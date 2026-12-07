"""Infer an SLH-DSA-SHA2-128s relay suffix from public hypertree addresses.

Run from any directory. --archive saves the verified public fixture and compiles
an archival draft update. Ordinary replay reads that fixture when available.
The packet assumes an ordered message list and a common public key at both ends.
"""
import argparse
import bisect
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = Path(__file__).with_name('release_slh128s_address_inferred_suffix.fixture')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
MARK = '// release-slh128s-address-inferred-suffix-v1'
PUBLIC = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
N = 16
LAYERS = 7
HEIGHT = 9
WOTS = 35 * N
LAYER = WOTS + HEIGHT * N
SIG = N + 14 * 13 * N + LAYERS * LAYER
COUNT = 32
RAW = b'SAR1'
COPY = b'SAC1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def address(pk, message, randomizer):
    # FIPS 205 pure mode, empty context. The 30-byte H_msg output fits
    # in MGF1 counter zero. Tree and leaf fields are padded separately.
    internal = b'\x00\x00' + message
    digest = sha(randomizer + pk + internal)
    fields = sha(randomizer + pk[:N] + digest + bytes(4))[:30]
    tree = int.from_bytes(fields[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(fields[28:30], 'big') & 511
    return (tree << HEIGHT) | leaf


def copy_bytes(differing_bits):
    if differing_bits == 0:
        # Equal position still permits a different message-dependent FORS root
        # and a different bottom WOTS signature. Keep both literal.
        return (LAYERS - 1) * LAYER + HEIGHT * N
    layer, bit = divmod(differing_bits - 1, HEIGHT)
    return (LAYERS - 1 - layer) * LAYER + (HEIGHT - 1 - bit) * N


def formal():
    x, y, mid = z3.BitVecs('x y mid', 63)
    checked = 0
    for cut in range(64):
        # Sharing a binary prefix is an interval in unsigned address order.
        # Either sorted neighbour therefore attains the best previous prefix.
        s = z3.SolverFor('QF_BV')
        s.add(z3.ULE(x, mid), z3.ULE(mid, y), z3.LShR(x, cut) == z3.LShR(y, cut),
              z3.LShR(mid, cut) != z3.LShR(x, cut))
        require(s.check() == z3.unsat, 'unsigned prefix interval')
        checked += 1
    fields = []
    for layer in range(LAYERS):
        fields.append((WOTS, HEIGHT * layer if layer else -1))
        fields.extend((N, HEIGHT * layer + level) for level in range(HEIGHT))
    for bits in range(64):
        delta = x ^ y
        s = z3.SolverFor('QF_BV')
        s.add(delta == 0 if bits == 0 else z3.LShR(delta, bits - 1) == 1)
        # Sibling selection toggles the same low bit for both addresses, so
        # equality of their shifted addresses is sufficient and necessary for
        # equality of the addressed node. Equal byte strings can also occur by chance.
        s.add(z3.Or(*[(z3.LShR(x, h) == z3.LShR(y, h)) != z3.BoolVal(h >= bits)
                      for h in range(63)]))
        require(s.check() == z3.unsat, 'field address equivalence')
        checked += 1
        suffix = 0
        for width, height in reversed(fields):
            if height < bits:
                break
            suffix += width
        require(suffix == copy_bytes(bits), 'wire suffix length')
    require(SIG == 7856 and SIG - copy_bytes(0) == 3488, 'signature layout')
    return checked


def plan(history, pos):
    if not history:
        return 0, None
    i = bisect.bisect_left(history, (pos, -1))
    neighbours = history[max(0, i - 1):i + 1]
    bits, source = min(((other ^ pos).bit_length(), ordinal) for other, ordinal in neighbours)
    return copy_bytes(bits), source


def header(magic, count):
    return magic + count.to_bytes(2, 'big')


def encode(pk, messages, signatures):
    require(len(signatures) == len(messages), 'signature count')
    result = bytearray(header(COPY, len(messages)))
    history = []
    for i, (message, sig) in enumerate(zip(messages, signatures)):
        pos = address(pk, message, sig[:N])
        size, source = plan(history, pos)
        require(len(sig) == SIG, 'stock signature size')
        if size:
            require(sig[-size:] == signatures[source][-size:], 'inferred suffix differs on stock bytes')
        result.extend(sig[:SIG - size])
        bisect.insort(history, (pos, i))
    return bytes(result)


def receive(packet, pk, messages, verifier):
    magic = packet[:4]
    require(magic in (RAW, COPY) and packet[:6] == header(magic, len(messages)), 'packet header')
    offset = 6
    history = []
    signatures = []
    for i, message in enumerate(messages):
        size, source = 0, None
        if magic == COPY:
            randomizer = packet[offset:offset + N]
            require(len(randomizer) == N, 'missing randomizer')
            pos = address(pk, message, randomizer)
            size, source = plan(history, pos)
        end = offset + SIG - size
        require(end <= len(packet), 'truncated signature')
        sig = packet[offset:end]
        if size:
            sig += signatures[source][-size:]
        require(verifier.verify(message, sig, pk), 'stock verification failed')
        signatures.append(sig)
        if magic == COPY:
            bisect.insort(history, (pos, i))
        offset = end
    require(offset == len(packet), 'trailing bytes')
    return signatures


def messages_for_fixture():
    return [sha(b'Sitoshi SLH address suffix v1/' + i.to_bytes(2, 'big')) for i in range(COUNT)]


def load_fixture(algorithm, messages):
    if FIXTURE.exists():
        data = FIXTURE.read_bytes()
    else:
        with oqs.Signature(algorithm) as signer:
            pk = signer.generate_keypair()
            data = pk + b''.join(signer.sign(m) for m in messages)
    require(len(data) == 32 + len(messages) * SIG, 'public fixture length')
    return data, data[:32], [data[i:i + SIG] for i in range(32, len(data), SIG)]


def negative_controls(verifier, pk, messages, compact):
    altered = bytearray(compact)
    altered[6 + N] ^= 1
    cases = [(compact[:-1], messages), (compact + b'X', messages), (bytes(altered), messages),
             (compact, messages[:-1]), (compact, messages[:-1] + [sha(b'different payment')])]
    for packet, supplied in cases:
        try:
            receive(packet, pk, supplied, verifier)
        except ValueError:
            continue
        raise ValueError('invalid reply accepted')
    return len(cases)


def bench(verifier, pk, messages, signatures):
    rows = []
    for width in (1, 4, 16, 32):
        msgs, sigs = messages[:width], signatures[:width]
        packets = {'raw': header(RAW, width) + b''.join(sigs), 'inferred': encode(pk, msgs, sigs)}
        for packet in packets.values():
            require(receive(packet, pk, msgs, verifier) == sigs, 'signature replay mismatch')
        samples = {mode: [] for mode in packets}
        for trial in range(8):
            for mode in (('raw', 'inferred') if trial % 2 == 0 else ('inferred', 'raw')):
                start = time.thread_time_ns()
                result = receive(packets[mode], pk, msgs, verifier)
                elapsed = time.thread_time_ns() - start
                require(result == sigs, 'timed signature mismatch')
                samples[mode].append(elapsed)
        deltas = [a - b for a, b in zip(samples['inferred'], samples['raw'])]
        rows.append({'payments': width, 'raw_B': len(packets['raw']), 'inferred_B': len(packets['inferred']),
                     'saved_B': len(packets['raw']) - len(packets['inferred']), 'receiver_thread_ns': samples,
                     'median_paired_extra_ns': statistics.median(deltas), 'packet_sha256': sha(packets['inferred']).hex()})
    return rows, negative_controls(verifier, pk, messages, packets['inferred'])


def original_replay():
    path = ROOT / 'implementation/formal/redteam_bip84_paired_column_carries.py'
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=120)
    require(result.returncode == 0, 'SIT-BIP-0501 replay failed: ' + (result.stdout + result.stderr)[-1000:])
    reports = [json.loads(line) for line in result.stdout.splitlines() if line.lstrip().startswith('{')]
    def records(obj):
        if isinstance(obj, dict):
            yield obj
            for child in obj.values():
                yield from records(child)
        elif isinstance(obj, list):
            for child in obj:
                yield from records(child)
    require(any(r.get('paired_column_record_B') == 94 and r.get('single_column_record_B') == 158
                for r in records(reports)), 'missing 158 B / 94 B scalar record result')
    return path.name


def public_hashes():
    checked = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        expected, name = line.split(maxsplit=1)
        pdf = RELEASES / Path(name.strip().lstrip('*')).name
        require(pdf.name not in checked and pdf.suffix == '.pdf', 'duplicate or invalid manifest entry')
        digest = sha(pdf.read_bytes()).hex()
        require(digest == expected.lower(), 'release digest mismatch: ' + pdf.name)
        checked[pdf.name] = digest
    require(set(checked) == {p.name for p in RELEASES.glob('*.pdf')}, 'incomplete PDF manifest')
    require(checked.get('Sitoshi-PQ-BTC-v1.3.pdf') == PUBLIC, 'v1.3 pin')
    return len(checked)


def archive(result, fixture):
    previous = DRAFT.read_bytes()
    text = previous.decode('utf-8')
    digest = result['public_fixture_sha256']
    if MARK in text:
        require(FIXTURE.exists() and digest in text.split(MARK, 1)[1], 'archived fixture mismatch')
        return 'replayed archived fixture'
    row = result['panels'][-1]
    addition = f'''\n\n{MARK}\n== Public addresses as an SLH-DSA relay index\n\nFor 32 ordered payment digests under one SHA2-128s public key, the ordinary reply occupied {row['raw_B']:,} bytes. Inferring a previous signature and its reusable suffix from the public hypertree address reduced the reply to {row['inferred_B']:,} bytes. Both frames carry a six-byte header. The receiver recovered every original signature and verified it with liboqs. The median paired difference in receiver thread CPU (inferred minus ordinary) was {row['median_paired_extra_ns'] / 1000:.2f} microseconds across eight pairs. Both parties already had the ordered messages and public key. Bitcoin still carries the full 7,856-byte signature.\n\nThe equal-position case retains the randomizer, FORS signature and bottom WOTS+ signature. Public address equality justifies copying the upper suffix. The Z3 checks cover all 64 possible lengths of the address difference and the choice of a previous address in sorted order. The host test includes address derivation, reconstruction and ordinary verification. Physical signer timing and block acceptance require separate measurements.\n\nPublic replay fixture SHA-256: #raw("{digest}").\n\n=== Council evidence since the previous archive entry\n\nIn T2772, one shared ML-DSA-44 authorization plus 1,024 individual Schnorr checks took 39.95 ms median on the measured host. Batching Schnorr verification with the same libsecp256k1 build took 22.81 ms and won all eight pairs at that width. In the independent T2773 second-key panel, suffix copying saved 3,104 relay bytes across 32 payments. T2774 reduced the optional signer cache from 512 to 496 bytes and measured 364.70 microseconds of additional median top-path CPU across eight paired samples.\n\nR6.5 remains under review. T2767 identified the shard 128 counter as SHA-256 digest bits. The five flagged shards still require candidate and honest first-connection CPU receipts from the same parent to decide the 1.20-times gate.\n'''
    candidate = previous + addition.encode('utf-8')
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        pdf = Path(temp) / 'check.pdf'
        # A sibling source preserves all paths relative to the archival draft.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            source = Path(out.name)
            out.write(candidate)
        try:
            shutil.copymode(DRAFT, source)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compile')
            require(DRAFT.read_bytes() == previous, 'draft advanced during verification')
            if not FIXTURE.exists():
                with tempfile.NamedTemporaryFile(dir=FIXTURE.parent, delete=False) as handle:
                    staged = Path(handle.name)
                    handle.write(fixture)
                try:
                    try:
                        os.link(staged, FIXTURE)
                    except FileExistsError:
                        pass
                finally:
                    staged.unlink(missing_ok=True)
            require(FIXTURE.read_bytes() == fixture, 'different public fixture installed')
            os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return 'public fixture retained and archival draft compiled'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    algorithm = next((a for a in oqs.get_enabled_sig_mechanisms() if a in
                      ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')), None)
    require(algorithm is not None, 'FIPS 205 pure SHA2-128s provider required')
    obligations = formal()
    # Exercise ties, duplicate positions, interior neighbours and both extremes.
    history = []
    for i, pos in enumerate((0, (1 << 63) - 1, 511, 512, 511, 256, 1 << 62, 0)):
        size, source = plan(history, pos)
        expected = max((copy_bytes((other ^ pos).bit_length()) for other, _ in history), default=0)
        require(size == expected and (source is None or source < i), 'neighbour selection')
        bisect.insort(history, (pos, i))
    original = original_replay()
    pdf_count = public_hashes()
    msgs = messages_for_fixture()
    data, pk, sigs = load_fixture(algorithm, msgs)
    with oqs.Signature(algorithm) as verifier:
        panels, controls = bench(verifier, pk, msgs, sigs)
    result = {'algorithm': algorithm, 'pinned_cpu': cpu, 'z3_unsat': obligations,
              'public_fixture_sha256': sha(data).hex(), 'panels': panels, 'rejection_controls': controls,
              'original_replay': original, 'release_hashes_checked': pdf_count, 'v1_3_sha256': PUBLIC,
              'scope': 'Ordered same-key relay, empty signing context. Receiver CPU includes parsing and stock verification. Signing, encoding, transport and block connection are outside the timer.'}
    if args.archive:
        result['draft'] = archive(result, data)
    print(json.dumps(result))


if __name__ == '__main__':
    main()
