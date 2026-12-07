"""Measure address-based sharing in same-key SLH-DSA-SHA2-128s payment relay.

Run from the repository root with the Core pod's Python. The receiver already
has the public key and ordered messages. Both wire sizes exclude that common
context. The frame contains a header, literal signature fields, and every
first occurrence of a shared field. Stock liboqs decides signature validity.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
ALG = 'SLH_DSA_PURE_SHA2_128S'
NODE = 16
HEIGHT = 9
LAYERS = 7
WOTS = 35 * NODE
PREFIX = NODE + 14 * (12 + 1) * NODE
SIG = PREFIX + LAYERS * (WOTS + HEIGHT * NODE)
TAG = b'SPR1'
LIMIT = 1024
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
BEGIN = '// BEGIN release-slh128s-shared-payment-authentication-bytes'
END = '// END release-slh128s-shared-payment-authentication-bytes'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def positions(pk, message, randomizer):
    # FIPS 205 pure mode with an empty context. SHA2-128s uses one
    # MGF1-SHA256 block for its 21 FORS, 7 tree and 2 leaf-index bytes.
    digest = hashlib.sha256(randomizer + pk + b'\x00\x00' + message).digest()
    expanded = hashlib.sha256(randomizer + pk[:NODE] + digest + bytes(4)).digest()
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(expanded[28:30], 'big') & 511
    for layer in range(LAYERS):
        yield layer, tree, leaf
        leaf, tree = tree & 511, tree >> HEIGHT


def fields(pk, message, randomizer):
    for layer, tree, leaf in positions(pk, message, randomizer):
        # At layer zero the WOTS message comes from the payment's FORS roots.
        # At each higher layer it is the root of the named lower XMSS tree.
        yield WOTS, ('wots', layer, tree, leaf) if layer else None
        for height in range(HEIGHT):
            yield NODE, ('auth', layer, tree, height, (leaf >> height) ^ 1)


def encode(pk, messages, signatures):
    count = len(messages)
    require(len(pk) == 32 and 1 <= count <= LIMIT and len(signatures) == count, 'frame context')
    frame = bytearray(TAG + count.to_bytes(2, 'big'))
    seen = {}
    saved = {'auth': 0, 'wots': 0}
    for message, sig in zip(messages, signatures):
        require(len(sig) == SIG, 'signature width')
        frame.extend(sig[:PREFIX])
        cursor = PREFIX
        for width, key in fields(pk, message, sig[:NODE]):
            value = sig[cursor:cursor + width]
            cursor += width
            if key is not None and key in seen:
                require(value == seen[key], 'different bytes at a repeated address')
                saved[key[0]] += width
            else:
                frame.extend(value)
                if key is not None:
                    seen[key] = value
        require(cursor == len(sig), 'field partition')
    require(len(frame) == 6 + count * SIG - sum(saved.values()), 'wire accounting')
    return bytes(frame), saved


def decode(pk, messages, frame):
    count = len(messages)
    require(len(pk) == 32 and 1 <= count <= LIMIT, 'receiver context')
    require(frame[:6] == TAG + count.to_bytes(2, 'big'), 'frame header')
    cursor = 6

    def take(width):
        nonlocal cursor
        end = cursor + width
        require(end <= len(frame), 'truncated frame')
        value = frame[cursor:end]
        cursor = end
        return value

    seen = {}
    result = []
    for message in messages:
        prefix = take(PREFIX)
        sig = bytearray(prefix)
        for width, key in fields(pk, message, prefix[:NODE]):
            if key is None:
                sig.extend(take(width))
                continue
            if key not in seen:
                seen[key] = take(width)
            sig.extend(seen[key])
        require(len(sig) == SIG, 'decoded signature width')
        result.append(bytes(sig))
    require(cursor == len(frame), 'trailing frame bytes')
    return result


def unsat(claim, *constraints):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    require(solver.check() == z3.unsat, claim)


def formal_checks():
    # Independent global index representation. Local tree and sibling index
    # must identify exactly one global sibling address at each fixed height.
    a, b = z3.BitVecs('position_a position_b', 63)
    checks = 0
    for layer in range(LAYERS):
        shift = HEIGHT * layer
        a_at, b_at = z3.LShR(a, shift), z3.LShR(b, shift)
        for h in range(HEIGHT):
            a_sib = z3.LShR(a_at & 511, h) ^ 1
            b_sib = z3.LShR(b_at & 511, h) ^ 1
            local_equal = z3.And(z3.LShR(a_at, HEIGHT) == z3.LShR(b_at, HEIGHT), a_sib == b_sib)
            global_equal = (z3.LShR(a, shift + h) ^ 1) == (z3.LShR(b, shift + h) ^ 1)
            unsat('sibling address decomposition', local_equal != global_equal)
            checks += 1
    count, shared = z3.Ints('payment_count emitted_shareable_bytes')
    literal_per_payment = PREFIX + WOTS
    floor16 = 6 + 16 * literal_per_payment
    unsat('literal lower bound', count >= 16, shared >= 0,
          6 + count * literal_per_payment + shared < floor16)
    require(floor16 > 51200, '50 KiB comparison')
    return {'address_equivalences_unsat': checks, 'literal_bytes_per_payment': literal_per_payment,
            'frame_floor_at_16_B': floor16}


def replay_sweep():
    script = ROOT / 'implementation/formal/release_aggregate_proof_sweep_crossover_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError('SIT-BIP-0103 replay failed\n' + (run.stdout + run.stderr)[-2400:])
    for line in reversed(run.stdout.splitlines()):
        try:
            doc = json.loads(line)
        except ValueError:
            continue
        if isinstance(doc, dict) and 'first_saving_deposits_at_49999_B' in doc:
            cutoffs = doc['first_saving_deposits_at_49999_B']
            require(cutoffs == {'independent_ml': 21, 'shared_ml_only': None, 'whole_hybrid': 732}, 'T2756 crossover mismatch')
            require(doc.get('public_v1_3_sha256') == V13, 'T2756 public digest')
            return cutoffs
    raise ValueError('T2756 receipt missing')


def public_hashes():
    directory = ROOT / 'specs/releases'
    manifest = (directory / 'SHA256SUMS.txt').read_text()
    files = sorted(directory.glob('Sitoshi-PQ-BTC-v*.pdf'))
    require(bool(files), 'public archive empty')
    for path in files:
        lines = [line for line in manifest.splitlines() if path.name in line]
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        require(len(lines) == 1 and re.search(r'\b' + digest + r'\b', lines[0]), 'manifest mismatch for ' + path.name)
    pdf = directory / 'Sitoshi-PQ-BTC-v1.3.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == V13, 'v1.3 digest')
    return len(files)


def benchmark():
    messages = [hashlib.sha256(b'Sitoshi SLH relay payment\x00' + i.to_bytes(4, 'big')).digest() for i in range(16)]
    rows = []
    with oqs.Signature(ALG) as stock:
        pk = stock.generate_keypair()
        signatures = [stock.sign(m) for m in messages]
        require(SIG == 7856 and all(len(s) == SIG for s in signatures), 'stock layout')
        for count in (1, 2, 4, 8, 16):
            ms, ss = messages[:count], signatures[:count]
            frame, saved = encode(pk, ms, ss)
            recovered = decode(pk, ms, frame)
            require(recovered == ss, 'stock signature round trip')
            require(all(stock.verify(m, s, pk) for m, s in zip(ms, recovered)), 'stock signature verification')
            rows.append({'payments': count, 'raw_B': sum(map(len, ss)), 'frame_B': len(frame),
                         'auth_B_omitted': saved['auth'], 'upper_WOTS_B_omitted': saved['wots'],
                         'net_relay_B_saved': count * SIG - len(frame)})
        require(rows[-1]['auth_B_omitted'] > 0, 'fixture exercised sharing')
        # Corrupt only literal FORS material, leaving addresses and framing intact.
        damaged = bytearray(frame)
        damaged[6 + NODE] ^= 1
        changed = decode(pk, messages, bytes(damaged))
        require(not stock.verify(messages[0], changed[0], pk), 'changed payment authorization')
        require(not stock.verify(messages[1], recovered[0], pk), 'message substitution')
        for malformed in (frame[:-1], frame + b'\x00', bytes(6) + frame[6:]):
            try:
                decode(pk, messages, malformed)
            except ValueError:
                continue
            raise ValueError('malformed frame accepted')
        samples = {'raw': [], 'frame': []}
        for i in range(8):
            for mode in (('raw', 'frame') if i % 2 == 0 else ('frame', 'raw')):
                start = time.thread_time_ns()
                batch = signatures if mode == 'raw' else decode(pk, messages, frame)
                ok = all(stock.verify(m, s, pk) for m, s in zip(messages, batch))
                elapsed = time.thread_time_ns() - start
                require(ok, 'timed authorization')
                samples[mode].append(elapsed)
    return rows, samples


def archive(rows, checks, samples):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    text = original.decode('utf-8')
    require(text.count(BEGIN) == text.count(END) and text.count(BEGIN) <= 1, 'draft markers')
    if BEGIN in text:
        require(text.index(BEGIN) < text.index(END), 'draft marker order')
        return 'first verified panel already archived'
    section = [BEGIN, '== Sharing authentication data across SLH-DSA payments', '',
               'A relay receiver starts with one public key and the ordered payment messages. The sender transmits each upper WOTS+ signature and each Merkle sibling once per hypertree address. The receiver restores each complete signature and verifies it with stock liboqs. Each frame includes its six-byte header. The table gives bytes for one generated key.', '',
               '#table(columns: 4, [Payments], [Stock bytes], [Relay bytes], [Net bytes saved],']
    for r in rows:
        section.append('[{payments}], [{raw_B}], [{frame_B}], [{net_relay_B_saved}],'.format(**r))
    section += [')', '', f"The codec retains {checks['literal_bytes_per_payment']:,} literal bytes per payment. Even if all shareable fields were free, a 16-payment frame would occupy at least {checks['frame_floor_at_16_B']:,} bytes. This bound applies to this encoding. Stock transaction witnesses still carry every signature.", '',
                'Eight paired runs on one pinned host core verified the same 16 messages in alternating order. Median thread CPU was %.3f ms for the stock bytes and %.3f ms for frame decoding plus stock verification.' % (statistics.median(samples['raw']) / 1e6, statistics.median(samples['frame']) / 1e6), '',
                'The T2756 transaction replay places the first saving from a 49,999-byte whole-hybrid replacement at 732 deposits. Replacing only the shared ML-DSA signature at that size yields no saving. The R6.5 veto still requires matched first active-chain connection CPU measurements from the same parent.', END, '']
    with tempfile.TemporaryDirectory(dir=draft.parent) as temp:
        candidate = Path(temp) / draft.name
        # Keep the source alongside the original for relative Typst includes.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as staged:
            staged.write(original + ('\n' + '\n'.join(section)).encode('utf-8'))
            stage = Path(staged.name)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(candidate.with_suffix('.pdf'))], check=True)
            require(draft.read_bytes() == original, 'draft changed during compilation; retry against latest')
            os.replace(stage, draft)
        finally:
            stage.unlink(missing_ok=True)
    return 'compiled and archived first verified panel'


def main():
    hashes = public_hashes()
    crossover = replay_sweep()
    checks = formal_checks()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    rows, samples = benchmark()
    require(all(r['frame_B'] >= 6 + r['payments'] * checks['literal_bytes_per_payment'] for r in rows), 'wire floors')
    disposition = archive(rows, checks, samples)
    print(json.dumps({'status': 'verified', 'algorithm': ALG, 'formal': checks, 'panels': rows,
                      'pinned_core': core, 'verify_16_thread_ns': samples, 'T2756_first_saving_deposits': crossover,
                      'public_pdf_hashes_checked': hashes, 'public_v1_3_sha256': V13, 'draft': disposition,
                      'scope': 'Same-key relay with ordered messages supplied to both paths. Bitcoin transaction weight savings: 0 WU.'}))


if __name__ == '__main__':
    main()
