"""Prove a byte cap for lossless ML-DSA-44 relay hints and replay stock signatures."""
import argparse
import hashlib
import json
import os
import random
import subprocess
import sys
import tempfile
from bisect import bisect_right
from dataclasses import dataclass
from math import comb
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
ROWS = 4
DEGREE = 256
SLOTS = ROWS * DEGREE
OMEGA = 80
TAIL = OMEGA + ROWS
STOCK_FRAMES = {1: 3739, 4: 14953, 16: 59809, 64: 239233}


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Group:
    weight: int
    count: int
    size: int
    first: int


def make_table():
    groups = []
    next_code = 0
    previous_size = 0
    for weight in range(OMEGA + 1):
        count = comb(SLOTS, weight)
        # At this byte length the class uses at most 1/81 of prefix space.
        size = ((count * (OMEGA + 1) - 1).bit_length() + 7) // 8
        first = next_code << (8 * (size - previous_size))
        require(first + count <= 256 ** size, 'prefix space overflow')
        groups.append(Group(weight, count, size, first))
        next_code = first + count
        previous_size = size
    return groups


GROUPS = make_table()
CAP = GROUPS[-1].size
STARTS = [g.first * 256 ** (CAP - g.size) for g in GROUPS]


def stock_tail(positions):
    require(len(positions) <= OMEGA and all(0 <= p < SLOTS for p in positions), 'support range')
    require(all(a < b for a, b in zip(positions, positions[1:])), 'support ordering')
    indices = bytes(p % DEGREE for p in positions)
    ends = bytes(sum(p < (row + 1) * DEGREE for p in positions) for row in range(ROWS))
    return indices.ljust(OMEGA, b'\0') + ends


def positions_of(tail):
    require(len(tail) == TAIL, 'stock tail size')
    start = 0
    positions = []
    for row, end in enumerate(tail[OMEGA:]):
        require(start <= end <= OMEGA, 'stock hint row boundary')
        indices = tail[start:end]
        require(all(a < b for a, b in zip(indices, indices[1:])), 'stock hint order')
        positions.extend(row * DEGREE + i for i in indices)
        start = end
    require(not any(tail[start:OMEGA]), 'stock hint padding')
    return positions


def encode(tail):
    positions = positions_of(tail)
    group = GROUPS[len(positions)]
    rank = sum(comb(p, i) for i, p in enumerate(positions, 1))
    require(rank < group.count, 'support rank overflow')
    return (group.first + rank).to_bytes(group.size, 'big')


def unrank(weight, rank):
    descending = []
    ceiling = SLOTS
    for i in range(weight, 0, -1):
        low, high = i - 1, ceiling
        while low + 1 < high:
            middle = (low + high) // 2
            if comb(middle, i) <= rank:
                low = middle
            else:
                high = middle
        rank -= comb(low, i)
        descending.append(low)
        ceiling = low
    require(rank == 0, 'support rank remainder')
    return list(reversed(descending))


def decode_one(data, offset):
    require(0 <= offset < len(data), 'missing hint')
    window = data[offset:offset + CAP].ljust(CAP, b'\0')
    word = int.from_bytes(window, 'big')
    index = bisect_right(STARTS, word) - 1
    require(index >= 0, 'unused prefix')
    group = GROUPS[index]
    end = offset + group.size
    require(end <= len(data), 'truncated hint')
    rank = int.from_bytes(data[offset:end], 'big') - group.first
    require(0 <= rank < group.count, 'unused code')
    return stock_tail(unrank(group.weight, rank)), end


def decode_stream(data, count):
    offset = 0
    result = []
    for _ in range(count):
        tail, offset = decode_one(data, offset)
        result.append(tail)
    require(offset == len(data), 'trailing hint data')
    return result


def prove_table():
    total = sum(g.count for g in GROUPS)
    require(256 ** 50 < total <= 256 ** 51 and CAP == 51, '51-byte capacity claim failed')
    # Every shorter code occupies all of its extensions to CAP bytes. A
    # prefix-free code bounded at 50 bytes has at most 256**50 such slots.
    word, a, b = z3.Ints('extended_word class_a class_b')
    def member(label):
        choices = []
        for g, start in zip(GROUPS, STARTS):
            stride = 256 ** (CAP - g.size)
            choices.append(z3.And(label == g.weight, word >= start, word < start + g.count * stride))
        return z3.Or(*choices)
    solver = z3.SolverFor('QF_LIA')
    solver.add(a < b, member(a), member(b))
    require(solver.check() == z3.unsat, 'ambiguous extended codeword or solver failure')
    for g in GROUPS:
        require(g.first + g.count <= 256 ** g.size, 'codeword does not fit')
    return total


def rejects(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError('malformed input accepted')


def boundary_panel():
    rng = random.Random(20444)
    tails = []
    for g in GROUPS:
        for positions in (list(range(g.weight)), list(range(SLOTS - g.weight, SLOTS)), sorted(rng.sample(range(SLOTS), g.weight))):
            tail = stock_tail(positions)
            encoded = encode(tail)
            require(len(encoded) == g.size and decode_one(encoded, 0) == (tail, g.size), 'weight boundary')
            for cut in range(len(encoded)):
                rejects(decode_one, encoded[:cut], 0)
            tails.append(tail)
    stream = b''.join(map(encode, tails))
    require(decode_stream(stream, len(tails)) == tails, 'mixed-width stream')
    rejects(decode_stream, stream + b'\0', len(tails))
    rejects(decode_one, b'\xff' * CAP, 0)
    rejects(encode, bytes(OMEGA) + bytes([81] * ROWS))
    rejects(encode, bytes(OMEGA) + bytes([1, 0, 0, 0]))
    rejects(encode, bytes(OMEGA) + bytes([2] * ROWS))
    rejects(encode, b'\x01' + bytes(TAIL - 1))
    return hashlib.sha256(stream).hexdigest()


def compact_item(data):
    require(253 <= len(data) <= 65535, 'fixture CompactSize width')
    return b'\xfd' + len(data).to_bytes(2, 'little') + data


def live_panel():
    records = []
    tails = []
    sizes = {}
    frame = bytearray(b'\x00')
    for i in range(64):
        message = hashlib.sha256(b'Sitoshi ML-DSA-44 hint replay v1' + bytes([i])).digest()
        with oqs.Signature('ML-DSA-44') as signer:
            public = signer.generate_keypair()
            signature = signer.sign(message)
        require((len(public), len(signature)) == (1312, 2420), 'stock profile changed')
        frame[0] = i + 1
        frame.extend(compact_item(public) + compact_item(signature))
        if i + 1 in STOCK_FRAMES:
            sizes[i + 1] = len(frame)
        records.append((public, message, signature))
        tails.append(signature[-TAIL:])
    require(sizes == STOCK_FRAMES, 'published stock frame sizes differ')
    require(len({pk for pk, _, _ in records}) == len(records), 'duplicate fixture key')
    encoded = b''.join(map(encode, tails))
    restored = decode_stream(encoded, len(records))
    with oqs.Signature('ML-DSA-44') as verifier:
        for (pk, message, signature), tail in zip(records, restored, strict=True):
            rebuilt = signature[:-TAIL] + tail
            require(rebuilt == signature and verifier.verify(message, rebuilt, pk), 'stock replay failed')
    return {'stock_frames_B': sizes, 'stock_accepts': len(records), 'stock_hint_bytes': len(records) * TAIL, 'encoded_hint_bytes': len(encoded)}


def verify_public_hashes():
    releases = ROOT / 'specs/releases'
    checked = {}
    for line in (releases / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, name = line.split(maxsplit=1)
        name = Path(name.lstrip('*')).name
        require(name not in checked and name.endswith('.pdf'), 'release manifest entry')
        actual = hashlib.sha256((releases / name).read_bytes()).hexdigest()
        require(actual == digest.lower(), 'release digest mismatch for ' + name)
        checked[name] = actual
    require(set(checked) == {p.name for p in releases.glob('*.pdf')}, 'release manifest coverage')
    require(checked.get('Sitoshi-PQ-BTC-v1.3.pdf', '').startswith('857942bd84ac'), 'v1.3 digest')
    return len(checked)


NOTE = '''
== Lossless ML-DSA-44 hint relay

A canonical ML-DSA-44 hint identifies up to 80 occupied positions among four rows of 256. The stock signature reserves 84 bytes for this field. The release verifier counts the possible supports at each weight and assigns each support a byte string that a receiver can delimit from its prefix. Every support fits in at most 51 bytes. At a cap of 50 bytes, a prefix-free code has fewer available slots than there are canonical supports. This bound assumes one independently decodable hint, an empty dictionary and no side information about its weight. The count covers the syntax accepted by the hint decoder. The frequency of each support in signer output is a separate question.

The verifier reproduces the stock reply sizes of 3,739, 14,953, 59,809 and 239,233 bytes for 1, 4, 16 and 64 wallets. It restores all 64 fresh signatures byte for byte and checks them with stock liboqs. T2792 separately measured a 236,608-byte ranked reply for 64 wallets with 1,363,760 ns of median additional receiver CPU. That timing belongs to the T2792 decoder. The consensus signature remains 2,420 bytes.

T2793 reconstructed 16 SLH-DSA-128s public roots. Its addressed-opening model required 46,592 bytes for FORS and 8,400 bytes for bottom-layer WOTS+ chain states, even with the upper layers supplied free. This counts 54,992 bytes on that fixture. It leaves succinct proofs of the signature relation open.

T2794 restored all eight padded Falcon enrollment fixtures from 48-byte backups on a guarded 64 KiB host thread stack. Median combined key-generation and signing CPU was 16.3872055 ms. The measurement covers the pinned key generator and excludes caller buffers, the signal stack and heap from the stack budget. Total device RAM and physical leakage remain open.

The R6.5 veto still requires candidate and honest first-connection CPU measurements from the same parent for T-005 shards 123, 125, 127, 128 and 129. T2780 measured repeatability of the identical honest block.
'''


def archive():
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    note = NOTE.encode('utf-8')
    heading = b'== Lossless ML-DSA-44 hint relay'
    if heading in original:
        require(original.count(heading) == 1 and note in original, 'existing editorial text needs review')
        candidate = original
    else:
        candidate = original + b'\n' + note
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
        temporary = Path(handle.name)
    try:
        temporary.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as work:
            output = Path(work) / 'archival-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temporary), str(output)], cwd=ROOT, check=True)
            require(output.read_bytes().startswith(b'%PDF-'), 'private draft compile failed')
        require(draft.read_bytes() == original, 'archival draft changed during verification')
        if candidate != original:
            temporary.chmod(draft.stat().st_mode & 0o777)
            os.replace(temporary, draft)
    finally:
        temporary.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true', help='compile and install the checked archival paragraph')
    args = parser.parse_args()
    total = prove_table()
    boundary_digest = boundary_panel()
    panel = live_panel()
    original = ROOT / 'implementation/formal/redteam_bip84_paired_column_carries.py'
    subprocess.run([sys.executable, str(original)], cwd=ROOT, check=True)
    hashes = verify_public_hashes()
    if args.archive:
        archive()
    print(json.dumps({'canonical_supports': str(total), 'minimax_prefix_cap_B': CAP, 'weights_checked': len(GROUPS), 'ambiguous_class_query': 'unsat', 'boundary_stream_sha256': boundary_digest, **panel, 'original_formal_replay': original.name, 'public_pdf_hashes_checked': hashes, 'archival_draft_checked': args.archive}, sort_keys=True))


if __name__ == '__main__':
    main()
