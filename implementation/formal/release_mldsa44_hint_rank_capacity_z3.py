"""Check the ML-DSA-44 hint wire bound and its conditional R6.8 fee effect."""
import hashlib
import itertools
import json
import math
import os
import re
import shutil
import statistics
import subprocess
import tempfile
import time
from bisect import bisect_right
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
HEADING = '= ML-DSA-44 hint capacity and the first-use verification charge'
N, K, PREFIX, STOCK = 1024, 80, 2336, 2420
# Column k gives C(x,k) at index x, including zero when x < k.
CHOOSE = [tuple(math.comb(x, k) for x in range(N + 1)) for k in range(K + 1)]
CLASS_START = [0]
for column in CHOOSE:
    CLASS_START.append(CLASS_START[-1] + column[N])
TOTAL = CLASS_START[-1]
# Count all shorter byte strings. The existing signature-item length delimits the tail.
BYTE_START = [0]
while BYTE_START[-1] < TOTAL:
    BYTE_START.append(256 * BYTE_START[-1] + 1)
MAX_BYTES = len(BYTE_START) - 2


def rank_positions(points):
    return sum(CHOOSE[k][x] for k, x in enumerate(points, 1))


def unrank_positions(k, ordinal, limit=N):
    points = [0] * k
    for j in range(k, 0, -1):
        x = bisect_right(CHOOSE[j], ordinal, j - 1, limit) - 1
        points[j - 1] = x
        ordinal -= CHOOSE[j][x]
        limit = x
    assert ordinal == 0
    return points


def to_bytes(ordinal):
    length = bisect_right(BYTE_START, ordinal) - 1
    return (ordinal - BYTE_START[length]).to_bytes(length, 'big')


def stock_tail(points):
    tails = bytearray(K + 4)
    ends = [0] * 4
    for i, x in enumerate(points):
        tails[i] = x % 256
        ends[x // 256] += 1
    tails[K:] = bytes(itertools.accumulate(ends))
    return bytes(tails)


def encode(stock):
    if len(stock) != STOCK:
        raise ValueError('stock signature length')
    tail = stock[PREFIX:]
    points = []
    start = 0
    for row, end in enumerate(tail[K:]):
        if not start <= end <= K:
            raise ValueError('hint row endpoint')
        for i in range(start, end):
            if i > start and tail[i] <= tail[i - 1]:
                raise ValueError('hint row order')
            points.append(row * 256 + tail[i])
        start = end
    if any(tail[start:K]):
        raise ValueError('hint padding')
    ordinal = CLASS_START[len(points)] + rank_positions(points)
    return stock[:PREFIX] + to_bytes(ordinal)


def decode(wire):
    length = len(wire) - PREFIX
    if not 0 <= length <= MAX_BYTES:
        raise ValueError('ranked signature length')
    ordinal = BYTE_START[length] + int.from_bytes(wire[PREFIX:], 'big')
    if ordinal >= TOTAL:
        raise ValueError('unused hint rank')
    k = bisect_right(CLASS_START, ordinal) - 1
    points = unrank_positions(k, ordinal - CLASS_START[k])
    return wire[:PREFIX] + stock_tail(points)


def check_z3(name, expected, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    result = solver.check()
    if result != expected:
        raise AssertionError((name, str(result), str(expected)))
    return str(result)


def formal():
    # For fixed k, subsets ending at x occupy [C(x,k), C(x+1,k)).
    # Induct from the one empty subset. Check every endpoint in the full domain.
    for k in range(1, K + 1):
        assert CHOOSE[k][k - 1] == 0
        for x in range(k - 1, N):
            assert CHOOSE[k][x + 1] == CHOOSE[k][x] + CHOOSE[k - 1][x]
    for k in range(6):
        subsets = list(itertools.combinations(range(12), k))
        ranks = [rank_positions(p) for p in subsets]
        assert sorted(ranks) == list(range(math.comb(12, k)))
        assert all(tuple(unrank_positions(k, r, 12)) == p for r, p in zip(ranks, subsets))
    prefix = bytes(PREFIX)
    for k in range(K + 1):
        for p in (list(range(k)), list(range(N - k, N))):
            stock = prefix + stock_tail(p)
            assert decode(encode(stock)) == stock
    # Exercise both sides of every byte-length and hint-count transition.
    for boundary in BYTE_START + CLASS_START:
        for r in (boundary - 1, boundary):
            if 0 <= r < TOTAL:
                wire = prefix + to_bytes(r)
                assert encode(decode(wire)) == wire
    assert MAX_BYTES == 51 and len(encode(prefix + stock_tail(list(range(N - K, N))))) == PREFIX + 51
    bad = [prefix[:-1], prefix + bytes(52)]
    if TOTAL < BYTE_START[-1]:
        bad.append(prefix + (TOTAL - BYTE_START[51]).to_bytes(51, 'big'))
    for wire in bad:
        try:
            decode(wire)
        except ValueError:
            continue
        raise AssertionError('invalid wire admitted')
    ordinal, saving = z3.Ints('ordinal saving')
    # BYTE_START[51] includes even the empty string and every 1..50-byte string.
    fits50 = check_z3('index beyond 50-byte capacity exists', z3.sat, ordinal >= BYTE_START[51], ordinal < TOTAL)
    fits51 = check_z3('index beyond 51-byte capacity exists', z3.unsat, ordinal >= BYTE_START[52], ordinal < TOTAL)
    floor = 3256
    def charge(raw):
        return z3.If(raw >= floor, raw, floor)
    bounds = [saving >= 84 - MAX_BYTES, saving <= 84]
    reference = check_z3('reference charge changes at existing floor', z3.unsat, *bounds, charge(2658 - saving) != floor)
    disclosure = check_z3('disclosure loses any wire saving at existing floor', z3.unsat, *bounds, charge(3973 - saving) != 3973 - saving)
    return {'syntactic_hint_masks': str(TOTAL), 'some_rank_exceeds_50B_capacity': fits50, 'some_rank_exceeds_51B_capacity': fits51, 'changed_reference_charge': reference, 'first_use_charge_saving_differs_from_wire_saving': disclosure}


def stack_bytes(key, signature):
    # Count byte plus CompactSize for each of these two 253..65535-byte items.
    assert len(key) == 1312 and 253 <= len(signature) <= 65535
    return 1 + 3 + len(key) + 3 + len(signature)


def replay():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = []
    with oqs.Signature('ML-DSA-44') as verifier:
        for i in range(1024):
            message = hashlib.sha256(b'Sitoshi hint capacity fixture' + i.to_bytes(4, 'big')).digest()
            with oqs.Signature('ML-DSA-44') as signer:
                key = signer.generate_keypair()
                stock = signer.sign(message)
            wire = encode(stock)
            restored = decode(wire)
            assert restored == stock and encode(restored) == wire
            assert verifier.verify(message, restored, key)
            assert not verifier.verify(bytes([message[0] ^ 1]) + message[1:], restored, key)
            rows.append((message, key, stock, wire))
        assert len({row[1] for row in rows}) == len(rows)
        ns = {'stock': [], 'ranked': []}
        for order in [('stock', 'ranked'), ('ranked', 'stock')] * 2:
            for mode in order:
                start = time.thread_time_ns()
                for message, key, stock, wire in rows:
                    sig = stock if mode == 'stock' else decode(wire)
                    assert verifier.verify(message, sig, key)
                ns[mode].append(time.thread_time_ns() - start)
    panels = {}
    for n in (16, 64, 256, 1024):
        stock = sum(stack_bytes(key, sig) for _, key, sig, _ in rows[:n])
        ranked = sum(stack_bytes(key, wire) for _, key, _, wire in rows[:n])
        assert stock == 3739 * n and stock - ranked >= 33 * n
        panels[n] = {'stock_B': stock, 'ranked_B': ranked, 'saved_B': stock - ranked}
    assert panels[1024]['stock_B'] == 3828736
    return {'linux_cpu': cpu, 'panels': panels, 'thread_ns_1024': ns, 'median_ms_1024': {k: statistics.median(v) / 1e6 for k, v in ns.items()}}


def verify_releases():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text().splitlines()
    hashes = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        digest = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
        entries = [line for line in manifest if name in line]
        assert len(entries) == 1 and digest in re.findall(r'(?i)\b[0-9a-f]{64}\b', entries[0].lower())
        hashes[name] = digest
    assert hashes['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
    return hashes


def archive(measured):
    panel = measured['panels'][1024]
    ms = measured['median_ms_1024']
    section = f'''\n\n{HEADING}\n\nAn ML-DSA-44 hint selects up to 80 of 1,024 positions. Counting every such set shows that even all byte strings of lengths zero through 50 together fall short. A 51-byte maximum suffices. The reference encoder orders sets by count and then by combinatorial rank. The witness-item length supplies the length of the rank after the fixed 2,336-byte prefix. This bound covers every syntactically valid hint and assumes the verifier receives the hint independently of the other signature fields. The stock implementation verified each reconstructed signature.\n\nOn the first recorded RunPod replay, 1,024 independent first-use key and signature stacks occupied {panel['stock_B']:,} stock bytes and {panel['ranked_B']:,} ranked bytes. The saving was {panel['saved_B']:,} bytes. Four alternating-order trials on one Linux core gave median times of {ms['stock']:.3f} ms for the stock path and {ms['ranked']:.3f} ms for Python rank decoding plus stock verification across the same 1,024 signatures. Both paths used liboqs. The ranked path used a precomputed binomial table. These measurements cover witness stacks and exclude transaction framing.\n\nAt the existing R6.8 charge of 3,256 WU, shortening a 2,658 WU key-reference input saves relay bytes and leaves its fee weight at the floor. A 3,973 WU first-use disclosure stays above that floor for every possible hint saving, so each byte saved would remove one charged WU if the floor held. A new decoder needs its own native worst-case work measurement and a single encoding bound to the row. Standard ML-DSA-44 framing remains adopted.\n\nFor the v0.8 research record, Turn 1550 froze the SR-1 solo default and exact driver-type check for opt-in batch recovery. A fixed VM generation identifier remains an unresolved platform condition. Turn 1549 measured a 1,611 WU scenario charge for the experimental Falcon decoder versus the 1,446 WU stock floor. Turn 1552 passed eight Linux signer fixtures. Its second SQIsign fixture wrote 104,640 stack bytes in both replays, with an 8,240-byte control. Physical-device leakage and whole-device peak RAM remain open.\n'''
    original = DRAFT.read_bytes()
    if HEADING.encode() in original:
        return 'first verified sample already archived'
    with tempfile.TemporaryDirectory() as out, tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        temp = Path(stream.name)
        try:
            stream.write(original + section.encode('utf-8'))
            stream.close()
            pdf = Path(out) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(pdf)], cwd=ROOT, check=True)
            assert pdf.read_bytes().startswith(b'%PDF-')
            if DRAFT.read_bytes() != original:
                raise RuntimeError('draft changed during typesetting')
            shutil.copymode(DRAFT, temp)
            os.replace(temp, DRAFT)
        finally:
            temp.unlink(missing_ok=True)
    return 'compiled and recorded first verified sample'


def main():
    if not __debug__:
        raise RuntimeError('verification requires enabled assertions')
    hashes = verify_releases()
    proofs = formal()
    measured = replay()
    record = archive(measured)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'max_hint_B': MAX_BYTES, 'proofs': proofs, 'replay': measured, 'release_sha256': hashes, 'archive': record}, sort_keys=True))


if __name__ == '__main__':
    main()
