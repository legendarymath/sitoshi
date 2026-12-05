"""Check exact digest capacity and measure an asymmetric one-time hash-chain profile."""
import argparse
import hashlib
import itertools
import json
import math
import os
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
CHAINS = 18
DIGESTS = 1 << 256
TURN974_WIDTHS = (
    115755084793373616770673771636647979893054932901759892614779556462424221180295,
    115809043947885704616733749500342951716754194987998786791675533570881380023924,
)
MARKER = '// release-ots-verifier-chain-budget-v1'


def require(test, detail):
    if not test:
        raise RuntimeError(str(detail))


def cumulative(n, total, limit):
    """Number of n-tuples in [0,limit]^n with sum at most total."""
    if total < 0:
        return 0
    if total >= n * limit:
        return (limit + 1) ** n
    step = limit + 1
    return sum((-1) ** j * math.comb(n, j) * math.comb(total - j * step + n, n)
               for j in range(min(n, total // step) + 1))


def width(n, total, limit):
    return cumulative(n, total, limit) - cumulative(n, total - 1, limit)


def first_true(lo, hi, predicate):
    require(predicate(hi), 'search has no feasible upper endpoint')
    while lo < hi:
        mid = (lo + hi) // 2
        if predicate(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def prefix_count(rest, total, limit, last):
    return cumulative(rest, total, limit) - cumulative(rest, total - last - 1, limit)


def unrank(n, total, limit, index):
    require(0 <= index < width(n, total, limit), 'rank outside layer')
    digits = []
    for rest in reversed(range(n)):
        digit = first_true(0, min(limit, total),
                           lambda end: prefix_count(rest, total, limit, end) > index)
        index -= prefix_count(rest, total, limit, digit - 1)
        digits.append(digit)
        total -= digit
    require(index == total == 0, 'unrank remainder')
    return digits


def rank(digits, total, limit):
    index = 0
    for pos, digit in enumerate(digits):
        require(0 <= digit <= limit, 'digit outside chain')
        index += prefix_count(len(digits) - pos - 1, total, limit, digit - 1)
        total -= digit
    require(total == 0, 'rank remainder')
    return index


def check_codec():
    for limit in range(1, 5):
        for total in range(3 * limit + 1):
            words = [w for w in itertools.product(range(limit + 1), repeat=3) if sum(w) == total]
            require(width(3, total, limit) == len(words), 'exhaustive layer count')
            for i, word in enumerate(words):
                require(tuple(unrank(3, total, limit, i)) == word, 'exhaustive decoding')
                require(rank(word, total, limit) == i, 'exhaustive encoding')


def profiles():
    def middle(limit):
        return width(CHAINS, CHAINS * limit // 2, limit)

    original = first_true(1, 65535, lambda limit: middle(limit) >= DIGESTS)
    require((middle(original - 1), middle(original)) == TURN974_WIDTHS, 'Turn 974 width mismatch')
    enlarged = 5 * original // 4
    # Equal-length layers are symmetric and unimodal: their counts are the
    # coefficients of (1+x+...+x^limit)^CHAINS, a convolution of uniform rows.
    least = first_true(0, CHAINS * enlarged // 2,
                       lambda total: width(CHAINS, total, enlarged) >= DIGESTS)
    require(width(CHAINS, least - 1, enlarged) < DIGESTS <= width(CHAINS, least, enlarged), 'layer boundary')
    require(4 * enlarged <= 5 * original < 4 * (enlarged + 1), 'key generation budget')
    for limit, total in ((original, CHAINS * original // 2), (enlarged, least)):
        for index in (0, 1, DIGESTS // 2, DIGESTS - 1):
            require(rank(unrank(CHAINS, total, limit, index), total, limit) == index, 'full-size boundary digest')
    return {'central': (original, CHAINS * original // 2), 'asymmetric': (enlarged, least)}


def formal_checks(selected):
    a = z3.IntVector('old', CHAINS)
    b = z3.IntVector('new', CHAINS)
    forward = [b[i] >= a[i] for i in range(CHAINS)] + [z3.Or(*[b[i] > a[i] for i in range(CHAINS)])]
    results = {}

    def query(name, clauses, expected):
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(*clauses)
        answer = solver.check()
        require(answer == expected, (name, str(answer)))
        results[name] = str(answer)

    # Conventional base-65536 Winternitz: 16 digest digits, 2 checksum digits.
    # A checksum equals the number of chain steps left in the message digits.
    radix = 1 << 16
    def winternitz(v):
        return [z3.And(x >= 0, x < radix) for x in v] + [
            z3.Sum(list(v[:16])) + v[16] + radix * v[17] == 16 * (radix - 1)]

    query('winternitz_strict_forward_change', forward + winternitz(a) + winternitz(b), z3.unsat)
    for label, (limit, remaining) in selected.items():
        signed = CHAINS * limit - remaining
        box = [z3.And(x >= 0, x <= limit) for x in list(a) + list(b)]
        origin = box + forward + [z3.Sum(list(a)) == signed]
        query(label + '_strict_forward_change', origin + [z3.Sum(list(b)) == signed], z3.unsat)
        query(label + '_one_step_relaxed_control', origin + [z3.Sum(list(b)) == signed + 1], z3.sat)
    return results


def hash32(data):
    return hashlib.sha256(data).digest()


def u32(value):
    return value.to_bytes(4, 'big')


def domain(profile):
    limit, remaining = profile
    return b'Sitoshi/OTS/release-chain-budget/v1/' + u32(CHAINS) + u32(limit) + u32(remaining)


def chain(prefix, index, value, start, stop):
    base = hashlib.sha256(prefix + b'C' + u32(index))
    for step in range(start, stop):
        h = base.copy()
        h.update(u32(step) + value)
        value = h.digest()
    return value


def fixture(profile, number, message):
    limit, remaining = profile
    tag = domain(profile)
    seed = hash32(tag + b'public' + u32(number))
    prefix = tag + seed
    # Deterministic public test secrets. A fixture key signs exactly one digest.
    starts = [hash32(tag + b'fixture secret' + u32(number) + u32(i)) for i in range(CHAINS)]
    ends = [chain(prefix, i, value, 0, limit) for i, value in enumerate(starts)]
    key = seed + hash32(prefix + b'R' + b''.join(ends))
    digits = unrank(CHAINS, remaining, limit, int.from_bytes(hash32(message), 'big'))
    sig = b''.join(chain(prefix, i, v, 0, limit - digits[i]) for i, v in enumerate(starts))
    # Bitcoin CompactSize item count and lengths, including the 576-byte signature.
    wire = b'\x02\x40' + key + b'\xfd\x40\x02' + sig
    return key, wire


def verify(profile, message, enrolled, wire):
    if len(wire) != 645 or wire[:2] != b'\x02\x40' or wire[2:66] != enrolled or wire[66:69] != b'\xfd\x40\x02':
        return False
    limit, remaining = profile
    prefix = domain(profile) + enrolled[:32]
    digits = unrank(CHAINS, remaining, limit, int.from_bytes(hash32(message), 'big'))
    ends = []
    for i, count in enumerate(digits):
        start = 69 + 32 * i
        ends.append(chain(prefix, i, wire[start:start + 32], limit - count, limit))
    return hash32(prefix + b'R' + b''.join(ends)) == enrolled[32:]


def benchmark(selected):
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    samples = {name: [] for name in selected}
    receipts = {name: hashlib.sha256() for name in selected}
    for key_number in range(3):
        message = b'Sitoshi/OTS/paired fixture/' + u32(key_number)
        cases = {name: fixture(profile, key_number, message) for name, profile in selected.items()}
        for name, (key, wire) in cases.items():
            receipts[name].update(wire)
            profile = selected[name]
            require(not verify(profile, message + b'!', key, wire), 'wrong message accepted')
            require(not verify(profile, message, key, wire[:-1] + bytes([wire[-1] ^ 1])), 'changed chain accepted')
            require(not verify(profile, message, key, wire + b'\x00'), 'trailing byte accepted')
        for rep in range(5):
            order = list(selected) if (key_number + rep) % 2 == 0 else list(reversed(selected))
            for name in order:
                start = time.thread_time_ns()
                valid = verify(selected[name], message, *cases[name])
                elapsed = time.thread_time_ns() - start
                require(valid, name + ' verification failed')
                samples[name].append(elapsed)
    rows = {}
    for name, (limit, remaining) in selected.items():
        rows[name] = {'chain_length': limit, 'keygen_chain_hashes': CHAINS * limit,
                      'sign_chain_hashes': CHAINS * limit - remaining, 'verify_chain_hashes': remaining,
                      'layer_size': width(CHAINS, remaining, limit), 'wire_bytes': 645,
                      'median_verify_thread_ns': statistics.median(samples[name]),
                      'three_frames_sha256': receipts[name].hexdigest()}
    return cpu, rows


def record(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    central, other = rows['central'], rows['asymmetric']
    section = (MARKER + '\n== One-time signatures with a fixed verification budget\n\n'
               'The Turn 974 central layer and a second constant-sum layer both encode all 256-bit digests. '
               'Both fixtures serialize to 645 bytes including the two witness-item lengths and the item count. '
               'The wallet knows the profile and the enrolled key before verification. Script and control-block bytes are additional. '
               f"The central profile uses {central['keygen_chain_hashes']:,} hashes for key generation, {central['sign_chain_hashes']:,} for signing and {central['verify_chain_hashes']:,} for verification. "
               f"The asymmetric profile uses {other['keygen_chain_hashes']:,}, {other['sign_chain_hashes']:,} and {other['verify_chain_hashes']:,}, respectively. "
               'These counts cover chain steps. Each profile uses 18 equal-length chains. The second profile takes the longest chains within the key-generation cap and the first layer that holds every digest. '
               'The exact count one layer below falls short. Z3 checked that advancing one or more disclosed chain values cannot reach a different codeword on the same layer. '
               'The result assumes one digest per key. Quantum security, wallet rollback and the transaction digest require separate evidence.\n')
    fixed = section.encode('utf-8')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and fixed in original, 'archived structural result differs')
        return 'previously recorded'
    timing = (f"\nMedian full verification on one RunPod CPU was {central['median_verify_thread_ns'] / 1e6:.3f} ms for the central profile and {other['median_verify_thread_ns'] / 1e6:.3f} ms for the asymmetric profile. "
              'Each median covers five passes on each of three public fixture keys in Python, including digest decoding, chain hashing and the root check.\n')
    with tempfile.TemporaryDirectory() as temp:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(original + b'\n\n' + fixed + timing.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(temp) / 'draft.pdf')], check=True, timeout=120)
            require(draft.read_bytes() == original, 'draft changed during typesetting')
            shutil.copymode(draft, candidate)
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded and typeset'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    check_codec()
    selected = profiles()
    proofs = formal_checks(selected)
    cpu, rows = benchmark(selected)
    archive = record(rows) if args.record else 'verification only'
    print(json.dumps({'status': 'PASS', 'turn974_adjacent_widths_reproduced': True, 'cpu': cpu,
                      'profiles': rows, 'z3': proofs, 'archive': archive,
                      'scope': 'Fixed-profile two-item witness fixture. One digest per key. Timings include Python decoding and domain-separated SHA-256. No PQ security estimate or consensus adoption.'}, sort_keys=True))


if __name__ == '__main__':
    main()
