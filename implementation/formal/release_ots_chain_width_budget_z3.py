"""Check fixed-sum OTS encodings against a common 256-bit message space."""
import argparse
import hashlib
import json
import os
import re
import shutil
import statistics
import subprocess
import tempfile
import time
from functools import lru_cache
from math import comb
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
TARGET = 1 << 256
BASELINE_FLOOR = 90189
MARK = '// release-editor: ots-chain-width-budget-v1'
END = '// end release-editor: ots-chain-width-budget-v1'
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


@lru_cache(maxsize=8192)
def at_most(n, total, cap):
    """Number of vectors in [0,cap]^n whose coordinate sum is at most total."""
    if total < 0:
        return 0
    if total >= n * cap:
        return (cap + 1) ** n
    stride = cap + 1
    return sum((-1) ** j * comb(n, j) * comb(total - j * stride + n, n)
               for j in range(min(n, total // stride) + 1))


def shell(n, total, cap):
    return at_most(n, total, cap) - at_most(n, total - 1, cap)


def capacity(n, cap):
    return shell(n, n * cap // 2, cap)


def choose_cap(n):
    lo, hi = 0, 1
    while capacity(n, hi) < TARGET:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if capacity(n, mid) >= TARGET:
            hi = mid
        else:
            lo = mid
    require(capacity(n, hi - 1) < TARGET <= capacity(n, hi), 'capacity boundary')
    return hi


def prefix_count(left, total, stop, cap):
    # Count suffixes after a first coordinate in [0, stop).
    return at_most(left, total, cap) - at_most(left, total - stop, cap)


def unrank(rank, n, cap):
    total = n * cap // 2
    require(0 <= rank < shell(n, total, cap), 'rank outside shell')
    digits = []
    for left in reversed(range(n)):
        lo, hi = 0, cap + 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if prefix_count(left, total, mid, cap) <= rank:
                lo = mid
            else:
                hi = mid
        rank -= prefix_count(left, total, lo, cap)
        digits.append(lo)
        total -= lo
    require(rank == 0 and total == 0, 'unranking residue')
    return digits


def rank_of(digits, cap):
    total = len(digits) * cap // 2
    result = 0
    for index, digit in enumerate(digits):
        require(0 <= digit <= cap, 'digit outside chain')
        result += prefix_count(len(digits) - index - 1, total, digit, cap)
        total -= digit
    require(total == 0, 'wrong digit sum')
    return result


def check_enumerator():
    from itertools import product
    for n in range(1, 6):
        for cap in range(1, 5):
            vectors = [v for v in product(range(cap + 1), repeat=n) if sum(v) == n * cap // 2]
            require(capacity(n, cap) == len(vectors), 'enumerated capacity mismatch')
            for index, vector in enumerate(vectors):
                require(tuple(unrank(index, n, cap)) == vector and rank_of(vector, cap) == index,
                        'lexicographic enumeration mismatch')


def solver_checks():
    out = {}

    def test(label, constraints, expected):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*constraints)
        actual = str(solver.check())
        require(actual == expected, f'{label}: {actual}, expected {expected}')
        out[label] = actual

    # Ordinary 256-bit WOTS+ base-16 message digits and its three checksum digits.
    x, y = ([z3.Int(f'{label}_{i}') for i in range(64)] for label in ('x', 'y'))
    a, b = ([z3.Int(f'{label}_{i}') for i in range(3)] for label in ('a', 'b'))
    limits = [z3.And(p >= 0, p <= q, q <= 15) for p, q in zip(x, y)]
    advance = limits + [z3.Sum(y) > z3.Sum(x)]
    test('wots_message_only_forward_control', advance, 'sat')
    checksum = lambda digits: z3.Sum([v * 16 ** i for i, v in enumerate(digits)])
    checks = [z3.And(p >= 0, p <= q, q <= 15) for p, q in zip(a, b)]
    test('wots_checksum_all_forward', advance + checks + [checksum(a) == 960 - z3.Sum(x),
         checksum(b) == 960 - z3.Sum(y)], 'unsat')
    for n in (20, 22):
        cap = choose_cap(n)
        p, q = x[:n], y[:n]
        monotone = [z3.And(i >= 0, j >= i, j <= cap) for i, j in zip(p, q)]
        total = n * cap // 2
        base = monotone + [z3.Sum(p) == total, z3.Or([i != j for i, j in zip(p, q)])]
        test(f'fixed_sum_{n}_forward', base + [z3.Sum(q) == total], 'unsat')
        test(f'adjacent_sum_{n}_control', base + [z3.Sum(q) == total + 1], 'sat')
    return out


def chain(value, salt, index, start, stop):
    width = len(value)
    prefix = b'\x01' + salt + bytes([index])
    for step in range(start, stop):
        value = hashlib.sha256(prefix + step.to_bytes(4, 'big') + value).digest()[:width]
    return value


def message_digits(message, n, cap):
    digest = hashlib.sha256(b'Sitoshi/OTS/width/message\x00' + message).digest()
    return unrank(int.from_bytes(digest, 'big'), n, cap)


def public_root(salt, endpoints):
    return hashlib.sha256(b'\x02' + salt + b''.join(endpoints)).digest()


def verify(message, wire, root, salt, n, width, cap):
    if len(wire) != n * width:
        return False
    digits = message_digits(message, n, cap)
    ends = [chain(wire[i * width:(i + 1) * width], salt, i, d, cap) for i, d in enumerate(digits)]
    return public_root(salt, ends) == root


def panel(n, width):
    cap = choose_cap(n)
    total = n * cap // 2
    for rank in (0, 1, TARGET // 2, TARGET - 1, capacity(n, cap) - 1):
        require(rank_of(unrank(rank, n, cap), cap) == rank, 'full-size rank mismatch')
    rows = []
    for fixture in range(5):
        label = b'Sitoshi/chain-width/fixture/' + bytes([n, width, fixture])
        salt = hashlib.sha256(b'salt' + label).digest()[:16]
        message = b'payment/' + bytes([fixture])
        starts = [hashlib.sha256(b'start' + label + bytes([i])).digest()[:width] for i in range(n)]
        root = public_root(salt, [chain(v, salt, i, 0, cap) for i, v in enumerate(starts)])
        digits = message_digits(message, n, cap)
        wire = b''.join(chain(v, salt, i, 0, digits[i]) for i, v in enumerate(starts))
        require(len(wire) == n * width, 'signature serialization')
        samples = []
        for _ in range(3):
            # Avoid giving a repeated message a warmed enumerative decoder.
            at_most.cache_clear()
            begin = time.thread_time_ns()
            accepted = verify(message, wire, root, salt, n, width, cap)
            samples.append(time.thread_time_ns() - begin)
            require(accepted, 'positive signature rejected')
        changed = bytes([wire[0] ^ 1]) + wire[1:]
        for m, w, r in [(message, changed, root), (message + b'!', wire, root),
                        (message, wire[:-1], root), (message, wire, bytes(32))]:
            require(not verify(m, w, r, salt, n, width, cap), 'negative control accepted')
        rows.append({'fixture': fixture, 'wire_sha256': hashlib.sha256(wire).hexdigest(),
                     'verify_thread_ns': samples})
    return {'chains': n, 'link_output_bytes': width, 'cap': cap, 'shell_capacity': capacity(n, cap),
            'wire_bytes': n * width, 'sign_steps': total, 'verify_steps': n * cap - total,
            'median_verify_thread_ms': statistics.median(t for row in rows for t in row['verify_thread_ns']) / 1e6,
            'fixtures': rows}


def check_releases():
    directory = ROOT / 'specs/releases'
    manifest = (directory / 'SHA256SUMS.txt').read_text()
    hashes = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        digest = hashlib.sha256((directory / name).read_bytes()).hexdigest()
        require(any(name in line and re.search(r'(?<![0-9a-f])' + digest + r'(?![0-9a-f])', line.lower())
                    for line in manifest.splitlines()), f'manifest mismatch for {name}')
        hashes[name] = digest
    require(hashes['Sitoshi-PQ-BTC-v0.7.pdf'] == V07, 'public v0.7 digest')
    return hashes


def archive(baseline, candidate):
    src = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = src.read_bytes()
    if MARK.encode() in original:
        require(original.count(MARK.encode()) == 1 and original.count(END.encode()) == 1, 'incomplete archive entry')
        return 'already recorded'
    section = f'''\n\n{MARK}
== One-time signature width and verification work

Turn 1395 bounded the worst-case verifier work for twenty 32-byte chain values at a minimum of 90,189 forward steps. A matched fixed-sum implementation used {baseline['verify_steps']:,} steps and 640 signature bytes. With twenty-two 29-byte values, the verifier used {candidate['verify_steps']:,} steps and read 638 signature bytes. Both encoders assign a distinct vector to every 256-bit digest. Moving forward in any chain changes the vector sum, so a second valid vector requires more than advancing the disclosed values.

Across five fixture keys per profile, the median of fifteen complete one-core Python verification timings was {baseline['median_verify_thread_ms']:.3f} ms for the 32-byte links and {candidate['median_verify_thread_ms']:.3f} ms for the 29-byte links. Each timing includes digest encoding, address-bound chain hashing and the public-root check. The byte counts cover the signature payload alone. Truncation changes the link output to 232 bits. Concrete multi-target and quantum security bounds remain open. Wallets still require a way to prevent a second signature from the same key.

For comparison, Turn 1393 verified an 870-byte Falcon public-key payload, or 873 bytes with CompactSize. Turn 1394 measured a 3,307,784-byte proof of the BIP-32 master chain-code relation. Binding that statement to a funded output remains open. The R8.6.1 restore model at Turn 1396 passed nine solver checks and retained a stranding case on a privately funded seven-header branch. Independent Red-Team clearance remains outstanding.
{END}\n'''
    with tempfile.TemporaryDirectory() as tmp:
        with tempfile.NamedTemporaryFile(dir=src.parent, suffix='.typ', delete=False) as staged:
            path = Path(staged.name)
        try:
            path.write_bytes(original + section.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(tmp) / 'proof.pdf')],
                           cwd=ROOT, check=True, timeout=90)
            require(src.read_bytes() == original, 'archival draft changed during compilation')
            shutil.copymode(src, path)
            os.replace(path, src)
        finally:
            path.unlink(missing_ok=True)
    return 'appended and draft-compiled'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    require(comb(BASELINE_FLOOR - 1 + 19, 19) < TARGET <= comb(BASELINE_FLOOR + 19, 19),
            'Turn 1395 projection bound failed to reproduce')
    check_enumerator()
    formal = solver_checks()
    hashes = check_releases()
    baseline = panel(20, 32)
    candidate = panel(22, 29)
    require(candidate['verify_steps'] < BASELINE_FLOOR <= baseline['verify_steps'], 'work comparison')
    require(candidate['wire_bytes'] == 638 and baseline['wire_bytes'] == 640, 'wire comparison')
    result = {'status': 'PASS', 'pinned_core': core, 'z3_version': z3.get_version_string(),
              'z3': formal, 'turn_1395_reproduced_floor': BASELINE_FLOOR, 'baseline': baseline,
              'candidate': candidate, 'release_hashes': hashes,
              'scope': 'Fixed-sum message encoding and experimental SHA-256 chain verification. Security reduction, wallet lifecycle and consensus pricing remain open.'}
    if args.archive:
        result['archival_draft'] = archive(baseline, candidate)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
