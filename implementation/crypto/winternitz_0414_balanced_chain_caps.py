"""Compare four fixed-sum one-time signature parameter sets on one host CPU.

Digits are little-endian in radix order. The digest integer is big-endian.
The profile, key identifier, chain number and step are bound by the hash domains.
Public, deterministic fixtures are for interoperability and measurement only.
"""
import hashlib
import itertools
import json
import math
import os
import platform
import statistics
import sys
import time
from dataclasses import dataclass


SHA = hashlib.sha256
CLOCK = time.thread_time_ns
SPACE = 1 << 256
CHAINS = 22
FIXTURES = 16


def balanced_caps(total):
    small, extra = divmod(total, CHAINS)
    return (small,) * (CHAINS - extra) + (small + 1,) * extra


def capacity(total):
    return math.prod(c + 1 for c in balanced_caps(total))


def minimum_caps():
    # At fixed total endpoint work, balancing two caps a,b with b-a>=2
    # increases their radix product by b-a-1. Hence this search is exact
    # among rectangular encodings that represent every digest before filtering.
    lo, hi = 0, CHAINS * 4095
    while lo < hi:
        mid = (lo + hi) // 2
        if capacity(mid) >= SPACE:
            hi = mid
        else:
            lo = mid + 1
    assert capacity(lo - 1) < SPACE <= capacity(lo)
    return balanced_caps(lo)


@dataclass(frozen=True)
class Profile:
    name: str
    tag: bytes
    radices: tuple
    caps: tuple
    target: int

    @property
    def verify_steps(self):
        return sum(self.caps) - self.target


def profiles():
    old = (4096,) * 21 + (16,)
    short = tuple(r - 1 for r in old)
    binary = (2048,) * 8 + (4096,) * 14
    optimal = minimum_caps()
    return (
        Profile('archived_geometry', b'A', old, (4095,) * CHAINS, 43005),
        Profile('four_bit_endpoint', b'B', old, short, 43005),
        Profile('balanced_binary', b'C', binary, tuple(r - 1 for r in binary), sum(r - 1 for r in binary) // 2),
        Profile('balanced_integer', b'D', tuple(c + 1 for c in optimal), optimal, sum(optimal) // 2),
    )


def digits(value, radices):
    result = []
    for radix in radices:
        value, digit = divmod(value, radix)
        result.append(digit)
    if value:
        raise ValueError('digest outside profile capacity')
    return result


def integer(ds, radices):
    value = 0
    for digit, radix in zip(reversed(ds), reversed(radices), strict=True):
        if not 0 <= digit < radix:
            raise ValueError('digit outside radix')
        value = value * radix + digit
    return value


def accepted_count(radices, target, limit):
    # Count integers in [0,limit] by the most significant digit at which
    # they first fall below limit. ways counts sums of all lower digits.
    top = digits(limit, radices)
    higher_sum = sum(top)
    answer = int(higher_sum == target)
    ways = [1]
    for i, (radix, bound) in enumerate(zip(radices, top, strict=True)):
        higher_sum -= bound
        rest = target - higher_sum
        start = max(0, rest - bound + 1)
        end = min(len(ways) - 1, rest)
        if start <= end:
            answer += sum(ways[start:end + 1])
        if i + 1 == len(radices):
            break
        width = min(target + 1, len(ways) + radix - 1)
        updated = [0] * width
        window = 0
        for j in range(width):
            if j < len(ways):
                window += ways[j]
            if 0 <= j - radix < len(ways):
                window -= ways[j - radix]
            updated[j] = window
        ways = updated
    return answer


def check_count():
    for radices in ((2,), (3, 5, 2), (4, 3, 4)):
        ordered = list(itertools.product(*(range(r) for r in reversed(radices))))
        for limit in range(len(ordered)):
            for target in range(sum(r - 1 for r in radices) + 2):
                expected = sum(sum(ds) == target for ds in ordered[:limit + 1])
                assert accepted_count(radices, target, limit) == expected


def hash32(data):
    return SHA(data).digest()


def walk(value, prefix, start, end):
    for step in range(start, end):
        value = hash32(prefix + step.to_bytes(2, 'big') + value)
    return value


def prefixes(profile, key_id):
    return [b'H' + profile.tag + key_id + bytes([i]) for i in range(CHAINS)]


def root(profile, key_id, ends):
    return hash32(b'R' + profile.tag + key_id + b''.join(ends))


def reader(profile, key_id, payment):
    pre = SHA(b'Sitoshi/0414/fixture/message' + profile.tag + key_id + payment)
    def read(counter):
        current = pre.copy()
        current.update(counter)
        return digits(int.from_bytes(current.digest(), 'big'), profile.radices)
    return read


def find_counter(profile, key_id, payment):
    read = reader(profile, key_id, payment)
    for n in range(1 << 32):
        counter = n.to_bytes(4, 'big')
        ds = read(counter)
        if sum(ds) == profile.target:
            return counter, ds, n + 1
    raise RuntimeError('counter space exhausted')


def verify(profile, key_id, payment, public_root, wire):
    if len(wire) != 4 + 32 * CHAINS:
        return False
    ds = reader(profile, key_id, payment)(wire[:4])
    if sum(ds) != profile.target:
        return False
    ends = []
    for i, (prefix, digit, cap) in enumerate(zip(prefixes(profile, key_id), ds, profile.caps, strict=True)):
        offset = 4 + 32 * i
        ends.append(walk(wire[offset:offset + 32], prefix, digit, cap))
    return root(profile, key_id, ends) == public_root


def run_payment(profile, fixture, payment):
    label = fixture.to_bytes(4, 'big')
    key_id = hash32(b'public fixture address' + label)[:16]
    seed = hash32(b'public fixture seed' + profile.tag + label)
    t0 = CLOCK()
    starts = [hash32(b'K' + seed + bytes([i])) for i in range(CHAINS)]
    ps = prefixes(profile, key_id)
    ends = [walk(v, p, 0, cap) for v, p, cap in zip(starts, ps, profile.caps, strict=True)]
    public_root = root(profile, key_id, ends)
    t1 = CLOCK()
    counter, ds, attempts = find_counter(profile, key_id, payment)
    t2 = CLOCK()
    wire = counter + b''.join(walk(v, p, 0, d) for v, p, d in zip(starts, ps, ds, strict=True))
    t3 = CLOCK()
    valid = verify(profile, key_id, payment, public_root, wire)
    t4 = CLOCK()
    assert valid and len(wire) == 708
    assert sum(cap - d for cap, d in zip(profile.caps, ds, strict=True)) == profile.verify_steps
    assert not verify(profile, key_id, payment, public_root, wire[:-1])
    assert not verify(profile, key_id, payment, public_root, wire + b'\0')
    assert not verify(profile, key_id, payment, public_root, wire[:4] + bytes([wire[4] ^ 1]) + wire[5:])
    assert not verify(profile, key_id, hash32(payment), public_root, wire)
    assert not verify(profile, key_id, payment, bytes(32), wire)
    assert not verify(profile, key_id, payment, public_root, bytes([wire[0] ^ 1]) + wire[1:])
    return {'fixture': fixture, 'attempts': attempts, 'provision_ms': (t1-t0)/1e6, 'search_ms': (t2-t1)/1e6, 'sign_including_search_ms': (t3-t1)/1e6, 'verify_ms': (t4-t3)/1e6, 'wire_sha256': hash32(wire).hex(), 'root': public_root.hex()}


def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check_count()
    panel = profiles()
    a, b, c, d = panel
    assert a.verify_steps == 47085 and b.verify_steps == a.verify_steps - 4080
    assert d.verify_steps < c.verify_steps < b.verify_steps
    assert sum(d.caps) < sum(c.caps) < sum(b.caps) < sum(a.caps)
    rows = {}
    for p in panel:
        assert len(p.radices) == len(p.caps) == CHAINS
        assert all(1 <= r - 1 <= cap < 65536 for r, cap in zip(p.radices, p.caps, strict=True))
        for x in (0, 1, SPACE // 2, SPACE - 1, *[int.from_bytes(hash32(bytes([i])), 'big') for i in range(64)]):
            assert integer(digits(x, p.radices), p.radices) == x
        count = accepted_count(p.radices, p.target, SPACE - 1)
        assert 0 < count < SPACE
        rows[p.name] = {'radices': p.radices, 'caps': p.caps, 'wire_B': 708, 'public_root_B': 32, 'provision_steps': sum(p.caps), 'sign_chain_steps': p.target, 'verify_chain_steps': p.verify_steps, 'accepted_digest_count': str(count), 'digest_space': str(SPACE), 'expected_trials_random_oracle': SPACE / count, 'samples': []}
    assert rows[a.name]['accepted_digest_count'] == rows[b.name]['accepted_digest_count']
    for i in range(FIXTURES):
        payment = hash32(b'Sitoshi/0414/synthetic payment' + i.to_bytes(4, 'big'))
        for j in range(len(panel)):
            p = panel[(i + j) % len(panel)]
            rows[p.name]['samples'].append(run_payment(p, i, payment))
    for row in rows.values():
        row['medians'] = {field: statistics.median(s[field] for s in row['samples']) for field in ('attempts', 'provision_ms', 'search_ms', 'sign_including_search_ms', 'verify_ms')}
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(), 'python': sys.version.split()[0], 'profiles': rows, 'scope': 'Independent reference profiles and synthetic 32-byte payment digests. Timings include Python and hashlib on one host core. Each fixture key signs once. The signature byte count excludes key commitments, Merkle paths and transaction framing. A changed endpoint or profile requires a new commitment. Minimum provisioning applies to rectangular mixed-radix encodings of all 256-bit values before fixed-sum filtering. Counter expectations assume independent uniform hash outputs. Physical signer costs, post-quantum security reduction, stale-backup safety and consensus pricing remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
