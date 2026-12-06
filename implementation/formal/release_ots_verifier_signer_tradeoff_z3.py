"""Measure the signer/verifier tradeoff for a fixed-size chain witness.

Run from the repository root. Pass --archive to compile and install the
verified research note in the archival Typst draft. Fixtures are public.
"""
import argparse
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import z3


N = 23
WIDTH = 28
MESSAGES = 1 << 256
ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
ANCHOR = '// release-ots-verifier-signer-tradeoff-v1'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def choose(a, b):
    return math.comb(a, b) if a >= b >= 0 else 0


def layer(n, h, r):
    """Coefficient of x**r in (1 + ... + x**h)**n."""
    if not 0 <= r <= n * h:
        return 0
    return sum((-1)**i * choose(n, i) * choose(r - i * (h + 1) + n - 1, n - 1)
               for i in range(min(n, r // (h + 1)) + 1))


def first_true(hi, predicate):
    check(predicate(hi), 'search interval excludes solution')
    lo = -1
    while hi - lo > 1:
        middle = (lo + hi) // 2
        if predicate(middle):
            hi = middle
        else:
            lo = middle
    return hi


def growing_search(predicate):
    hi = 1
    while not predicate(hi):
        hi *= 2
    return first_true(hi, predicate)


def prefix_count(n, h, r, k):
    """Count vectors on the layer whose first coordinate is at most k."""
    if k < 0:
        return 0
    k = min(h, k)
    total = 0
    for i in range(min(n - 1, r // (h + 1)) + 1):
        a = r - i * (h + 1) + n - 1
        total += (-1)**i * choose(n - 1, i) * (choose(a, n - 1) - choose(a - k - 1, n - 1))
    return total


def unrank(n, h, r, rank):
    check(0 <= rank < layer(n, h, r), 'rank out of range')
    digits = []
    for left in range(n, 1, -1):
        d = first_true(min(r, h), lambda k: prefix_count(left, h, r, k) > rank)
        rank -= prefix_count(left, h, r, d - 1)
        digits.append(d)
        r -= d
    check(rank == 0 and 0 <= r <= h, 'invalid final coordinate')
    return digits + [r]


def rank_of(h, digits):
    r = sum(digits)
    rank = 0
    for i, d in enumerate(digits):
        rank += prefix_count(len(digits) - i, h, r, d - 1)
        r -= d
    return rank


def test_counting():
    vectors = list(itertools.product(range(4), repeat=4))
    for r in range(13):
        expected = [list(v) for v in vectors if sum(v) == r]
        check(layer(4, 3, r) == len(expected), 'small layer count')
        for j, v in enumerate(expected):
            check(unrank(4, 3, r, j) == v and rank_of(3, v) == j, 'small lexicographic oracle')


def formal():
    expected = {}
    def prove(name, clauses, want):
        solver = z3.Solver()
        solver.set(timeout=6000)
        solver.add(*clauses)
        actual = str(solver.check())
        check(actual == want, name + ' returned ' + actual)
        expected[name] = actual
    x = z3.IntVector('x', N)
    y = z3.IntVector('y', N)
    up = [a <= b for a, b in zip(x, y)]
    lt = z3.Or(*[a < b for a, b in zip(x, y)])
    gt = z3.Or(*[a > b for a, b in zip(x, y)])
    prove('equal_sum_distinct_forward', up + [lt, z3.Sum(x) == z3.Sum(y)], 'unsat')
    prove('neighboring_sum_forward_control', up + [z3.Sum(y) == z3.Sum(x) + 1], 'sat')
    prove('incomparable_vectors_with_same_projection', [lt, gt] + [x[i] == y[i] for i in range(N - 1)], 'unsat')
    # WOTS base-16 message digits and their three-digit checksum. A forward
    # move in every checksum digit can only increase its base-16 value.
    a, b = z3.IntVector('ma', 64), z3.IntVector('mb', 64)
    c, d = z3.IntVector('ca', 3), z3.IntVector('cb', 3)
    bounds = [z3.And(0 <= v, v < 16) for seq in (a, b, c, d) for v in seq]
    value = lambda ds: z3.Sum([16**i * ds[i] for i in range(3)])
    message_move = [u <= v for u, v in zip(a, b)] + [z3.Sum(b) > z3.Sum(a)]
    sums = [value(c) == 960 - z3.Sum(a), value(d) == 960 - z3.Sum(b)]
    prove('wots_checksum_forward', bounds + sums + message_move + [u <= v for u, v in zip(c, d)], 'unsat')
    prove('wots_message_only_control', bounds + sums + message_move, 'sat')
    return expected


def parameters():
    # Delete the last residual coordinate. Its projection identifies each
    # member of an antichain, because vectors agreeing on all other entries
    # are comparable. The N-1 survivors have sum <= R, hence at most
    # C(R+N-1,N-1) projections. With cap >= R the exact-sum layer attains it.
    capacity = lambda r: choose(r + N - 1, N - 1)
    floor = growing_search(lambda r: capacity(r) >= MESSAGES)
    check(capacity(floor - 1) < MESSAGES <= layer(N, floor, floor), 'projection floor boundary')
    check(layer(N, floor, floor) == capacity(floor), 'unbounded layer attainment')
    # The convolution of symmetric unimodal interval counts is symmetric
    # unimodal. On the lower half, layer capacity is monotone in the sum.
    cap = growing_search(lambda h: layer(N, h, N * h // 2) >= MESSAGES)
    profiles = []
    for h in (cap, 2 * cap):
        r = first_true(N * h // 2, lambda k: layer(N, h, k) >= MESSAGES)
        size = layer(N, h, r)
        check(layer(N, h, r - 1) < MESSAGES <= size and floor <= r, 'bounded layer boundary')
        for j in (0, 1, MESSAGES // 2, MESSAGES - 1, size - 1):
            v = unrank(N, h, r, j)
            check(sum(v) == r and rank_of(h, v) == j, 'full-width rank boundary')
        profiles.append((h, r))
    check(profiles[1][1] < profiles[0][1], 'larger cap must reduce verified steps on this panel')
    return floor, profiles


def digest(data):
    return hashlib.sha256(data).digest()


def u32(i):
    return i.to_bytes(4, 'big')


def links(salt, h, i, start, stop, value):
    prefix = b'Sitoshi/research/chain/link/v1' + u32(h) + salt + u32(i)
    for j in range(start, stop):
        value = digest(prefix + u32(j) + value)[:WIDTH]
    return value


def commit(h, salt, endpoints):
    return digest(b'Sitoshi/research/chain/key/v1' + u32(h) + salt + b''.join(endpoints))


def coordinates(h, r, salt, msg):
    target = digest(b'Sitoshi/research/chain/payment/v1' + u32(h) + salt + msg)
    return unrank(N, h, r, int.from_bytes(target, 'big'))


def verify(h, r, pub, msg, wire):
    if len(wire) != 16 + N * WIDTH:
        return False
    salt = wire[:16]
    residuals = coordinates(h, r, salt, msg)
    ends = []
    for i, rest in enumerate(residuals):
        offset = 16 + i * WIDTH
        ends.append(links(salt, h, i, h - rest, h, wire[offset:offset + WIDTH]))
    return commit(h, salt, ends) == pub


def panel(h, r):
    rows = []
    for fixture in range(3):
        msg = digest(b'paired payment fixture' + u32(fixture))
        seed = digest(b'public test key fixture' + u32(h) + u32(fixture))
        begin = time.thread_time_ns()
        salt = digest(b'salt' + seed)[:16]
        secret = [digest(b'chain start' + seed + u32(i))[:WIDTH] for i in range(N)]
        pub = commit(h, salt, [links(salt, h, i, 0, h, v) for i, v in enumerate(secret)])
        key_ns = time.thread_time_ns() - begin
        begin = time.thread_time_ns()
        residuals = coordinates(h, r, salt, msg)
        wire = salt + b''.join(links(salt, h, i, 0, h - residuals[i], v) for i, v in enumerate(secret))
        sign_ns = time.thread_time_ns() - begin
        times = []
        for _ in range(5):
            begin = time.thread_time_ns()
            valid = verify(h, r, pub, msg, wire)
            times.append(time.thread_time_ns() - begin)
            check(valid, 'complete verification')
        check(len(wire) == 660, 'wire size')
        for bad_msg, bad_wire in ((digest(msg), wire), (msg, wire[:-1]), (msg, wire + b'0'),
                                  (msg, bytes([wire[0] ^ 1]) + wire[1:]),
                                  (msg, wire[:-1] + bytes([wire[-1] ^ 1]))):
            check(not verify(h, r, pub, bad_msg, bad_wire), 'mutation accepted')
        rows.append(dict(wire_sha256=digest(wire).hex(), keygen_ns=key_ns, sign_ns=sign_ns, verify_ns=times))
    return dict(cap=h, keygen_links=N*h, sign_links=N*h-r, verify_links=r, payload_bytes=660,
                one_item_witness_bytes=664, fixtures=rows,
                median_keygen_ms=statistics.median(x['keygen_ns'] for x in rows)/1e6,
                median_sign_ms=statistics.median(x['sign_ns'] for x in rows)/1e6,
                median_verify_ms=statistics.median(statistics.median(x['verify_ns']) for x in rows)/1e6)


def release_hashes():
    folder = ROOT / 'specs/releases'
    manifest = (folder / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    hashes = {}
    for version in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{version}.pdf'
        entries = [line for line in manifest if name in line]
        actual = digest((folder / name).read_bytes()).hex()
        check(len(entries) == 1 and actual in re.findall(r'\b[0-9a-f]{64}\b', entries[0].lower()), name)
        hashes[name] = actual
    check(hashes['Sitoshi-PQ-BTC-v0.7.pdf'] == V07, 'published v0.7 digest')
    return hashes


def archive(report):
    a, b = report['profiles']
    note = f'''{ANCHOR}
== Verification work in a 664-byte experimental one-time witness

Turn 1403 measured 3,323.125 µs for 23 chains with 28-byte links and 442.604 µs for stock SLH-DSA on its native panel. The experimental witness carries a 16-byte salt and 644 bytes of chain values. The item count and length add four bytes. The public-key commitment and the surrounding Bitcoin transaction carry separate costs.

This experiment assigns every payment digest a distinct vector whose entries sum to a fixed number of remaining chain steps. Deleting one entry must distinguish all vectors in any set where no vector can be reached from another by advancing chains. Counting the possible projections gives a worst-case floor of {report['floor_links']:,} link evaluations for 23 chains and a 256-bit digest. An unrestricted fixed-sum layer attains that count. The argument bounds hashes along chains and assumes this encoding model.

At a maximum of {a['cap']:,} steps per chain, the verifier evaluated {a['verify_links']:,} links and the signer evaluated {a['sign_links']:,}. Doubling that maximum reduced verification to {b['verify_links']:,} links and raised signing to {b['sign_links']:,}. Generating the public key took {a['keygen_links']:,} and {b['keygen_links']:,} links respectively. In this Python implementation the paired profiles took {a['median_verify_ms']:.3f} and {b['median_verify_ms']:.3f} ms to verify, {a['median_sign_ms']:.3f} and {b['median_sign_ms']:.3f} ms to sign, and {a['median_keygen_ms']:.3f} and {b['median_keygen_ms']:.3f} ms to generate a key. Each verification figure is the median of three per-key medians with five trials per key. Link truncation, security across many targets, one-time wallet recovery and consensus pricing require separate evidence.

For SIT-BIP-0501, Turn 1404 measured a median packet of 8,480 bytes across 128 challenges for the reordered tape-seed tree. Turn 1398 measured 3,020,667 neighboring transcript bytes in the pruned proof. The tree experiment covers seed reconstruction. Integration into the proof and binding to a funded output remain open.
'''
    original = DRAFT.read_bytes()
    # Keep the first verified timing panel on subsequent replays.
    changed = ANCHOR.encode() not in original
    candidate = original + b'\n' + note.encode('utf-8') if changed else original
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as scratch:
        stage = Path(scratch) / DRAFT.name
        # Keep sibling-relative Typst imports at their original depth.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            temp = Path(stream.name)
            stream.write(candidate)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(stage.with_suffix('.pdf'))], cwd=ROOT, check=True, timeout=60)
            if changed:
                check(DRAFT.read_bytes() == original, 'archival draft changed during compilation')
                shutil.copymode(DRAFT, temp)
                os.replace(temp, DRAFT)
        finally:
            temp.unlink(missing_ok=True)
    return 'appended' if changed else 'already present'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    test_counting()
    proofs = formal()
    floor, pairs = parameters()
    replay = ROOT / 'specs/drafts/sit_bip_0002_r6_26_1_slh_anchor_identity.py'
    subprocess.run([sys.executable, str(replay)], cwd=ROOT, stdout=subprocess.DEVNULL, check=True, timeout=45)
    report = dict(core=cpu, z3_version=z3.get_version_string(), z3=proofs, floor_links=floor,
                  stock_slh_pricing_replay='PASS', release_hashes=release_hashes(),
                  profiles=[panel(h, r) for h, r in pairs],
                  scope='Chain encodings and host thread CPU. Security reduction, wallet recovery and block pricing remain open.')
    if args.archive:
        report['draft'] = archive(report)
    print(json.dumps(dict(status='PASS', **report), sort_keys=True))


if __name__ == '__main__':
    main()
