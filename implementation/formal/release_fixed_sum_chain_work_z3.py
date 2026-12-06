"""Measure the work behind 20 direct hash-chain openings for a 256-bit digest.

Scope: independent addressed chains, an injective digest encoding, one transmitted
32-byte value per chain, a committed endpoint vector, and uncached forward hashing.
The fixture measures a primitive. Wallet recovery, multi-target security, consensus
pricing and a production signature reduction are separate questions.
"""
import argparse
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
from collections import Counter
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
WORDS = 20
MESSAGES = 1 << 256
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MARKER = '// release-editor: fixed-sum direct-chain work, experiment 1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def first_feasible(predicate):
    lo, hi = 0, 1
    while not predicate(hi):
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if predicate(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def layer(caps, level):
    """Coefficient of x^level in the product of (1 + ... + x^cap)."""
    total = sum(caps)
    if not 0 <= level <= total:
        return 0
    if not caps:
        return 1
    level = min(level, total - level)
    terms = {0: 1}
    for cap, count in Counter(caps).items():
        next_terms = Counter()
        for offset, coefficient in terms.items():
            limit = min(count, (level - offset) // (cap + 1))
            for j in range(limit + 1):
                next_terms[offset + j * (cap + 1)] += coefficient * (-1)**j * math.comb(count, j)
        terms = next_terms
    k = len(caps) - 1
    return sum(coefficient * math.comb(level - offset + k, k) for offset, coefficient in terms.items())


def balanced_caps(total):
    low, extra = divmod(total, WORDS)
    return (low,) * (WORDS - extra) + (low + 1,) * extra


def unrank(caps, level, index):
    require(0 <= index < layer(caps, level), 'index outside the selected layer')
    digits = []
    for i, cap in enumerate(caps):
        tail = caps[i + 1:]
        lo, hi = 0, min(cap, level)
        while lo < hi:
            mid = (lo + hi) // 2
            if layer((mid,) + tail, level) > index:
                hi = mid
            else:
                lo = mid + 1
        if lo:
            index -= layer((lo - 1,) + tail, level)
        digits.append(lo)
        level -= lo
    require(index == 0 and level == 0, 'incomplete digest decoding')
    return tuple(digits)


def rank(caps, digits):
    level, index = sum(digits), 0
    for i, digit in enumerate(digits):
        require(0 <= digit <= caps[i], 'out-of-range digit')
        if digit:
            index += layer((digit - 1,) + caps[i + 1:], level)
        level -= digit
    return index


def enumeration_controls():
    for caps in ((0,), (0, 3, 1), (2, 0, 2, 3), (3, 3, 3, 3)):
        rows = list(itertools.product(*(range(c + 1) for c in caps)))
        for level in range(sum(caps) + 1):
            expected = [row for row in rows if sum(row) == level]
            require(layer(caps, level) == len(expected), 'independent enumeration count')
            for i, row in enumerate(expected):
                require(unrank(caps, level, i) == row and rank(caps, row) == i, 'enumeration order')


def formal_checks():
    out = {}

    def check(name, clauses, expected):
        solver = z3.Solver()
        solver.set(timeout=20000)
        solver.add(*clauses)
        result = str(solver.check())
        require(result == expected, name + ' returned ' + result)
        out[name] = result

    a = z3.IntVector('opening_a', WORDS)
    b = z3.IntVector('opening_b', WORDS)
    advance = [a[i] >= 0 for i in range(WORDS)] + [b[i] >= a[i] for i in range(WORDS)]
    different = z3.Or(*[a[i] != b[i] for i in range(WORDS)])
    check('advance_within_fixed_sum', advance + [different, z3.Sum(a) == z3.Sum(b)], 'unsat')
    check('advance_to_adjacent_sum_control', advance + [different, z3.Sum(b) == z3.Sum(a) + 1], 'sat')
    same_prefix = [a[i] == b[i] for i in range(WORDS - 1)]
    incomparable = [z3.Or(*[x < y for x, y in zip(a, b)]), z3.Or(*[x > y for x, y in zip(a, b)])]
    check('incomparable_words_share_projection', same_prefix + incomparable, 'unsat')

    # Ordinary base-16 Winternitz with a 32-byte digest: 64 message digits and
    # three big-endian checksum digits. Leading byte-alignment padding is fixed.
    x, y = z3.IntVector('wots_x', 67), z3.IntVector('wots_y', 67)
    bounds = [z3.And(v >= 0, v <= 15) for v in list(x) + list(y)]
    checksum = lambda v: 256*v[64] + 16*v[65] + v[66] == 960 - z3.Sum(list(v)[:64])
    moved = [x[i] <= y[i] for i in range(67)] + [z3.Sum(list(x)[:64]) < z3.Sum(list(y)[:64])]
    check('ordinary_wots_checksum_forward_only', bounds + moved + [checksum(x), checksum(y)], 'unsat')
    check('ordinary_wots_without_checksum_control', bounds + moved, 'sat')
    return out


def sha(data):
    return hashlib.sha256(data).digest()


def chain(seed, index, start, stop, value):
    prefix = hashlib.sha256(b'Sitoshi/chain-work/step/v1' + seed + index.to_bytes(2, 'big'))
    for position in range(start, stop):
        h = prefix.copy()
        h.update(position.to_bytes(4, 'big') + value)
        value = h.digest()
    return value


def root_hash(seed, endpoints):
    return sha(b'Sitoshi/chain-work/root/v1' + seed + b''.join(endpoints))


def verify(caps, level, seed, commitment, digest, wire):
    if len(wire) != 32 * len(caps) or len(digest) != 32:
        return False
    steps = unrank(caps, level, int.from_bytes(digest, 'big'))
    ends = [chain(seed, i, c - steps[i], c, wire[32*i:32*i+32]) for i, c in enumerate(caps)]
    return root_hash(seed, ends) == commitment


def measure(caps, level):
    rows = []
    for panel in range(5):
        fixture = b'Sitoshi/chain-work/public-fixture/v1' + bytes([panel])
        seed = sha(b'address' + fixture)
        starts = [sha(b'fixture start' + fixture + bytes([i])) for i in range(WORDS)]
        commitment = root_hash(seed, [chain(seed, i, 0, c, starts[i]) for i, c in enumerate(caps)])
        digest = sha(b'digest' + fixture)
        start = time.thread_time_ns()
        steps = unrank(caps, level, int.from_bytes(digest, 'big'))
        wire = b''.join(chain(seed, i, 0, c - steps[i], starts[i]) for i, c in enumerate(caps))
        sign_ns = time.thread_time_ns() - start
        require(rank(caps, steps) == int.from_bytes(digest, 'big'), 'digest round trip')
        verify_ns = []
        for _ in range(3):
            start = time.thread_time_ns()
            valid = verify(caps, level, seed, commitment, digest, wire)
            verify_ns.append(time.thread_time_ns() - start)
            require(valid, 'honest verification')
        changed = bytes([wire[0] ^ 1]) + wire[1:]
        require(not verify(caps, level, seed, commitment, digest, changed), 'changed opening accepted')
        require(not verify(caps, level, seed, commitment, sha(digest), wire), 'changed digest accepted')
        require(not verify(caps, level, seed, commitment, digest, wire[:-1]), 'short opening accepted')
        rows.append(dict(fixture=panel, wire_bytes=len(wire), wire_sha256=sha(wire).hex(), sign_ns=sign_ns, verify_ns=verify_ns))
    return rows


def archive_hashes():
    release = ROOT / 'specs/releases'
    manifest = (release / 'SHA256SUMS.txt').read_text()
    hashes = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        lines = [line for line in manifest.splitlines() if name in line]
        actual = sha((release / name).read_bytes()).hex()
        require(len(lines) == 1 and actual in re.findall(r'(?i)\b[0-9a-f]{64}\b', lines[0].lower()), name)
        hashes[name] = actual
    require(hashes['Sitoshi-PQ-BTC-v0.7.pdf'] == V07, 'v0.7 published digest')
    return hashes


def archive(stable, timing):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    if MARKER.encode() in before:
        require(before.count(MARKER.encode()) == 1 and stable.encode() in before, 'inspect conflicting archive entry')
        return 'existing entry verified'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as temp:
        candidate = Path(temp.name)
    try:
        candidate.write_bytes(before + ('\n\n' + MARKER + '\n' + stable + '\n\n' + timing + '\n').encode())
        shutil.copymode(draft, candidate)
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(scratch) / 'private.pdf')], check=True)
        require(before == draft.read_bytes(), 'archival draft changed during private compile')
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'added after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    enumeration_controls()
    checks = formal_checks()

    # Project onto the first k-1 remaining lengths. Two words with the same
    # projection are comparable. At budget V the number of projections is
    # C(V+k-1,k-1), attained by filling the last coordinate to exactly V.
    possible = lambda v: math.comb(v + WORDS - 1, WORDS - 1)
    floor = first_feasible(lambda v: possible(v) >= MESSAGES)
    require(possible(floor - 1) < MESSAGES <= possible(floor), 'verifier floor boundary')

    # A separate profile balances setup, signing and verification. Equalizing
    # chain caps by one at a time only increases layer coefficients: for a+1<b,
    # the two-factor gain is x^(a+1) + ... + x^(b-1). The symmetric product
    # of interval polynomials is unimodal, so its middle layer is largest.
    capacity = lambda total: layer(balanced_caps(total), total // 2)
    total = first_feasible(lambda t: capacity(t) >= MESSAGES)
    caps, level = balanced_caps(total), total // 2
    require(capacity(total - 1) < MESSAGES <= capacity(total), 'balanced profile boundary')
    require(level >= floor, 'profile violates projection bound')
    for index in (0, 1, MESSAGES - 1):
        require(rank(caps, unrank(caps, level, index)) == index, 'boundary digest round trip')
    rows = measure(caps, level)
    require(all(row['wire_bytes'] == 640 for row in rows), 'wire length')
    median_ms = statistics.median(statistics.median(r['verify_ns']) for r in rows) / 1e6
    falcon_domain = 12289**512
    falcon_bytes = ((falcon_domain - 1).bit_length() + 7) // 8
    require(falcon_bytes == 870 and 256**869 < falcon_domain <= 256**870, 'Falcon full-domain byte bound')
    pdfs = archive_hashes()
    stable = f'''== Direct hash-chain work at 640 bytes

Twenty 32-byte openings encode a 256-bit digest. If a verifier follows each opening forward to a committed endpoint, its worst-case budget must allow at least {floor:,} chain steps. To see why, delete the last remaining chain length from each valid word. Two words with the same prefix would be comparable by forward hashing. Counting the distinct prefixes gives the bound. Filling the last length to a constant sum attains this counting bound when chain setup cost is unrestricted.

The executable balances chain lengths to limit setup work. The selected layer takes {total:,} chain steps to generate the endpoints, {total-level:,} to sign and {level:,} to verify. The 640 bytes cover the openings alone. Each fixture supplies a separate public addressing seed and endpoint commitment. The experiment establishes encoding capacity and forward-chain work. Bitcoin authorization, post-quantum security and safe signer restoration require independent evidence.

At Turn 1393 the Falcon experiment carried an entire coefficient vector in 870 payload bytes, or 873 bytes with CompactSize. The paired decode-plus-verify ratios were 1.04313 for ordinary groups and 1.04597 for keys containing an exceptional coefficient. These measurements concern first key disclosure. Turn 1389 pinned the SIT-BIP-0002 pricing denominator to stock single-signature SLH-DSA. Turn 1391 verified honest wallet receipts of 804 to 1,061 bytes. Turn 1392 kept the SIT-BIP-0413 restore veto open after the draft scanner recovered zero of four fixture coins under each of three tested conditions.'''
    timing = f'On the first archived RunPod run, Python and hashlib verified the fixture in {median_ms:.3f} ms of thread CPU time, taking the median of three checks per key and then the median across five independent fixture keys. Verification includes digest decoding and endpoint commitment reconstruction. Each changed digest, changed opening and truncated opening was rejected.'
    entry = archive(stable, timing) if args.archive else 'check only'
    print(json.dumps(dict(status='PASS', z3_version=z3.get_version_string(), z3_checks=checks, words=WORDS, wire_bytes=640, verifier_floor_steps=floor, capacity_below_floor=possible(floor-1), capacity_at_floor=possible(floor), chain_caps=caps, balanced_setup_steps=total, balanced_sign_steps=total-level, balanced_verify_steps=level, capacity_previous_total=capacity(total-1), capacity_selected_total=capacity(total), fixtures=rows, median_verify_thread_ms=median_ms, falcon_full_domain_bytes=falcon_bytes, pdf_hashes=pdfs, draft=entry), sort_keys=True))


if __name__ == '__main__':
    main()
