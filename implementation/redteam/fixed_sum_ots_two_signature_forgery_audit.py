# Red-Team FS-1: reuse forgery audit for the 23-chain fixed-sum one-time signature.
#
# Target: implementation/crypto/fixed_sum_filtered_digest_wallet.py (Turn 1409).
# One signature reveals chain values at positions cap - r_i, where r is the
# fixed-sum digit vector of the message digest. Anyone can hash forward, so a
# forger can reach any vector r' with r'_i <= r_i. Because sum(r') must equal
# sum(r), a single signature admits only r itself (an exact 256-bit digest match).
# After k signatures with one key, the forger can use every vector with
# r'_i <= max_j r_j,i. This file counts those vectors exactly (an integer DP,
# lexicographically restricted to reachable ranks), checks the counts against
# brute force, checks the lemma in Z3, and forges a signature against the
# target's own verify() on the real 23-chain parameters.
import bisect
import hashlib
import importlib.util
import itertools
import json
import math
import multiprocessing as mp
import os
import random
import statistics
import sys
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation' / 'crypto' / 'fixed_sum_filtered_digest_wallet.py'
START = time.time()
H = hashlib.sha256


def log(message):
    print('[rt-fs1 %7.2fs] %s' % (time.time() - START, message), file=sys.stderr, flush=True)


def load_target():
    spec = importlib.util.spec_from_file_location('fixed_sum_target', TARGET)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


FS = load_target()
N = FS.N
LINK = FS.LINK
GRIND = {}


def bounded_tables(bounds, total):
    # tables[k][s] = number of vectors on coords k..n-1 with v_i <= bounds[i] and sum <= s
    n = len(bounds)
    g = [0] * (total + 1)
    g[0] = 1
    tables = [None] * (n + 1)
    tables[n] = list(itertools.accumulate(g))
    for k in range(n - 1, -1, -1):
        prev = tables[k + 1]
        w = bounds[k] + 1
        g = prev[:w] + [prev[s] - prev[s - w] for s in range(w, total + 1)]
        tables[k] = list(itertools.accumulate(g))
    return tables


def window(prefix, hi, lo):
    lo = max(lo, 0)
    if hi < lo:
        return 0
    return prefix[hi] - (prefix[lo - 1] if lo > 0 else 0)


def dominated_below(bounds, total, cap, limit, tables):
    # Count dominated vectors whose lexicographic rank (the target's unrank order) is < limit.
    n = len(bounds)
    top = FS.unrank(limit - 1, n, total, cap)
    count, rem = 0, total
    for k in range(n):
        d_max = min(top[k] - 1, bounds[k], rem)
        if d_max >= 0:
            count += window(tables[k + 1], rem, rem - d_max)
        if top[k] > bounds[k]:
            return count
        rem -= top[k]
    return count + 1


def brute_check(rng):
    cases = 0
    for n, cap, total in ((3, 4, 6), (4, 3, 6), (4, 5, 9), (5, 2, 5)):
        layer = [v for v in itertools.product(range(cap + 1), repeat=n) if sum(v) == total]
        for r, v in enumerate(layer):
            if tuple(FS.unrank(r, n, total, cap)) != v:
                raise RuntimeError('target unrank order differs from lexicographic order')
        for _ in range(25):
            bounds = [rng.randint(0, cap) for _ in range(n)]
            limit = rng.randint(1, len(layer))
            tables = bounded_tables(bounds, total)
            dom = [all(a <= b for a, b in zip(v, bounds)) for v in layer]
            if window(tables[0], total, total) != sum(dom):
                raise RuntimeError('DP total mismatch')
            if dominated_below(bounds, total, cap, limit, tables) != sum(dom[:limit]):
                raise RuntimeError('DP lexicographic mismatch')
            cases += 1
    return cases


def dominated_digits(rank, bounds, total, cap, b0):
    d = bisect.bisect_right(b0, rank)
    if d > bounds[0]:
        return None
    if d:
        rank -= b0[d - 1]
    digits = [d]
    n, t, k = N - 1, total - d, 1
    while n > 1:
        lo, hi = max(0, t - (n - 1) * cap), min(cap, t)
        bound = bounds[k]
        if bound < lo:
            return None
        if bound < hi:
            if rank >= FS.prefix_count(n, t, cap, bound):
                return None
            hi = bound
        while lo < hi:
            mid = (lo + hi) // 2
            if FS.prefix_count(n, t, cap, mid) > rank:
                hi = mid
            else:
                lo = mid + 1
        rank -= FS.prefix_count(n, t, cap, lo - 1)
        digits.append(lo)
        t -= lo
        n -= 1
        k += 1
    if t > bounds[-1] or t > cap or rank != 0:
        return None
    digits.append(t)
    return digits


def grind_chunk(span):
    lo, hi = span
    g = GRIND
    for c in range(lo, hi):
        rank = int.from_bytes(H(g['prefix'] + c.to_bytes(4, 'big')).digest(), 'big')
        digits = dominated_digits(rank, g['bounds'], g['total'], g['cap'], g['b0'])
        if digits is not None:
            return c, digits, hi - lo
    return None, None, hi - lo


def parallel_grind(prefix, bounds, total, cap, b0, budget):
    GRIND.update(prefix=prefix, bounds=bounds, total=total, cap=cap, b0=b0)
    workers = max(1, min(96, len(os.sched_getaffinity(0))))
    chunk = 2048
    spans = [(lo, min(lo + chunk, budget)) for lo in range(0, budget, chunk)]
    scanned = 0
    with mp.get_context('fork').Pool(workers) as pool:
        for c, digits, size in pool.imap_unordered(grind_chunk, spans):
            scanned += size
            if c is not None:
                pool.terminate()
                return c, digits, scanned, workers
    return None, None, scanned, workers


def live_forgery():
    bits = 0
    cap, total = FS.profile(bits)
    params = (cap, total)
    seed = H(b'Sitoshi red-team FS-1/public-seed').digest()[:12]
    secret = H(b'Sitoshi red-team FS-1/test-secret').digest()
    starts = b''.join(H(b'SFS1' + secret + bytes([i])).digest()[:LINK] for i in range(N))
    root = FS.commitment(bits, seed, FS.reference_walk(bits, seed, starts, [0] * N, [cap] * N))
    sigs, history, chosen = [], [], None
    limit = 1 << 256
    for k in range(1, 11):
        message = H(b'Sitoshi red-team FS-1/honest-payment/' + bytes([k])).digest()
        counter = bytes(4)
        rank = FS.eligible_rank(FS.digest_prefix(bits, root, message, seed), counter, bits)
        remaining = FS.unrank(rank, N, total, cap)
        positions = [cap - r for r in remaining]
        wire = seed + counter + FS.reference_walk(bits, seed, starts, [0] * N, positions)
        if not FS.verify(FS.reference_walk, bits, params, root, message, wire):
            raise RuntimeError('honest signature rejected')
        sigs.append({'message': message, 'remaining': remaining, 'wire': wire})
        bounds = [max(s['remaining'][i] for s in sigs) for i in range(N)]
        tables = bounded_tables(bounds, total)
        reach = dominated_below(bounds, total, cap, limit, tables)
        del tables
        work = 256 - math.log2(reach)
        history.append({'signatures': k, 'forgeable_vectors_log2': round(math.log2(reach), 3),
                        'log2_expected_trials': round(work, 3)})
        if k >= 2 and work <= 17.0:
            chosen = (bounds, work)
            break
    if chosen is None:
        return {'forged': False, 'history': history}
    bounds, work = chosen
    k = len(sigs)
    forged_message = H(b'Sitoshi red-team FS-1/attacker-chosen-payment').digest()
    prefix = FS.digest_prefix(bits, root, forged_message, seed)
    b0 = [FS.prefix_count(N, total, cap, d) for d in range(cap + 1)]
    budget = min(1 << 31, int(16 * 2 ** work) + 4096)
    t0 = time.perf_counter()
    c, digits, scanned, workers = parallel_grind(prefix, bounds, total, cap, b0, budget)
    grind_s = time.perf_counter() - t0
    if c is None:
        return {'forged': False, 'history': history, 'budget': budget, 'scanned': scanned}
    counter = c.to_bytes(4, 'big')
    rank = FS.eligible_rank(prefix, counter, bits)
    decoded_ok = FS.unrank(rank, N, total, cap) == digits
    targets = [cap - r for r in digits]
    states, begin, donors = bytearray(), [], set()
    for i in range(N):
        j = max(range(k), key=lambda idx: sigs[idx]['remaining'][i])
        donors.add(j)
        p = cap - sigs[j]['remaining'][i]
        if p > targets[i]:
            raise RuntimeError('grinder returned an undominated vector')
        states += sigs[j]['wire'][16 + LINK * i:16 + LINK * (i + 1)]
        begin.append(p)
    forged = seed + counter + FS.reference_walk(bits, seed, bytes(states), begin, targets)
    return {
        'forged': True,
        'profile_bits': bits, 'chain_cap': cap, 'layer_sum': total,
        'signatures_reused': k, 'history': history,
        'log2_expected_trials': round(work, 3), 'budget': budget,
        'counter_found': c, 'counters_scanned_upper': scanned, 'workers': workers,
        'grind_s': round(grind_s, 3), 'grind_trials_per_s': round(scanned / grind_s, 1),
        'donor_signatures_used': len(donors), 'wire_bytes': len(forged),
        'forged_wire_sha256': H(forged).hexdigest(),
        'decoded_matches_target_unrank': decoded_ok,
        'target_verify_accepts_forgery': FS.verify(FS.reference_walk, bits, params, root, forged_message, forged),
        'control_wrong_message_rejected': not FS.verify(FS.reference_walk, bits, params, root, H(forged_message).digest(), forged),
        'control_other_profile_rejected': not FS.verify(FS.reference_walk, 8, FS.profile(8), root, forged_message, forged),
        'forged_vector_and_message_new': all(digits != s['remaining'] for s in sigs) and all(forged_message != s['message'] for s in sigs),
    }


def z3_checks(r1, r2):
    n, total = len(r1), sum(r1)
    out = {}
    s = z3.Solver()
    s.set('timeout', 30000)
    a = [z3.Int('a%d' % i) for i in range(n)]
    b = [z3.Int('b%d' % i) for i in range(n)]
    for i in range(n):
        s.add(b[i] >= 0, b[i] <= a[i])
    s.add(z3.Sum(b) == z3.Sum(a), z3.Or([b[i] != a[i] for i in range(n)]))
    out['fixed_sum_dominated_vector_differs'] = str(s.check())
    s = z3.Solver()
    s.set('timeout', 30000)
    x = [z3.Int('x%d' % i) for i in range(n)]
    for i in range(n):
        s.add(x[i] >= 0, x[i] <= r1[i])
    s.add(z3.Sum(x) == total, z3.Or([x[i] != r1[i] for i in range(n)]))
    out['one_signature_second_vector'] = str(s.check())
    s = z3.Solver()
    s.set('timeout', 30000)
    y = [z3.Int('y%d' % i) for i in range(n)]
    for i in range(n):
        s.add(y[i] >= 0, y[i] <= max(r1[i], r2[i]))
    s.add(z3.Sum(y) == total)
    s.add(z3.Or([y[i] != r1[i] for i in range(n)]), z3.Or([y[i] != r2[i] for i in range(n)]))
    out['two_signature_third_vector'] = str(s.check())
    return out


def hashlib_rate():
    p = bytes(81)
    n = 1 << 18
    t0 = time.perf_counter()
    for c in range(n):
        H(p + c.to_bytes(4, 'big')).digest()
    return n / (time.perf_counter() - t0)


def main():
    rng = random.Random(0xF51)
    checks = {}
    log('brute-force DP check')
    brute = brute_check(rng)
    checks['dp_matches_brute_force_100_cases'] = brute == 100
    log('profile sampling')
    plan = ((1, 1), (2, 5), (3, 2), (4, 2))
    profiles, first_pair = {}, None
    for bits in FS.BITS:
        cap, total = FS.profile(bits)
        limit = 1 << (256 - bits)
        rows = {}
        for k, samples in plan:
            works = []
            for _ in range(samples):
                vecs = [FS.unrank(rng.getrandbits(256 - bits), N, total, cap) for _ in range(k)]
                if k == 2 and first_pair is None:
                    first_pair = vecs
                bounds = [max(col) for col in zip(*vecs)]
                tables = bounded_tables(bounds, total)
                reach = dominated_below(bounds, total, cap, limit, tables)
                full = window(tables[0], total, total)
                del tables
                if not (1 <= reach <= full):
                    raise RuntimeError('reachable count out of range')
                works.append(256 - math.log2(reach))
            rows[str(k)] = {'samples': samples,
                            'log2_work_median': round(statistics.median(works), 3),
                            'log2_work_min': round(min(works), 3),
                            'log2_work_max': round(max(works), 3)}
        profiles[str(bits)] = {'chain_cap': cap, 'layer_sum': total, 'reuse': rows}
        checks['p%d_single_use_needs_2^256' % bits] = rows['1']['log2_work_min'] == 256.0
        checks['p%d_two_use_median_below_2^64' % bits] = rows['2']['log2_work_median'] < 64
        checks['p%d_two_use_all_samples_below_2^112' % bits] = rows['2']['log2_work_max'] < 112
        checks['p%d_four_use_cheaper_than_two' % bits] = rows['4']['log2_work_median'] < rows['2']['log2_work_median']
        log('profile %d bits done' % bits)
    log('hashlib rate')
    rate = hashlib_rate()
    for bits, row in profiles.items():
        row['two_use_median_python_one_core_s'] = round(2 ** row['reuse']['2']['log2_work_median'] / rate, 3)
    filter_gap = round(profiles['16']['reuse']['2']['log2_work_median'] - profiles['0']['reuse']['2']['log2_work_median'], 3)
    log('z3')
    z3_out = z3_checks(first_pair[0], first_pair[1])
    z3_expected = {'fixed_sum_dominated_vector_differs': 'unsat',
                   'one_signature_second_vector': 'unsat',
                   'two_signature_third_vector': 'sat'}
    checks['z3_matches_expected'] = z3_out == z3_expected
    log('live forgery against target verify()')
    live = live_forgery()
    checks['live_forgery_accepted'] = bool(live.get('forged')) and live.get('target_verify_accepts_forgery') is True
    checks['live_controls'] = bool(live.get('forged')) and all(live.get(key) is True for key in (
        'decoded_matches_target_unrank', 'control_wrong_message_rejected',
        'control_other_profile_rejected', 'forged_vector_and_message_new'))
    checks['live_wire_660_bytes'] = live.get('wire_bytes') == 660
    status = 'PASS' if all(checks.values()) else 'FAIL'
    p0 = profiles['0']['reuse']['2']['log2_work_median']
    p16 = profiles['16']['reuse']['2']['log2_work_median']
    verdict = ('FS-1: the fixed-sum OTS is single-use secure (exact 256-bit digest match; 224-bit chain preimage), '
               'but two signatures from one key cut forgery to a median 2^%.1f hashes (no filter) and 2^%.1f (16-bit filter). '
               'The filter adds %.1f bits for the forger and 16 bits for the honest signer. Live forgery against Turn 1409 verify() '
               'with %s reused signatures: accepted=%s. Any SIT-BIP-0413 R8 state failure or RBF re-sign with this family is theft, not a liveness bug.'
               % (p0, p16, filter_gap, live.get('signatures_reused'), live.get('target_verify_accepts_forgery')))
    report = {
        'status': status, 'target': str(TARGET.relative_to(ROOT)),
        'brute_force_cases': brute, 'profiles': profiles,
        'filter_bits_gap_two_use': filter_gap,
        'python_hashlib_rate_per_s': round(rate, 1),
        'live_forgery': live, 'z3': z3_out, 'z3_expected': z3_expected,
        'checks': checks, 'weight_units': 0,
        'scope': 'Exact integer counts of forgeable reachable vectors for sampled honest digests; per-hash success = count/2^256. '
                 'Live forgery uses the target module verify() with its pure-Python reference walk on the real 23x28 bits=0 profile, '
                 'adding reused signatures until <= 2^17 expected trials. Grover/quantum and native GPU grinding not measured.',
        'verdict': verdict, 'runtime_s': round(time.time() - START, 3),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    log('done')
    if status != 'PASS':
        print('FAIL: ' + ', '.join(k for k, v in checks.items() if not v))
        sys.exit(1)
    print('PASS: ' + verdict)


if __name__ == '__main__':
    main()
