#!/usr/bin/env python3
'''Red-Team SR1-F29b: R7.19.3 four-way batch FRI and the pre-attempt image replay.

Self-contained model (no teammate imports). Masked trace value P(X) = S + X*M(X) over
F_p, p = 2^31 - 1, deg M = h - 1, h = 2048. Any h distinct nonzero openings are
independent of S; h + 1 openings determine S = P(0). A VM image saved before the
attempt replays one mask and one challenge (same OOD point); a sybil co-owner swaps
the joint transcript so each restore opens q fresh cosets of a points (fold arity a).
Also checks the commit-phase (a-1) accounting for 10 binary vs 5 four-way folds.
'''
import hashlib
import json
import sys
import time

import numpy as np
import z3

P = 2**31 - 1
H = 2048
N0 = 2**21
OWNERS = 12
CELLS = [(2, 81), (2, 121), (4, 81), (4, 121)]
SOLO_RESTORES = 20
T0 = time.time()


def log(msg):
    print(f'[rt-sr1f29b {time.time() - T0:6.2f}s] {msg}', flush=True)


def h64(*parts):
    return int.from_bytes(hashlib.sha256(repr(parts).encode()).digest()[:8], 'big')


def rng_for(*parts):
    return np.random.default_rng(h64(*parts))


def seed_chunk(owner):
    return h64('seed-chunk', owner) % P


def masked_poly(owner, mask_parts):
    m = rng_for('mask', *mask_parts).integers(0, P, size=H, dtype=np.int64)
    return [seed_chunk(owner)] + [int(v) for v in m]


def evaluate(coef, xs):
    arr = np.asarray(xs, dtype=np.int64)
    acc = np.zeros(len(arr), dtype=np.int64)
    for c in reversed(coef):
        acc = (acc * arr + c) % P
    return [int(v) for v in acc]


def interpolate_at_zero(xs, ys):
    arr = np.asarray(xs, dtype=np.int64)
    n = len(arr)
    d = (arr[None, :] - arr[:, None]) % P
    np.fill_diagonal(d, 1)
    while d.shape[1] > 1:
        if d.shape[1] % 2:
            d = np.concatenate([d, np.ones((n, 1), dtype=np.int64)], axis=1)
        d = (d[:, 0::2] * d[:, 1::2]) % P
    total = 1
    for v in xs:
        total = total * v % P
    s = 0
    for xi, yi, di in zip(xs, ys, d[:, 0]):
        li = total * pow(xi, P - 2, P) % P * pow(int(di), P - 2, P) % P
        s = (s + yi * li) % P
    return s


def coset_points(coset, a):
    step = N0 // a
    return [coset + t * step + 1 for t in range(a)]


def ood_point(owner, mask_parts):
    return N0 + 1 + h64('ood', owner, mask_parts) % (P - N0 - 2)


def batch_cosets(owner, a, q, ctx):
    g = rng_for('batch-pos', owner, a, q, ctx)
    return [int(c) for c in g.integers(0, N0 // a, size=q)]


def solo_cosets(owner, a, q, mask_parts):
    g = rng_for('solo-pos', owner, a, q, mask_parts)
    return [int(c) for c in g.integers(0, N0 // a, size=q)]


def first_exceeding_restore(a, q):
    k = 0
    while 1 + a * q * (k + 1) <= H:
        k += 1
    return k


def image_attack(owner, a, q):
    mask_parts = ('pre-attempt-image', owner, 'round1-ctx')
    coef = masked_poly(owner, mask_parts)
    pts = {ood_point(owner, mask_parts)}
    k = -1
    while len(pts) <= H:
        k += 1
        for c in batch_cosets(owner, a, q, ('sybil-swap', k)):
            pts.update(coset_points(c, a))
    return coef, sorted(pts), k


def reseed_control(owner, a, q, restores):
    worst = 0
    for r in range(restores + 1):
        mp = ('reseed', owner, r)
        pts = {ood_point(owner, mp)}
        for c in batch_cosets(owner, a, q, ('sybil-swap', r)):
            pts.update(coset_points(c, a))
        worst = max(worst, len(pts))
    return worst


def solo_control(owner, a, q):
    mp = ('pre-attempt-image', owner, 'round1-ctx')
    union = {ood_point(owner, mp)}
    sets = set()
    for _ in range(SOLO_RESTORES + 1):
        cs = solo_cosets(owner, a, q, mp)
        sets.add(tuple(cs))
        for c in cs:
            union.update(coset_points(c, a))
    return len(union), len(sets)


def z3_restore_budget():
    out = {}
    for a, q in CELLS:
        budget = first_exceeding_restore(a, q) - 1
        for kk in (budget, budget + 1):
            s = z3.Solver()
            k = z3.Int('k')
            s.add(k == kk, 1 + a * q * (k + 1) <= H)
            out[f'a{a}_q{q}_{kk}_image_restores_within_h'] = str(s.check())
    return out


def z3_hiding(npts):
    p = 13
    s = z3.Solver()
    S1, S2, m0, m1, n0, n1 = z3.Ints('S1 S2 m0 m1 n0 n1')
    for v in (S1, S2, m0, m1, n0, n1):
        s.add(v >= 0, v < p)
    s.add(S1 != S2)
    for x in (1, 2, 3)[:npts]:
        s.add((S1 + x * m0 + x * x * m1 - S2 - x * n0 - x * x * n1) % p == 0)
    return str(s.check())


def commit_phase_accounting():
    binary = [(2, N0 >> r) for r in range(10)]
    quad = [(4, N0 >> (2 * r)) for r in range(5)]
    ud_b = sum((a - 1) * n for a, n in binary)
    ud_q = sum((a - 1) * n for a, n in quad)
    j_b = sum((a - 1) * n * n for a, n in binary)
    j_q = sum((a - 1) * n * n for a, n in quad)
    s1 = z3.Solver()
    s1.add(z3.IntVal(ud_q) != 2 * z3.IntVal(ud_b))
    s2 = z3.Solver()
    s2.add(15 * z3.IntVal(j_q) != 36 * z3.IntVal(j_b))
    return {
        'sum_a_minus_1_binary': sum(a - 1 for a, _ in binary),
        'sum_a_minus_1_quad': sum(a - 1 for a, _ in quad),
        'ud_ratio_quad_over_binary': ud_q / ud_b,
        'johnson_ratio_quad_over_binary': j_q / j_b,
        'ud_bits_lost': float(np.log2(ud_q / ud_b)),
        'johnson_bits_lost': float(np.log2(j_q / j_b)),
        'z3': {'commit_ud_quad_ne_2x_binary': str(s1.check()),
               'commit_johnson_quad_ne_2p4x_binary': str(s2.check())},
    }


def main():
    log('start: self-contained model, no teammate imports')
    cells = {}
    ok = True
    for a, q in CELLS:
        pred = first_exceeding_restore(a, q)
        log(f'cell a={a} q={q}: pre-attempt image, no reseed, sybil swap, {OWNERS} owners')
        ks = []
        recovered = 0
        h_fit_wrong = 0
        worst_reseed = 0
        solo_union = 0
        solo_sets = 0
        for o in range(OWNERS):
            coef, pts, k = image_attack(o, a, q)
            ks.append(k)
            xs = pts[:H + 1]
            ys = evaluate(coef, xs)
            if interpolate_at_zero(xs, ys) == seed_chunk(o):
                recovered += 1
            if (a, q) == (4, 121) and interpolate_at_zero(xs[:H], ys[:H]) != seed_chunk(o):
                h_fit_wrong += 1
            worst_reseed = max(worst_reseed, reseed_control(o, a, q, pred))
            u, ns = solo_control(o, a, q)
            solo_union = max(solo_union, u)
            solo_sets = max(solo_sets, ns)
        cell = {
            'predicted_first_exceeding_restore': pred,
            'predicted_restores_within_zk': pred - 1,
            'measured_first_exceeding_restore': ks,
            'seed_chunks_recovered': recovered,
            'reseed_worst_points_per_mask': worst_reseed,
            'solo_union_points_after_20_restores': solo_union,
            'solo_distinct_position_sets': solo_sets,
            'bound_1_plus_aq': 1 + a * q,
        }
        good = (recovered == OWNERS and all(k in (pred, pred + 1) for k in ks)
                and worst_reseed <= 1 + a * q and solo_union <= 1 + a * q and solo_sets == 1)
        if (a, q) == (4, 121):
            cell['h_point_fit_wrong'] = h_fit_wrong
            good = good and h_fit_wrong == OWNERS
        cell['ok'] = good
        cells[f'a{a}_q{q}'] = cell
        ok = ok and good
    log('z3 + commit-phase accounting')
    z3res = z3_restore_budget()
    z3res['hiding_two_points_two_secrets_p13_h2'] = z3_hiding(2)
    z3res['hiding_three_points_two_secrets_p13_h2'] = z3_hiding(3)
    commit = commit_phase_accounting()
    z3res.update(commit['z3'])
    expected = {}
    for a, q in CELLS:
        b = first_exceeding_restore(a, q) - 1
        expected[f'a{a}_q{q}_{b}_image_restores_within_h'] = 'sat'
        expected[f'a{a}_q{q}_{b + 1}_image_restores_within_h'] = 'unsat'
    expected['hiding_two_points_two_secrets_p13_h2'] = 'sat'
    expected['hiding_three_points_two_secrets_p13_h2'] = 'unsat'
    expected['commit_ud_quad_ne_2x_binary'] = 'unsat'
    expected['commit_johnson_quad_ne_2p4x_binary'] = 'unsat'
    z3_match = z3res == expected
    ratio_ok = abs(commit['ud_ratio_quad_over_binary'] - 2.0) < 1e-12 and abs(commit['johnson_ratio_quad_over_binary'] - 2.4) < 1e-12
    ok = ok and z3_match and ratio_ok
    out = {
        'finding': 'SR1-F29b',
        'target': 'SIT-BIP-0501 R7.19.3 (four-way batch FRI) with R7.19.2f per-attempt restore count',
        'model': {'p': P, 'h': H, 'domain': N0, 'owners': OWNERS},
        'cells': cells,
        'commit_phase': commit,
        'z3': z3res,
        'z3_expected': expected,
        'z3_match': z3_match,
        'z3_version': z3.get_version_string(),
        'severity': 'blocking (spec text); 0 consensus bytes to fix',
        'fix': 'R7.19.2h: solo required unless reseed survives snapshot; count restores per image; four-way image budget 5 (q=81) / 3 (q=121)',
        'runtime_s': round(time.time() - T0, 2),
        'status': 'PASS' if ok else 'FAIL',
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    firsts = {name: c['measured_first_exceeding_restore'][0] for name, c in cells.items()}
    recs = {name: c['seed_chunks_recovered'] for name, c in cells.items()}
    if ok:
        print(f'PASS: VETO stays on SIT-BIP-0501 (SR1-F29/F29b). Image replay first exceeds h at restores {firsts}; seed chunks recovered {recs}; four-way commit term x2.0 (UD) / x2.4 (Johnson).')
    else:
        print('FAIL: audit expectations not met; see JSON above.')
    log('done')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
