#!/usr/bin/env python3
'''Red-Team SR1-F22: full authenticated single-recovery floor for SIT-BIP-0501 SR-1.

SR1-F21 (Turn 1306) bounded only trace rows plus trace Merkle paths and reported
single_recovery_q_max = 68. A real STARK opening also carries every committed FRI
oracle. This audit adds the committed FRI layers (coset leaves of k degree-10
BabyBear elements plus Merkle paths), OOD values, terminal polynomial and roots,
then sweeps LDE domain 2^17..2^26, folding radix k in {2,4,8,16}, every committed
layer count, three opening layouts, three FRI soundness regimes and grinding
g in {0,16,24,32} bits at lambda = 128.

Every simplification favours the defender (the result is a floor):
  * trace row = 64 B (SR1-F18 512-bit information floor); extension element
    = ceil(10*log2(p)/8) = 39 B; coset leaf = ceil(10*k*log2(p)/8) B;
  * layout B's g*x row and layout C's shifted coset rows are raw bytes with no
    authentication path; layout A's quotient is one combined extension value;
  * the R7.9 FRI mask oracle, grinding nonce and framing are excluded;
  * masks shrink with q (h = |S|(points*q + 10)), lowering the FRI degree bound.
Expected Merkle hash counts use an exact closed form for q distinct uniform query
indices mapped to leaf = index mod L, checked against a brute-force counter and
SR1-F21's 1,355.02 hashes at q = 121.
'''
import json
import math
import random
import sys
from functools import lru_cache
from math import ceil, log2

import z3

P = 2013265921
LOG2P = log2(P)
EXT_DEG = 10
E_BYTES = ceil(EXT_DEG * LOG2P / 8)
ROW_BYTES = 64
HASH = 32
BUDGET = 30720
LAMBDA = 128
N_TRACE = 32768
OOD_COLS = 17
OOD_OFFSETS = 2
F21_A2_CAP1 = 1355.02
REGIMES = ('unique', 'johnson_m3', 'capacity_conjectured')
PROVEN = ('unique', 'johnson_m3')
GRIND = (0, 16, 24, 32)
RADIX = (2, 4, 8, 16)
LAYOUTS = ('A_committed_D_committed_Q', 'B_committed_D_virtual_Q', 'C_virtual_D_coset_rows')
E_RANGE = range(17, 27)
FAILURES = []


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)


def coset_leaf_bytes(k):
    return ceil(k * EXT_DEG * LOG2P / 8)


@lru_cache(maxsize=None)
def log_p_empty(N, q, m):
    '''log P(no index of a uniform distinct q-subset of [0,N) lies in a fixed m-set).'''
    if q == 0:
        return 0.0
    if m > N - q:
        return -math.inf
    return math.fsum(math.log1p(-m / (N - i)) for i in range(q))


def p_empty(N, q, m):
    lp = log_p_empty(N, q, m)
    return 0.0 if lp == -math.inf else math.exp(lp)


@lru_cache(maxsize=None)
def tree_stats(N, L, q):
    '''Exact E[distinct leaves], E[authentication hashes] for a binary tree with L
    leaves when leaf = idx mod L and idx is a uniform distinct q-subset of [0,N).'''
    per = N // L
    lp = log_p_empty(N, q, per)
    distinct = float(L) if lp == -math.inf else L * (-math.expm1(lp))
    hashes = 0.0
    s = 1
    while s < L:
        hashes += (L // s) * (p_empty(N, q, s * per) - p_empty(N, q, 2 * s * per))
        s *= 2
    return distinct, hashes


def mc_tree(N, L, q, draws, seed):
    rng = random.Random(seed)
    th = 0
    td = 0
    for _ in range(draws):
        level = {i % L for i in rng.sample(range(N), q)}
        td += len(level)
        size = L
        while size > 1:
            th += sum(1 for v in level if (v ^ 1) not in level)
            level = {v >> 1 for v in level}
            size >>= 1
    return th / draws, td / draws


def bits_per_query(regime, rho):
    if regime == 'unique':
        return -log2((1 + rho) / 2)
    if regime == 'johnson_m3':
        return -log2(math.sqrt(rho) * (1 + 1 / 6))
    return -log2(rho)


def h_masks(layout, k, q):
    ood = OOD_OFFSETS * EXT_DEG
    if layout[0] == 'A':
        return q + ood
    if layout[0] == 'B':
        return 2 * q + ood
    return 2 * k * q + ood


@lru_cache(maxsize=None)
def solve_q(e, layout, k, regime, g):
    N = 1 << e
    q = 1
    for _ in range(500):
        h = h_masks(layout, k, q)
        ddeg = N_TRACE + 2 * h - 1
        rho = ddeg / N
        if rho > 0.5:
            return None
        need = ceil((LAMBDA - g) / bits_per_query(regime, rho))
        if need <= q:
            return q, rho, ddeg, h
        q = need
    return None


def config_cost(e, k, r, layout, q, ddeg):
    '''Return (shared S, per-statement M); n position-sharing statements cost S + n*M.'''
    N = 1 << e
    shared = 0.0
    per_stmt = 0.0
    roots = 0
    if layout[0] in 'AB':
        d_t, h_t = tree_stats(N, N, q)
        shared += HASH * h_t
        per_stmt += d_t * ROW_BYTES * (2 if layout[0] == 'B' else 1)
        roots += 1
        if layout[0] == 'A':
            shared += d_t * E_BYTES + HASH * h_t
            roots += 1
        first = 0
    else:
        d_t, h_t = tree_stats(N, N // k, q)
        shared += HASH * h_t
        per_stmt += d_t * k * ROW_BYTES * 2
        roots += 1
        first = 1
    leaf = coset_leaf_bytes(k)
    for i in range(first, r):
        d_i, h_i = tree_stats(N, N // k ** (i + 1), q)
        shared += d_i * leaf + HASH * h_i
        roots += 1
    shared += roots * HASH + E_BYTES + ceil(ddeg / k ** r) * E_BYTES
    per_stmt += OOD_OFFSETS * OOD_COLS * E_BYTES
    return shared, per_stmt


def sweep():
    rows = {}
    evaluated = 0
    for regime in REGIMES:
        for g in GRIND:
            best = None
            best_n = None
            for e in E_RANGE:
                N = 1 << e
                for layout in LAYOUTS:
                    for k in RADIX:
                        sol = solve_q(e, layout, k, regime, g)
                        if sol is None:
                            continue
                        q, rho, ddeg, h = sol
                        r = 1
                        while k ** r <= N:
                            S, M = config_cost(e, k, r, layout, q, ddeg)
                            evaluated += 1
                            Si, Mi = ceil(S), ceil(M)
                            cfg = {'e': e, 'k': k, 'r': r, 'layout': layout, 'q': q,
                                   'rho': round(rho, 6), 'h': h, 'ddeg': ddeg,
                                   'shared_bytes': Si, 'per_statement_bytes': Mi,
                                   'single_bytes': Si + Mi}
                            if best is None or cfg['single_bytes'] < best['single_bytes']:
                                best = cfg
                            if Mi < BUDGET:
                                n = max(1, -(-Si // (BUDGET - Mi)))
                                tot = Si + n * Mi
                                if best_n is None or (n, tot) < (best_n['n_min'], best_n['batch_total_bytes']):
                                    c2 = dict(cfg)
                                    c2['n_min'] = n
                                    c2['batch_total_bytes'] = tot
                                    c2['per_recovery_bytes_at_n_min'] = round(tot / n, 1)
                                    best_n = c2
                            r += 1
            rows[regime + '_g' + str(g)] = {'best_single': best, 'best_batch': best_n}
    return rows, evaluated


def main():
    out = {'finding': 'SR1-F22',
           'target': 'SR1-F21 single_recovery_q_max=68 and SR1-F18 single-point fix vs 30 KiB SR-1 budget, with FRI layers',
           'budget_bytes': BUDGET, 'lambda': LAMBDA, 'ext_element_bytes': E_BYTES,
           'row_bytes_floor': ROW_BYTES, 'hash_bytes': HASH}

    exact121 = tree_stats(524288, 524288, 121)
    mc121 = mc_tree(524288, 524288, 121, 2000, 1307)
    exact_mod = tree_stats(524288, 8192, 121)
    mc_mod = mc_tree(524288, 8192, 121, 2000, 1308)
    tiny = tree_stats(16, 16, 1)
    full = tree_stats(16, 16, 16)
    check(E_BYTES == 39, 'extension element bytes != 39')
    check(abs(exact121[1] - F21_A2_CAP1) < 3.0, 'exact formula disagrees with F21 1355.02')
    check(abs(mc121[0] - exact121[1]) / exact121[1] < 0.01, 'MC vs exact (L=N) > 1%')
    check(abs(mc_mod[0] - exact_mod[1]) / exact_mod[1] < 0.015, 'MC vs exact (L=N/64) hashes > 1.5%')
    check(abs(mc_mod[1] - exact_mod[0]) / exact_mod[0] < 0.01, 'MC vs exact distinct leaves > 1%')
    check(abs(tiny[1] - 4.0) < 1e-9 and abs(full[1]) < 1e-12, 'tiny tree identities failed')
    check(abs(bits_per_query('unique', 1 / 16) - 0.91254) < 1e-4, 'unique-decoding bits wrong')
    out['selftests'] = {'exact_q121_L524288_hashes': round(exact121[1], 2),
                        'f21_reported': F21_A2_CAP1,
                        'mc2000_q121_hashes': round(mc121[0], 2),
                        'exact_q121_L8192_hashes': round(exact_mod[1], 2),
                        'mc2000_q121_L8192_hashes': round(mc_mod[0], 2)}

    ref = {}
    for name, lay, q in (('R7.8_virtual_D_q121', LAYOUTS[2], 121),
                         ('layout_A_q121', LAYOUTS[0], 121),
                         ('F21_qmax68_layout_A', LAYOUTS[0], 68),
                         ('F21_qmax68_layout_B', LAYOUTS[1], 68),
                         ('F21_qmax68_layout_C', LAYOUTS[2], 68)):
        S, M = config_cost(19, 4, 7, lay, q, 49152)
        ref[name] = {'shared': ceil(S), 'per_statement': ceil(M), 'single_bytes': ceil(S) + ceil(M)}
    for nm in ('F21_qmax68_layout_A', 'F21_qmax68_layout_B', 'F21_qmax68_layout_C'):
        check(ref[nm]['single_bytes'] > BUDGET, nm + ' fits 30 KiB')
    qfit = 0
    for q in range(1, 122):
        best = min(sum(map(ceil, config_cost(19, 4, 7, lay, q, 49152))) for lay in LAYOUTS)
        if best <= BUDGET:
            qfit = q
    rho_ref = 49152 / 524288
    out['r78_geometry'] = {'e': 19, 'k': 4, 'r': 7, 'ddeg': 49152, 'profiles': ref,
                           'max_q_fitting_single': qfit,
                           'bits_at_max_q': {rg: round(qfit * bits_per_query(rg, rho_ref), 2) for rg in REGIMES}}

    rows, evaluated = sweep()
    out['configs_evaluated'] = evaluated
    out['sweep'] = rows
    proven_singles = []
    z3res = {}
    for rg in PROVEN:
        for g in GRIND:
            key = rg + '_g' + str(g)
            row = rows[key]
            check(row['best_single'] is not None, key + ': no sound config')
            if row['best_single'] is None:
                continue
            proven_singles.append(row['best_single']['single_bytes'])
            check(row['best_single']['single_bytes'] > BUDGET, key + ': single recovery fits 30 KiB')
            bb = row['best_batch']
            check(bb is not None, key + ': no batch size fits')
            if bb is None:
                continue
            S, M, n = bb['shared_bytes'], bb['per_statement_bytes'], bb['n_min']
            nv = z3.Int('n')
            s1 = z3.Solver()
            s1.add(nv == n, S + nv * M <= BUDGET * nv)
            s0 = z3.Solver()
            s0.add(nv >= 1, nv <= n - 1, S + nv * M <= BUDGET * nv)
            bs = row['best_single']
            s_single = z3.Solver()
            s_single.add(nv == 1, bs['shared_bytes'] + nv * bs['per_statement_bytes'] <= BUDGET * nv)
            z3res[key] = {'n_min_fits': str(s1.check()), 'below_n_min_fits': str(s0.check()),
                          'best_single_fits': str(s_single.check())}
            check(z3res[key]['n_min_fits'] == 'sat', key + ': z3 n_min not sat')
            check(z3res[key]['below_n_min_fits'] == 'unsat', key + ': z3 below n_min sat')
            check(z3res[key]['best_single_fits'] == 'unsat', key + ': z3 single fits')
    out['z3'] = z3res
    out['z3_version'] = z3.get_version_string()
    out['min_proven_single_bytes'] = min(proven_singles) if proven_singles else None
    cap = rows['capacity_conjectured_g32']['best_single']
    out['min_conjectured_g32_single_bytes'] = cap['single_bytes'] if cap else None
    out['n_min'] = {k: (v['best_batch']['n_min'] if v['best_batch'] else None) for k, v in rows.items()}
    out['excluded'] = 'R7.9 FRI mask oracle, grinding nonce, framing, auth paths of shifted rows (floor is a lower bound)'
    out['fix_routes'] = ['make shared-position batching normative at n >= n_min (per regime above) with joint trace leaves and one shared FRI',
                         'give single recoveries a separate measured budget >= min_proven_single_bytes, or a non-FRI proof system with its own audit']
    out['open'] = {'SR1-F19': 'OPEN (R7.12 inherits unpatched R7.11 sign check)',
                   'SR1-F20': 'OPEN (schema/degree-field gate)',
                   'SR1-F18_F21': 'EXTENDED by F22: FRI layers make the single-recovery floor larger still'}
    out['failures'] = FAILURES
    out['status'] = 'PASS' if not FAILURES else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    if FAILURES:
        print('FAIL: ' + '; '.join(FAILURES))
        sys.exit(1)
    print('PASS: SR1-F22 %d configs; min proven-sound single recovery %d B > %d B; F21 q=68 + FRI = %d/%d/%d B (A/B/C); R7.8 geometry fits q<=%d; n_min johnson_g32=%s unique_g32=%s' % (
        evaluated, out['min_proven_single_bytes'], BUDGET,
        ref['F21_qmax68_layout_A']['single_bytes'], ref['F21_qmax68_layout_B']['single_bytes'],
        ref['F21_qmax68_layout_C']['single_bytes'], qfit,
        out['n_min'].get('johnson_m3_g32'), out['n_min'].get('unique_g32')))


if __name__ == '__main__':
    main()
