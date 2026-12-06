#!/usr/bin/env python3
# Red-Team SR1-F21: SR1-F18's single-point trace-opening fix (7,744 B floor) ignored
# Merkle authentication. This audit lower-bounds trace rows + authentication hashes
# for q Fiat-Shamir-random distinct rows in a 2^19-row commitment, over several tree
# arities and caps, BEFORE any FRI layer (so the true proof is strictly larger).
import json, math
import numpy as np
from z3 import Int, Solver, sat, unsat, get_version_string

N = 1 << 19          # committed rows (Turn 1299 geometry)
Q = 121              # R7.8 frozen query count
ROW = 64             # >= 512 secret bits per SHA-512 row (SR1-F18)
ROW_1299 = 66        # Turn 1299 wire bytes per row (7,986 / 121)
H = 32               # hash bytes
BUDGET = 30720
L = 19
DESIGNS = [(2, 1), (2, 128), (2, 1024), (4, 1), (8, 1), (16, 1), (4, 256)]

def log_p_empty(b, q, n=N):
    if b + q > n:
        return float('-inf')
    s = 0.0
    for i in range(q):
        s += math.log((n - b - i) / (n - i))
    return s

def schedule(a, cap):
    ars = []
    size = N
    while size > cap:
        ar = a
        while size // ar < cap:
            ar //= 2
        ars.append(ar)
        size //= ar
    return ars

def expected_siblings(q, a, cap):
    ars = schedule(a, cap)
    b = 1
    occ = [float(q)]
    for ar in ars:
        b *= ar
        occ.append((N / b) * (1.0 - math.exp(log_p_empty(b, q))))
    e = sum(ars[j] * occ[j + 1] - occ[j] for j in range(len(ars)))
    if cap > 1:
        e += cap - occ[-1]
    return e

def count_siblings(pos, a, cap):
    nodes = set(int(x) for x in pos)
    c = 0
    for ar in schedule(a, cap):
        par = {v // ar for v in nodes}
        c += ar * len(par) - len(nodes)
        nodes = par
    if cap > 1:
        c += cap - len(nodes)
    return c

def brute_binary(pos):
    # independent count: siblings of all path nodes that are not themselves path nodes
    P = set()
    for x in pos:
        v = int(x)
        for lvl in range(L + 1):
            P.add((lvl, v))
            v //= 2
    sib = {(lvl, v ^ 1) for (lvl, v) in P if lvl < L}
    return len(sib - P)

rng = np.random.default_rng(1304)

def sample(q):
    s = set()
    while len(s) < q:
        s.update(rng.integers(0, N, q - len(s)).tolist())
    return sorted(s)

failures = []
# 1. cross-check counter vs brute path-union on 200 draws
for _ in range(200):
    p = sample(Q)
    if count_siblings(p, 2, 1) != brute_binary(p):
        failures.append('counter_mismatch')
        break

# 2. exact expectations per design at Q
design_rows = {}
for a, cap in DESIGNS:
    e = expected_siblings(Q, a, cap)
    mc = [count_siblings(sample(Q), a, cap) for _ in range(300)]
    design_rows['a%d_cap%d' % (a, cap)] = {
        'expected_hashes': round(e, 2),
        'mc300_mean': round(float(np.mean(mc)), 2),
        'floor_bytes': round(Q * ROW + H * e, 1),
        'exceeds_budget': Q * ROW + H * e > BUDGET}
    if abs(np.mean(mc) - e) / e > 0.03:
        failures.append('mc_vs_exact_%d_%d' % (a, cap))
best_key = min(design_rows, key=lambda k: design_rows[k]['floor_bytes'])
E_best = min(expected_siblings(Q, a, c) for a, c in DESIGNS)

# 3. Monte Carlo on binary root tree
S_fit = (BUDGET - Q * ROW) // H
mc = np.array([count_siblings(sample(Q), 2, 1) for _ in range(4000)])
E_bin = expected_siblings(Q, 2, 1)
if abs(mc.mean() - E_bin) / E_bin > 0.01:
    failures.append('binary_mc_vs_exact')
mc_fit = int((mc <= S_fit).sum())

# 4. McDiarmid bound (i.i.d. draws, c = 2L, then condition on distinctness)
E_wr = 0.0
b = 1
occ = [None] * (L + 1)
for lvl in range(L + 1):
    occ[lvl] = (N / b) * (1.0 - (1.0 - b / N) ** Q)
    b *= 2
E_wr = sum(2 * occ[l + 1] - occ[l] for l in range(L))
t = E_wr - S_fit
log_p_distinct = sum(math.log(1 - i / N) for i in range(Q))
log2_tail = (-2 * t * t / (Q * (2 * L) ** 2) - log_p_distinct) / math.log(2)

# 5. largest single-recovery q that fits (best design, expectation)
def best_floor(q):
    return min(q * ROW + H * expected_siblings(q, a, c) for a, c in DESIGNS)
q_max = max(q for q in range(1, Q + 1) if best_floor(q) <= BUDGET)

# 6. batch with shared positions: per-recovery = Q*ROW + H*E/n
n_min = next(n for n in range(1, 17) if Q * ROW + H * E_best / n <= BUDGET)

# 7. hash size 121 queries would need
hash_bytes_needed = (BUDGET - Q * ROW) / E_best

# 8. Z3 integer checks (conservative rounding)
z = {}
S = Int('S')
s = Solver(); s.add(S >= int(mc.min()), Q * ROW + H * S <= BUDGET)
z['q121_fits_given_mc_min'] = str(s.check())
qq = q_max + 1
Eq = int(math.floor(min(expected_siblings(qq, a, c) for a, c in DESIGNS)))
s = Solver(); s.add(S == Eq, qq * ROW + H * S <= BUDGET)
z['qmax_plus1_fits'] = str(s.check())
Em = int(math.ceil(min(expected_siblings(q_max, a, c) for a, c in DESIGNS)))
s = Solver(); s.add(S == Em, q_max * ROW + H * S <= BUDGET)
z['qmax_fits'] = str(s.check())
n = Int('n')
s = Solver(); s.add(n == n_min, n * (BUDGET - Q * ROW) >= H * int(math.ceil(E_best)))
z['batch_nmin_fits'] = str(s.check())
if n_min > 1:
    s = Solver(); s.add(n == n_min - 1, n * (BUDGET - Q * ROW) >= H * int(math.floor(E_best)))
    z['batch_nmin_minus1_fits'] = str(s.check())

if not all(v['exceeds_budget'] for v in design_rows.values()):
    failures.append('F21_not_reproduced_some_design_fits')
if mc_fit != 0:
    failures.append('mc_draw_fits_budget')
if z['q121_fits_given_mc_min'] != 'unsat' or z['qmax_plus1_fits'] != 'unsat' or z['qmax_fits'] != 'sat' or z['batch_nmin_fits'] != 'sat':
    failures.append('z3')
if n_min > 1 and z.get('batch_nmin_minus1_fits') != 'unsat':
    failures.append('z3_batch')

out = {
    'finding': 'SR1-F21',
    'target': 'SR1-F18 single-point fix + R7.8 121-query profile vs 30 KiB SR-1 budget',
    'scope': 'Trace rows + trace Merkle authentication only; FRI layers, OOD values, mask oracles excluded (floor is a lower bound).',
    'rows': N, 'queries': Q, 'row_bytes_floor': ROW, 'hash_bytes': H, 'budget': BUDGET,
    'trace_data_floor_bytes': Q * ROW,
    'designs': design_rows, 'best_design': best_key,
    'best_expected_hashes': round(E_best, 2),
    'best_floor_bytes': round(Q * ROW + H * E_best, 1),
    'turn1299_format_floor_bytes': round(Q * ROW_1299 + H * E_bin, 1),
    'turn1299_measured_bytes': 51218,
    'binary_mc4000': {'mean': round(float(mc.mean()), 2), 'min': int(mc.min()), 'max': int(mc.max()), 'draws_fitting_budget': mc_fit, 'fit_threshold_hashes': int(S_fit)},
    'mcdiarmid_log2_P_fit_upper': round(log2_tail, 2),
    'single_recovery_q_max': q_max,
    'batch_shared_positions_n_min': n_min,
    'hash_bytes_needed_at_q121': round(hash_bytes_needed, 2),
    'hash_bits_needed_at_q121': round(8 * hash_bytes_needed, 1),
    'sr1_f18': 'OPEN: single-point fix closes the row-data floor only; authenticated floor exceeds budget',
    'sr1_f19_f20': 'OPEN as of Turn 1303 (R7.12 conforms() inherits unpatched R7.11 gate)',
    'fix_routes': ['certify FRI soundness at q <= single_recovery_q_max (grinding/proximity proof) and re-freeze R7.8', 'make shared-position batching (n >= n_min) normative and give single recoveries a measured, separate budget'],
    'failures': failures,
    'status': 'PASS' if not failures else 'FAIL',
    'z3': z, 'z3_version': get_version_string()}
print(json.dumps(out, indent=1, sort_keys=True))
if failures:
    raise SystemExit(1)
print('PASS: SR1-F21 authenticated floor %.0f B > %d B at q=%d for all %d designs; MC 0/4000 fit; single-recovery q_max=%d; batch n_min=%d; q=121 needs %.1f-byte hashes' % (Q * ROW + H * E_best, BUDGET, Q, len(DESIGNS), q_max, n_min, hash_bytes_needed))
