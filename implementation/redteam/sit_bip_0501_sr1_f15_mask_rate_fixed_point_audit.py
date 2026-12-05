'''Red-Team SR1-F15: mask capacity versus query count in the R7.4 FRI geometry.

R7.4 masks the trace as t + Z_H * v with deg v < M and tests the virtual
quotient Q = t(t-1)/Z_H. plan() sets count_q = n + 2M - 1, so every mask
coefficient costs two slots of the FRI degree bound. At the current bound
36,864 the largest admissible M is 2,048. Turn 1256 assumed 4,096
(DIMENSION - TRACE), which ignores the quotient.

Turn 1253 measured that one query path over three adjacent layers exposes
rank 43 (degree-9 challenges) or 46 (degree-10) of the masked trace. Hiding
q queries on distinct groups needs M >= rank * q. A larger M raises the
rate, a higher rate raises the Johnson query count, and more queries raise M.
This audit solves that loop:
  1. imports R7.4 plan() and checks a generalised plan(n, M, blowup) against it;
  2. imports F14's ethSTARK commit/query bound unchanged;
  3. proves with Z3 that bound 36,864 admits M = 2,048 but not 2,049, and that
     T1246's (d=9, q=166) and (d=10, q=146) profiles cannot be hidden there;
  4. iterates M -> rate -> q -> rank*q to a fixed point for d in {9, 10},
     blowup in {8, 16}, grinding g in {0, 20};
  5. certifies each fixed point with an exact rational inequality, checked in
     Python and Z3: query error + commit error <= 2^-224, using the integer
     bit floor of the commit term.
Scope: Booleanity component and trace-mask rank only. Q openings, Merkle hash
terms, the HMAC relation and the SR1-F8 carrier weight are excluded. Ranks
43/46 are Turn 1253 measurements for its disjoint 64-point groups. Requiring
rank*q assumes every query lands in a distinct group, the worst case for
privacy. Wire bytes are depth-scaled linear estimates from F13 wires, not
measured proofs.
'''
import importlib.util
import json
import math
import os
import sys
from fractions import Fraction

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
R74_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_4_virtual_quotient_wire.py')
F14_PATH = os.path.join(HERE, 'sit_bip_0501_sr1_f14_johnson_commit_term_audit.py')
T1256_PATH = os.path.join(ROOT, 'implementation', 'formal', 'release_sr1_joint_mask_degree_capacity_z3.py')
N = 32768
CURRENT_MASKS = 2048
CURRENT_BOUND = 36864
TARGET = 224
RANK = {9: 43, 10: 46}
T1246_Q = {9: 166, 10: 146}
STD_LIMIT_WU, SPEND_OVERHEAD_WU = 400000, 384
MGRID = [3 + 0.25 * i for i in range(1600)]
BASE_DEPTH = sum(int(math.log2(s)) for s in (262144, 65536, 16384, 4096, 1024, 256))


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def gplan(n, masks, blowup):
    sizes = []
    size = blowup * n
    while size > 64:
        sizes.append(size)
        size //= 4
    divisor = 4 ** len(sizes)
    count_t = n + masks
    count_q = n + 2 * masks - 1
    length = (max(count_t, count_q) + divisor - 1) // divisor
    return sizes, length, length * divisor, count_q, length < size


def capacity(bound, n=N):
    return min(bound - n, (bound - n + 1) // 2)


def zcheck(label, expected, *conds, results):
    s = z3.Solver()
    s.add(*conds)
    r = s.check()
    check(r == expected, f'{label}: {r}')
    results[label] = str(r)


def certify(F14, d, q, g, m, bound, L0, sum_a):
    c = F14.commit_log2(m, d, L0, bound / L0, sum_a)
    b_c = math.floor(-c - 1e-6)
    if b_c <= TARGET:
        return None
    k = b_c - TARGET
    mm = Fraction(m)
    base = Fraction(bound, L0) * (1 + Fraction(1) / (2 * mm)) ** 2
    lhs = base ** q
    left = lhs.numerator * 2 ** (2 * TARGET) * 4 ** k
    right = 4 ** g * (2 ** k - 1) ** 2 * lhs.denominator
    s = z3.Solver()
    s.add(z3.IntVal(left) <= z3.IntVal(right))
    zr = str(s.check())
    holds = left <= right
    check(holds == (zr == 'sat'), 'python and z3 disagree on certificate')
    return dict(commit_log2=round(c, 3), commit_bits_floor=b_c, holds=holds, z3=zr)


def solve_q(F14, d, g, bound, L0, layers):
    rho = bound / L0
    sum_a = 4 * layers
    cands = []
    for m in MGRID:
        q = F14.min_q(m, d, g, L0, rho, sum_a)
        if q is None:
            continue
        cands.append((q, F14.total_log2(m, d, q, g, L0, rho, sum_a), m))
    if not cands:
        return None
    cands.sort()
    found = None
    for q, _tot, m in cands:
        if found and q >= found['q']:
            break
        for extra in range(4):
            if found and q + extra >= found['q']:
                break
            cert = certify(F14, d, q + extra, g, m, bound, L0, sum_a)
            if cert and cert['holds']:
                found = dict(q_float_min=q, q=q + extra, m=m,
                             total_log2=round(F14.total_log2(m, d, q + extra, g, L0, rho, sum_a), 3),
                             certificate=cert)
                break
    check(found is not None, f'no exact certificate (d={d}, g={g}, bound={bound}, L0={L0})')
    return found


def fixed_point(F14, d, g, blowup):
    masks = CURRENT_MASKS
    trail = []
    for _ in range(40):
        sizes, length, bound, count_q, ok = gplan(N, masks, blowup)
        if not ok:
            return dict(feasible=False, reason='terminal degree exceeds last layer', trail=trail)
        sol = solve_q(F14, d, g, bound, sizes[0], len(sizes))
        if sol is None:
            return dict(feasible=False, reason='Johnson commit term alone exceeds 2^-224',
                        bound=bound, layer0=sizes[0], trail=trail)
        need = RANK[d] * sol['q']
        trail.append(dict(masks=masks, bound=bound, q=sol['q'], rank_needed=need))
        if need <= masks:
            check(capacity(bound) >= need, 'mask does not fit bound')
            check(gplan(N, need, blowup)[2] <= bound, 'final mask raises bound')
            depth = sum(int(math.log2(s)) for s in sizes)
            est = int(F14.ext_upper_est(sol['q'], d) * depth / BASE_DEPTH)
            return dict(feasible=True, masks=need, bound=bound, layer0=sizes[0], layers=len(sizes),
                        rate=str(Fraction(bound, sizes[0])), rate_float=round(bound / sizes[0], 5),
                        mask_capacity_at_bound=capacity(bound), q=sol['q'], m=sol['m'],
                        total_log2=sol['total_log2'], certificate=sol['certificate'],
                        est_wire_bytes_depth_scaled=est,
                        est_headroom_wu=STD_LIMIT_WU - SPEND_OVERHEAD_WU - est, iterations=trail)
        masks = need
    return dict(feasible=False, reason='no convergence in 40 iterations', trail=trail)


def main():
    R = load('sit_bip_0501_r7_4_virtual_quotient_wire', R74_PATH)
    F14 = load('sit_bip_0501_sr1_f14_johnson_commit_term_audit', F14_PATH)
    check(F14.P == R.P == 2013265921, 'field mismatch')
    check(F14.TARGET == TARGET, 'target mismatch')
    for masks in (0, 1, 1024, 2047, 2048, 2049, 4096, 6716, 7138, 7866, 9245):
        mine = gplan(N, masks, 8)
        ref = R.plan(N, masks)
        check(mine[0] == ref[0] and mine[1] == ref[1] and mine[2] == ref[2] and mine[3] == ref[4],
              f'generalised plan differs from R7.4 plan at M={masks}')
    check(gplan(N, CURRENT_MASKS, 8)[2] == CURRENT_BOUND, 'current bound changed')
    check(capacity(CURRENT_BOUND) == 2048, 'capacity at 36864')
    check(gplan(N, 2049, 8)[2] == 40960 and gplan(N, 4096, 8)[2] == 40960, 'successor bound')
    with open(T1256_PATH) as fh:
        src1256 = fh.read()
    check('{9: 43, 10: 46}' in src1256 and 'DIMENSION = 36864' in src1256 and 'cap = DIMENSION - TRACE' in src1256,
          'Turn 1256 provenance changed')
    with open(F14_PATH) as fh:
        src14 = fh.read()
    check('MASKS >= 4 * q' in src14, 'F14 hiding flag text changed')

    z = {}
    M = z3.Int('M')

    def fits(bound):
        return [N + 2 * M - 1 <= bound, N + M <= bound, M >= 0]

    zcheck('bound36864_admits_2048', z3.sat, M == 2048, *fits(CURRENT_BOUND), results=z)
    zcheck('bound36864_admits_2049', z3.unsat, M >= 2049, *fits(CURRENT_BOUND), results=z)
    zcheck('t1256_ceiling_4096_under_r74_quotient', z3.unsat, M == 4096, *fits(CURRENT_BOUND), results=z)
    current = {}
    for d, q in T1246_Q.items():
        need = RANK[d] * q
        zcheck(f'd{d}_q{q}_hidden_at_36864', z3.unsat, M >= need, *fits(CURRENT_BOUND), results=z)
        zcheck(f'd{d}_q{q}_hidden_under_t1256_model', z3.unsat, M >= need, N + M <= CURRENT_BOUND, results=z)
        current[str(d)] = dict(queries=q, rank_per_group=RANK[d], masks_needed=need,
                               masks_available=capacity(CURRENT_BOUND),
                               max_hidden_groups=capacity(CURRENT_BOUND) // RANK[d],
                               t1256_model_max_groups=(CURRENT_BOUND - N) // RANK[d],
                               f14_flag_rank_assumed=4)

    fps = {}
    for blowup in (8, 16):
        for d in (9, 10):
            for g in (0, 20):
                fp = fixed_point(F14, d, g, blowup)
                if fp['feasible']:
                    zcheck(f'fp_b{blowup}_d{d}_g{g}_fits', z3.sat, M == fp['masks'],
                           M >= RANK[d] * fp['q'], *fits(fp['bound']), results=z)
                fps[f'blowup{blowup}_d{d}_g{g}'] = fp
    key = 'blowup8_d10_g20'
    check(fps[key]['feasible'], 'expected the degree-10 blowup-8 g20 profile to close')
    feasible = {k: v for k, v in fps.items() if v['feasible']}
    best_key = min(feasible, key=lambda k: feasible[k]['est_wire_bytes_depth_scaled'])

    out = dict(
        target='SIT-BIP-0501 R7.4/R7.5 mask, rate and query profile; corrects Turn 1256 capacity and F14 hiding flag',
        current_geometry=dict(n=N, masks=CURRENT_MASKS, bound=CURRENT_BOUND, layer0=262144,
                              mask_capacity=capacity(CURRENT_BOUND), t1256_assumed_capacity=CURRENT_BOUND - N),
        current_profiles=current, fixed_points=fps, recommended=best_key, z3=z,
        bound_reference='F14 ethSTARK v1.2 Thm 2 form (BCIKS20), m >= 3, imported unchanged',
        scope='Booleanity component; trace-mask rank from Turn 1253 disjoint groups; distinct-group worst case; Q openings, Merkle terms, HMAC relation and SR1-F8 weight excluded; wire figures are depth-scaled estimates, not measured proofs.')
    print(json.dumps(out, indent=1, sort_keys=True))
    k = fps[key]
    b = fps[best_key]
    print('PASS: bound 36864 admits M<=2048 (T1256 assumed 4096); T1246 needs %d (d9) / %d (d10); '
          'd10 b8 g20 fixed point rate %s q=%d M=%d; cheapest %s q=%d M=%d est %d B'
          % (current['9']['masks_needed'], current['10']['masks_needed'], k['rate'], k['q'], k['masks'],
             best_key, b['q'], b['masks'], b['est_wire_bytes_depth_scaled']))


if __name__ == '__main__':
    main()
