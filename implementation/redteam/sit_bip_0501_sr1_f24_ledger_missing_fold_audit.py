#!/usr/bin/env python3
'''Red-Team SR1-F24: the R7.13 byte ledger skips the first FRI fold.

Target: SIT-BIP-0501 R7.13 (Turn 1316): R7.13d n_min and the R7.13a/b descriptor.

R7.13 folds a degree-bound D = 49,152 oracle on L0 = 2^19 points by radix 4
down to TERMINAL = 3 coefficients. That takes 7 folds (49,152 / 4^7 = 3), so 7
oracles feed a fold: sizes 2^19, 2^17, ..., 2^7. The ledger commits only 6
(2^17 .. 2^7). The 2^19 oracle is neither committed nor opened at its coset
siblings: the ledger pays one 64 B trace row per query. A radix-4 fold at
y = x^4 needs the oracle at all four points x*w^k (toy below: two polynomials
agree at x yet fold to different values). Two honest repairs exist:
  A  commit the 2^19 DEEP oracle: one more coset tree (3 E-values + path/query);
  C  keep it virtual: open 4 trace rows per query per statement.
Under A the corrected n_min exceeds R7.13's 8 (and its MC 9). Under C the
per-statement row bytes alone reach 4*64*E[distinct] > 30,720 B, so no batch
of n <= 64 fits except with negligible probability.
Also checked: (i) the R7.13 schema gate closes SR1-F19/F20 (replayed, no
failures); (ii) the descriptor has no LDE-offset key, so SR1-F23's coset shift
is not bound by the descriptor hash; (iii) statements up to 64 conform, but F23
found n >= 22 exceeds the 400,000 WU standard limit.
'''
import importlib.util
import json
import math
import os
import random
import sys
import time

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
R713_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_13_strict_descriptor_batch_ledger.py')
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R713 = load('sit_r713_for_f24', R713_PATH)
L0, Q, ROW, HASH = R713.L0, R713.Q, R713.ROW_MIN, R713.HASH
BUDGET, NMAX, EVAL, FOLD = R713.BUDGET, R713.NMAX, R713.EVAL, R713.FOLD
FRI_SIZES, TERMINAL = list(R713.FRI_SIZES), R713.TERMINAL
D = R713.R711.D
T1310_SHARED = {2: 228648, 3: 229576, 4: 228952, 8: 228160, 16: 228304}
F23_N_MIN_MEASURED, F23_N_MAX_STANDARD = 10, 21
P_BB = 2013265921
MC_DRAWS = 2000


def fold_census():
    term_dom = FRI_SIZES[-1] // FOLD
    folds = 0
    cur = L0
    while cur > term_dom:
        cur //= FOLD
        folds += 1
    fed = [L0 // FOLD ** i for i in range(folds)]
    uncommitted = [sz for sz in fed if sz not in FRI_SIZES]
    need(cur == term_dom, 'L0 is not a power-of-FOLD multiple of the terminal domain')
    need(D % FOLD ** folds == 0 and D // FOLD ** folds == TERMINAL, 'fold count does not reach TERMINAL')
    need(folds == len(FRI_SIZES) + 1, 'ledger commits %d of %d folded oracles' % (len(FRI_SIZES), folds))
    need(uncommitted == [L0], 'uncommitted folded oracles %s' % uncommitted)
    return dict(L0=L0, degree_bound=D, fold=FOLD, folds=folds, oracles_fed_to_folds=fed,
                ledger_committed=FRI_SIZES, uncommitted=uncommitted, terminal_coeffs=TERMINAL)


def toy_fold(trials=64, deg=64):
    p = P_BB
    w = pow(31, (p - 1) // 4, p)
    need(pow(w, 2, p) != 1 and pow(w, 4, p) == 1, 'w is not a primitive 4th root')
    inv4 = pow(4, p - 2, p)
    rng = random.Random(2424)

    def ev(c, x):
        acc = 0
        for a in reversed(c):
            acc = (acc * x + a) % p
        return acc

    def fold_coeffs(c, alpha, y):
        out = 0
        for j in range(FOLD):
            out = (out + pow(alpha, j, p) * ev(c[j::FOLD], y)) % p
        return out

    def fold_coset(vals, x, alpha):
        out = 0
        for j in range(FOLD):
            fj = 0
            for k in range(FOLD):
                xk = x * pow(w, k, p) % p
                fj = (fj + vals[k] * pow(xk, (p - 1 - j) % (p - 1), p)) % p
            out = (out + pow(alpha, j, p) * fj * inv4) % p
        return out

    agree = differ = same_at_x = sib_changed = 0
    for _ in range(trials):
        c = [rng.randrange(p) for _ in range(deg)]
        x = rng.randrange(1, p)
        alpha = rng.randrange(p)
        y = pow(x, FOLD, p)
        pts = [x * pow(w, k, p) % p for k in range(FOLD)]
        a = fold_coeffs(c, alpha, y)
        agree += a == fold_coset([ev(c, t) for t in pts], x, alpha)
        g = list(c)
        g[0] = (g[0] - x) % p
        g[1] = (g[1] + 1) % p
        same_at_x += ev(g, x) == ev(c, x)
        sib_changed += sum(ev(g, t) != ev(c, t) for t in pts[1:])
        differ += fold_coeffs(g, alpha, y) != a
    need(agree == trials, 'coset fold formula disagrees with coefficient fold')
    need(same_at_x == trials and differ == trials, 'toy: value at x alone determined the fold')
    return dict(field='BabyBear', trials=trials, coset_formula_agrees=agree, same_value_at_x=same_at_x,
                sibling_values_changed=sib_changed, folded_value_differs=differ)


def mc_layer0(draws=MC_DRAWS, seed=2424):
    rng = random.Random(seed)
    m = L0 // FOLD
    depth = m.bit_length() - 1
    sibs, dist = [], []
    for _ in range(draws):
        pos = rng.sample(range(L0), Q)
        idx = {x % m for x in pos}
        dist.append(len(idx))
        sibs.append(R713.count_tree(idx, depth))
    return sibs, dist


def analysis():
    exp = R713.ledger(Q)
    shared = exp['shared']
    shared_int = int(math.ceil(shared))
    n_r713 = R713.n_min_for(shared_int)
    mc713 = R713.monte_carlo(exp)
    n_r713_mc = R713.n_min_for(mc713['shared_max'])
    d0, sb0 = R713.exp_tree(Q, L0 // FOLD)
    sibs, dist = mc_layer0()
    ms, md = sum(sibs) / len(sibs), sum(dist) / len(dist)
    need(abs(ms - sb0) <= max(0.03 * sb0, 2.0), 'layer-0 siblings MC %.1f vs exact %.1f' % (ms, sb0))
    need(abs(md - d0) <= 0.5, 'layer-0 distinct MC %.2f vs exact %.2f' % (md, d0))

    layer0 = EVAL * (FOLD - 1) * d0 + HASH * sb0
    shared_a = shared + layer0 + HASH
    shared_a_int = int(math.ceil(shared_a))
    n_a = R713.n_min_for(shared_a_int)
    need(n_a is not None and n_r713 is not None and n_r713_mc is not None, 'n_min not found')
    need(n_a is not None and n_a > max(n_r713, n_r713_mc), 'repair A does not raise n_min')
    ns = sorted({n_r713, n_r713_mc, F23_N_MIN_MEASURED, n_a})
    per_a = {n: round(Q * ROW + shared_a / n, 1) for n in ns}
    for n in (n_r713, n_r713_mc):
        need(per_a[n] > BUDGET, 'R7.13 n=%d fits after repair A' % n)

    shared_c = shared - exp['trace_auth'] + HASH * sb0
    shared_c_int = int(math.ceil(shared_c))
    per_stmt_c = FOLD * ROW * d0
    need(per_stmt_c > BUDGET, 'virtual layer-0 rows fit the budget')
    d_max = -1
    for d in range(Q + 1):
        if any(n * (BUDGET - FOLD * ROW * d) >= shared_c_int for n in range(1, NMAX + 1)):
            d_max = d
    k = Q - d_max
    p_hit = 3.0 * (Q - 1) / (L0 - Q + 1)
    log2_c = (math.lgamma(Q + 1) - math.lgamma(k + 1) - math.lgamma(Q - k + 1)) / math.log(2)
    log2_p = log2_c + k * math.log2(p_hit)
    need(0 <= d_max < Q and log2_p <= -40, 'virtual route fit probability not negligible (log2 %.1f)' % log2_p)
    mc_fit_c = sum(1 for x in dist if x <= d_max)
    need(mc_fit_c == 0, 'MC virtual fit observed')

    t1310_min = min(T1310_SHARED.values())
    n_t1310 = R713.n_min_for(t1310_min)
    return dict(
        r713=dict(shared=round(shared, 1), trace_auth=round(exp['trace_auth'], 1), fri_bytes=round(exp['fri_bytes'], 1),
                  single=round(exp['single'], 1), n_min=n_r713, n_min_mc_max=n_r713_mc,
                  mc_shared_max=mc713['shared_max']),
        layer0=dict(size=L0, leaves=L0 // FOLD, distinct_expected=round(d0, 3), siblings_expected=round(sb0, 2),
                    mc_draws=MC_DRAWS, mc_siblings_mean=round(ms, 2), mc_distinct_mean=round(md, 3),
                    mc_distinct_min=min(dist), bytes=round(layer0, 1)),
        repair_A_committed=dict(shared=round(shared_a, 1), n_min=n_a, per_recovery=per_a),
        repair_C_virtual=dict(shared=round(shared_c, 1), per_statement_rows_expected=round(per_stmt_c, 1),
                              d_max_any_n_le_nmax=d_max, coset_collisions_needed=k,
                              log2_P_fit_upper=round(log2_p, 1), mc_fits=mc_fit_c),
        t1310=dict(shared_min=t1310_min, n_min=n_t1310, f23_reported_n_min=F23_N_MIN_MEASURED),
        ints=dict(shared_a_int=shared_a_int, shared_c_int=shared_c_int, d0_floor=int(math.floor(d0))))


def descriptor_gaps():
    keys = sorted(R713.KEYS)
    shift_like = [k for k in keys if any(s in k for s in ('shift', 'coset', 'lde'))]
    need(not shift_like, 'descriptor already carries %s' % shift_like)
    d = R713.with_()
    d['lde_offset'] = R713.R711.GEN
    extra = R713.conforms(d)
    need(extra == 'schema', 'lde_offset key verdict %s' % extra)
    probe = {n: R713.conforms(R713.with_(statements=n)) for n in
             (F23_N_MAX_STANDARD, F23_N_MAX_STANDARD + 1, NMAX, NMAX + 1)}
    need(probe[F23_N_MAX_STANDARD + 1] == 'ok' and probe[NMAX] == 'ok' and probe[NMAX + 1] == 'statements',
         'statements probe %s' % probe)
    nonstd = [n for n in range(F23_N_MAX_STANDARD + 1, NMAX + 1)
              if R713.conforms(R713.with_(statements=n)) == 'ok']
    return dict(keys=keys, lde_offset_key_verdict=extra, gen_constant_outside_descriptor=R713.R711.GEN,
                statements_probe=probe, nonstandard_statement_counts_admitted=len(nonstd),
                nonstandard_range=[nonstd[0], nonstd[-1]] if nonstd else None)


def z3_facts(a):
    out = {}

    def zc(label, expected, *conds):
        s = z3.Solver()
        s.add(*conds)
        r = s.check()
        need(r == expected, 'z3 %s: %s' % (label, r))
        out[label] = str(r)
    n, d = z3.Ints('n d')
    room = BUDGET - Q * ROW
    sa = a['ints']['shared_a_int']
    sc = a['ints']['shared_c_int']
    na = a['repair_A_committed']['n_min']
    zc('r713_nmin_mc_fits_after_A', z3.unsat, n == a['r713']['n_min_mc_max'], n * room >= sa)
    zc('repair_A_nmin_fits', z3.sat, n == na, n * room >= sa)
    zc('repair_A_nmin_minus1_fits', z3.unsat, n == na - 1, n * room >= sa)
    dm = a['repair_C_virtual']['d_max_any_n_le_nmax']
    zc('virtual_beyond_dmax_fits', z3.unsat, n >= 1, n <= NMAX, d >= dm + 1, d <= Q,
       n * BUDGET >= n * FOLD * ROW * d + sc)
    zc('virtual_dmax_fits', z3.sat, n >= 1, n <= NMAX, d == dm, n * BUDGET >= n * FOLD * ROW * d + sc)
    zc('virtual_expected_distinct_any_n', z3.unsat, n >= 1, d == a['ints']['d0_floor'],
       n * BUDGET >= n * FOLD * ROW * d + 1)
    return out


def main():
    t0 = time.time()
    census = fold_census()
    toy = toy_fold()
    schema = R713.schema_tests()
    a = analysis()
    need(not R713.FAILS, 'R7.13 internal checks failed: %s' % R713.FAILS)
    desc = descriptor_gaps()
    z = z3_facts(a)
    out = dict(finding='SR1-F24', target='SIT-BIP-0501 R7.13 (Turn 1316) ledger, R7.13d n_min, descriptor',
               fold_census=census, toy_fold=toy, ledger=a, descriptor=desc, z3=z,
               closed=dict(sr1_f19='CLOSED by R7.13a strict gate (replayed %d attacks)' % len(schema['f19_f20_attacks']),
                           sr1_f20='CLOSED (sweep %d descriptors, %d accepted encoding)'
                           % (schema['sweep']['descriptors'], schema['malleability']['accepted_distinct_encodings'])),
               open=dict(sr1_f24='ledger omits the 2^19 folded oracle; R7.13d n_min unsound',
                         sr1_f23_shift='no LDE-offset key; coset shift unbound by descriptor hash',
                         sr1_f23_window='statements 22..64 conform but exceed 400,000 WU standard limit'),
               fixes=['count every folded oracle: add the 2^19 layer (committed) or 4 coset rows/query (virtual)',
                      'derive n_min from the corrected ledger AND a measured full wire; take the max',
                      'add lde_offset (integer, not in the trace subgroup H) to the strict descriptor',
                      'cap statements at the standard n_max or add explicit consensus-only policy text'],
               z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: SR1-F24 ledger commits %d of %d folded oracles; committed-L0 repair n_min=%d (R7.13 %d, MC %d; T1310 %d); '
          'virtual-L0 rows %.0f B > %d B per statement, any n<=%d needs distinct<=%d (log2 P<=%.1f); '
          'F19/F20 closed; no LDE-offset key; %d non-standard statement counts conform'
          % (len(FRI_SIZES), census['folds'], a['repair_A_committed']['n_min'], a['r713']['n_min'],
             a['r713']['n_min_mc_max'], a['t1310']['n_min'], a['repair_C_virtual']['per_statement_rows_expected'],
             BUDGET, NMAX, a['repair_C_virtual']['d_max_any_n_le_nmax'], a['repair_C_virtual']['log2_P_fit_upper'],
             desc['nonstandard_statement_counts_admitted']))


if __name__ == '__main__':
    main()
