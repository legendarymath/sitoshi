#!/usr/bin/env python3
'''SIT-BIP-0501 R7.12: DEEP ledger for every SR-1 masked oracle, AIR degree budget, v0.8 freeze.

Closes the R7.11d open item (quotient and FRI-mask budgets under a DEEP variant
were not certified) and freezes the SR-1 mask/OOD rule for v0.8 under standing
directive 9. R7.7 through R7.12 are six consecutive Architect revisions of this rule.

R7.12a (normative) Ledger. Only the trace oracle T' carries masks that absorb
       openings (R7.11b: h >= |S|(4q + 10k)). Every other value the verifier
       sees must be an F_p-linear function of T' openings already counted by
       R7.11b. Acceptance test: adding those rows leaves the exact rank of the
       view unchanged.
R7.12b (normative) Quotient. Q = C(T')/Z_div is one unsplit oracle
       (quotient_chunks = 1). Q(x) is a function of T'(x), T'(g x); Q(z) is a
       function of T'(z), T'(g z). It adds 0 mask dimensions. A split quotient
       is rejected ('quotient_split'): for nonlinear C its chunk values are not
       functions of the trace openings, and that leak is not measured here.
R7.12c (normative) DEEP. Each DEEP value (f(x) - f(g^s z))/(x - g^s z) at a
       layer-0 point is F_p-linear in f(x) and the 10 coordinates of f(g^s z).
       It adds 0 dimensions.
R7.12d (normative) FRI mask M (R7.9). M is opened only along FRI query paths
       and never at an OOD point ('mask_ood'). The R7.9b lemma holds for any
       linear map, so it covers the DEEP batch unchanged.
R7.12e (normative, AIR manifest) Degree budget. Every constraint class with
       degree d and public selector degree s must satisfy
       s + d(N + h - 1) - (N - e) <= D - 1, where e counts rows excluded from
       the divisor. At h = 8,192: degree-2 constraints must be selector-free
       with e <= 1 (headroom 1); degree 3 never fits; degree-1 constraints may
       carry any public selector of degree < N. The R7.11 fact
       h8192_fits_D49152 is exactly the d = 2, e = 0 case.
R7.12f Freeze for v0.8: field E (degree 10), R7.8 profile (blowup 16, q = 121,
       D = 49,152, 20 grind bits), S = {0, 1}, natural leaf order, 8,192
       carried trace masks, gate |S|(4q + 10k), unsplit quotient, E-valued M
       with no OOD opening. Reopening requires a failing exact-rank or degree
       witness. Next SR-1 work: the AIR manifest under R7.12e. An AIR that
       needs more excluded rows may lower carried h toward the gate; that is a
       profile change with a new descriptor hash.

Checks: (1) exact BabyBear ranks on a scaled two-column copy-constraint AIR
with masks, an unsplit quotient, E-valued OOD points and DEEP rows; (2) the
quotient identity Z(x)Q(x) = A'(gx) - B'(x) at a base point and an E point;
(3) production ledger; (4) Z3 degree facts; (5) conformance controls and a
regression against the R7.11 conforms().
Scope: linear-constraint toy for the rank test; the degree budget is exact
arithmetic. The split-quotient leak under a nonlinear AIR, proof bytes and the
SHA-512 AIR itself are not measured.
'''
import hashlib
import importlib.util
import json
import os
import random
import sys
import time

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
R711_PATH = os.path.join(HERE, 'sit_bip_0501_r7_11_extension_weighted_ood_gate.py')


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R711 = load('sit_r711_for_r712', R711_PATH)
P, GEN, EDEG = R711.P, R711.GEN, R711.EDEG
N, Q, HMAX, D = R711.N, R711.Q, R711.HMAX, R711.D
NORMATIVE_S = R711.NORMATIVE_S
TOY_N, TOY_BLOW, TOY_Q, TOY_S = 16, 16, [5, 37], [0, 1]
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


ONE = R711.e_one()
ZERO = [0] * EDEG
emul = R711.e_mul


def eadd(a, b):
    return [(x + y) % P for x, y in zip(a, b)]


def esub(a, b):
    return [(x - y) % P for x, y in zip(a, b)]


def escal(c, a):
    return [c * x % P for x in a]


def ebase(x):
    return [x % P] + [0] * (EDEG - 1)


def einv(a):
    return R711.e_pow(a, P ** EDEG - 2)


# ---- (1) scaled two-column copy-constraint AIR ----
# Columns A, B with B(x) = A(g x). Masked: A' = A + Z*RA, B' = B + Z*RB.
# Constraint C = A'(g x) - B'(x) = Z(x) (RA(g x) - RB(x)), so Q = RA(g x) - RB(x).
# Unknown vector: [A_0..A_{n-1}, RA_0..RA_{h-1}, RB_0..RB_{h-1}].
def toy_geom():
    n0 = TOY_N * TOY_BLOW
    w = pow(GEN, (P - 1) // n0, P)
    g = pow(w, TOY_BLOW, P)
    need(pow(g, TOY_N, P) == 1 and pow(g, TOY_N // 2, P) != 1, 'toy trace generator order')
    return n0, w, g


def erow(kind, x, n, h, g):
    width = max(n, h)
    pw = [ONE]
    for _ in range(width):
        pw.append(emul(pw[-1], x))
    Z = esub(pw[n], ONE)
    need(any(Z), 'Z vanishes at an opened point')
    A, RA, RB = [ZERO] * n, [ZERO] * h, [ZERO] * h
    if kind == 'A':
        A = [pw[i] for i in range(n)]
        RA = [emul(Z, pw[j]) for j in range(h)]
    elif kind == 'B':
        A = [escal(pow(g, i, P), pw[i]) for i in range(n)]
        RB = [emul(Z, pw[j]) for j in range(h)]
    elif kind == 'Q':
        gx = escal(g, x)
        pg = [ONE]
        for _ in range(h - 1):
            pg.append(emul(pg[-1], gx))
        RA = pg
        RB = [esub(ZERO, pw[j]) for j in range(h)]
    else:
        raise ValueError(kind)
    return A + RA + RB


def coords(row, dims):
    if dims == 1:
        need(all(not any(e[1:]) for e in row), 'base opening has extension coordinates')
    return [[e[c] for e in row] for c in range(dims)]


def deep_row(rx, rz, inv):
    return [emul(esub(a, b), inv) for a, b in zip(rx, rz)]


def toy_rows(h, k):
    n0, w, g = toy_geom()
    n = TOY_N
    pts = sorted(R711.opened(TOY_Q, TOY_S, n0, TOY_BLOW))
    x0 = sorted(R711.opened(TOY_Q, [0], n0, TOY_BLOW))
    cache = {}

    def R(kind, x):
        key = (kind, tuple(x))
        if key not in cache:
            cache[key] = erow(kind, x, n, h, g)
        return cache[key]

    base, derived, ood = [], [], []
    for i in pts:
        xe = ebase(GEN * pow(w, i, P))
        for kind in ('A', 'B'):
            base += coords(R(kind, xe), 1)
    for j in range(k):
        z = R711.e_rand(b'SR1 R7.12 toy OOD' + j.to_bytes(4, 'little'))
        for s in TOY_S:
            zs = escal(pow(g, s, P), z)
            for kind in ('A', 'B'):
                base += coords(R(kind, zs), EDEG)
            ood.append((s, z, zs))
        derived += coords(R('Q', z), EDEG)
    for i in x0:
        xe = ebase(GEN * pow(w, i, P))
        derived += coords(R('Q', xe), 1)
        for s, z, zs in ood:
            diff = esub(xe, zs)
            inv = einv(diff)
            need(emul(inv, diff) == ONE, 'E inverse failed')
            for kind in ('A', 'B'):
                derived += coords(deep_row(R(kind, xe), R(kind, zs), inv), EDEG)
            if s == 0:
                derived += coords(deep_row(R('Q', xe), R('Q', z), inv), EDEG)
    return base, derived, len(pts), len(x0)


def view_rank(rows, n):
    full = R711.rank_mod(rows)
    masked = R711.rank_mod([r[n:] for r in rows])
    return full, masked, full - masked


def toy():
    out = {}
    for label, h, k, want_zero in (('k1_h36_at_gate', 36, 1, True),
                                   ('k1_h35_one_short', 35, 1, False),
                                   ('k0_h16_at_gate', 16, 0, True)):
        base, derived, npts, nx0 = toy_rows(h, k)
        fb, mb, lb = view_rank(base, TOY_N)
        fa, ma, la = view_rank(base + derived, TOY_N)
        gate = R711.h_min(len(TOY_S), len(TOY_Q), k)
        X = npts + EDEG * len(TOY_S) * k
        need(X == gate, '%s: per-column opened dims %d != R7.11 gate %d' % (label, X, gate))
        need(fa == fb, '%s: quotient/DEEP rows raise rank %d -> %d' % (label, fb, fa))
        need(la == lb, '%s: quotient/DEEP rows change leak %d -> %d' % (label, lb, la))
        need((lb == 0) == want_zero, '%s: leak %d, want_zero=%s' % (label, lb, want_zero))
        out[label] = dict(h=h, ood_points=k, r711_gate=gate, layer0_points=nx0,
                          trace_rows=len(base), quotient_and_deep_rows=len(derived),
                          rank_trace_only=fb, rank_with_quotient_deep=fa,
                          leak_trace_only=lb, leak_with_quotient_deep=la)
    return out


# ---- (2) quotient identity ----
def quotient_identity():
    n0, w, g = toy_geom()
    n, h = TOY_N, 36
    rng = random.Random(1212)
    u = [rng.randrange(P) for _ in range(n + 2 * h)]

    def ev(row):
        acc = ZERO
        for e, c in zip(row, u):
            acc = eadd(acc, escal(c, e))
        return acc

    res = {}
    for label, x in (('base', ebase(GEN * pow(w, 5, P))), ('E', R711.e_rand(b'SR1 R7.12 identity'))):
        lhs = esub(ev(erow('A', escal(g, x), n, h, g)), ev(erow('B', x, n, h, g)))
        Z = esub(R711.e_pow(x, n), ONE)
        rhs = emul(Z, ev(erow('Q', x, n, h, g)))
        ok = need(lhs == rhs, 'quotient identity fails at %s point' % label)
        res[label] = 'ok' if ok else 'FAIL'
    return res


# ---- (3) production ledger and degree budget ----
def deg_q(d, sel, h, e):
    return sel + d * (N + h - 1) - (N - e)


def ledger():
    nS = len(NORMATIVE_S)
    g0, g1 = R711.h_min(nS, Q, 0), R711.h_min(nS, Q, 1)
    need((g0, g1) == (968, 988), 'trace gates changed: %s' % ((g0, g1),))
    hr = D - 1 - deg_q(2, 0, HMAX, 0)
    need(hr == 1, 'degree-2 headroom at h=8192 is %d, expected 1' % hr)
    d3 = deg_q(3, 0, 0, 0)
    need(d3 > D - 1, 'degree-3 quotient unexpectedly fits')
    return dict(trace=dict(gate_k0=g0, gate_k1=g1, carried=HMAX),
                quotient=dict(chunks=1, extra_mask_dims=0),
                deep_rows=dict(extra_mask_dims=0),
                fri_mask=dict(field_degree=EDEG, ood_open=False, extra_mask_dims=0),
                degree_bound=D, degree2_quotient_degree_at_8192=deg_q(2, 0, HMAX, 0),
                degree2_headroom_at_8192=hr, max_divisor_exclusions_at_8192=hr,
                degree2_headroom_at_h988=D - 1 - deg_q(2, 0, 988, 0),
                degree3_quotient_degree_at_h0=d3)


# ---- (4) Z3 ----
def z3_facts():
    out = {}

    def zc(label, expected, *conds):
        s = z3.Solver()
        s.add(*conds)
        r = s.check()
        need(r == expected, '%s: %s' % (label, r))
        out[label] = str(r)

    d, s, h, e = z3.Ints('d s h e')
    fits = s + d * (N + h - 1) - (N - e) <= D - 1
    zc('deg2_h8192_e0_fits', z3.sat, d == 2, s == 0, h == HMAX, e == 0, fits)
    zc('deg2_h8192_e1_fits', z3.sat, d == 2, s == 0, h == HMAX, e == 1, fits)
    zc('deg2_h8192_e2_fits', z3.unsat, d == 2, s == 0, h == HMAX, e == 2, fits)
    zc('deg2_h8193_e0_fits', z3.unsat, d == 2, s == 0, h == HMAX + 1, e == 0, fits)
    zc('deg3_any_h_fits', z3.unsat, d == 3, s == 0, e == 0, h >= 0, fits)
    zc('deg2_period2_selector_h_ge_968_fits', z3.unsat, d == 2, s == N // 2, e == 0, h >= 968, fits)
    zc('deg2_selector1_e0_h8192_fits', z3.sat, d == 2, s == 1, h == HMAX, e == 0, fits)
    zc('deg2_selector1_e1_h8192_fits', z3.unsat, d == 2, s == 1, h == HMAX, e == 1, fits)
    zc('deg1_selector_N_minus_1_h8192_fits', z3.sat, d == 1, s == N - 1, h == HMAX, e == 0, fits)
    zc('deg2_e2_h4096_fits', z3.sat, d == 2, s == 0, h == 4096, e == 2, fits)
    zc('r711_fact_equals_deg2_e0_case', z3.unsat, h >= 0,
       z3.Not((N + 2 * h - 1 <= D) == (2 * (N + h - 1) - N <= D - 1)))
    return out


# ---- (5) conformance ----
REF = dict(R711.REF)
REF.update(quotient_chunks=1, mask_ood_open=False, max_constraint_degree=2,
           nonlinear_selector_degree=0, linear_selector_degree=N - 1, divisor_exclusions=0)


def degree_ok(d):
    h, e = d['trace_masks'], d['divisor_exclusions']
    classes = [(1, d['linear_selector_degree'])]
    if d['max_constraint_degree'] >= 2:
        classes.append((d['max_constraint_degree'], d['nonlinear_selector_degree']))
    return all(deg_q(dc, sc, h, e) <= D - 1 for dc, sc in classes)


def conforms(d):
    base = R711.conforms(d)
    if base != 'ok':
        return base
    if d['quotient_chunks'] != 1:
        return 'quotient_split'
    if d['mask_ood_open']:
        return 'mask_ood'
    if d['divisor_exclusions'] < 0 or not degree_ok(d):
        return 'degree'
    return 'ok'


def descriptor_hash(d):
    canon = json.dumps(d, sort_keys=True, separators=(',', ':')).encode()
    tag = hashlib.sha256(b'SIT-BIP-0501/R7.12/air-descriptor').digest()
    return hashlib.sha256(tag + tag + canon).hexdigest()


def controls():
    res = {}
    need(conforms(REF) == 'ok', 'reference descriptor fails')
    for label, change, want in (
            ('k1_988', dict(trace_masks=988, ood_points=1), 'ok'),
            ('f17_970_k1', dict(trace_masks=970, ood_points=1), 'mask'),
            ('k1_ood_in_Fp', dict(ood_points=1, ood_field_degree=1), 'ood_field'),
            ('trace_masks_8193', dict(trace_masks=8193), 'geometry'),
            ('quotient_split_2', dict(quotient_chunks=2), 'quotient_split'),
            ('mask_opened_at_ood', dict(mask_ood_open=True), 'mask_ood'),
            ('exclusions_1', dict(divisor_exclusions=1), 'ok'),
            ('exclusions_2', dict(divisor_exclusions=2), 'degree'),
            ('exclusions_2_h4096', dict(divisor_exclusions=2, trace_masks=4096), 'ok'),
            ('degree_3', dict(max_constraint_degree=3), 'degree'),
            ('nl_selector_1_e0', dict(nonlinear_selector_degree=1), 'ok'),
            ('nl_selector_1_e1', dict(nonlinear_selector_degree=1, divisor_exclusions=1), 'degree'),
            ('nl_selector_period2', dict(nonlinear_selector_degree=N // 2), 'degree'),
            ('nl_selector_period2_h988', dict(nonlinear_selector_degree=N // 2, trace_masks=988), 'degree'),
            ('linear_only_air', dict(max_constraint_degree=1, nonlinear_selector_degree=N - 1), 'ok')):
        d = dict(REF)
        d.update(change)
        got = conforms(d)
        res[label] = got
        need(got == want, 'control %s: %s (want %s)' % (label, got, want))
    return res


def r711_regression():
    out = {}
    for label, change, want in (('quotient_split_2', dict(quotient_chunks=2), 'quotient_split'),
                                ('degree_3', dict(max_constraint_degree=3), 'degree'),
                                ('mask_opened_at_ood', dict(mask_ood_open=True), 'mask_ood')):
        d = dict(REF)
        d.update(change)
        old, new = R711.conforms(d), conforms(d)
        need(old == 'ok', 'R7.11 conforms() no longer accepts %s (got %s)' % (label, old))
        need(new == want, 'R7.12 conforms() gives %s for %s' % (new, label))
        out[label] = dict(r711=old, r712=new)
    return out


def main():
    t0 = time.time()
    out = dict(spec='SIT-BIP-0501 R7.12 DEEP masked-oracle ledger, AIR degree budget and v0.8 freeze',
               target='R7.11d open item: quotient and FRI-mask budgets under DEEP',
               rule=dict(trace_gate='h >= |S|*(4q + 10k)', quotient='unsplit, +0 dims',
                         deep='linear in T openings, +0 dims', fri_mask='E-valued, never OOD-opened, +0 dims',
                         degree_budget='s + d(N+h-1) - (N-e) <= D-1'),
               frozen_v08=dict(field_degree=EDEG, blowup=R711.BLOW, queries=Q, degree_bound=D, grind_bits=20,
                               offsets=list(NORMATIVE_S), leaf_order='natural', trace_masks=HMAX,
                               quotient_chunks=1, mask_field='E', mask_ood_open=False),
               reference_descriptor=REF, descriptor_sha256=descriptor_hash(REF),
               toy=toy(), quotient_identity=quotient_identity(), ledger=ledger(), z3=z3_facts(),
               conformance_controls=controls(), r711_regression=r711_regression(),
               z3_version=z3.get_version_string(),
               scope=('Exact ranks on a scaled linear copy-constraint AIR with E-valued OOD and DEEP rows; '
                      'degree budget is exact arithmetic. Split-quotient leak under nonlinear AIRs, proof '
                      'bytes and the SHA-512 AIR are not measured.'))
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    t = out['toy']
    print('PASS: quotient+DEEP rows leave rank and leak unchanged (k1 h36 leak %d, h35 leak %d, k0 h16 leak %d); '
          'Z(x)Q(x)=A(gx)-B(x) at base and E points; degree-2 headroom at 8192 = %d (e<=1), degree 3 never fits; '
          '%d controls ok; R7.11 accepted split quotient, degree 3 and OOD-opened mask, R7.12 rejects all three'
          % (t['k1_h36_at_gate']['leak_with_quotient_deep'], t['k1_h35_one_short']['leak_with_quotient_deep'],
             t['k0_h16_at_gate']['leak_with_quotient_deep'], out['ledger']['degree2_headroom_at_8192'],
             len(out['conformance_controls'])))


if __name__ == '__main__':
    main()
