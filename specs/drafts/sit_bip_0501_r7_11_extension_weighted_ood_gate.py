#!/usr/bin/env python3
'''SIT-BIP-0501 R7.11: extension-weighted out-of-domain gate for SR-1 trace masks.

Answers Red-Team SR1-F17 (Turn 1286). R7.10b set h >= |S|*(4q + k) and counted
each out-of-domain (OOD) point as one opening. R7.7 draws every SR-1 challenge
from E = F_p[w]/(w^10 - 11). A DEEP point must lie in E: drawn from BabyBear its
DEEP error is (N + h)/p, about 2^-15.6. T' has BabyBear coefficients, so T'(z)
for z in E is ten F_p-linear functionals of the trace, not one.

R7.11a (normative) Opening weight. A masked oracle opened at a point of a
       degree-e extension of F_p consumes e mask dimensions. Base-domain query
       points have e = 1. Every E-point has e = [E:F_p] = 10. The rule covers
       every masked oracle, not only the trace.
R7.11b (normative) Trace-mask gate: h >= |S| * (4q + e_ood * k), e_ood = 10.
       At q = 121 and S = {0, 1}: 968 for k = 0 (the normative fixed-site
       profile), 988 for k = 1 (DEEP), 1,008 for k = 2. The carried h stays
       8,192. With k = 1, up to |S| = 16 offsets fit (7,904).
R7.11c (normative) The AIR descriptor carries ood_field_degree, which must
       equal field_degree (10). A descriptor that draws OOD points from F_p is
       rejected as 'ood_field', because its DEEP term alone exceeds 2^-16.
R7.11d R7.10a (S = {0, 1}), R7.10c (natural leaf order), the R7.8 query profile
       and the 8,192 carried masks are unchanged. The normative SR-1 profile
       keeps k = 0. Quotient and FRI-mask budgets under a DEEP variant are not
       certified here.

Checks: (1) E is a field. (2) Exact BabyBear ranks on a scaled instance with
E-valued and F_p-valued OOD points, including two OOD points. (3) The four
F16/R7.10 production fixtures and 2,000 random query sets. (4) Z3 gate facts.
(5) Conformance controls, plus a regression showing that R7.10's own conforms()
accepts 970/k=1 while R7.11 rejects it.
Scope: raw trace openings and OOD evaluations only. Proof bytes are not measured.
'''
import hashlib
import importlib.util
import json
import math
import os
import random
import sys
import time

import z3

P = 2013265921
GEN = 31
ARITY = 4
EDEG = 10
ENR = 11
N, BLOW, Q, HMAX, D = 32768, 16, 121, 8192, 49152
N0 = N * BLOW
COS = N0 // ARITY
NORMATIVE_S = (0, 1)
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def rank_mod(rows):
    A = [[v % P for v in r] for r in rows]
    if not A:
        return 0
    nr, nc = len(A), len(A[0])
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], P - 2, P)
        A[r] = [v * inv % P for v in A[r]]
        for i in range(r + 1, nr):
            f = A[i][c]
            if f:
                A[i] = [(a - f * b) % P for a, b in zip(A[i], A[r])]
        r += 1
        if r == nr:
            break
    return r


def opened(q_pos, shifts, n0, row_step):
    cos = n0 // ARITY
    pts = set()
    for j in q_pos:
        for s in shifts:
            b = (j + s * row_step) % cos
            for k in range(ARITY):
                pts.add(b + k * cos)
    return pts


def h_min(n_s, q, k, e_ood=EDEG):
    return n_s * (ARITY * q + e_ood * k)


def leak_formula(x, n, h):
    return min(x, n + h) - min(x, h)


# ---- E = F_p[w]/(w^10 - 11) ----
def e_one():
    return [1] + [0] * (EDEG - 1)


def e_mul(a, b):
    r = [0] * (2 * EDEG - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] = (r[i + j] + x * y) % P
    for k in range(2 * EDEG - 2, EDEG - 1, -1):
        if r[k]:
            r[k - EDEG] = (r[k - EDEG] + r[k] * ENR) % P
    return r[:EDEG]


def e_pow(a, e):
    out, base = e_one(), list(a)
    while e:
        if e & 1:
            out = e_mul(out, base)
        base = e_mul(base, base)
        e >>= 1
    return out


def e_rand(tag):
    ctr = 0
    while True:
        d = hashlib.sha512(b'SR1 R7.11 E-point' + tag + ctr.to_bytes(4, 'little')).digest()
        z = [int.from_bytes(d[4 * i:4 * i + 4], 'little') % P for i in range(EDEG)]
        ctr += 1
        if any(z[1:]):
            return z


def fp_rand(tag, n, n0):
    ctr = 0
    while True:
        z = int.from_bytes(hashlib.sha256(b'SR1 R7.11 Fp-point' + tag + ctr.to_bytes(4, 'little')).digest()[:8], 'little') % P
        ctr += 1
        zr = z * pow(GEN, P - 2, P) % P
        if z and pow(z, n, P) != 1 and pow(zr, n0, P) != 1:
            return [z] + [0] * (EDEG - 1)


def field_check():
    non_sq = pow(ENR, (P - 1) // 2, P) != 1
    non_5th = pow(ENR, (P - 1) // 5, P) != 1
    need((P - 1) % EDEG == 0, 'p-1 not divisible by 10')
    need(non_sq and non_5th, 'w^10 - 11 reducible over F_p')
    a = e_rand(b'field-check')
    inv = e_pow(a, P ** EDEG - 2)
    need(e_mul(a, inv) == e_one(), 'E inverse via a^(p^10-2) failed')
    return dict(eleven_non_square=non_sq, eleven_non_fifth_power=non_5th, inverse_check='ok')


def deep_error():
    fp = math.log2((N + HMAX) / P)
    ext = math.log2(N + HMAX) - EDEG * math.log2(P)
    need(fp > -16, 'F_p DEEP error unexpectedly small')
    need(ext < -128, 'E DEEP error too large')
    return dict(log2_deep_term_ood_in_Fp=round(fp, 3), log2_deep_term_ood_in_E=round(ext, 2))


# ---- (2) scaled exact rank ----
def toy_case(label, n, h, blow, q_pos, shifts, k, field, want_zero):
    n0 = n * blow
    w = pow(GEN, (P - 1) // n0, P)
    need(pow(w, n0, P) == 1 and pow(w, n0 // 2, P) != 1, '%s: root order' % label)
    g = pow(w, blow, P)
    need(pow(g, n, P) == 1 and pow(g, n // 2, P) != 1, '%s: trace generator order' % label)
    width = max(n, h)
    rows = []
    base = sorted(opened(q_pos, shifts, n0, blow))
    for i in base:
        x = GEN * pow(w, i, P) % P
        zx = (pow(x, n, P) - 1) % P
        need(zx != 0, '%s: Z vanishes at base point' % label)
        pw = [pow(x, e, P) for e in range(width)]
        rows.append(pw[:n] + [zx * pw[e] % P for e in range(h)])
    dims = EDEG if field == 'E' else 1
    ood_dims = 0
    for j in range(k):
        tag = (label + ':%d' % j).encode()
        z = e_rand(tag) if field == 'E' else fp_rand(tag, n, n0)
        for s in shifts:
            gs = pow(g, s, P)
            zs = [gs * c % P for c in z]
            pw = [e_one()]
            for _ in range(1, width):
                pw.append(e_mul(pw[-1], zs))
            zn = e_mul(pw[n - 1], zs)
            Zz = [(zn[0] - 1) % P] + zn[1:]
            need(any(Zz), '%s: Z vanishes at OOD point' % label)
            zp = [e_mul(Zz, pw[e]) for e in range(h)]
            for c in range(dims):
                rows.append([pw[e][c] for e in range(n)] + [zp[e][c] for e in range(h)])
            ood_dims += dims
    X = len(base) + ood_dims
    full = rank_mod(rows)
    rm = rank_mod([r[n:] for r in rows])
    leak = full - rm
    bound = h_min(len(shifts), len(q_pos), k, dims)
    need(leak == leak_formula(X, n, h), '%s: leak %d != formula %d' % (label, leak, leak_formula(X, n, h)))
    need((leak == 0) == want_zero, '%s: leak %d, want_zero=%s' % (label, leak, want_zero))
    need(X == bound, '%s: X %d != R7.11 bound %d' % (label, X, bound))
    return dict(n=n, h=h, shifts=list(shifts), ood_points=k, ood_field=field, opened_dims=X,
                r711_bound=bound, r710b_bound=h_min(len(shifts), len(q_pos), k, 1), leak=leak)


def toy():
    qp, S = [5, 37], [0, 1]
    cases = [
        ('E_k0_h16_bound', 16, 16, 16, qp, S, 0, 'E', True),
        ('E_k1_h36_r711', 16, 36, 16, qp, S, 1, 'E', True),
        ('E_k1_h35_one_short', 16, 35, 16, qp, S, 1, 'E', False),
        ('E_k1_h18_r710b_gate', 16, 18, 16, qp, S, 1, 'E', False),
        ('Fp_k1_h18_r710_blindspot', 16, 18, 16, qp, S, 1, 'Fp', True),
        ('E_k2_h56_r711', 16, 56, 16, qp, S, 2, 'E', True),
    ]
    return {c[0]: toy_case(*c) for c in cases}


# ---- (3) production geometry ----
def fixture_pos(seed):
    return [int.from_bytes(hashlib.sha256(b'SR1-F16 fixture' + seed.to_bytes(4, 'little') + i.to_bytes(4, 'little')).digest()[:8], 'little') % COS for i in range(Q)]


def production():
    S = list(NORMATIVE_S)
    out = {}
    for seed in range(1, 5):
        xb = len(opened(fixture_pos(seed), S, N0, BLOW))
        row = dict(base_openings=xb)
        for k in (0, 1, 2):
            X = xb + EDEG * len(S) * k
            gate = h_min(len(S), Q, k)
            r = dict(opened_dims=X, r711_gate=gate, leak_at_r711_gate=leak_formula(X, N, gate),
                     r710b_gate=h_min(len(S), Q, k, 1), leak_at_r710b_gate=leak_formula(X, N, h_min(len(S), Q, k, 1)),
                     leak_at_8192=leak_formula(X, N, HMAX))
            need(r['leak_at_r711_gate'] == 0 and r['leak_at_8192'] == 0, 'seed%d k%d: leaks under R7.11' % (seed, k))
            row['k%d' % k] = r
        out['seed%d' % seed] = row
    rng = random.Random(1291)
    leaks970, leaks988 = [], []
    for _ in range(2000):
        pos = [rng.randrange(COS) for _ in range(Q)]
        X = len(opened(pos, S, N0, BLOW)) + EDEG * len(S)
        leaks970.append(leak_formula(X, N, 970))
        leaks988.append(leak_formula(X, N, 988))
    need(max(leaks988) == 0, 'random set leaks at 988')
    need(max(leaks970) == 18, 'worst random leak at 970 is %d, expected 18' % max(leaks970))
    return dict(fixtures=out, random_sets=2000, random_leaking_at_970=sum(1 for v in leaks970 if v),
                random_worst_leak_at_970=max(leaks970), random_worst_leak_at_988=max(leaks988))


# ---- (4) Z3 ----
def z3_facts():
    out = {}

    def zc(label, expected, *conds):
        s = z3.Solver()
        s.add(*conds)
        r = s.check()
        need(r == expected, '%s: %s' % (label, r))
        out[label] = str(r)

    h, nS, k, e = z3.Ints('h nS k e')
    gate = h >= nS * (ARITY * Q + e * k)
    zc('k0_min_is_968', z3.unsat, nS == 2, k == 0, e == EDEG, gate, h < 968)
    zc('k1_min_is_988', z3.unsat, nS == 2, k == 1, e == EDEG, gate, h < 988)
    zc('k2_min_is_1008', z3.unsat, nS == 2, k == 2, e == EDEG, gate, h < 1008)
    zc('r710b_970_meets_r711', z3.unsat, h == 970, nS == 2, k == 1, e == EDEG, gate)
    zc('k1_988_meets_r711', z3.sat, h == 988, nS == 2, k == 1, e == EDEG, gate)
    zc('S16_k1_fits_8192', z3.sat, h == HMAX, nS == 16, k == 1, e == EDEG, gate)
    zc('S17_k1_fits_8192', z3.unsat, h == HMAX, nS == 17, k == 1, e == EDEG, gate)
    zc('S2_k361_fits_8192', z3.sat, h == HMAX, nS == 2, k == 361, e == EDEG, gate)
    zc('S2_k362_fits_8192', z3.unsat, h == HMAX, nS == 2, k == 362, e == EDEG, gate)
    zc('h8192_fits_D49152', z3.sat, h == HMAX, N + 2 * h - 1 <= D)
    return out


# ---- (5) conformance ----
REF = dict(offsets=list(NORMATIVE_S), ood_points=0, ood_field_degree=EDEG, trace_masks=HMAX, queries=Q,
           mask_field='E', degree_bound=D, blowup=BLOW, field_degree=EDEG, grind_bits=20, leaf_order='natural')


def conforms(d):
    if set(d['offsets']) - set(NORMATIVE_S) or 0 not in d['offsets']:
        return 'offset'
    if d['leaf_order'] != 'natural':
        return 'leaf_order'
    if d['mask_field'] != 'E':
        return 'mask_field'
    if (d['queries'], d['degree_bound'], d['blowup'], d['field_degree'], d['grind_bits']) != (Q, D, BLOW, EDEG, 20):
        return 'profile'
    if d['ood_field_degree'] != d['field_degree']:
        return 'ood_field'
    if d['trace_masks'] > HMAX:
        return 'geometry'
    if d['trace_masks'] < h_min(len(set(d['offsets'])), d['queries'], d['ood_points'], d['ood_field_degree']):
        return 'mask'
    return 'ok'


def descriptor_hash(d):
    canon = json.dumps(d, sort_keys=True, separators=(',', ':')).encode()
    tag = hashlib.sha256(b'SIT-BIP-0501/R7.11/air-descriptor').digest()
    return hashlib.sha256(tag + tag + canon).hexdigest()


def controls():
    res = {}
    need(conforms(REF) == 'ok', 'reference descriptor fails')
    for label, change, want in (
            ('k0_968', dict(trace_masks=968), 'ok'),
            ('k0_967', dict(trace_masks=967), 'mask'),
            ('f17_k1_970', dict(trace_masks=970, ood_points=1), 'mask'),
            ('k1_987', dict(trace_masks=987, ood_points=1), 'mask'),
            ('k1_988', dict(trace_masks=988, ood_points=1), 'ok'),
            ('k2_1007', dict(trace_masks=1007, ood_points=2), 'mask'),
            ('k2_1008', dict(trace_masks=1008, ood_points=2), 'ok'),
            ('k1_ood_in_Fp', dict(ood_points=1, ood_field_degree=1), 'ood_field'),
            ('k0_ood_degree_mismatch', dict(ood_field_degree=5), 'ood_field'),
            ('f16_contiguous_17', dict(offsets=list(range(17))), 'offset'),
            ('t1280_offsets_0_1_9_14_16', dict(offsets=[0, 1, 9, 14, 16]), 'offset'),
            ('r79_trace_masks_484', dict(trace_masks=484), 'mask'),
            ('trace_masks_8193', dict(trace_masks=8193), 'geometry'),
            ('mask_field_base', dict(mask_field='base'), 'mask_field'),
            ('leaf_order_bitrev', dict(leaf_order='bitrev'), 'leaf_order'),
            ('k1_8192_carried', dict(ood_points=1), 'ok')):
        d = dict(REF)
        d.update(change)
        got = conforms(d)
        res[label] = got
        need(got == want, 'control %s: %s (want %s)' % (label, got, want))
    return res


def r710_regression():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sit_bip_0501_r7_10_normative_row_offsets.py')
    spec = importlib.util.spec_from_file_location('sit_r710', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    d = dict(mod.REF)
    d.update(trace_masks=970, ood_points=1)
    old = mod.conforms(d)
    new = conforms(dict(REF, trace_masks=970, ood_points=1))
    need(old == 'ok', 'R7.10 conforms() no longer accepts 970/k=1 (got %s)' % old)
    need(new == 'mask', 'R7.11 conforms() does not reject 970/k=1 (got %s)' % new)
    d0 = dict(mod.REF)
    d0.update(trace_masks=968)
    same_k0 = mod.conforms(d0) == conforms(dict(REF, trace_masks=968)) == 'ok'
    need(same_k0, 'k=0 behaviour changed between R7.10 and R7.11')
    return dict(r710_conforms_970_k1=old, r711_conforms_970_k1=new, k0_968_unchanged=same_k0)


def main():
    t0 = time.time()
    out = dict(spec='SIT-BIP-0501 R7.11 extension-weighted OOD trace-mask gate',
               target='Red-Team SR1-F17 (Turn 1286); replaces R7.10b h >= |S|(4q+k)',
               rule=dict(S=list(NORMATIVE_S), mask_gate='h >= |S|*(4q + 10k)', opening_weight='e = [F(z):F_p]',
                         h_min_k0=h_min(2, Q, 0), h_min_k1=h_min(2, Q, 1), h_min_k2=h_min(2, Q, 2),
                         h_carried=HMAX, ood_field_degree=EDEG, normative_k=0),
               reference_descriptor=REF, descriptor_sha256=descriptor_hash(REF),
               field=field_check(), deep=deep_error(), toy=toy(), production=production(),
               z3=z3_facts(), conformance_controls=controls(), r710_regression=r710_regression(),
               z3_version=z3.get_version_string(),
               scope=('Raw trace openings and OOD evaluations at production geometry; exact ranks on a scaled '
                      'instance. Quotient/FRI-mask DEEP budgets and proof bytes are not measured.'))
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    pr = out['production']
    print('PASS: E field ok; OOD weight 10 per E-point; gate 968/988/1008 (k=0/1/2) <= 8192; toy E leaks 0 at '
          'R7.11 bound, >0 below, F_p OOD reproduces R7.10 blind spot; 4 fixtures leak 0 at R7.11 gate; '
          '%d/2000 random sets leak at 970 (worst %d), 0 at 988; R7.10 conforms() accepts 970/k=1, R7.11 '
          'rejects; %d controls ok' % (pr['random_leaking_at_970'], pr['random_worst_leak_at_970'],
                                       len(out['conformance_controls'])))


if __name__ == '__main__':
    main()
