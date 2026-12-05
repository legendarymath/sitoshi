#!/usr/bin/env python3
'''Red-Team SR1-F17: an out-of-domain point in SR-1's degree-10 field opens ten
trace coordinates, not one.

Target: SIT-BIP-0501 R7.10b (Turn 1278). The gate is h >= |S|*(4q + k), where k
counts out-of-domain (OOD) points per row offset. For the DEEP variant (k = 1)
R7.10 sets h >= 970, and its conforms() returns ok for trace_masks = 970.

Attack. R7.7 puts every SR-1 challenge in E = F_p[w]/(w^10 - 11). A DEEP OOD
point z has to come from E: drawn from BabyBear, the DEEP error alone is at least
(N + h)/p, about 2^-15.6. T' has BabyBear coefficients, so T'(z) in E is ten
F_p-linear functionals of those coefficients. Each OOD opening uses ten mask
dimensions. R7.10's rank toy drew z from F_p (z % P), so its h = 18 case showed
no leak. The correct gate is h >= |S|*(4q + [E:F_p]*k) = 2*(484 + 10) = 988 at
q = 121. At h = 970 a query set without coset collisions leaks 18 F_p-linear
combinations of the private Boolean trace.

Checks
 1. E is a field: 11 is neither a square nor a fifth power mod p.
 2. Exact BabyBear ranks on a scaled instance with E-valued and F_p-valued OOD
    points; leak = min(X, n+h) - min(X, h), X = base openings + 10*|S|*k.
 3. Production geometry: the four F16/R7.10 fixtures and 2,000 random query sets.
 4. R7.10's own conforms(), loaded from specs/drafts, against a patched gate.
 5. Side checks: Turn 1280's offsets {0,1,9,14,16} under R7.10a, and the width
    crossover between R7.10's in-row window and the 6-offset layout.
Scope: raw trace openings and OOD evaluations only. Quotient and FRI-mask
openings, Merkle salts and Fiat-Shamir conditioning are not modeled. Column
counts in check 5 are lower bounds.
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


def leak_formula(x, n, h):
    return min(x, n + h) - min(x, h)


# ---- E = F_p[w]/(w^10 - 11) ----
def e_const(c):
    return [c % P] + [0] * (EDEG - 1)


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


def e_scal(c, a):
    return [c * x % P for x in a]


def e_sub(a, b):
    return [(x - y) % P for x, y in zip(a, b)]


def e_pow(a, e):
    r = e_const(1)
    b = list(a)
    while e:
        if e & 1:
            r = e_mul(r, b)
        b = e_mul(b, b)
        e >>= 1
    return r


def field_check():
    sq = pow(ENR, (P - 1) // 2, P)
    fifth = pow(ENR, (P - 1) // 5, P)
    need((P - 1) % EDEG == 0, 'p-1 not divisible by 10')
    need(sq != 1, '11 is a square mod p')
    need(fifth != 1, '11 is a fifth power mod p')
    return dict(modulus='w^10 - 11', p_minus_1_mod_10=(P - 1) % EDEG, euler_11_half=sq,
                euler_11_fifth=fifth, irreducible=(sq != 1 and fifth != 1))


# ---- (2) scaled exact rank ----
def toy_case(label, n, h, blow, q_pos, shifts, n_ood, field, want):
    n0 = n * blow
    w = pow(GEN, (P - 1) // n0, P)
    g = pow(w, blow, P)
    need(pow(g, n, P) == 1 and pow(g, n // 2, P) != 1, '%s: trace generator order' % label)
    idx = sorted(opened(q_pos, shifts, n0, blow))
    m = max(n, h)
    rows = []
    for i in idx:
        x = GEN * pow(w, i, P) % P
        zx = (pow(x, n, P) - 1) % P
        need(zx != 0, '%s: Z vanishes at opened point' % label)
        pw = [pow(x, e, P) for e in range(m)]
        rows.append(pw[:n] + [zx * pw[e] % P for e in range(h)])
    ood_rows = []
    for t in range(n_ood):
        c = [int.from_bytes(hashlib.sha256(b'SR1-F17 ood' + bytes([t, j])).digest()[:8], 'little') % P
             for j in range(EDEG)]
        z = c if field == 'E' else e_const(c[0])
        if field == 'E':
            need(e_pow(z, P ** 2) != z and e_pow(z, P ** 5) != z, '%s: z in a proper subfield' % label)
        for s in shifts:
            y = e_scal(pow(g, s, P), z)
            zy = e_sub(e_pow(y, n), e_const(1))
            need(any(zy), '%s: Z vanishes at OOD point' % label)
            pw = [e_const(1)]
            while len(pw) < m:
                pw.append(e_mul(pw[-1], y))
            zpw = [e_mul(zy, pw[e]) for e in range(h)]
            for ci in range(EDEG):
                ood_rows.append([pw[e][ci] for e in range(n)] + [zpw[e][ci] for e in range(h)])
    allr = rows + ood_rows
    full = rank_mod(allr)
    rm = rank_mod([r[n:] for r in allr])
    leak = full - rm
    per = EDEG if field == 'E' else 1
    ood_dims = rank_mod(ood_rows) if ood_rows else 0
    need(ood_dims == min(per * len(shifts) * n_ood, n + h), '%s: OOD rank %d' % (label, ood_dims))
    X = len(idx) + per * len(shifts) * n_ood
    expect = leak_formula(X, n, h)
    need(leak == expect, '%s: leak %d != formula %d' % (label, leak, expect))
    need(leak == want, '%s: leak %d != expected %d' % (label, leak, want))
    return dict(n=n, h=h, blowup=blow, queries=list(q_pos), shifts=list(shifts), ood_points=n_ood,
                ood_field=field, base_openings=len(idx), ood_rank=ood_dims, effective_X=X,
                r710b_bound=len(shifts) * (ARITY * len(q_pos) + n_ood),
                f17_bound=len(shifts) * (ARITY * len(q_pos) + EDEG * n_ood), leak=leak)


def toy():
    cases = [
        ('E_ood_h18_r710b_bound', 64, 18, 16, [5, 37], [0, 1], 1, 'E', 18),
        ('E_ood_h35_one_short', 64, 35, 16, [5, 37], [0, 1], 1, 'E', 1),
        ('E_ood_h36_f17_bound', 64, 36, 16, [5, 37], [0, 1], 1, 'E', 0),
        ('Fp_ood_h18_r710_toy_model', 64, 18, 16, [5, 37], [0, 1], 1, 'Fp', 0),
        ('no_ood_h16_fixed_site', 64, 16, 16, [5, 37], [0, 1], 0, 'E', 0),
    ]
    return {c[0]: toy_case(*c) for c in cases}


# ---- (3) production geometry ----
def production():
    out = {}
    for seed in range(1, 5):
        pos = [int.from_bytes(hashlib.sha256(b'SR1-F16 fixture' + seed.to_bytes(4, 'little') + i.to_bytes(4, 'little')).digest()[:8], 'little') % COS for i in range(Q)]
        X = len(opened(pos, [0, 1], N0, BLOW))
        xt = X + EDEG * 2
        row = dict(opened_S01=X, X_r710_model=X + 2, X_true=xt, leak_h970=leak_formula(xt, N, 970),
                   leak_h988=leak_formula(xt, N, 988), leak_h8192=leak_formula(xt, N, HMAX))
        need(row['leak_h988'] == 0 and row['leak_h8192'] == 0, 'seed%d leaks under F17 gate' % seed)
        out['seed%d' % seed] = row
    worst = 2 * ARITY * Q + EDEG * 2
    need(worst == 988, 'worst X')
    need(leak_formula(worst, N, 970) == 18, 'worst leak at 970 != 18')
    rng = random.Random(1717)
    over, mx = 0, 0
    for _ in range(2000):
        pos = [rng.randrange(COS) for _ in range(Q)]
        xt = len(opened(pos, [0, 1], N0, BLOW)) + EDEG * 2
        lk = leak_formula(xt, N, 970)
        over += lk > 0
        mx = max(mx, lk)
        need(leak_formula(xt, N, 988) == 0, 'random set leaks at 988')
    need(over > 0, 'no random set leaks at 970')
    return dict(fixtures=out, worst_case_X=worst, worst_case_leak_h970=leak_formula(worst, N, 970),
                random_sets=2000, random_sets_leaking_h970=over, random_max_leak_h970=mx)


# ---- (4) R7.10 conformance, loaded from the draft ----
def load_r710():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'specs', 'drafts',
                        'sit_bip_0501_r7_10_normative_row_offsets.py')
    spec = importlib.util.spec_from_file_location('r710_draft', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(open(path, 'rb').read()).hexdigest()


def conforms_f17(m, d):
    base = m.conforms(d)
    if base not in ('ok', 'mask'):
        return base
    if d['trace_masks'] < len(set(d['offsets'])) * (ARITY * d['queries'] + EDEG * d['ood_points']):
        return 'mask'
    return 'ok'


def conformance():
    m, sha = load_r710()
    out = dict(r710_source_sha256=sha)

    def both(label, change):
        d = dict(m.REF)
        d.update(change)
        out[label] = dict(r710=m.conforms(d), f17=conforms_f17(m, d))
        return out[label]

    r = both('reference_k0_8192', {})
    need(r['r710'] == 'ok' and r['f17'] == 'ok', 'reference descriptor')
    r = both('deep_k1_970', dict(trace_masks=970, ood_points=1))
    need(r['r710'] == 'ok', 'R7.10 no longer accepts 970/k=1')
    need(r['f17'] == 'mask', 'patched gate accepts 970/k=1')
    r = both('deep_k1_987', dict(trace_masks=987, ood_points=1))
    need(r['f17'] == 'mask', 'patched gate accepts 987')
    r = both('deep_k1_988', dict(trace_masks=988, ood_points=1))
    need(r['f17'] == 'ok', 'patched gate rejects 988')
    r = both('fixed_site_k0_968', dict(trace_masks=968))
    need(r['r710'] == 'ok' and r['f17'] == 'ok', 'k=0 968 changed')
    r = both('deep_k1_8192', dict(ood_points=1))
    need(r['r710'] == 'ok' and r['f17'] == 'ok', 'carried 8192 with k=1')
    r = both('turn1280_offsets_0_1_9_14_16', dict(offsets=[0, 1, 9, 14, 16]))
    need(r['r710'] == 'offset', 'R7.10a accepts Turn 1280 offsets')
    out['r710_req_masks_k1'] = m.req_masks(2, Q, 1)
    need(out['r710_req_masks_k1'] == 970, 'R7.10 k=1 bound changed')
    out['turn1280_mask_need_k0'] = 5 * ARITY * Q
    out['turn1280_mask_need_k1_f17'] = 5 * (ARITY * Q + EDEG)
    return out


# ---- (5) width crossover ----
def width_check():
    limbs = next(l for l in range(1, 6) if P ** l >= 2 ** 64)

    def vbytes(cos_per_query, width):
        return cos_per_query * Q * ARITY * 4 * width

    cross = next(w0 for w0 in range(0, 4096) if vbytes(2, w0 + 16 * limbs) < vbytes(6, w0 + limbs))
    state_cols = 8 * limbs
    need(limbs == 3, 'limbs per 64-bit word')
    need(cross == 20, 'crossover %d' % cross)
    need(state_cols >= cross, 'state below crossover')
    return dict(limbs_per_64bit_word=limbs, window_cols=16 * limbs, round_per_row_cols=limbs,
                cosets_per_query_window=2, cosets_per_query_6offset=6, crossover_base_width=cross,
                sha512_state_cols_lower_bound=state_cols,
                example_w0_24=dict(window_B=vbytes(2, 24 + 16 * limbs), six_offset_B=vbytes(6, 24 + limbs)))


def z3_facts():
    out = {}

    def zc(label, expected, *conds):
        s = z3.Solver()
        s.add(*conds)
        r = s.check()
        need(r == expected, '%s: %s' % (label, r))
        out[label] = str(r)

    h, nS, k = z3.Ints('h nS k')
    zc('r710_970_meets_f17_gate', z3.unsat, h == 970, nS == 2, k == 1, h >= nS * (4 * Q + EDEG * k))
    zc('f17_988_fits_8192', z3.sat, h == 988, nS == 2, k == 1, h >= nS * (4 * Q + EDEG * k), h <= HMAX)
    zc('f17_min_is_988', z3.unsat, nS == 2, k == 1, h >= nS * (4 * Q + EDEG * k), h < 988)
    zc('S16_k1_fits_8192', z3.sat, nS == 16, k == 1, HMAX >= nS * (4 * Q + EDEG * k))
    zc('S17_k1_fits_8192', z3.unsat, nS == 17, k == 1, HMAX >= nS * (4 * Q + EDEG * k))
    zc('S5_k1_fits_8192', z3.sat, nS == 5, k == 1, HMAX >= nS * (4 * Q + EDEG * k))
    return out


def main():
    t0 = time.time()
    deep_fp = math.log2((N + HMAX) / P)
    deep_e = math.log2(N + HMAX) - EDEG * math.log2(P)
    need(deep_fp > -16, 'base-field DEEP error unexpectedly small')
    out = dict(finding='SR1-F17', target='SIT-BIP-0501 R7.10b DEEP gate h >= |S|(4q+k) (Turn 1278)',
               required_rule='h >= |S| * (4q + [E:F_p] * k) = 988 at |S|=2, q=121, k=1',
               field=field_check(), deep_error_log2=dict(z_in_Fp=round(deep_fp, 2), z_in_E=round(deep_e, 2)),
               toy=toy(), production=production(), conformance=conformance(), width=width_check(),
               z3=z3_facts(), z3_version=z3.get_version_string(),
               scope=('Raw trace openings and OOD evaluations; exact ranks on a scaled instance. Quotient and '
                      'FRI-mask openings, Merkle salts and Fiat-Shamir conditioning are not modeled.'))
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    pr = out['production']
    print('PASS: E field ok; E-valued OOD adds 10 dims per point (toy leak 18 at R7.10b h=18, 0 at 36); '
          'F_p OOD reproduces R7.10 toy (0); production worst leak at h=970 = %d, %d/2000 random sets leak; '
          'R7.10 conforms() accepts 970/k=1, patched gate needs 988 <= 8192; Turn 1280 offsets rejected by '
          'R7.10a; window crossover W0=%d' % (pr['worst_case_leak_h970'], pr['random_sets_leaking_h970'],
                                             out['width']['crossover_base_width']))


if __name__ == '__main__':
    main()
