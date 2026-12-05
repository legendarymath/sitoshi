#!/usr/bin/env python3
'''SIT-BIP-0501 R7.9: the R7.3 FRI mask oracle must take values in the challenge field.

Answers the open R7.8d rank obligation and the SR1-F15 sizing model (Turn 1259).

Why F15 needed 46 masks per query. R7.4's fixture mask column M has base-field
coefficients (mask_column uses base-field words). Fold values live in the degree-10
field E, so a0*M cannot cover them: each new fold value has 10 E-coordinates, but
the base-field M points behind it supply only a few base dimensions. The trace mask
then has to absorb every layer's exposure (43/46 per group at three layers in
Turn 1253, more at seven).

R7.9a  (normative) M has coefficients in E, deg M < D, sampled with the R7.3c XOF.
       It is batched as F = a0*M + a1*T' + a2*Q (a0 != 0, independent draws,
       as in R7.4).
R7.9b  (lemma, R7.3) For ANY linear map L on codewords (all fold values at all
       layers plus the terminal coefficients), (M(X), L(a0*M + C)) depends on C only
       through C(X). Substituting M -> a0^-1 C shows this, which is valid exactly
       because M ranges over all E-polynomials of degree < D. C(X) is a function of
       T'(X).
R7.9c  Trace mask. T'(X) hides T iff |X| <= h (Turn 1203). X is the set of
       distinct opened layer-0 points, at most 4q = 484 at q = 121. R7.8's 8,192
       masks remain: every h in [484, 8192] keeps D = 49,152. The R7.8d
       7-layer rank obligation and its fallback are withdrawn.
R7.9d  Wire. Each opened M value is 40 B (R7.7e) instead of 4 B: +36 B x 4 points
       x q = +17,424 B over the F15 estimate. Soundness is unchanged: M is one more
       independently batched oracle under the R7.8c budget.

Checks: (1) exact ranks on a scaled degree-10 instance (D=32, blowup 8, three
radix-4 folds, terminal constant), comparing E-valued, base-field and absent
masks under two models of C: arbitrary E-polynomial, and a1*T + a2*Q with T, Q
arbitrary base polynomials. (2) R7.8 profile recertified with bias; q=120 has no
certificate. (3) Z3 trace-mask and geometry facts. (4) Conformance controls.
Scope: field-value view only. Salted Merkle leaves, adaptive Fiat-Shamir and full
proof bytes are not measured. The wire figure is an estimate.
'''
import hashlib
import importlib.util
import json
import os
import sys
import time

import numpy as np
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
R78_PATH = os.path.join(HERE, 'sit_bip_0501_r7_8_certified_blowup16_profile.py')
P = 2013265921
DEG = 10
NR = 11
GEN = 31
INV4 = pow(4, P - 2, P)
TOY_D = 32
TOY_BLOW = 8
TOY_N0 = TOY_D * TOY_BLOW
TOY_QUERIES = [5, 37, 30]
E_BYTES, B_BYTES = 40, 4
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


# ---- E = F_p[w]/(w^10 - 11) ----
def emul(a, b):
    c = [0] * (2 * DEG - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] = (c[i + j] + x * y) % P
    for k in range(2 * DEG - 2, DEG - 1, -1):
        c[k - DEG] = (c[k - DEG] + NR * c[k]) % P
    return c[:DEG]


def emat(a):
    cols = []
    for j in range(DEG):
        wj = [0] * DEG
        wj[j] = 1
        cols.append(emul(a, wj))
    return np.array([[cols[j][r] for j in range(DEG)] for r in range(DEG)], dtype=np.int64)


def rand_e(tag):
    out, ctr = [], 0
    lim = (2 ** 64 // P) * P
    while len(out) < DEG:
        v = int.from_bytes(hashlib.sha256(tag + ctr.to_bytes(4, 'little')).digest()[:8], 'little')
        ctr += 1
        if v < lim:
            out.append(v % P)
    return out


def bmatmul(A, B):
    A0 = A & 0xFFFF
    A1 = A >> 16
    t0 = np.matmul(A0, B) % P
    t1 = np.matmul(A1, B) % P
    return (t1 * 65536 + t0) % P


def rank_mod(rows):
    A = np.array(rows, dtype=np.int64) % P
    if A.size == 0:
        return 0
    nr, nc = A.shape
    r = 0
    for c in range(nc):
        if r == nr:
            break
        nz = np.flatnonzero(A[r:, c])
        if nz.size == 0:
            continue
        pv = r + int(nz[0])
        if pv != r:
            A[[r, pv]] = A[[pv, r]]
        A[r] = A[r] * pow(int(A[r, c]), P - 2, P) % P
        idx = np.flatnonzero(A[r + 1:, c])
        if idx.size:
            rr = r + 1 + idx
            A[rr] = (A[rr] - (A[rr, c][:, None] * A[r][None, :]) % P) % P
        r += 1
    return r


# ---- scaled instance ----
def toy_setup():
    w = pow(GEN, (P - 1) // TOY_N0, P)
    need(pow(w, TOY_N0, P) == 1 and pow(w, TOY_N0 // 2, P) != 1, 'toy root order')
    pts = [GEN * pow(w, j, P) % P for j in range(TOY_N0)]
    Xp = np.empty((TOY_N0, TOY_D), dtype=np.int64)
    for j, x in enumerate(pts):
        v = 1
        for i in range(TOY_D):
            Xp[j, i] = v
            v = v * x % P
    return pts, Xp


def layout(model, mask):
    nP = TOY_D * DEG if model == 'arbE' else 2 * TOY_D
    nM = {'E': TOY_D * DEG, 'base': TOY_D, 'none': 0}[mask]
    return nP, nM


def layer0(model, mask, Xp, a0, a1, a2):
    nP, nM = layout(model, mask)
    L = np.zeros((TOY_N0, DEG, nP + nM), dtype=np.int64)
    ar = np.arange(TOY_D) * DEG
    for r in range(DEG):
        if model == 'arbE':
            L[:, r, ar + r] = Xp
        else:
            L[:, r, :TOY_D] = Xp * a1[r] % P
            L[:, r, TOY_D:2 * TOY_D] = Xp * a2[r] % P
    if mask == 'E':
        A0 = emat(a0)
        for r in range(DEG):
            for rp in range(DEG):
                if A0[r, rp]:
                    L[:, r, nP + ar + rp] = (L[:, r, nP + ar + rp] + Xp * int(A0[r, rp])) % P
    elif mask == 'base':
        for r in range(DEG):
            L[:, r, nP:nP + TOY_D] = Xp * a0[r] % P
    return L


def fold(cur, pts, beta):
    bp = [[1] + [0] * (DEG - 1), beta, emul(beta, beta)]
    bp.append(emul(bp[2], beta))
    n = len(pts)
    q4 = n // 4
    out = np.zeros((q4, DEG, cur.shape[2]), dtype=np.int64)
    for k in range(4):
        mats = np.empty((q4, DEG, DEG), dtype=np.int64)
        for t in range(q4):
            xi = pow(pts[t + k * q4], P - 2, P)
            c = [0] * DEG
            for j in range(4):
                s = pow(xi, j, P) * INV4 % P
                c = [(c[r] + s * bp[j][r]) % P for r in range(DEG)]
            mats[t] = emat(c)
        out = (out + bmatmul(mats, cur[k * q4:(k + 1) * q4])) % P
    new = [pow(pts[t], 4, P) for t in range(q4)]
    need(all(pow(pts[t + k * q4], 4, P) == new[t] for t in range(q4) for k in range(4)), 'fold coset alignment')
    return out, new


def reveal(model, mask, Xp, L1, L2, L3, queries):
    nP, nM = layout(model, mask)
    nc = nP + nM
    ar = np.arange(TOY_D) * DEG
    pub, msk, fri = [], [], []
    for j0 in queries:
        for k in range(4):
            x = Xp[j0 + k * (TOY_N0 // 4)]
            if model == 'arbE':
                for r in range(DEG):
                    row = np.zeros(nc, np.int64)
                    row[ar + r] = x
                    pub.append(row)
            else:
                rt = np.zeros(nc, np.int64)
                rt[:TOY_D] = x
                rq = np.zeros(nc, np.int64)
                rq[TOY_D:2 * TOY_D] = x
                pub += [rt, rq]
            if mask == 'E':
                for r in range(DEG):
                    row = np.zeros(nc, np.int64)
                    row[nP + ar + r] = x
                    msk.append(row)
            elif mask == 'base':
                row = np.zeros(nc, np.int64)
                row[nP:] = x
                msk.append(row)
        q1 = len(L1) // 4
        b1 = j0 % q1
        for k in range(4):
            fri.extend(list(L1[b1 + k * q1]))
        q2 = len(L2) // 4
        b2 = b1 % q2
        for k in range(4):
            fri.extend(list(L2[b2 + k * q2]))
    fri.extend(list(L3[0]))
    return pub, msk, fri, nP


def toy():
    pts, Xp = toy_setup()
    a0, a1, a2 = (rand_e(b'SR1 R7.9 toy ' + t) for t in (b'a0', b'a1', b'a2'))
    betas = [rand_e(b'SR1 R7.9 toy beta' + bytes([i])) for i in range(3)]
    need(any(a0), 'a0 nonzero')
    res = {}
    for model in ('arbE', 'batched'):
        for mask in ('E', 'base', 'none'):
            L0 = layer0(model, mask, Xp, a0, a1, a2)
            L1, p1 = fold(L0, pts, betas[0])
            L2, p2 = fold(L1, p1, betas[1])
            L3, _ = fold(L2, p2, betas[2])
            need(len(L3) == 4, 'terminal size')
            u = [int.from_bytes(hashlib.sha256(b'u' + i.to_bytes(4, 'little')).digest()[:8], 'little') % P
                 for i in range(L3.shape[2])]
            vals = [tuple(sum(int(L3[t, r, c]) * u[c] for c in range(L3.shape[2])) % P for r in range(DEG))
                    for t in range(len(L3))]
            need(len(set(vals)) == 1, 'terminal layer not constant (%s/%s)' % (model, mask))
            for q in (1, 3):
                pub, msk, fri, nP = reveal(model, mask, Xp, L1, L2, L3, TOY_QUERIES[:q])
                rows = pub + msk + fri
                full = rank_mod(rows)
                rm = rank_mod([r[nP:] for r in rows]) if layout(model, mask)[1] else 0
                ro = rank_mod(pub)
                extra = full - rm - ro
                res['%s/%s/q%d' % (model, mask, q)] = dict(rank_full=full, rank_mask_cols=rm, rank_opened=ro,
                                                           extra_leak=extra, rows=len(rows))
                if mask == 'E':
                    need(extra == 0, 'E mask leaks %d (%s q%d)' % (extra, model, q))
                else:
                    need(extra > 0, '%s mask shows no leak (%s q%d)' % (mask, model, q))
    return res


def main():
    t0 = time.time()
    toy_res = toy()
    t_toy = time.time() - t0

    R78 = load('sit_bip_0501_r7_8_certified_blowup16_profile', R78_PATH)
    F15 = load('sit_bip_0501_sr1_f15_mask_rate_fixed_point_audit', R78.F15_PATH)
    F14 = load('sit_bip_0501_sr1_f14_johnson_commit_term_audit', F15.F14_PATH)
    R77 = load('sit_bip_0501_r7_7_degree10_challenge_field', R78.R77_PATH)
    need(R77.P == P and R77.DEG == DEG and F15.TARGET == 224, 'field/target provenance')
    N = F15.N
    bias = R78.bias_log2(R77.P, R77.DEG)
    prof = dict(R78.PROFILE)
    prof.update(mask_field='E', trace_masks=prof.pop('masks'))
    q = prof['queries']

    sizes, length, bound, _cq, ok = F15.gplan(N, prof['trace_masks'], prof['blowup'])
    need(ok and bound == 49152 and sizes[0] == 524288 and len(sizes) == 7 and length == 3, 'R7.8 geometry')
    min_masks = 4 * q
    need(F15.gplan(N, min_masks, 16)[2] == 49152, 'D moves at minimum mask')

    cert = R78.find_cert(F14, F15, 10, q, prof['grind_bits'], bound, sizes[0], len(sizes), bias)
    need(cert is not None and cert['holds'] and cert.get('z3') == 'sat', 'q=121 certificate')
    q120 = [m for m in F15.MGRID if R78.certify(F14, F15.TARGET, 10, q - 1, prof['grind_bits'], m, bound,
                                                  sizes[0], 4 * len(sizes), bias)['holds']]
    need(not q120, 'q=120 certifies')

    z = {}

    def zc(label, expected, *conds):
        s = z3.Solver()
        s.add(*conds)
        r = s.check()
        need(r == expected, '%s: %s' % (label, r))
        z[label] = str(r)

    h, X, Mt = z3.Ints('h X Mt')
    zc('points_484_hidden_by_8192', z3.sat, h == 8192, X == 4 * q, X <= h)
    zc('points_484_hidden_by_483', z3.unsat, h == 483, X == 4 * q, X <= h)
    zc('mt_484_to_8192_moves_D', z3.unsat, Mt >= 4 * q, Mt <= 8192,
       z3.Or(N + 2 * Mt - 1 > 49152, N + 2 * Mt - 1 <= 32768))

    def conforms(p):
        s_, l_, b_, _c, ok_ = F15.gplan(N, p['trace_masks'], p['blowup'])
        if not ok_ or b_ != p['degree_bound'] or s_[0] != p['layer0'] or len(s_) != p['layers'] \
                or l_ != p['terminal_len'] or p['fold_arity'] != 4:
            return 'geometry'
        if p['field_degree'] != 10 or p['mask_field'] != 'E':
            return 'mask_field'
        if p['trace_masks'] < 4 * p['queries'] or p['trace_masks'] > F15.capacity(b_):
            return 'mask'
        if R78.find_cert(F14, F15, p['field_degree'], p['queries'], p['grind_bits'], b_, s_[0], len(s_),
                         bias) is None:
            return 'budget'
        return 'ok'

    need(conforms(prof) == 'ok', 'adopted profile fails conformance')
    controls = {}
    for label, change, want in (('mask_field_base', dict(mask_field='base'), 'mask_field'),
                                ('trace_masks_483', dict(trace_masks=483), 'mask'),
                                ('trace_masks_484', dict(trace_masks=484), 'ok'),
                                ('trace_masks_8193', dict(trace_masks=8193), 'geometry'),
                                ('queries_120', dict(queries=120), 'budget'),
                                ('blowup_8', dict(blowup=8), 'geometry'),
                                ('octic_field', dict(field_degree=8), 'mask_field')):
        p = dict(prof)
        p.update(change)
        got = conforms(p)
        controls[label] = got
        need(got == want, 'control %s: %s (want %s)' % (label, got, want))

    fp16 = F15.fixed_point(F14, 10, 20, 16)
    base_est = fp16['est_wire_bytes_depth_scaled']
    delta = q * 4 * (E_BYTES - B_BYTES)
    out = dict(spec='SIT-BIP-0501 R7.9 extension-field FRI mask oracle',
               target='R7.8d rank obligation; SR1-F15 sizing model (Turn 1259)',
               toy=dict(D=TOY_D, blowup=TOY_BLOW, folds=3, field='F_p[w]/(w^10-11)', results=toy_res,
                        elapsed_s=round(t_toy, 2)),
               profile=prof, certificate=cert, q_minus_1_certifying_m=len(q120),
               trace_mask=dict(needed=min_masks, carried=prof['trace_masks'],
                               r78d_needed_at_rank46=46 * q, max_hidden_points=prof['trace_masks']),
               wire=dict(f15_est_base_mask=base_est, e_mask_delta=delta, est_total=base_est + delta,
                         note='estimate; M opening 40 B vs 4 B per point'),
               conformance_controls=controls, z3=z, z3_version=z3.get_version_string(),
               scope=('Field-value view on a scaled degree-10 instance plus profile, budget and conformance. '
                      'Merkle salts, adaptive Fiat-Shamir and measured proof bytes open.'),
               elapsed_s=round(time.time() - t0, 2),
               status='FAIL' if (FAILS or R78.FAILS) else 'PASS', failures=FAILS + list(R78.FAILS))
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS or R78.FAILS:
        print('FAIL: ' + '; '.join(FAILS + list(R78.FAILS)))
        sys.exit(1)
    print('PASS: E-valued M extra leak 0 (arbE and batched, q=1,3); base/none leak >0; trace masks need 4q=%d '
          '(R7.8d: %d); q=121 recertified, q=120 none; est wire %d + %d = %d B; %d controls ok'
          % (min_masks, 46 * q, base_est, delta, base_est + delta, len(controls)))


if __name__ == '__main__':
    main()
