#!/usr/bin/env python3
'''SIT-BIP-0501 SR1-F7 (Red-Team): mask reuse across spend-bound SR-1 proofs, exact layer-0 model.

Turn 1197's audit failed its own controls because it counted fold-layer and terminal values as linear
functionals. In the real protocol those values pass through the Booleanity quotient T'(T'-1)/Z_H and
are quadratic in the mask R. This audit keeps only layer-0 openings, which are exactly
T'(x) = T(x) + Z_H(x) R(x).

Exact statement checked here. T' ranges bijectively over polynomials of degree < n+h. For D distinct
opened points outside H with ONE mask shared by every proof, the number of independent linear
equations in the trace alone is leak(D) = min(D, n+h) - min(D, h). Independent masks with D_i <= h
each leak 0.

Model: BabyBear p = 15*2^27+1, rate 8, FRI degree bound 2n, fold-by-4 rows (4 points per query),
query positions from SHA256(sighash || nonce). Exact rank by modular Gaussian elimination.
Controls: unmasked proof, single masked proof, independent masks, one mask shared over k fee bumps,
same-sighash nonce regrind with the same mask, canonical-nonce re-proof, exact trace recovery.
Live arithmetic: n = 32768, h = 2048, q = 68, 272 layer-0 values per proof, 131072 row slots,
expected collisions included.
Scope: layer 0 only. Hiding of fold layers and the terminal (F7b) stays open.
'''
import hashlib
import json
import math
import sys
import time

import numpy as np
import z3

P = 15 * 2 ** 27 + 1
TAG = b'Sitoshi/RedTeam/SR1-F7/'
BIND = b'Sitoshi/SR1/R7/spend-bind'
START = time.time()
FAILS = []


def log(msg):
    print('[f7 %6.2fs] %s' % (time.time() - START, msg), file=sys.stderr, flush=True)


def require(ok, msg):
    if not ok:
        FAILS.append(msg)
    return bool(ok)


def H(*parts):
    return hashlib.sha256(b''.join(parts)).digest()


def tagged(tag, msg):
    t = hashlib.sha256(tag).digest()
    return hashlib.sha256(t + t + msg).digest()


def find_gen():
    for g in range(2, 1000):
        if all(pow(g, (P - 1) // f, P) != 1 for f in (2, 3, 5)):
            return g
    raise RuntimeError('no generator')


GEN = find_gen()


def root(order):
    assert (P - 1) % order == 0
    return pow(GEN, (P - 1) // order, P)


def rref(rows):
    A = np.array(rows, dtype=np.int64) % P
    nr, nc = A.shape
    r = 0
    for c in range(nc):
        if r == nr:
            break
        piv = np.nonzero(A[r:, c])[0]
        if piv.size == 0:
            continue
        pr = r + int(piv[0])
        if pr != r:
            A[[r, pr]] = A[[pr, r]]
        A[r] = A[r] * pow(int(A[r, c]), P - 2, P) % P
        col = A[:, c].copy()
        col[r] = 0
        nz = np.nonzero(col)[0]
        if nz.size:
            A[nz] = (A[nz] - col[nz, None] * A[r] % P) % P
        r += 1
    return r, A


def rank(rows):
    return rref(rows)[0]


class Model:
    def __init__(self, n, h, q, rate=8):
        self.n, self.h, self.q = n, h, q
        self.N = rate * 2 * n
        self.stride = self.N // 4
        self.w = root(self.N)
        om = root(n)
        self.Hs = [pow(om, j, P) for j in range(n)]
        self.ninv = pow(n, P - 2, P)
        self.cache = {}

    def row(self, i):
        if i not in self.cache:
            x = GEN * pow(self.w, i, P) % P
            zx = (pow(x, self.n, P) - 1) % P
            if zx == 0:
                raise RuntimeError('opened point lies in H')
            t = [zx * hj % P * self.ninv % P * pow((x - hj) % P, P - 2, P) % P for hj in self.Hs]
            r, v = [], zx
            for _ in range(self.h):
                r.append(v)
                v = v * x % P
            self.cache[i] = (t, r)
        return self.cache[i]

    def positions(self, sighash, nonce):
        out, ctr = set(), 0
        while len(out) < self.q:
            d = H(TAG, b'pos', sighash, nonce.to_bytes(8, 'little'), ctr.to_bytes(4, 'little'))
            out.add(int.from_bytes(d[:8], 'little') % self.stride)
            ctr += 1
        return [i + k * self.stride for i in sorted(out) for k in range(4)]

    def formula(self, D):
        return min(D, self.n + self.h) - min(D, self.h)

    def shared(self, proofs):
        full, rr = [], []
        for pts in proofs:
            for i in pts:
                t, r = self.row(i)
                full.append(t + r)
                rr.append(r)
        D = len(set(i for pts in proofs for i in pts))
        return rank(full) - rank(rr), D

    def independent(self, proofs):
        k = len(proofs)
        full, rr = [], []
        for j, pts in enumerate(proofs):
            for i in pts:
                t, r = self.row(i)
                pad = [0] * (self.h * j) + r + [0] * (self.h * (k - 1 - j))
                full.append(t + pad)
                rr.append(pad)
        return rank(full) - rank(rr)

    def unmasked(self, pts):
        return rank([self.row(i)[0] for i in pts])

    def recover(self, proofs, t_true, r_true):
        aug = []
        for pts in proofs:
            for i in pts:
                t, r = self.row(i)
                y = (sum(a * b for a, b in zip(t, t_true)) + sum(a * b for a, b in zip(r, r_true))) % P
                aug.append(t + r + [y])
        rk, A = rref(aug)
        m = self.n + self.h
        if rk != m or any(int(A[i, i]) != 1 for i in range(m)):
            return None
        return [int(A[i, m]) for i in range(self.n)]


def trial(model, label, K, K_ind):
    n, h = model.n, model.h
    sb = H(TAG, b'trace', label)
    t_true = [H(sb, j.to_bytes(4, 'little'))[0] & 1 for j in range(n)]
    r_true = [int.from_bytes(H(sb, b'R', k.to_bytes(4, 'little'))[:8], 'little') % P for k in range(h)]
    sigs = [tagged(BIND, b'stmt|' + label + bytes([j])) for j in range(K)]
    proofs = [model.positions(s, 0) for s in sigs]
    D1 = len(proofs[0])
    out = {'label': label.decode(), 'n': n, 'h': h, 'points_per_proof': D1}
    out['unmasked_leak'] = model.unmasked(proofs[0])
    require(out['unmasked_leak'] == min(D1, n), '%s unmasked leak %d != %d' % (label, out['unmasked_leak'], min(D1, n)))
    single, _ = model.shared(proofs[:1])
    out['single_masked_leak'] = single
    require(D1 <= h and single == 0, '%s single masked proof leaks %d' % (label, single))
    out['independent_mask_leak'] = [model.independent(proofs[:k]) for k in range(1, K_ind + 1)]
    require(all(x == 0 for x in out['independent_mask_leak']), '%s independent masks leak %s' % (label, out['independent_mask_leak']))
    rows, first_full, first_leak = [], None, None
    for k in range(1, K + 1):
        leak, D = model.shared(proofs[:k])
        rows.append({'k': k, 'distinct_points': D, 'leak': leak, 'formula': model.formula(D)})
        require(leak == model.formula(D), '%s shared k=%d leak %d != formula %d' % (label, k, leak, model.formula(D)))
        if first_leak is None and leak > 0:
            first_leak = k
        if first_full is None and D >= n + h:
            first_full = k
    out['shared_mask'] = rows
    out['k_first_leak'] = first_leak
    out['k_full_recovery'] = first_full
    require(first_full is not None, '%s no full recovery by k=%d' % (label, K))
    if first_full is not None:
        rec = model.recover(proofs[:first_full], t_true, r_true)
        out['exact_trace_recovered'] = rec == t_true
        require(rec == t_true, '%s exact recovery failed at k=%d' % (label, first_full))
        if first_full > 1:
            prev = model.recover(proofs[:first_full - 1], t_true, r_true)
            out['unique_solution_one_proof_earlier'] = prev is not None
            require(prev is None, '%s unique solution before D >= n+h' % label)
    rg = [model.positions(sigs[0], 0), model.positions(sigs[0], 1)]
    lr, Dr = model.shared(rg)
    out['same_sighash_regrind_same_mask'] = {'distinct_points': Dr, 'leak': lr, 'formula': model.formula(Dr)}
    require(lr == model.formula(Dr) and lr > 0, '%s regrind leak %d' % (label, lr))
    lc, Dc = model.shared([proofs[0], model.positions(sigs[0], 0)])
    out['same_sighash_canonical_nonce_reproof'] = {'distinct_points': Dc, 'leak': lc}
    require(lc == 0 and Dc == D1, '%s canonical re-proof leak %d' % (label, lc))
    return out


def hedged_seed(seed, stmt, sighash, rho):
    t = tagged(b'Sitoshi/SR1/R7.2a/mask', stmt + sighash)
    return hashlib.shake_256(b'Sitoshi/SR1/R7.2a/mask' + t + seed + rho).digest(32)


def hedged_checks():
    seed, stmt = H(b'seed'), H(b'stmt')
    s1, s2 = H(b'sighash-1'), H(b'sighash-2')
    stuck = bytes(32)
    a = hedged_seed(seed, stmt, s1, stuck)
    b = hedged_seed(seed, stmt, s2, stuck)
    c = hedged_seed(seed, stmt, s1, H(b'rho-2'))
    d = hedged_seed(seed, stmt, s1, stuck)
    out = {'stuck_rng_new_sighash_new_mask': a != b, 'same_sighash_new_rho_new_mask': a != c,
           'same_inputs_deterministic': a == d}
    require(all(out.values()), 'hedged derivation checks %s' % out)
    return out


def live():
    n = 1 << math.ceil(math.log2(30408))
    h, q = 2048, 68
    rows = 4 * q
    S = 8 * 2 * n // 4

    def E(k):
        return S * (1 - (1 - 1 / S) ** (q * k))

    def leak(D):
        return min(D, n + h) - min(D, h)

    k1 = next(k for k in range(1, 10 ** 4) if rows * k > h)
    kf = next(k for k in range(1, 10 ** 4) if rows * k >= n + h)
    c1 = next(k for k in range(1, 10 ** 4) if 4 * E(k) > h)
    cf = next(k for k in range(1, 10 ** 4) if 4 * E(k) >= n + h)
    return {'n': n, 'h': h, 'queries': q, 'layer0_values_per_proof': rows, 'row_slots': S,
            'no_collision': {'k_first_leak': k1, 'leak_at_k_first': leak(rows * k1), 'k_full_recovery': kf},
            'expected_with_collisions': {'k_first_leak': c1, 'leak_at_k_first': round(leak(4 * E(c1)), 1),
                                         'k_full_recovery': cf, 'distinct_points_at_k_full': round(4 * E(cf), 1)}}


def z3_checks(lv):
    n, h, D = z3.Ints('n h D')
    leak = z3.If(D <= h, 0, z3.If(D >= n + h, n, D - h))

    def mn(a, b):
        return z3.If(a <= b, a, b)

    def check(*c):
        s = z3.Solver()
        s.add(n >= 1, h >= 1, D >= 0)
        s.add(*c)
        return str(s.check())
    out = {'piecewise_equals_min_form': check(leak != mn(D, n + h) - mn(D, h)),
           'hidden_iff_D_le_h': check(z3.Not((leak == 0) == (D <= h))),
           'full_iff_D_ge_n_plus_h': check(z3.Not((leak == n) == (D >= n + h)))}
    k = z3.Int('k')
    r, hh, nn = lv['layer0_values_per_proof'], lv['h'], lv['n']
    k1, kf = lv['no_collision']['k_first_leak'], lv['no_collision']['k_full_recovery']
    s = z3.Solver()
    s.add(k >= 1, k < k1, r * k > hh)
    out['no_earlier_first_leak'] = str(s.check())
    s = z3.Solver()
    s.add(k >= 1, k < kf, r * k >= nn + hh)
    out['no_earlier_full_recovery'] = str(s.check())
    for key, v in out.items():
        require(v == 'unsat', 'z3 %s = %s' % (key, v))
    out['z3_version'] = z3.get_version_string()
    return out


def main():
    log('SR1-F7 layer-0 model; BabyBear p=%d gen=%d' % (P, GEN))
    small = Model(64, 64, 12)
    medium = Model(128, 128, 24)
    trials = []
    for j in range(4):
        t = trial(small, b'small-%d' % j, 5, 4)
        trials.append(t)
        log('%s: D=%d unmasked %d single %d indep %s first leak k=%s full k=%s regrind %d' % (
            t['label'], t['points_per_proof'], t['unmasked_leak'], t['single_masked_leak'], t['independent_mask_leak'],
            t['k_first_leak'], t['k_full_recovery'], t['same_sighash_regrind_same_mask']['leak']))
    for j in range(2):
        t = trial(medium, b'medium-%d' % j, 5, 3)
        trials.append(t)
        log('%s: D=%d unmasked %d single %d indep %s first leak k=%s full k=%s regrind %d' % (
            t['label'], t['points_per_proof'], t['unmasked_leak'], t['single_masked_leak'], t['independent_mask_leak'],
            t['k_first_leak'], t['k_full_recovery'], t['same_sighash_regrind_same_mask']['leak']))
    hc = hedged_checks()
    lv = live()
    zc = z3_checks(lv)
    report = {'spec': 'SIT-BIP-0501 R7 SR-1: Red-Team SR1-F7 mask reuse, exact layer-0 model',
              'field': {'p': P, 'generator': GEN}, 'trials': trials, 'hedged_r7_2a': hc, 'live': lv, 'z3': zc,
              'scope': 'Layer-0 openings only (exactly linear in trace and mask). Fold layers and the terminal pass through the quadratic Booleanity quotient, so their hiding (F7b) is not covered. Live figures are arithmetic on R5/R7 parameters with expected position collisions.',
              'status': 'PASS' if not FAILS else 'FAIL', 'failures': FAILS}
    print(json.dumps(report, indent=1, sort_keys=True))
    if FAILS:
        print('FAIL: SR1-F7 layer-0 audit: ' + '; '.join(FAILS))
        sys.exit(1)
    nc, ec = lv['no_collision'], lv['expected_with_collisions']
    print('PASS: SR1-F7 layer-0: single masked proof and independent masks leak 0 in %d trials; shared-mask leak equals min(D,n+h)-min(D,h) at every k; exact trace recovery once D>=n+h; same-sighash regrind with reused mask leaks; canonical re-proof leaks 0; live first leak k=%d (%d eq), full recovery k=%d (no collisions) / k=%d (expected collisions)' % (
        len(trials), nc['k_first_leak'], nc['leak_at_k_first'], nc['k_full_recovery'], ec['k_full_recovery']))


if __name__ == '__main__':
    main()
