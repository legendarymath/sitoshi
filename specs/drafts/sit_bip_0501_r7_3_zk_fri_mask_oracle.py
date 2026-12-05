#!/usr/bin/env python3
'''SIT-BIP-0501 R7.3: ZK-FRI mask oracle for SR-1 (answers Red-Team SR1-F7b).

F7b (Turn 1203): every FRI fold value and terminal value of SR-1 passes through the
Booleanity quotient Q = T'(T'-1)/Z_H, which is quadratic in the trace mask R, so the
layer-0 rank argument does not cover them.

R7.3 rule:
  R7.3a (wire)     The round-1 leaf at each layer-0 point carries M(x) next to T'(x), where
                   M has coefficients in the challenge field and deg M < d (FRI degree bound).
  R7.3b (verifier) a0 is drawn from the transcript after the round-1 root and before a1, a2;
                   a zero draw is resampled. F(x) = a0*M(x) + a1*T'(x) + a2*Q(x). Folding,
                   queries and the final-layer check are unchanged.
  R7.3c (wallet)   M coefficients = XOF(K, 'SR1/R7.3/M') with the R7.2a key K and the
                   Turn 1202 sampler, so R7.2a/R7.2b freshness carries over to M.

Lemma (exact, linear): let C = a1*T' + a2*Q with deg C < d, M uniform over polynomials
of degree < d, a0 != 0, X the opened layer-0 points and L ANY linear map on codewords
(all fold values at every layer plus the whole final layer). Then (M(X), L(a0*M + C))
depends on C only through C(X). Proof: if y_M.M(X) + y_L.L(a0*M) = 0 for every M, then
y_L.L = -a0^-1 y_M.E_X on degree-<d polynomials, so every functional of C the view exposes
lies in span(E_X). C(X) and Q(X) are functions of T'(X), so the transcript is a function of
T'(X) plus independent randomness. Turn 1203 shows T'(X) hides T exactly when |X| <= h.

Checks (fixed queries and challenges, BabyBear p = 2013265921, radix-2 folds):
 1. Exact rank: extra leak beyond C(X) is 0 with deg M < d at 12, 16 and 48 opened points;
    > 0 with no mask and with a half-degree mask.
 2. Full nonlinear prover: for two different Boolean traces, the measure-preserving map
    R2 = R1 + Delta, M2 = M1 + (C1 - C2)/a0 yields byte-identical transcripts that both
    verify whenever |X| <= h. Without M the same pair yields different transcripts.
    With |X| > h no Delta of degree < h exists.
 3. The verifier rejects tampered fold, final-layer and M values.
Scope: field values only. Salted Merkle commitments, adaptive Fiat-Shamir queries and the
batched-FRI soundness term for one extra oracle are not covered here.
'''
import hashlib
import json
import random
import time

P = 2013265921
GEN = 31
INV2 = (P + 1) // 2
N_TRACE = 16
H_MASK = 16
D_FRI = 64
BLOWUP = 8
N_DOM = D_FRI * BLOWUP
ROUNDS = 4
FINAL_BOUND = D_FRI >> ROUNDS
LIVE_L0_POINTS = 272
T_START = time.time()


def log(msg):
    print('[r7.3 %6.2fs] %s' % (time.time() - T_START, msg), flush=True)


def inv(a):
    a %= P
    assert a != 0
    return pow(a, P - 2, P)


def root_of_unity(n):
    assert (P - 1) % n == 0
    w = pow(GEN, (P - 1) // n, P)
    assert pow(w, n, P) == 1 and (n == 1 or pow(w, n // 2, P) != 1)
    return w


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def deg_lt(a, d):
    return len(trim(a)) <= d


def padd(a, b):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P for i in range(n)]


def pscale(a, s):
    return [x * s % P for x in a]


def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % P
    return r


def peval(c, x):
    r = 0
    for a in reversed(c):
        r = (r * x + a) % P
    return r


def div_zh(a, n):
    a = list(a)
    q = [0] * max(len(a) - n, 0)
    for k in range(len(a) - 1, n - 1, -1):
        c = a[k]
        if c:
            q[k - n] = (q[k - n] + c) % P
            a[k - n] = (a[k - n] + c) % P
            a[k] = 0
    assert all(v == 0 for v in a[:n]), 'T^2 - T not divisible by Z_H'
    return q


def lagrange_eval(xs, ys, x):
    tot = 0
    for i, (xi, yi) in enumerate(zip(xs, ys)):
        num = 1
        den = 1
        for j, xj in enumerate(xs):
            if j != i:
                num = num * (x - xj) % P
                den = den * (xi - xj) % P
        tot = (tot + yi * num * inv(den)) % P
    return tot


def rank(rows, ncols):
    m = [list(r) for r in rows]
    rk = 0
    for col in range(ncols):
        piv = None
        for i in range(rk, len(m)):
            if m[i][col]:
                piv = i
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        ip = inv(m[rk][col])
        prow = m[rk]
        for i in range(rk + 1, len(m)):
            f = m[i][col]
            if f:
                f = f * ip % P
                m[i] = [(v - f * w) % P for v, w in zip(m[i], prow)]
        rk += 1
        if rk == len(m):
            break
    return rk


def solve(rows, rhs, ncols):
    m = [list(r) + [b % P] for r, b in zip(rows, rhs)]
    piv_cols = []
    rk = 0
    for col in range(ncols):
        piv = None
        for i in range(rk, len(m)):
            if m[i][col]:
                piv = i
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        ip = inv(m[rk][col])
        m[rk] = [v * ip % P for v in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][col]:
                f = m[i][col]
                m[i] = [(v - f * w) % P for v, w in zip(m[i], m[rk])]
        piv_cols.append(col)
        rk += 1
    for i in range(rk, len(m)):
        if m[i][ncols]:
            return None
    x = [0] * ncols
    for i, col in enumerate(piv_cols):
        x[col] = m[i][ncols]
    return x


def build_domains():
    w = root_of_unity(N_DOM)
    xs = [GEN * pow(w, j, P) % P for j in range(N_DOM)]
    doms = [xs]
    for _ in range(ROUNDS):
        prev = doms[-1]
        half = len(prev) // 2
        assert all((prev[j] + prev[j + half]) % P == 0 for j in range(half))
        doms.append([prev[j] * prev[j] % P for j in range(half)])
    return doms


DOMS = build_domains()
INV_DOMS = [[inv(x) for x in dom] for dom in DOMS]
ZH = [P - 1] + [0] * (N_TRACE - 1) + [1]


def fold(ev, layer, beta):
    half = len(ev) // 2
    ix = INV_DOMS[layer]
    return [((ev[j] + ev[j + half]) * INV2 + beta * ((ev[j] - ev[j + half]) % P) % P * INV2 % P * ix[j]) % P
            for j in range(half)]


def interp_H(vals):
    n = len(vals)
    w = root_of_unity(n)
    ninv = inv(n)
    c = [ninv * sum(v * pow(w, (-i * k) % n, P) for i, v in enumerate(vals)) % P for k in range(n)]
    for i, v in enumerate(vals):
        assert peval(c, pow(w, i, P)) == v
    return c


def build(T, R, alphas):
    a0, a1, a2 = alphas
    tp = trim(padd(T, pmul(ZH, R)))
    q = trim(div_zh(padd(pmul(tp, tp), pscale(tp, P - 1)), N_TRACE))
    assert deg_lt(tp, N_TRACE + H_MASK) and deg_lt(q, N_TRACE + 2 * H_MASK)
    c = trim(padd(pscale(tp, a1), pscale(q, a2)))
    return tp, q, c


def prove(T, R, M, alphas, betas):
    a0, a1, a2 = alphas
    tp, q, c = build(T, R, alphas)
    f = trim(padd(pscale(M, a0), c))
    assert deg_lt(f, D_FRI) and deg_lt(M, D_FRI)
    xs = DOMS[0]
    tp_ev = [peval(tp, x) for x in xs]
    q_ev = [peval(q, x) for x in xs]
    m_ev = [peval(M, x) for x in xs]
    f0 = [(a0 * m + a1 * t + a2 * u) % P for t, u, m in zip(tp_ev, q_ev, m_ev)]
    for j in (0, 1, N_DOM - 1):
        assert f0[j] == peval(f, xs[j])
    layers = [f0]
    for i, b in enumerate(betas):
        layers.append(fold(layers[-1], i, b))
    fin = layers[ROUNDS]
    assert all(lagrange_eval(DOMS[ROUNDS][:FINAL_BOUND], fin[:FINAL_BOUND], x) == y
               for x, y in zip(DOMS[ROUNDS], fin))
    return {'tp': tp_ev, 'q': q_ev, 'm': m_ev, 'layers': layers, 'C': c, 'Tp': tp}


def query_paths(t0s):
    paths = []
    for t in t0s:
        path = [t]
        for i in range(ROUNDS):
            path.append(path[-1] % (len(DOMS[i]) // 2))
        paths.append(path)
    return paths


def opened_l0(t0s):
    half = N_DOM // 2
    out = set()
    for t in t0s:
        out.add(t % half)
        out.add(t % half + half)
    return sorted(out)


def choose_queries(rng, q):
    half = N_DOM // 2
    return [s + rng.choice((0, half)) for s in rng.sample(range(half), q)]


def view(proof, t0s):
    v = {'L0': {}, 'mid': {}, 'final': list(proof['layers'][ROUNDS])}
    for path in query_paths(t0s):
        for i in range(ROUNDS):
            half = len(DOMS[i]) // 2
            s = path[i] % half
            for idx in (s, s + half):
                if i == 0:
                    v['L0'][idx] = (proof['tp'][idx], proof['q'][idx], proof['m'][idx])
                else:
                    v['mid'][(i, idx)] = proof['layers'][i][idx]
    return v


def vdigest(v):
    items = [('L0', k, val) for k, val in sorted(v['L0'].items())]
    items += [('mid', k[0], k[1], val) for k, val in sorted(v['mid'].items())]
    items.append(('final', tuple(v['final'])))
    return hashlib.sha256(repr(items).encode()).hexdigest()


def verify(v, t0s, alphas, betas):
    a0, a1, a2 = alphas

    def f0(idx):
        tp, q, m = v['L0'][idx]
        return (a0 * m + a1 * tp + a2 * q) % P

    for idx, (tp, q, m) in v['L0'].items():
        zh = (pow(DOMS[0][idx], N_TRACE, P) - 1) % P
        if q * zh % P != (tp * tp - tp) % P:
            return False
    for path in query_paths(t0s):
        for i in range(ROUNDS):
            half = len(DOMS[i]) // 2
            s = path[i] % half
            if i == 0:
                a, b = f0(s), f0(s + half)
            else:
                a, b = v['mid'][(i, s)], v['mid'][(i, s + half)]
            folded = ((a + b) * INV2 + betas[i] * ((a - b) % P) % P * INV2 % P * INV_DOMS[i][s]) % P
            nxt = path[i + 1]
            target = v['final'][nxt] if i + 1 == ROUNDS else v['mid'][(i + 1, nxt)]
            if folded != target:
                return False
    fin = v['final']
    dom = DOMS[ROUNDS]
    for x, y in zip(dom, fin):
        if lagrange_eval(dom[:FINAL_BOUND], fin[:FINAL_BOUND], x) != y:
            return False
    return True


def layer0_functionals():
    rows = []
    for x in DOMS[0]:
        r = [1] * D_FRI
        for e in range(1, D_FRI):
            r[e] = r[e - 1] * x % P
        rows.append(r)
    return rows


LAYER0 = layer0_functionals()


def functionals(betas):
    lay = [LAYER0]
    for i, b in enumerate(betas):
        prev = lay[-1]
        half = len(prev) // 2
        nxt = []
        for j in range(half):
            bi = b * INV_DOMS[i][j] % P
            ca = INV2 * (1 + bi) % P
            cb = INV2 * (1 - bi) % P
            nxt.append([(ca * x + cb * y) % P for x, y in zip(prev[j], prev[j + half])])
        lay.append(nxt)
    return lay


def leak_rows(lay, t0s):
    seen = set()
    L = []
    for path in query_paths(t0s):
        for i in range(1, ROUNDS):
            half = len(DOMS[i]) // 2
            s = path[i] % half
            for idx in (s, s + half):
                if (i, idx) not in seen:
                    seen.add((i, idx))
                    L.append(lay[i][idx])
    L += lay[ROUNDS]
    EX = [lay[0][idx] for idx in opened_l0(t0s)]
    return L, EX


def extra_leak(L, EX, a0, dM):
    if dM == 0:
        return rank(L + EX, D_FRI) - rank(EX, D_FRI)
    rows = [phi + [a0 * v % P for v in phi[:dM]] for phi in L]
    rows += [[0] * D_FRI + phi[:dM] for phi in EX]
    rows += [phi + [0] * dM for phi in EX]
    B = [r[D_FRI:] for r in rows]
    return rank(rows, D_FRI + dM) - rank(B, dM) - rank(EX, D_FRI)


def mask_shift(T1, T2, X):
    xs = [DOMS[0][i] for i in X]
    rhs = [(peval(T1, x) - peval(T2, x)) * inv(pow(x, N_TRACE, P) - 1) % P for x in xs]
    rows = [[pow(x, e, P) for e in range(H_MASK)] for x in xs]
    return solve(rows, rhs, H_MASK)


def copy_view(v):
    return {'L0': dict(v['L0']), 'mid': dict(v['mid']), 'final': list(v['final'])}


def main():
    assert all(pow(x, N_TRACE, P) != 1 for x in DOMS[0]), 'domain meets H'
    rng = random.Random(0x5137)
    log('R7.3 ZK-FRI mask oracle; p=%d n=%d h=%d d=%d N=%d rounds=%d' % (P, N_TRACE, H_MASK, D_FRI, N_DOM, ROUNDS))
    trials = []
    for trial in range(4):
        q = 6 if trial % 2 == 0 else 8
        alphas = tuple(rng.randrange(1, P) for _ in range(3))
        betas = [rng.randrange(1, P) for _ in range(ROUNDS)]
        lay = functionals(betas)
        if trial == 0:
            f = [rng.randrange(P) for _ in range(D_FRI)]
            ev = [peval(f, x) for x in DOMS[0]]
            layers = [ev]
            for i, b in enumerate(betas):
                layers.append(fold(layers[-1], i, b))
            for i in range(ROUNDS + 1):
                for j in (0, len(layers[i]) - 1, len(layers[i]) // 3):
                    assert sum(a * c for a, c in zip(lay[i][j], f)) % P == layers[i][j]
        t0s = choose_queries(rng, q)
        X = opened_l0(t0s)
        assert len(X) == 2 * q <= H_MASK
        while True:
            T1v = [rng.randrange(2) for _ in range(N_TRACE)]
            T2v = [rng.randrange(2) for _ in range(N_TRACE)]
            if T1v != T2v:
                break
        T1 = interp_H(T1v)
        T2 = interp_H(T2v)
        R1 = [rng.randrange(P) for _ in range(H_MASK)]
        M1 = [rng.randrange(P) for _ in range(D_FRI)]
        delta = mask_shift(T1, T2, X)
        assert delta is not None, 'no mask shift with |X| <= h'
        R2 = padd(R1, delta)
        tp1, q1, C1 = build(T1, R1, alphas)
        tp2, q2, C2 = build(T2, R2, alphas)
        assert tp1 != tp2 and C1 != C2
        M2 = trim(padd(M1, pscale(padd(C1, pscale(C2, P - 1)), inv(alphas[0]))))
        assert deg_lt(M2, D_FRI)
        p1 = prove(T1, R1, M1, alphas, betas)
        p2 = prove(T2, R2, M2, alphas, betas)
        v1 = view(p1, t0s)
        v2 = view(p2, t0s)
        d1 = vdigest(v1)
        d2 = vdigest(v2)
        assert d1 == d2, 'masked transcripts differ'
        assert verify(v1, t0s, alphas, betas) and verify(v2, t0s, alphas, betas)
        ua = (0, alphas[1], alphas[2])
        u1 = view(prove(T1, R1, [], ua, betas), t0s)
        u2 = view(prove(T2, R2, [], ua, betas), t0s)
        assert verify(u1, t0s, ua, betas) and verify(u2, t0s, ua, betas)
        assert u1['L0'] == u2['L0'], 'layer-0 should match under the R shift'
        assert vdigest(u1) != vdigest(u2), 'unmasked FRI layers should separate the traces'
        bad = copy_view(v1)
        k = sorted(bad['mid'])[0]
        bad['mid'][k] = (bad['mid'][k] + 1) % P
        assert not verify(bad, t0s, alphas, betas)
        bad = copy_view(v1)
        bad['final'][0] = (bad['final'][0] + 1) % P
        assert not verify(bad, t0s, alphas, betas)
        bad = copy_view(v1)
        k0 = X[0]
        tp, qq, mm = bad['L0'][k0]
        bad['L0'][k0] = (tp, qq, (mm + 1) % P)
        assert not verify(bad, t0s, alphas, betas)
        L, EX = leak_rows(lay, t0s)
        leak_full = extra_leak(L, EX, alphas[0], D_FRI)
        leak_half = extra_leak(L, EX, alphas[0], D_FRI // 2)
        leak_none = extra_leak(L, EX, 0, 0)
        assert leak_full == 0, 'full-degree mask leaked %d' % leak_full
        assert leak_half > 0 and leak_none > 0, 'controls failed to leak'
        t_big = choose_queries(rng, 24)
        Lb, EXb = leak_rows(lay, t_big)
        leak_big = extra_leak(Lb, EXb, alphas[0], D_FRI)
        assert leak_big == 0
        t_over = choose_queries(rng, 12)
        Xo = opened_l0(t_over)
        assert len(Xo) > H_MASK
        over_shift_exists = mask_shift(T1, T2, Xo) is not None
        assert not over_shift_exists, 'mask shift should not exist with |X| > h'
        row = {'trial': trial, 'queries': q, 'opened_layer0_points': len(X),
               'masked_transcripts_identical': d1 == d2, 'masked_transcript_sha256': d1,
               'unmasked_transcripts_identical': False, 'tamper_rejections': 3,
               'extra_leak_full_degree_mask': leak_full, 'extra_leak_half_degree_mask': leak_half,
               'extra_leak_no_mask': leak_none, 'extra_leak_full_mask_48_points': leak_big,
               'mask_shift_exists_at_24_points_gt_h': over_shift_exists}
        trials.append(row)
        log('trial %d: |X|=%d identical=%s leak full/half/none=%d/%d/%d big=%d over_h_shift=%s'
            % (trial, len(X), d1 == d2, leak_full, leak_half, leak_none, leak_big, over_shift_exists))
    wire = {'live_layer0_points_per_proof_turn_1203': LIVE_L0_POINTS,
            'extra_bytes_by_field': {'base_31bit_4B': LIVE_L0_POINTS * 4,
                                     'babybear_quartic_16B': LIVE_L0_POINTS * 16,
                                     'field64_quartic_32B': LIVE_L0_POINTS * 32},
            'extra_merkle_roots': 0, 'extra_auth_paths': 0,
            'turn_1195_fixture_bytes_for_scale': 118472,
            'note': 'M(x) rides in the round-1 trace leaf, so each opened point gains one field element and no new path'}
    report = {'spec': 'SIT-BIP-0501 R7.3 ZK-FRI mask oracle (closes F7b fold/terminal hiding for fixed schedules)',
              'params': {'p': P, 'trace_rows': N_TRACE, 'mask_degree_h': H_MASK, 'fri_degree_bound': D_FRI,
                         'domain': N_DOM, 'rounds': ROUNDS, 'final_layer_revealed_in_full': True},
              'trials': trials, 'wire_cost': wire,
              'scope': 'Fixed queries and challenges; field values only. Salted Merkle hiding, adaptive Fiat-Shamir and the batched-FRI soundness term for one extra oracle remain for Red-Team and Release Editor.',
              'status': 'PASS'}
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS: full-degree mask leaks 0 beyond C(X) on all trials (12/16/48 points); no-mask and half-degree controls leak; complete transcripts byte-identical for distinct Boolean traces when |X| <= h; no shift when |X| > h; 3 tamper rejections per trial')


if __name__ == '__main__':
    main()
