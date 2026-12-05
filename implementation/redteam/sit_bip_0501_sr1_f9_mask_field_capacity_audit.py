#!/usr/bin/env python3
# Red-Team SR1-F9: field and capacity audit of SIT-BIP-0501 R7.3 (Turn 1217).
#
# R7.3 runs FRI on F = a0*M + a1*T + a2*Q with deg M < d and claims the FRI
# view leaks nothing about C = a1*T + a2*Q beyond C(X) for any queries or folds.
# For 112-bit soundness the FRI challenges must lie in an extension E of the
# 31-bit base field. Question: if M has base-field coefficients (the 1,088 B wire
# option), does hiding survive?
#
# The first version of this audit predicted a leak once the base-field rank of the
# FRI view exceeded the mask's spare dimensions. Exact ranks refuted that: the base
# mask leaks 0 at every tested query count, at d=64 and d=256. Reason: the radix-4
# fold maps (M_4j, ..., M_4j+3) to sum_i beta^i M_4j+i. For beta generic in E,
# {1, beta, beta^2, beta^3} is an F_p-basis of E, so after one fold a0*fold(M)
# covers all of E^(d/4), the space the folded F lives in. The real condition is
# that fold challenges are not in a proper subfield. Control: with beta drawn from
# F_{p^2} = span(1, w^2), the powers span only 2 base dims and the base mask leaks.
#
# Model: BabyBear p = 15*2^27+1, E = F_p[w]/(w^4 - W). T and Q are independent
# base polynomials of degree < d. That gives more secret freedom than SR-1, so
# zero-leak results carry over to SR-1. The verifier sees T(x), Q(x), M(x) at
# each layer-0 point x in X, every opened radix-4 coset at layers 1..L-1, and
# the terminal coefficients.
# Leak = I(full view) - I(layer-0 view), where
# I(A) = rank(A) - rank(A restricted to mask columns), computed exactly mod p.
import json, math, random, sys, time
import numpy as np

P = 15 * (1 << 27) + 1
T0 = time.time()


def log(msg):
    print(f'[f9 {time.time() - T0:6.2f}s] {msg}', flush=True)


def is_nonresidue(a):
    return pow(a, (P - 1) // 2, P) == P - 1


W = 11 if is_nonresidue(11) else next(a for a in range(2, 1000) if is_nonresidue(a))
GEN = next(a for a in range(2, 1000) if is_nonresidue(a))
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)
WT = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]


def emul(a, b):
    r = [0] * 7
    for i in range(4):
        ai = a[i]
        if ai:
            for j in range(4):
                r[i + j] += ai * b[j]
    return ((r[0] + W * r[4]) % P, (r[1] + W * r[5]) % P, (r[2] + W * r[6]) % P, r[3] % P)


def eadd(a, b):
    return tuple((x + y) % P for x, y in zip(a, b))


def escal(c, a):
    return tuple(c * x % P for x in a)


def rand_e(rng):
    while True:
        e = tuple(rng.randrange(P) for _ in range(4))
        if any(e):
            return e


def rand_sub(rng):
    # element of the subfield F_{p^2} = span(1, w^2), not in F_p
    return (rng.randrange(P), 0, rng.randrange(1, P), 0)


def beta_powers(b):
    b2 = emul(b, b)
    return [ONE, b, b2, emul(b2, b)]


def fold_weights(d, L, betas):
    # fw[k][l] = prod_{s<k} beta_s^{digit_s(l)}, with digit_s(l) = (l >> 2s) & 3
    fw = [[ONE] * d]
    for k in range(1, L + 1):
        bp = beta_powers(betas[k - 1])
        prev = fw[-1]
        s = k - 1
        fw.append([emul(prev[l], bp[(l >> (2 * s)) & 3]) for l in range(d)])
    return fw


def point(n, k, u):
    om = pow(GEN, (P - 1) // n, P)
    e = 4 ** k
    return pow(GEN, e, P) * pow(om, e * u, P) % P


def rank_mod(A):
    A = np.array(A, dtype=np.int64) % P
    if A.size == 0:
        return 0
    nr, nc = A.shape
    r = 0
    for c in range(nc):
        if r == nr:
            break
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), P - 2, P)
        A[r, c:] = (A[r, c:] * inv) % P
        below = r + 1 + np.nonzero(A[r + 1:, c])[0]
        if below.size:
            f = A[below, c:c + 1]
            A[below, c:] = (A[below, c:] - (f * A[r, c:]) % P) % P
        r += 1
    return r


def powers_base_rank(b):
    return rank_mod([list(x) for x in beta_powers(b)])


def info(rows, d):
    if not rows:
        return 0
    A = np.array(rows, dtype=np.int64)
    full = rank_mod(A)
    mask = rank_mod(A[:, 2 * d:]) if A.shape[1] > 2 * d else 0
    return full - mask


def e_rows(lam, d, ncols, coeffs, kind, mlen):
    a0, a1, a2 = coeffs
    R = np.zeros((4, ncols), dtype=np.int64)
    for l, lv in lam:
        ta = emul(lv, a1)
        qa = emul(lv, a2)
        for k in range(4):
            R[k, l] = ta[k]
            R[k, d + l] = qa[k]
        if kind != 'none' and l < mlen:
            ma = emul(lv, a0)
            if kind == 'base':
                for k in range(4):
                    R[k, 2 * d + l] = ma[k]
            else:
                for t in range(4):
                    mt = emul(ma, WT[t])
                    for k in range(4):
                        R[k, 2 * d + 4 * l + t] = mt[k]
    return list(R)


def ev(coeffs, y):
    acc = ZERO
    for cc in reversed(coeffs):
        acc = eadd(escal(y, acc), cc)
    return acc


def fold_selfcheck(seed):
    # Check the closed-form fold functional and the radix-4 coset fold
    # against explicit coefficient folding.
    d, n, L = 64, 256, 2
    rng = random.Random(seed)
    a0, a1, a2 = rand_e(rng), rand_e(rng), rand_e(rng)
    betas = [rand_e(rng) for _ in range(L)]
    T = [rng.randrange(P) for _ in range(d)]
    Q = [rng.randrange(P) for _ in range(d)]
    M = [rand_e(rng) for _ in range(d)]
    c = [eadd(eadd(emul(a0, M[l]), escal(T[l], a1)), escal(Q[l], a2)) for l in range(d)]
    fw = fold_weights(d, L, betas)
    layers = [c]
    for k in range(L):
        prev = layers[-1]
        bp = beta_powers(betas[k])
        nxt = []
        for j in range(len(prev) // 4):
            acc = ZERO
            for i in range(4):
                acc = eadd(acc, emul(bp[i], prev[4 * j + i]))
            nxt.append(acc)
        layers.append(nxt)
    ok = True
    for k in range(1, L + 1):
        y = point(n, k, 3)
        direct = ev(layers[k], y)
        via = ZERO
        for l in range(d):
            via = eadd(via, emul(escal(pow(y, l >> (2 * k), P), fw[k][l]), c[l]))
        ok = ok and direct == via
    om = pow(GEN, (P - 1) // n, P)
    zeta = pow(om, n // 4, P)
    ok = ok and pow(zeta, 2, P) != 1 and pow(zeta, 4, P) == 1
    x = point(n, 0, 7)
    vals = [ev(layers[0], x * pow(zeta, t, P) % P) for t in range(4)]
    inv4 = pow(4, P - 2, P)
    bp0 = beta_powers(betas[0])
    rec = ZERO
    for i in range(4):
        part = ZERO
        for t in range(4):
            pnt = x * pow(zeta, t, P) % P
            w = pow(pnt, -i, P) if i else 1
            part = eadd(part, escal(w, vals[t]))
        rec = eadd(rec, emul(bp0[i], escal(inv4, part)))
    ok = ok and rec == ev(layers[1], pow(x, 4, P))
    ok = ok and point(n, 1, 7) == pow(x, 4, P)
    ok = ok and point(n, 0, 7 + n // 4) == x * zeta % P
    return ok


def cell(d, n, L, nq, kind, mlen, seed, sub=False):
    rng = random.Random(seed)
    a0, a1, a2 = rand_e(rng), rand_e(rng), rand_e(rng)
    betas = [rand_sub(rng) if sub else rand_e(rng) for _ in range(L)]
    fw = fold_weights(d, L, betas)
    mcols = 0 if kind == 'none' else (mlen if kind == 'base' else 4 * mlen)
    ncols = 2 * d + mcols
    coeffs = (a0, a1, a2)
    reps = [(5 * q) % (n // 4) for q in range(nq)]
    l0 = []
    xs = []
    for i in reps:
        for t in range(4):
            x = point(n, 0, i + (n // 4) * t)
            xs.append(x)
            xp = [pow(x, l, P) for l in range(d)]
            r = np.zeros(ncols, dtype=np.int64)
            r[:d] = xp
            l0.append(r)
            r = np.zeros(ncols, dtype=np.int64)
            r[d:2 * d] = xp
            l0.append(r)
            if kind == 'base':
                r = np.zeros(ncols, dtype=np.int64)
                r[2 * d:2 * d + mlen] = xp[:mlen]
                l0.append(r)
            elif kind == 'ext':
                for tt in range(4):
                    r = np.zeros(ncols, dtype=np.int64)
                    r[2 * d + tt:2 * d + 4 * mlen:4] = xp[:mlen]
                    l0.append(r)
    assert len(set(xs)) == len(xs)
    fri = []
    fri_values = 0
    for k in range(1, L):
        m = n >> (2 * k)
        seen = set()
        for i in reps:
            j = i % (m // 4)
            for t in range(4):
                u = j + (m // 4) * t
                if u in seen:
                    continue
                seen.add(u)
                y = point(n, k, u)
                lam = [(l, escal(pow(y, l >> (2 * k), P), fw[k][l])) for l in range(d)]
                fri.extend(e_rows(lam, d, ncols, coeffs, kind, mlen))
                fri_values += 1
    term = d >> (2 * L)
    for jt in range(term):
        lam = [(l, fw[L][l]) for l in range(d) if (l >> (2 * L)) == jt]
        fri.extend(e_rows(lam, d, ncols, coeffs, kind, mlen))
    i_l0 = info(l0, d)
    i_full = info(l0 + fri, d)
    return {'d': d, 'n': n, 'L': L, 'queries': nq, 'mask': kind, 'mask_len': mlen,
            'beta_field': 'F_p2' if sub else 'E',
            'layer0_points': len(xs), 'fri_e_values': fri_values, 'terminal_coeffs': term,
            'rows': len(l0) + len(fri), 'cols': ncols, 'info_layer0': i_l0,
            'info_full': i_full, 'leak': i_full - i_l0}


def main():
    checks = {}
    checks['p_1_mod_4'] = P % 4 == 1
    checks['w_nonresidue_so_quartic_irreducible'] = is_nonresidue(W)
    rng = random.Random(1219)
    x, y, z = rand_e(rng), rand_e(rng), rand_e(rng)
    checks['e_assoc'] = emul(emul(x, y), z) == emul(x, emul(y, z))
    checks['e_comm'] = emul(x, y) == emul(y, x)
    checks['fold_selfcheck'] = fold_selfcheck(1219)
    sb = rand_sub(rng)
    checks['subfield_closed_under_mul'] = all(v[1] == 0 and v[3] == 0 for v in beta_powers(sb))
    gen_ranks = [powers_base_rank(rand_e(rng)) for _ in range(8)]
    sub_ranks = [powers_base_rank(rand_sub(rng)) for _ in range(8)]
    checks['generic_beta_powers_base_rank_4'] = all(r == 4 for r in gen_ranks)
    checks['subfield_beta_powers_base_rank_2'] = all(r == 2 for r in sub_ranks)
    log(f'field W={W} GEN={GEN} checks={checks}')

    d, n, L = 64, 256, 2
    QS = [1, 2, 4, 8, 14]
    configs = [('none', 'none', 0), ('base_half', 'base', d // 2), ('base_full', 'base', d),
               ('ext_half', 'ext', d // 2), ('ext_full', 'ext', d)]
    res = {}
    cells = []
    idx = 0
    for name, kind, mlen in configs:
        res[name] = {}
        for q in QS:
            idx += 1
            c = cell(d, n, L, q, kind, mlen, 1219000 + idx)
            c['config'] = name
            res[name][q] = c['leak']
            cells.append(c)
        log(f'd={d} {name}: leaks {res[name]}')
    large = {}
    for q in (8, 16):
        idx += 1
        c = cell(256, 1024, 3, q, 'base', 256, 1219000 + idx)
        c['config'] = 'base_full_d256'
        large[q] = c['leak']
        cells.append(c)
    log(f'd=256 base_full: leaks {large}')

    # Control: fold challenges confined to the subfield F_{p^2}
    cs = cell(d, n, L, 8, 'base', d, 1219900, sub=True)
    cs['config'] = 'base_full_subfield_beta'
    cells.append(cs)
    sub_leak = cs['leak']
    log(f'd={d} base_full with F_p2 challenges q=8: leak {sub_leak}')

    # Production capacity, from Turn 1203/1212 parameters
    qp, xp, rows, h = 68, 272, 32768, 2048
    d_min = rows + h
    L_assumed, t_assumed = 7, 64
    n_upper = 3 * qp * L_assumed + t_assumed
    base_need = xp + 4 * n_upper
    prod = {'query_paths': qp, 'layer0_points': xp, 'trace_rows': rows, 'trace_mask_coeffs': h,
            'deg_bound_lower': d_min, 'fold_layers_assumed': L_assumed,
            'terminal_coeffs_assumed': t_assumed, 'fri_e_values_upper': n_upper,
            'base_mask_needed_dims': base_need, 'base_mask_margin': round(d_min / base_need, 3),
            'ext_mask_condition': 'none (exact for any query count)',
            'base_mask_condition': 'fold challenges generic in E (not in F_p or F_p2); deg M > layer-0 openings',
            'wire_base_mask_bytes': 4 * xp, 'wire_quartic_mask_bytes': 16 * xp}
    sound = {'lde_domain_log2': 19, 'base_field_log2': round(math.log2(P), 3),
             'single_fold_error_term_log2_if_base_challenges': round(19 - math.log2(P), 3),
             'note': 'With 31-bit challenges, the |D|/|F| term in FRI proximity bounds is about 2^-12 per fold, so challenges must use an extension field'}

    asserts = {
        'ext_full_zero_leak_all_queries': all(res['ext_full'][q] == 0 for q in QS),
        'base_full_zero_leak_all_queries': all(res['base_full'][q] == 0 for q in QS),
        'base_half_leaks_q8': res['base_half'][8] > 0,
        'no_mask_leaks_q_le_8': all(res['none'][q] > 0 for q in (1, 2, 4, 8)),
        'ext_half_leaks_q_le_8': all(res['ext_half'][q] > 0 for q in (1, 2, 4, 8)),
        'd256_base_zero_q8_q16': large[8] == 0 and large[16] == 0,
        'subfield_beta_base_mask_leaks_q8': sub_leak > 0,
        'production_base_capacity_holds': base_need <= d_min,
    }
    asserts.update(checks)
    out = {'audit': 'SR1-F9', 'target': 'SIT-BIP-0501 R7.3 (Turn 1217)', 'field': {'p': P, 'W': W},
           'leaks_d64': {k: {str(q): v for q, v in m.items()} for k, m in res.items()},
           'leaks_d256_base_full': {str(q): v for q, v in large.items()},
           'leak_subfield_beta_control_q8': sub_leak,
           'beta_powers_base_rank': {'generic': gen_ranks, 'subfield': sub_ranks},
           'cells': cells, 'production': prod, 'soundness_note': sound, 'asserts': asserts,
           'finding': 'Original hypothesis (base mask leaks past capacity) refuted by exact ranks. '
                      'Radix-4 fold with generic quartic challenge spreads base mask over all of E.',
           'scope': 'Linear view of FRI openings and terminal coefficients with exact ranks. '
                    'Excludes Merkle sibling-leaf digests and salting, the adaptive Fiat-Shamir transcript, the full HMAC relation and carrier weight (SR1-F8).'}
    print(json.dumps(out, indent=1, sort_keys=True))
    failed = [k for k, v in asserts.items() if not v]
    if failed:
        print('FAIL: ' + ', '.join(failed))
        sys.exit(1)
    print('PASS: base and quartic masks both leak 0 at every tested q (d=64 and d=256); '
          'F_p2-challenge control leaks ' + str(sub_leak) + '; production base capacity '
          + str(base_need) + ' <= ' + str(d_min))


if __name__ == '__main__':
    main()
