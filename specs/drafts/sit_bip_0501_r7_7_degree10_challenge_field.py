#!/usr/bin/env python3
'''SIT-BIP-0501 R7.7: degree-10 challenge field and a single-regime error budget for SR-1 FRI.

Answers Red-Team SR1-F14 (Turn 1246). With |L0| = 2^18, the proven Johnson-regime
commit term scales with |L0|^2/|F|, so the octic field (|F| = p^8) cannot reach
2^-224. R7.7 replaces R7.5a and R7.5b. R7.5c (base-field mask) and R7.6 (Merkle
opening checked before fold links) carry over unchanged.

R7.7a  Field. Every SR-1 Fiat-Shamir field challenge (a0, a1, a2 and every FRI
       fold challenge) lies in E = F_p[w]/(w^10 - 11), p = 15*2^27 + 1 (BabyBear).
       Since 10 | p - 1, E is a Kummer extension: Frobenius maps w -> zeta*w,
       where zeta = 11^((p-1)/10) has order 10. The proper subfields are F_p,
       F_p2 = span(1, w^5) and F_p5 = span(1, w^2, w^4, w^6, w^8).
R7.7b  Challenge derivation. Candidate ctr (0..255) is
         S = SHA256(T||ctr||0) || SHA256(T||ctr||1) || SHA256(T||ctr||2),
         T = tag || len(label) || label || transcript, ctr as 4-byte big-endian,
       and coefficient c_i = int.from_bytes(S[8i:8i+8], 'big') mod p, i = 0..9.
       A fold challenge is valid iff it lies in neither F_p2 nor F_p5:
         c1|c3|c7|c9 != 0, or (c5 != 0 and c2|c4|c6|c8 != 0).
       The verifier takes the first valid candidate. If none of the 256
       candidates is valid, the proof is rejected. a0 takes the first nonzero
       candidate.
R7.7c  Error budget. The council budget uses one proven regime (BCIKS20 Thm 1.5,
       as stated in ethSTARK v1.2 Thm 2, m >= 3) for both commit and query terms:
         eps = B * eps_C(m) + (sqrt(rho) (1 + 1/(2m)))^q * 2^-g <= 2^-224,
       with rho = D/|L0| = 9/64. B = (ceil(2^64/p) p / 2^64)^10 bounds the
       reduction bias of R7.7b relative to uniform E. The adopted profile is
       q = 146 queries with g = 20 grinding bits (nonce verified per R5). A
       budget may not combine a unique-decoding commit term with a Johnson
       query term.
R7.7d  Mask. R7.4's 2,048 masks are the maximum at D = 36,864: 2,049 moves D to
       40,960. The mask oracle M has D base coefficients. The number of F_p
       dimensions one proof reveals from M, q*(4 + 5*4*10) + 9*10, must stay
       below D. This count is necessary for hiding but not sufficient; the
       joint-rank certificate at q = 146 remains with the Release Editor's
       multisite check.
R7.7e  Wire. Every opened value at layer 1 or above, and every terminal
       coefficient, is 10 little-endian u32 limbs (40 B), each < p. A limb >= p
       rejects.

Scope: field, challenge rule, budget and encoding. This file does not build or
measure a degree-10 proof. Wire figures are F14's linear estimates from F13's
measured base wires. The HMAC relation and the complete SR-1 weight (SR1-F8)
remain open.
'''
import hashlib
import importlib.util
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
F14_PATH = os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_sr1_f14_johnson_commit_term_audit.py')

P = 2013265921
DEG = 10
C = 11
TAG = b'SIT-BIP-0501/R7.7/challenge'
MAX_CTR = 256
TARGET = 224
N, MASKS = 32768, 2048
Q_ADOPTED, G_ADOPTED = 146, 20
ZERO = (0,) * DEG
ONE = (1,) + (0,) * (DEG - 1)
W = (0, 1) + (0,) * (DEG - 2)
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def emul(a, b):
    r = [0] * (2 * DEG - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return tuple((r[k] + (C * r[k + DEG] if k + DEG < 2 * DEG - 1 else 0)) % P for k in range(DEG))


def epow(a, e):
    out = ONE
    while e:
        if e & 1:
            out = emul(out, a)
        a = emul(a, a)
        e >>= 1
    return out


def ptrim(f):
    f = [x % P for x in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def pmod(a, b):
    a, b = ptrim(a), ptrim(b)
    inv = pow(b[-1], P - 2, P)
    while len(a) >= len(b):
        c = a[-1] * inv % P
        s = len(a) - len(b)
        for i in range(len(b)):
            a[s + i] = (a[s + i] - c * b[i]) % P
        a = ptrim(a)
    return a


def pgcd(a, b):
    a, b = ptrim(a), ptrim(b)
    while b:
        a, b = b, pmod(a, b)
    return a


def rank(rows):
    m = [list(r) for r in rows]
    rk = 0
    for c in range(len(m[0])):
        piv = next((i for i in range(rk, len(m)) if m[i][c]), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][c], P - 2, P)
        m[rk] = [x * inv % P for x in m[rk]]
        for i in range(rk + 1, len(m)):
            if m[i][c]:
                f = m[i][c]
                m[i] = [(x - f * y) % P for x, y in zip(m[i], m[rk])]
        rk += 1
        if rk == len(m):
            break
    return rk


def powers(b, k):
    out = [ONE]
    for _ in range(k - 1):
        out.append(emul(out[-1], b))
    return out


def power_rank(b):
    return rank(powers(b, DEG))


def support_degree(S):
    if all(i == 0 for i in S):
        return 1
    if all(i in (0, 5) for i in S):
        return 2
    if all(i % 2 == 0 for i in S):
        return 5
    return DEG


def rule_fold_ok(b):
    return bool(b[1] or b[3] or b[7] or b[9] or (b[5] and (b[2] or b[4] or b[6] or b[8])))


def candidates(transcript, label):
    t = TAG + bytes([len(label)]) + label + transcript
    for ctr in range(MAX_CTR):
        c = ctr.to_bytes(4, 'big')
        s = b''.join(hashlib.sha256(t + c + bytes([j])).digest() for j in range(3))
        yield tuple(int.from_bytes(s[8 * i:8 * i + 8], 'big') % P for i in range(DEG))


def select(cands, kind):
    for ctr, b in enumerate(cands):
        if ctr >= MAX_CTR:
            break
        if kind == 'fold' and rule_fold_ok(b):
            return b, ctr
        if kind == 'nonzero' and any(b):
            return b, ctr
    return None, None


def encode(e):
    return b''.join(x.to_bytes(4, 'little') for x in e)


def decode(bs):
    if len(bs) != 4 * DEG:
        raise ValueError('length')
    e = tuple(int.from_bytes(bs[4 * i:4 * i + 4], 'little') for i in range(DEG))
    if any(x >= P for x in e):
        raise ValueError('non-canonical limb')
    return e


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def span_elem(rng, idx):
    return tuple(rng.randrange(1, P) if i in idx else 0 for i in range(DEG))


def field_checks(rng):
    lang = {l: pow(C, (P - 1) // l, P) != 1 for l in (2, 5)}
    zeta = pow(C, (P - 1) // DEG, P)
    order = next(k for k in range(1, DEG + 1) if pow(zeta, k, P) == 1)
    f = [(-C) % P] + [0] * (DEG - 1) + [1]
    benor, x = {}, W
    for k in range(1, DEG // 2 + 1):
        x = epow(x, P)
        g = list(x)
        g[1] = (g[1] - 1) % P
        benor[k] = len(pgcd(f, g)) - 1
    frob = epow(W, P) == tuple(zeta if i == 1 else 0 for i in range(DEG))
    inv_ok = True
    for _ in range(6):
        a = tuple(rng.randrange(P) for _ in range(DEG))
        if any(a):
            inv_ok = inv_ok and emul(a, epow(a, P ** DEG - 2)) == ONE
    fixed = {}
    for name, idx, k in (('fp2', (0, 5), 2), ('fp5', (0, 2, 4, 6, 8), 5)):
        ok = all(epow(b, P ** k) == b for b in (span_elem(rng, idx) for _ in range(4)))
        g = tuple(rng.randrange(1, P) for _ in range(DEG))
        fixed[name] = {'span': list(idx), 'fixed_by_frobenius_power': ok, 'generic_not_fixed': epow(g, P ** k) != g}
    need((P - 1) % DEG == 0 and all(lang.values()) and order == DEG, 'Kummer conditions')
    need(all(v == 0 for v in benor.values()), 'Ben-Or irreducibility')
    need(frob and inv_ok, 'Frobenius or inverse check')
    need(all(v['fixed_by_frobenius_power'] and v['generic_not_fixed'] for v in fixed.values()), 'subfield spans')
    return dict(modulus='w^10 - 11', p_minus_1_mod_10=(P - 1) % DEG, lang_not_lth_power=lang, zeta=zeta,
                zeta_order=order, frobenius_diagonal=frob, ben_or_gcd_degrees=benor, inverse_check=inv_ok, subfields=fixed)


def rule_checks(rng):
    mism, hist = 0, {}
    for mask in range(1 << DEG):
        S = [i for i in range(DEG) if mask >> i & 1]
        want = support_degree(S)
        for _ in range(2):
            b = span_elem(rng, S)
            r = power_rank(b)
            hist[r] = hist.get(r, 0) + 1
            if r != want or rule_fold_ok(b) != (want == DEG):
                mism += 1
    s = [z3.Bool('s%d' % i) for i in range(DEG)]
    rule = z3.Or(s[1], s[3], s[7], s[9], z3.And(s[5], z3.Or(s[2], s[4], s[6], s[8])))
    in2 = z3.And([z3.Not(s[i]) for i in range(DEG) if i not in (0, 5)])
    in5 = z3.And([z3.Not(s[i]) for i in range(DEG) if i % 2])
    sol = z3.Solver()
    sol.add(z3.Xor(rule, z3.And(z3.Not(in2), z3.Not(in5))))
    zr = str(sol.check())
    need(mism == 0, 'support enumeration mismatch')
    need(hist == {1: 4, 2: 4, 5: 60, 10: 1980}, 'power-rank histogram')
    need(zr == 'unsat', 'z3 rule equivalence')
    return dict(support_patterns=1 << DEG, samples=2 << DEG, power_rank_histogram=hist, mismatches=mism,
                z3_rule_xor_not_in_proper_subfield=zr)


def fold_rank(b1, b2):
    p1, p2 = powers(b1, 4), powers(b2, 4)
    return rank(p1), rank([emul(x, y) for y in p2 for x in p1])


def fold_checks(rng):
    out = {}
    for name, idx, want in (('fp5', (0, 2, 4, 6, 8), (4, 5)), ('fp2', (0, 5), (2, 2)), ('fp', (0,), (1, 1))):
        got = fold_rank(span_elem(rng, idx), span_elem(rng, idx))
        out[name] = {'one_fold_rank': got[0], 'two_fold_rank': got[1], 'expected': list(want)}
        need(got == want, 'fold rank control ' + name)
    return out


def derivation_checks():
    n, res, r10, fr = 3000, 0, 0, 0
    for i in range(n):
        tr = hashlib.sha256(b'r7.7-transcript' + i.to_bytes(4, 'big')).digest()
        b1, c1 = select(candidates(tr, b'fold0'), 'fold')
        b2, c2 = select(candidates(tr, b'fold1'), 'fold')
        if not need(b1 is not None and b2 is not None, 'derivation exhausted counter'):
            break
        res += int(c1 > 0) + int(c2 > 0)
        r10 += int(power_rank(b1) == DEG)
        fr += int(fold_rank(b1, b2) == (4, DEG))
    need(r10 == n and fr == n, 'derived challenges not full rank')
    fp2c = (3, 0, 0, 0, 0, 7, 0, 0, 0, 0)
    fp5c = (1, 0, 4, 0, 0, 0, 0, 0, 9, 0)
    okc = (0, 0, 1, 0, 0, 2, 0, 0, 0, 0)
    sel = {'skips_fp2_then_fp5_candidate': select([fp2c, fp5c, okc], 'fold')[1] == 2,
           'rejects_after_cap': select([fp5c] * MAX_CTR + [okc], 'fold')[0] is None,
           'a0_skips_zero': select([ZERO, okc], 'nonzero')[1] == 1}
    need(all(sel.values()), 'selection controls')
    resample_log2 = math.log2(P ** 2 + P ** 5) - DEG * math.log2(P)
    return dict(transcripts=n, challenges=2 * n, resampled=res, power_rank10=r10, two_fold_rank10=fr,
                log2_subfield_hit_prob=round(resample_log2, 3), selection_controls=sel)


def encoding_checks(rng):
    e = tuple(rng.randrange(P) for _ in range(DEG))
    out = {'roundtrip': decode(encode(e)) == e}
    for name, bad in (('limb_eq_p', encode(e)[:-4] + P.to_bytes(4, 'little')), ('short', encode(e)[:-1])):
        try:
            decode(bad)
            out[name + '_rejected'] = False
        except ValueError:
            out[name + '_rejected'] = True
    out['bytes_per_value'] = len(encode(e))
    need(all(v for k, v in out.items() if k != 'bytes_per_value') and out['bytes_per_value'] == 40, 'encoding controls')
    return out


def budget_checks():
    F = load(F14_PATH, 'sit_bip_0501_sr1_f14_johnson_commit_term_audit')
    R = F.load_r74()
    sizes, length, bound, shifts, count_q = R.plan(N, MASKS)
    n0, layers = sizes[0], len(sizes)
    need(n0 == 262144 and bound == 36864 and Fraction(bound, n0) == Fraction(9, 64), 'R7.4 geometry')
    next_bound = R.plan(N, MASKS + 1)[2]
    need(next_bound > bound, 'mask headroom expected to be zero')
    rho = bound / n0
    sum_a = 4 * layers
    per = Fraction(-(-(2 ** 64) // P) * P, 2 ** 64)
    bias_log2 = DEG * math.log1p(float(per - 1)) / math.log(2)

    def la(m):
        return math.log2(math.sqrt(rho) * (1 + 1 / (2 * m)))

    def commit(m, d):
        return F.commit_log2(m, d, n0, rho, sum_a) + bias_log2

    def total(m, d, q, g):
        return F.lse(commit(m, d), q * la(m) - g)

    def minq(m, d, g):
        q = F.min_q(m, d, g, n0, rho, sum_a)
        if q is None or commit(m, d) >= -TARGET:
            return None
        while total(m, d, q, g) > -TARGET:
            q += 1
        while q > 1 and total(m, d, q - 1, g) <= -TARGET:
            q -= 1
        return q

    mgrid = [3 + 0.25 * i for i in range(1600)]
    prof = {}
    for d in (9, 10):
        for g in (0, 20):
            best = None
            for m in mgrid:
                q = minq(m, d, g)
                if q is not None and (best is None or q < best[0]):
                    best = (q, m)
            key = 'd%d_g%d' % (d, g)
            if not need(best is not None, 'no feasible profile ' + key):
                prof[key] = None
                continue
            q, m = best
            t = total(m, d, q, g)
            prof[key] = dict(min_q=q, m=m, total_log2=round(t, 3), slack_bits=round(-TARGET - t, 3),
                             best_total_at_q_minus_1_log2=round(min(total(mm, d, q - 1, g) for mm in mgrid), 3),
                             hiding_masks_ge_4q=MASKS >= 4 * q, est_upper_wire_bytes=F.ext_upper_est(q, d))
    p10, p9 = prof.get('d10_g20'), prof.get('d9_g20')
    if p10 and p9:
        need(p10['min_q'] == Q_ADOPTED, 'adopted q differs from computed minimum: %d' % p10['min_q'])
        need(p10['best_total_at_q_minus_1_log2'] > -TARGET, 'q - 1 unexpectedly feasible')
        need(p10['est_upper_wire_bytes'] < p9['est_upper_wire_bytes'], 'degree 10 should beat degree 9 on wire')
    octic_floor = F.commit_log2(3, 8, n0, rho, sum_a, const=False)
    need(octic_floor > -TARGET, 'octic floor should be infeasible')
    revealed = Q_ADOPTED * (4 + (layers - 1) * 4 * DEG) + length * DEG
    need(revealed < bound, 'mask dimension count exceeds D')
    est10 = p10['est_upper_wire_bytes'] if p10 else None
    return dict(geometry=dict(layer0_domain=n0, degree_bound_D=bound, rate='9/64', layers=layers, terminal_coefficients=length,
                              masks=MASKS, D_at_masks_plus_1=next_bound),
                bias_factor_log2=bias_log2, octic_johnson_floor_log2=round(octic_floor, 3), profiles=prof,
                mask_dimension_count=dict(q=Q_ADOPTED, revealed_fp_dims_upper=revealed, D=bound, slack=bound - revealed,
                                          note='necessary for hiding, not sufficient'),
                standard_spend_fit=dict(limit_wu=400000, overhead_wu=384, est_booleanity_wire_bytes=est10,
                                        est_headroom_bytes=(400000 - 384 - est10) if est10 else None))


def main():
    t0 = time.time()
    rng = random.Random(1246)
    out = {'spec': 'SIT-BIP-0501 R7.7 degree-10 challenge field and single-regime budget',
           'target': 'Red-Team SR1-F14 (Turn 1246); supersedes R7.5a/R7.5b', 'p': P}
    out['field'] = field_checks(rng)
    out['rule'] = rule_checks(rng)
    out['fold_rank_controls'] = fold_checks(rng)
    out['derivation'] = derivation_checks()
    out['encoding'] = encoding_checks(rng)
    out['budget'] = budget_checks()
    out['scope'] = ('Field, challenge rule, budget and encoding only. No degree-10 proof is built; wire figures are F14 linear '
                    'estimates from F13 measured base wires. Joint mask rank at q=146, HMAC relation and SR1-F8 complete weight remain open.')
    out['z3_version'] = z3.get_version_string()
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    b = out['budget']['profiles']
    print('PASS: w^10-11 irreducible (Lang + Ben-Or), Frobenius diagonal; rule == degree-10 minimal polynomial on all 1024 supports '
          '(Z3 unsat); %d derived challenges rank 10; d10 q=%d g=20 total 2^%.2f (q-1: 2^%.2f), d9 needs q=%d; '
          'd10 g0 q=%d; est wire d10 %d B vs d9 %d B; mask dims %d < D=%d'
          % (out['derivation']['challenges'], b['d10_g20']['min_q'], b['d10_g20']['total_log2'],
             b['d10_g20']['best_total_at_q_minus_1_log2'], b['d9_g20']['min_q'], b['d10_g0']['min_q'],
             b['d10_g20']['est_upper_wire_bytes'], b['d9_g20']['est_upper_wire_bytes'],
             out['budget']['mask_dimension_count']['revealed_fp_dims_upper'], out['budget']['geometry']['degree_bound_D']))


if __name__ == '__main__':
    main()
