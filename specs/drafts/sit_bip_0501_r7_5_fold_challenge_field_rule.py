#!/usr/bin/env python3
'''SIT-BIP-0501 R7.5: fold-challenge field rule for SR-1 FRI.

Closes the open condition from Red-Team SR1-F9 (Turn 1225).

R7.5a  Every Fiat-Shamir field challenge in SR-1 (a0, a1, a2 and every FRI
       fold challenge) is an element of E = F_p[w]/(w^4 - W), p = BabyBear.
R7.5b  A fold challenge beta is valid only if beta lies outside the subfield
       F_p2 = span(1, w^2), i.e. (c1, c3) != (0, 0). The verifier derives
       candidates H(tag || len(label) || label || transcript || ctr) for
       ctr = 0..255 and takes the first valid one; no valid candidate rejects
       the proof. a0 uses the same loop with the R7.3 test a0 != 0.
R7.5c  The R7.3 mask M may use base-field coefficients (the 1,088 B option on
       Turn 1203's 272-point count) once R7.5b holds.

Checks:
  1. x^4 - W is irreducible over F_p: gcd(x^4 - W, x^(p^2) - x) = 1.
  2. Rule <=> degree-4 minimal polynomial: base rank of {1,b,b^2,b^3} is 4
     exactly when R7.5b accepts (crafted classes and derived challenges).
  3. Simulator: for random targets in E^(d/4), solve for a base-field M with
     a0*fold_b(M) = target. Generic b: rank d, always solvable. b in F_p2:
     rank d/2. b in F_p: rank d/4. This is the layer-1 structural cause in
     Turn 1225; the full-view rank experiment is not repeated here.
  4. Derivation: 20,000 transcripts, counter resamples, cap control.
  5. Wire: upper bound on R7.4's 63,588 B (base challenges, Turn 1221)
     when every opened field value and terminal coefficient becomes quartic.
'''
import hashlib
import json
import math
import random
import sys
import time

P = 2013265921
TAG = b'SIT-BIP-0501/R7.5/challenge'
MAX_CTR = 256


def nonresidue():
    for a in range(2, 1000):
        if pow(a, (P - 1) // 2, P) == P - 1:
            return a
    raise SystemExit('no quadratic nonresidue found')


W = nonresidue()
ONE = (1, 0, 0, 0)
ZERO = (0, 0, 0, 0)


def emul(a, b):
    r = [0] * 7
    for i in range(4):
        if a[i]:
            for j in range(4):
                r[i + j] += a[i] * b[j]
    return tuple((r[k] + (W * r[k + 4] if k + 4 < 7 else 0)) % P for k in range(4))


def eadd(a, b):
    return tuple((x + y) % P for x, y in zip(a, b))


def escale(a, s):
    return tuple(x * s % P for x in a)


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


def irreducibility():
    f = [(-W) % P, 0, 0, 0, 1]
    xq = epow((0, 1, 0, 0), P * P)
    g = [xq[0], (xq[1] - 1) % P, xq[2], xq[3]]
    d = pgcd(f, g)
    return {'W': W, 'p_mod_4': P % 4,
            'W_is_nonsquare': pow(W, (P - 1) // 2, P) == P - 1,
            'gcd_degree_with_x_p2_minus_x': len(d) - 1,
            'irreducible': len(d) == 1}


def solve(A, t):
    n = len(A[0])
    m = [list(A[r]) + [t[r] % P] for r in range(len(A))]
    rank, pivots = 0, []
    for c in range(n):
        piv = next((i for i in range(rank, len(m)) if m[i][c]), None)
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        inv = pow(m[rank][c], P - 2, P)
        m[rank] = [x * inv % P for x in m[rank]]
        for i in range(len(m)):
            if i != rank and m[i][c]:
                f = m[i][c]
                m[i] = [(x - f * y) % P for x, y in zip(m[i], m[rank])]
        pivots.append(c)
        rank += 1
    if any(m[i][n] for i in range(rank, len(m))):
        return rank, None
    sol = [0] * n
    for r, c in enumerate(pivots):
        sol[c] = m[r][n]
    return rank, sol


def powers(b):
    pw = [ONE]
    for _ in range(3):
        pw.append(emul(pw[-1], b))
    return pw


def power_rank(b):
    return solve(powers(b), [0, 0, 0, 0])[0]


def rule_fold_ok(b):
    return bool(b[1] or b[3])


def select(cands, need):
    for ctr, b in enumerate(cands):
        if ctr >= MAX_CTR:
            break
        if need == 'fold' and rule_fold_ok(b):
            return b, ctr
        if need == 'nonzero' and any(b):
            return b, ctr
    return None, None


def candidates(transcript, label):
    for ctr in range(MAX_CTR):
        h = hashlib.sha256(TAG + bytes([len(label)]) + label + transcript + ctr.to_bytes(4, 'big')).digest()
        yield tuple(int.from_bytes(h[8 * i:8 * i + 8], 'big') % P for i in range(4))


def derive(transcript, label, need):
    return select(candidates(transcript, label), need)


def fold_base(M, b, a0):
    pw = powers(b)
    out = []
    for j in range(len(M) // 4):
        acc = ZERO
        for i in range(4):
            acc = eadd(acc, escale(pw[i], M[4 * j + i]))
        out.append(emul(a0, acc))
    return out


def fold_matrix(b, a0, d):
    coeff = [emul(a0, x) for x in powers(b)]
    A = [[0] * d for _ in range(d)]
    for j in range(d // 4):
        for i in range(4):
            for k in range(4):
                A[4 * j + k][4 * j + i] = coeff[i][k]
    return A


def simulate(b, a0, d, rng):
    target = [rng.randrange(P) for _ in range(d)]
    rank, sol = solve(fold_matrix(b, a0, d), target)
    match = False
    if sol is not None:
        match = [x for e in fold_base(sol, b, a0) for x in e] == target
    return {'rank': rank, 'solvable': sol is not None, 'fold_matches_target': match}


def rand_elem(rng, cls):
    while True:
        x = [rng.randrange(P) for _ in range(4)]
        if cls == 'fp':
            x[1] = x[2] = x[3] = 0
        elif cls == 'fp2':
            x[1] = x[3] = 0
            if x[2] == 0:
                continue
        elif cls == 'c1_only':
            x[3] = 0
            if x[1] == 0:
                continue
        elif cls == 'c3_only':
            x[1] = 0
            if x[3] == 0:
                continue
        return tuple(x)


def main():
    t0 = time.time()
    rng = random.Random(1225)
    fails = []
    out = {'spec': 'SIT-BIP-0501 R7.5 fold-challenge field rule', 'p': P,
           'target': 'Red-Team SR1-F9 (Turn 1225) condition on R7.3 base-field mask'}

    irr = irreducibility()
    out['field'] = irr
    if not (irr['irreducible'] and irr['W_is_nonsquare']):
        fails.append('x^4 - W not irreducible')

    expected = {'fp': 1, 'fp2': 2, 'c1_only': 4, 'c3_only': 4, 'uniform': 4}
    classes = {}
    for cls, want in expected.items():
        ranks, agree, n = {}, 0, 200
        for _ in range(n):
            if cls == 'uniform':
                b = tuple(rng.randrange(P) for _ in range(4))
            else:
                b = rand_elem(rng, cls)
            r = power_rank(b)
            ranks[r] = ranks.get(r, 0) + 1
            agree += int(rule_fold_ok(b) == (r == 4))
        classes[cls] = {'samples': n, 'rank_histogram': ranks, 'rule_agrees_with_rank4': agree,
                        'rule_accepts': rule_fold_ok(b)}
        if agree != n:
            fails.append(cls + ': rule disagrees with rank-4 test')
        if set(ranks) != {want}:
            fails.append(cls + ': unexpected power rank')
    out['power_rank_classes'] = classes

    sims = []
    for d in (64, 128):
        for _ in range(3):
            tr = rng.randbytes(32)
            b, _c = derive(tr, b'fold0', 'fold')
            a0, _c = derive(tr, b'a0', 'nonzero')
            s = simulate(b, a0, d, rng)
            s.update(d=d, beta_class='derived_generic', expected_rank=d)
            sims.append(s)
            if not (s['rank'] == d and s['solvable'] and s['fold_matches_target']):
                fails.append('generic simulator failed at d=%d' % d)
        for cls, want in (('fp2', d // 2), ('fp', d // 4)):
            b = rand_elem(rng, cls)
            a0, _c = derive(rng.randbytes(32), b'a0', 'nonzero')
            s = simulate(b, a0, d, rng)
            s.update(d=d, beta_class=cls, expected_rank=want)
            sims.append(s)
            if not (s['rank'] == want and not s['solvable']):
                fails.append('%s control did not show rank deficiency at d=%d' % (cls, d))
    out['simulator'] = sims

    n, resampled, rank4 = 20000, 0, 0
    for i in range(n):
        tr = hashlib.sha256(b'r7.5-transcript' + i.to_bytes(4, 'big')).digest()
        b, ctr = derive(tr, b'fold', 'fold')
        if b is None:
            fails.append('derivation exhausted counter')
            break
        resampled += int(ctr > 0)
        rank4 += int(power_rank(b) == 4)
    if rank4 != n:
        fails.append('derived fold challenge without rank 4')
    out['derivation'] = {'transcripts': n, 'resampled': resampled, 'rank4': rank4,
                         'log2_resample_prob_per_challenge': round(-2 * math.log2(P), 3),
                         'counter_cap': MAX_CTR}

    sel = {}
    b, ctr = select([(5, 0, 7, 0), (9, 0, 0, 0), (3, 2, 0, 0)], 'fold')
    sel['skips_two_subfield_candidates'] = ctr == 2
    b, ctr = select([(1, 0, 4, 0)] * MAX_CTR + [(1, 1, 1, 1)], 'fold')
    sel['rejects_after_cap'] = b is None
    b, ctr = select([ZERO, (0, 0, 0, 1)], 'nonzero')
    sel['a0_skips_zero'] = ctr == 1
    out['selection_controls'] = sel
    if not all(sel.values()):
        fails.append('selection control failed')

    r74 = {'header': 16, 'roots': 192, 'siblings': 56256, 'fields': 7088, 'terminal': 36}
    base_total = sum(r74.values())
    upper = r74['header'] + r74['roots'] + r74['siblings'] + 4 * r74['fields'] + 4 * r74['terminal']
    std_limit, overhead = 400000, 384
    out['wire'] = {'r7_4_turn_1221_base_challenge_bytes': base_total,
                   'quartic_challenge_upper_bound_bytes': upper,
                   'upper_bound_note': 'every opened field and terminal value counted at 16 B; layer-0 trace/mask values stay 4 B, so the true figure is lower',
                   'base_mask_bytes_turn_1203_count': 272 * 4,
                   'quartic_mask_bytes_turn_1203_count': 272 * 16,
                   'standard_spend_limit_wu': std_limit,
                   'spend_overhead_wu_turn_1218': overhead,
                   'headroom_for_remaining_sr1_components_bytes': std_limit - overhead - upper,
                   'zkboo_folded_turn_1218_bytes': 5525968,
                   'zkboo_fits_standard': 5525968 + overhead <= std_limit}
    if base_total != 63588:
        fails.append('R7.4 baseline mismatch')

    out['scope'] = ('Challenge-field rule and layer-1 fold surjectivity only. Full-view ranks are Turn 1225. '
                    'Wire figure is an upper bound, not a measured quartic proof. Soundness at 68 queries, '
                    'the HMAC relation and SR1-F8 complete-proof weight remain open.')
    out['elapsed_s'] = round(time.time() - t0, 2)
    out['status'] = 'FAIL' if fails else 'PASS'
    out['failures'] = fails
    print(json.dumps(out, indent=1, sort_keys=True))
    if fails:
        print('FAIL: ' + '; '.join(fails))
        sys.exit(1)
    print('PASS: x^4-W irreducible; rule accepts exactly rank-4 challenges; base mask reaches every folded target for generic beta (rank d), not for F_p2 (d/2) or F_p (d/4); %d/%d derived challenges rank 4, %d resamples' % (rank4, n, resampled))


if __name__ == '__main__':
    main()
