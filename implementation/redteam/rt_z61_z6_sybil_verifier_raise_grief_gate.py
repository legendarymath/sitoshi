#!/usr/bin/env python3
'''RT-Z6.1 (Red-Team): attack SIT-BIP-0002 Z6 (T2471) before adoption.

Z6 as stated in T2471: keep P2.1 (score = max(own, peer)) and P2.3 (V2 draws the peer); admit a
report only if every exact ratio is within 21/20 of its single drawn peer's ratio (peer_disagree
otherwise); merge votes only along submitter-submitter edges in the same epoch.

A1 Sybil-verifier raise. The attacker runs s_v V2 identities that only act as peers (never submit),
   so Z6 never merges them, plus s_r Sybil reporters. A Sybil reporter that draws a Sybil verifier
   passes the 21/20 test at any value and stays its own component. Two such components move the
   class price (2nd-highest component). Per epoch P[raise] = P[Bin(s_r, s_v/P) >= 2].
A2 Magnitude. With a Sybil peer the 21/20 test bounds nothing: Z3 admits score 3/2.
A3 Veto-lift griefing. A Sybil verifier drawn by an honest reporter returns a ratio above 21/20 * H
   and the honest report is rejected. Lift needs 3 admitted honest reports: P = (1 - s_v/P)^3.
Counter-rule P4 (intake only, 0 consensus bytes, no price/cap change):
  P4.1 V2 draws K=5 distinct peers per report; admit only if >= 3 of them agree with own within 21/20.
  P4.2 score = max(own, median of the 5 peer ratios).
  P4.3 a raise needs >= 3 components above the honest band and at least half of admitted components.
  P4.4 (= P3.3) the raise must recur in two consecutive epochs with fresh draws.
Z3: with >= 3 honest peers in [L, H], every P4 score is <= 21/20 * H, and two griefers cannot reject an
honest report when the honest spread H/L <= 21/20.
Model: peers drawn uniformly from a pool of P = 20 that excludes same-epoch submitters (the case most
favourable to Z6); honest ratios in [0.960, 1.000]; values are permille integers.
Remaining trust: V2 arch field, V2 draw randomness, V2 record of peer ratios, and a bounded Sybil
fraction in the peer pool. P4 scales with that fraction; it does not remove it.
'''
import json, random, sys, time
from fractions import Fraction as Fr
from math import comb, sqrt

T0 = time.time()
POOL = 20
K = 5
MAJ = 3
H = 3
LO, HI = 960, 1000
INFL = 1100
GRIEF = 1300
BAND_TOP = 1050  # 21/20 * HI
CHECKS = []


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def agree(a, b):
    lo, hi = min(a, b), max(a, b)
    return lo > 0 and 20 * hi <= 21 * lo


def z6_admit(own, peer):
    return max(own, peer) if agree(own, peer) else None


def p4_admit(own, peers):
    if len(peers) != K:
        return None
    if sum(1 for p in peers if agree(own, p)) < MAJ:
        return None
    return max(own, sorted(peers)[K // 2])


def z6_raise_event(scores):
    if len(scores) < 3:
        return False
    s = sorted(scores, reverse=True)
    return s[1] > BAND_TOP


def p4_raise_event(scores):
    hi = [x for x in scores if x > BAND_TOP]
    return len(hi) >= 3 and 2 * len(hi) >= len(scores)


def binom_tail(n, p, k):
    return sum(Fr(comb(n, i)) * p ** i * (1 - p) ** (n - i) for i in range(k, n + 1))


def binom_tail_f(n, p, k):
    return sum(comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(k, n + 1))


def hyper_tail(N, Kb, n, k):
    return Fr(sum(comb(Kb, i) * comb(N - Kb, n - i) for i in range(k, min(Kb, n) + 1)), comb(N, n))


def exact(s_v, s_r):
    q = Fr(s_v, POOL)
    p4 = hyper_tail(POOL, s_v, K, MAJ)
    return {'q': q, 'p4': p4,
            'z6_raise': binom_tail(s_r, q, 2), 'p4_raise': binom_tail(s_r, p4, 3),
            'z6_lift': (1 - q) ** H, 'p4_lift': (1 - p4) ** H}


def two_consec_within(p, E):
    a0, a1, done = 1.0, 0.0, 0.0
    for _ in range(E):
        done += a1 * p
        a0, a1 = (a0 + a1) * (1 - p), a0 * p
    return done


def simulate(rule, mode, s_v, s_r, n, seed):
    rng = random.Random(seed)

    def hv():
        return rng.randint(LO, HI)

    def peer_val(idx, reporter):
        if idx >= s_v:
            return hv()
        if mode == 'grief':
            return GRIEF
        return INFL if reporter == 'sybil' else hv()

    def admit(own, reporter):
        if rule == 'z6':
            return z6_admit(own, peer_val(rng.randrange(POOL), reporter))
        return p4_admit(own, [peer_val(i, reporter) for i in rng.sample(range(POOL), K)])

    hits = 0
    for _ in range(n):
        scores = []
        honest_ok = 0
        for _j in range(H):
            sc = admit(hv(), 'honest')
            if sc is not None:
                scores.append(sc)
                honest_ok += 1
        if mode == 'grief':
            hits += 1 if honest_ok >= 3 else 0
            continue
        for _j in range(s_r):
            sc = admit(INFL, 'sybil')
            if sc is not None:
                scores.append(sc)
        ev = z6_raise_event(scores) if rule == 'z6' else p4_raise_event(scores)
        hits += 1 if ev else 0
    return hits


def mc_ok(hits, n, p):
    p = float(p)
    if p == 0.0:
        return hits == 0, 0.0
    if p == 1.0:
        return hits == n, 0.0
    sd = sqrt(p * (1 - p) / n)
    z = abs(hits / n - p) / sd
    return z <= 5.0, round(z, 3)


def z3_lemmas():
    import z3
    out = {}

    def ag(a, b):
        return z3.And(20 * a <= 21 * b, 20 * b <= 21 * a)

    own, peer = z3.Reals('own peer')
    s = z3.Solver()
    s.add(own > 0, peer > 0, ag(own, peer))
    s.add(z3.If(own >= peer, own, peer) >= z3.RealVal('3/2'))
    out['L1'] = str(s.check())

    ps = z3.Reals('p0 p1 p2 p3 p4')
    m, o, L, Hh = z3.Reals('m o L H')
    s2 = z3.Solver()
    s2.add(L > 0, L <= Hh, o > 0)
    for p in ps:
        s2.add(p > 0)
    for p in ps[:3]:
        s2.add(p >= L, p <= Hh)
    s2.add(z3.Or([m == p for p in ps]))
    s2.add(z3.Sum([z3.If(p <= m, 1, 0) for p in ps]) >= 3)
    s2.add(z3.Sum([z3.If(p >= m, 1, 0) for p in ps]) >= 3)
    s2.add(z3.Sum([z3.If(ag(o, p), 1, 0) for p in ps]) >= 3)
    s2.add(20 * z3.If(o >= m, o, m) > 21 * Hh)
    out['L2'] = str(s2.check())

    o3, g3, L3, H3 = z3.Reals('o3 g3 L3 H3')
    s3 = z3.Solver()
    s3.add(L3 > 0, L3 <= H3, o3 >= L3, o3 <= H3, 20 * g3 > 21 * H3, ag(o3, g3))
    out['L3'] = str(s3.check())

    qs = z3.Reals('q0 q1 q2 q3 q4')
    o4, L4, H4 = z3.Reals('o4 L4 H4')
    s4 = z3.Solver()
    s4.add(L4 > 0, L4 <= H4, 20 * H4 <= 21 * L4, o4 >= L4, o4 <= H4)
    for p in qs:
        s4.add(p > 0)
    for p in qs[:3]:
        s4.add(p >= L4, p <= H4)
    s4.add(z3.Sum([z3.If(ag(o4, p), 1, 0) for p in qs]) < 3)
    out['L4'] = str(s4.check())
    return out


def main():
    report = {'rule_under_attack': 'SIT-BIP-0002 R6.5 Z6 (T2471; ran FAIL 21/23, not merged)',
              'model': {'pool': POOL, 'peers_per_report_p4': K, 'agree_majority_p4': MAJ,
                        'honest_reporters': H, 'honest_permille': [LO, HI], 'sybil_inflate': INFL,
                        'grief_value': GRIEF, 'band_top': BAND_TOP,
                        'pool_excludes_submitters': True}}
    check('unit_z6_sybil_pair_admitted_at_1100', z6_admit(INFL, INFL) == INFL)
    check('unit_z6_griefer_rejects_honest', z6_admit(980, GRIEF) is None)
    check('unit_p4_honest_survives_two_griefers', p4_admit(980, [GRIEF, GRIEF, 990, 970, 1000]) == 1000)
    check('unit_p4_sybil_with_two_sybil_peers_rejected', p4_admit(INFL, [INFL, INFL, 990, 970, 1000]) is None)

    base = exact(4, 2)
    ten = exact(4, 10)
    check('a1_q_is_1_5', base['q'] == Fr(1, 5), str(base['q']))
    check('p4_three_of_five_sybil_is_31_969', base['p4'] == Fr(31, 969), str(base['p4']))
    check('a1_z6_raise_two_reporters_is_1_25', base['z6_raise'] == Fr(1, 25), str(base['z6_raise']))
    check('p4_raise_two_reporters_impossible', base['p4_raise'] == 0, str(base['p4_raise']))
    check('a1_z6_raise_ten_reporters_gt_0_6', ten['z6_raise'] > Fr(3, 5), float(ten['z6_raise']))
    check('p4_raise_ten_reporters_lt_0_005', ten['p4_raise'] < Fr(1, 200), float(ten['p4_raise']))
    check('a3_z6_lift_is_64_125', base['z6_lift'] == Fr(64, 125), str(base['z6_lift']))
    check('p4_lift_gt_0_9', base['p4_lift'] > Fr(9, 10), float(base['p4_lift']))

    life = {}
    for E in (52, 520):
        for s_r in (2, 10):
            ex = exact(4, s_r)
            life['E%d_sr%d' % (E, s_r)] = {
                'z6': round(two_consec_within(float(ex['z6_raise']), E), 6),
                'p4': round(two_consec_within(float(ex['p4_raise']), E), 8)}
    report['lifetime_two_consecutive_raise'] = life
    check('a1_z6_lifetime_520_sr2_gt_0_4', life['E520_sr2']['z6'] > 0.4, life['E520_sr2'])
    check('a1_z6_lifetime_52_sr10_gt_0_99', life['E52_sr10']['z6'] > 0.99, life['E52_sr10'])
    check('p4_lifetime_520_sr10_lt_0_01', life['E520_sr10']['p4'] < 0.01, life['E520_sr10'])

    need_z6 = next((s for s in range(2, 41) if binom_tail(s, Fr(1, 5), 2) >= Fr(1, 2)), None)
    p4f = float(base['p4'])
    need_p4 = next((s for s in range(3, 400) if binom_tail_f(s, p4f, 3) >= 0.5), None)
    report['sybil_reporters_for_half_epoch_raise_f_1_5'] = {'z6': need_z6, 'p4': need_p4}
    check('a1_z6_half_raise_needs_le_9_reporters', need_z6 is not None and need_z6 <= 9, need_z6)
    check('p4_half_raise_needs_ge_50_reporters', need_p4 is not None and need_p4 >= 50, need_p4)

    grid = []
    for s_v in (2, 4, 5):
        for s_r in (2, 4, 10):
            ex = exact(s_v, s_r)
            grid.append({'f': str(Fr(s_v, POOL)), 's_r': s_r,
                         'z6_raise': round(float(ex['z6_raise']), 6),
                         'p4_raise': round(float(ex['p4_raise']), 8),
                         'z6_lift': round(float(ex['z6_lift']), 4),
                         'p4_lift': round(float(ex['p4_lift']), 4)})
    report['grid'] = grid
    check('p4_never_worse_on_grid',
          all(g['p4_raise'] <= g['z6_raise'] and g['p4_lift'] >= g['z6_lift'] for g in grid))

    N = 40000
    mc = {}
    scen = [('z6', 'raise', 4, 2, base['z6_raise']), ('p4', 'raise', 4, 2, base['p4_raise']),
            ('z6', 'raise', 4, 10, ten['z6_raise']), ('p4', 'raise', 4, 10, ten['p4_raise']),
            ('z6', 'grief', 4, 0, base['z6_lift']), ('p4', 'grief', 4, 0, base['p4_lift'])]
    for i, (rule, mode, s_v, s_r, p) in enumerate(scen):
        hits = simulate(rule, mode, s_v, s_r, N, 7000 + i)
        ok, z = mc_ok(hits, N, p)
        key = '%s_%s_sr%d' % (rule, mode, s_r)
        mc[key] = {'hits': hits, 'n': N, 'exact': round(float(p), 6), 'z': z}
        check('mc_' + key, ok, mc[key])
    report['monte_carlo'] = mc

    try:
        zl = z3_lemmas()
    except Exception as e:
        zl = {'error': repr(e)}
    report['z3'] = zl
    check('z3_L1_z6_sybil_peer_admits_1_5x_sat', zl.get('L1') == 'sat', zl.get('L1'))
    check('z3_L2_p4_score_le_21_20_H_unsat', zl.get('L2') == 'unsat', zl.get('L2'))
    check('z3_L3_z6_one_griefer_rejects_every_honest_unsat', zl.get('L3') == 'unsat', zl.get('L3'))
    check('z3_L4_p4_two_griefers_cannot_reject_honest_unsat', zl.get('L4') == 'unsat', zl.get('L4'))

    report['counter_rule_P4'] = {
        'P4.1': 'V2 draws 5 distinct peers per report; admit only if >= 3 agree with own within 21/20',
        'P4.2': 'score = max(own, median of the 5 peer ratios)',
        'P4.3': 'raise needs >= 3 components above band and >= half of admitted components',
        'P4.4': 'raise must recur in two consecutive epochs with fresh draws (= P3.3)',
        'cost': '5 peer re-measurements per report instead of 1',
        'limit': 'still scales with the Sybil share of the peer pool; V2 must bound it'}
    report['veto_effect'] = ('Z6 is not adoptable as written: Sybil peers that never submit raise prices '
                             '(1/25 per epoch at f=1/5 with 2 reporters) and grief veto lifts (0.512). '
                             'SIT-BIP-0002 veto stands on R6.5: physical arm64/apple_m/riscv64 reports, '
                             'adoption of P3.1-P3.3 plus P4 (or equivalent), and V2 peer_ok provenance.')
    report['scope'] = ('Intake-rule model only, 0 consensus bytes. Exact rational probabilities, seeded '
                       'Monte Carlo of the admission code, Z3 lemmas. No timing claims.')
    passed = sum(1 for c in CHECKS if c['ok'])
    report['checks_passed'] = passed
    report['checks_total'] = len(CHECKS)
    report['failures'] = [c for c in CHECKS if not c['ok']]
    ok = passed == len(CHECKS)
    report['token'] = 'RTZ61_Z6_SYBIL_VERIFIER_RAISE_AND_GRIEF' if ok else 'RTZ61_FAIL'
    report['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(report, indent=1, default=str))
    print('%s: RT-Z6.1 | %s | z6_raise(sr2)=%s p4=%s | z6_lift=%s p4_lift=%.4f | %d/%d checks' % (
        'PASS' if ok else 'FAIL', report['token'], base['z6_raise'], base['p4_raise'],
        base['z6_lift'], float(base['p4_lift']), passed, len(CHECKS)))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
