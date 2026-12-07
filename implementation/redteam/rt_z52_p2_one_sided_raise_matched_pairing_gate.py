#!/usr/bin/env python3
'''RT-Z5.2 (Red-Team): attack counter-rule P2 (RT-Z5.1, T2460) before Z5.2 adopts it.

P2.1 scores max(submitter, peer). That bounds LOWERING only.
  A1 Two Sybils that V2 pairs with two DIFFERENT honest peers land in two components. Each component
     scores the Sybil's inflated value, so the class price (2nd-highest component) rises. Z2/Z4 prices
     only ratchet up, so the raise persists.
  A2 A Sybil never has to submit: drawn as the peer of an honest submitter, its inflated peer ratios
     become that honest submission's P2.1 score.
  A3 Magnitude: P2 places no ceiling on the typed ratio (1.50x run, compared with the 395,009 WU Z4 cap).
  L1 Liveness: if V2 draws peers from the same class's reporter pool (P2.3), the agent--peer graph is a
     random functional graph and P2.2 rarely yields 3 components, so honest classes rarely reach quorum.
Counter-rule P3 (veto-lift intake only, 0 consensus bytes, no price/cap change):
  P3.1 two-sided agreement: reject a submission unless, for every row and for each component
       (ref, first) of that row, max(own,peer) <= (1+tau)*min(own,peer), tau = 1/10; score at the max (as P2.1).
       (Each row is a pair (ref_ratio, first_ratio) = ratios_at(m); both scale with m, so components must be
       compared own-vs-peer individually -- dividing ref by first would cancel m.)
  P3.2 matched pairing: V2 draws a uniformly random perfect matching of the class's epoch reporters
       (one triple if odd); components are the matched groups; quorum counts groups (as P2.2).
  P3.3 a raise above the current price applies only if two consecutive epochs (fresh matchings) show it.
Limits: tau must exceed genuine same-class spread, which needs the T-R65-K2-XCPU physical reports.
Still trusts the V2 arch field, the V2 draw and the V2 record of peer ratios.
'''
import importlib.util, json, random, sys, time, traceback
from fractions import Fraction as Fr
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
RTZ51_PATH = HERE / 'rt_z51_z5_sybil_peer_ring_gate.py'
TAU = Fr(1, 10)
QUORUM = 3  # components per class, per RT-Z5.1 order-statistic table (h+s >= 3)
Z4_OVIP_CAP_WU = 395009
CHECKS = []
R = None
REQ = []
TARGET = 'arm64'


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load():
    global R, REQ, TARGET
    spec = importlib.util.spec_from_file_location('rtz51_for_rtz52', str(RTZ51_PATH))
    R = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(R)
    ok = R.setup()
    REQ = list(R.Z4.G.REQUIRED)
    TARGET = 'arm64' if 'arm64' in REQ else REQ[0]
    return bool(ok)


def comps_of(v):
    '''Row value -> tuple of Fractions. A row is [ref_ratio, first_ratio] (RT22.ratios_at); a scalar is 1-tuple.'''
    if isinstance(v, (list, tuple)):
        return tuple(Fr(x) for x in v)
    return (Fr(v),)


def disagreement(it, r):
    '''Worst component-wise max(own,peer)/min(own,peer) over all rows; None if not comparable.'''
    own = it['receipt']['ratios']
    peer = r.get('peer_ratios') or {}
    worst = Fr(1)
    for row, v in own.items():
        if row not in peer:
            return None
        a, b = comps_of(v), comps_of(peer[row])
        if len(a) != len(b):
            return None
        for x, y in zip(a, b):
            if x < 0 or y < 0:
                return None
            if x == y:
                continue
            lo, hi = min(x, y), max(x, y)
            if lo == 0:
                return None
            worst = max(worst, hi / lo)
    return worst


def p3_filter(pairs, tau=TAU):
    keep, rej = [], []
    for it, r in pairs:
        d = disagreement(it, r)
        if d is None or d > 1 + tau:
            rej.append(it['submitter'])
        else:
            keep.append((it, r))
    return keep, rej


def p3_score(state, pairs):
    keep, rej = p3_filter(pairs)
    z, comps, _ = R.p2_score(state, keep)
    return z, comps, rej


def base(tag):
    return R.honest(tag, [c for c in REQ if c != TARGET])


def arm(tag, ms=('0.97', '0.96', '0.95'), peers=None):
    out = []
    for j, m in enumerate(ms):
        a = 'h-%s-arm-%d' % (tag, j)
        p, pm = a + '-vp', None
        if peers and peers[j]:
            p, pm = peers[j]
        it = R.item(TARGET, a, Fr(m), p)
        out.append((it, R.rec(it, p, peer_m=None if pm is None else Fr(pm))))
    return out


def syb(specs):
    out = []
    for a, m, p, pm in specs:
        it = R.item(TARGET, a, Fr(m), p)
        out.append((it, R.rec(it, p, peer_m=Fr(pm))))
    return out


def a1_pairs(tag, m0, m1):
    return base(tag) + arm(tag) + syb([('syb-%s-0' % tag, m0, 'h-%s-arm-0' % tag, '0.97'),
                                       ('syb-%s-1' % tag, m1, 'h-%s-arm-1' % tag, '0.96')])


def factor(z):
    F = {'ref': dict(R.Z4.G.F10_REF), 'first': dict(R.Z4.G.F10_FIRST)}
    best = Fr(1)
    for f in ('ref', 'first'):
        for r in F[f]:
            if F[f][r] > 0:
                best = max(best, Fr(z[f][r]) / Fr(F[f][r]))
    return best


def probe():
    it = R.item(TARGET, 'probe', Fr(1), 'probe-vp')
    d1 = disagreement(it, R.rec(it, 'probe-vp', peer_m=Fr(105, 100)))
    d0 = disagreement(it, R.rec(it, 'probe-vp'))
    check('p3_disagreement_metric_is_ratio_of_m', d1 == Fr(105, 100) and d0 == 1, [str(d1), str(d0)])
    return {'peer_1_05_vs_own_1_00': str(d1), 'self': str(d0)}


def a1():
    zc, _, _ = R.z5_score(R.Z5.init(), base('a1c') + arm('a1c'))
    check('a1_control_honest_clears_at_f10_no_raise', zc['veto_clears'] and R.Z5.at_f10(zc) and not R.raised(zc))
    pairs = a1_pairs('a1', '1.10', '1.11')
    z5, _, _ = R.z5_score(R.Z5.init(), pairs)
    zp, comps, _ = R.p2_score(R.Z5.init(), pairs)
    zq, _, rej = p3_score(R.Z5.init(), pairs)
    check('a1_z5_raises_sanity', len(R.raised(z5)) > 0)
    check('a1_p2_two_sybils_with_honest_peers_raise', len(R.raised(zp)) > 0,
          {'raised_rows': len(R.raised(zp)), 'components_target': sum(1 for c in comps if c['cpu_class'] == TARGET)})
    check('a1_p3_rejects_both_and_clears_at_f10', {'syb-a1-0', 'syb-a1-1'} <= set(rej) and zq['veto_clears']
          and R.Z5.at_f10(zq) and not R.raised(zq), {'rej': rej, 'raised': len(R.raised(zq))})
    return {'p2_raised_rows': len(R.raised(zp)), 'p2_factor': float(factor(zp)),
            'p2_ovip_first': R.raised(zp).get('first/OV-Ip'), 'p3_rejected': rej, 'p3_raised_rows': len(R.raised(zq))}


def a1b():
    pairs = a1_pairs('a1b', '1.06', '1.05')
    zq, _, rej = p3_score(R.Z5.init(), pairs)
    k = 1 + TAU
    zb, _, _ = R.z5_score(R.Z5.init(), base('a1bb') + arm('a1bb', ms=(Fr('0.97') * k, Fr('0.96') * k, '0.95')))
    over = [(f, r, zq[f][r], zb[f][r]) for f in ('ref', 'first') for r in zq[f] if zq[f][r] > zb[f][r]]
    check('a1b_p3_within_tau_accepted_and_bounded_by_honest_x_1_1', not rej and not over, {'rej': rej, 'over': over[:4]})
    return {'p3_accepted': not rej, 'p3_factor': float(factor(zq)), 'bound_factor': float(factor(zb)), 'rows_over_bound': len(over)}


def a2():
    pairs = base('a2') + arm('a2', peers=[('syb-a2-P', '1.10'), ('syb-a2-Q', '1.11'), None])
    zp, _, _ = R.p2_score(R.Z5.init(), pairs)
    zq, _, rej = p3_score(R.Z5.init(), pairs)
    check('a2_p2_peer_only_sybils_raise', len(R.raised(zp)) > 0, {'raised_rows': len(R.raised(zp))})
    check('a2_p3_no_raise', not R.raised(zq), {'rej': rej})
    return {'p2_raised_rows': len(R.raised(zp)), 'p3_rejected_honest': rej, 'p3_veto_clears': zq['veto_clears'],
            'note': 'P3 suppresses (liveness cost), never raises'}


def a3(f_a1):
    pairs = a1_pairs('a3', '1.50', '1.51')
    zp, _, _ = R.p2_score(R.Z5.init(), pairs)
    zq, _, rej = p3_score(R.Z5.init(), pairs)
    fp = factor(zp)
    ov = R.raised(zp).get('first/OV-Ip')
    check('a3_p2_raise_grows_with_typed_ratio', fp > 1 and fp >= Fr(f_a1), {'factor': float(fp), 'a1_factor': f_a1})
    check('a3_p3_no_raise', not R.raised(zq), {'rej': rej})
    return {'p2_factor': float(fp), 'p2_ovip_first': ov,
            'p2_ovip_first_exceeds_z4_cap_395009': bool(ov and ov[1] > Z4_OVIP_CAP_WU), 'p3_raised_rows': len(R.raised(zq))}


def z3_lemmas():
    import z3
    x, p = z3.Reals('x p')
    k = z3.RealVal('11/10')
    s = z3.If(x >= p, x, p)
    acc = z3.And(x > 0, p > 0, z3.If(x >= p, x <= k * p, p <= k * x))
    out = {}
    for name, f in (('p3_raise_above_1_1p', z3.And(acc, s > k * p)), ('p3_score_below_p', z3.And(acc, s < p)),
                    ('p2_raise_above_2p', z3.And(x > 0, p > 0, s > 2 * p))):
        sv = z3.Solver()
        sv.add(f)
        out[name] = str(sv.check())
    check('z3_p3_score_in_p_to_1_1p', out['p3_raise_above_1_1p'] == 'unsat' and out['p3_score_below_p'] == 'unsat', out)
    check('z3_p2_unbounded_above', out['p2_raise_above_2p'] == 'sat', out)
    out['version'] = z3.get_version_string()
    return out


def find(par, x):
    while par[x] != x:
        par[x] = par[par[x]]
        x = par[x]
    return x


def mc_p2(h, s, trials, rng):
    n = h + s
    live = rz = lo = 0
    for _ in range(trials):
        par = list(range(n))
        for i in range(n):
            j = rng.randrange(n - 1)
            j += j >= i
            a, b = find(par, i), find(par, j)
            if a != b:
                par[max(a, b)] = min(a, b)
        comps = {}
        for i in range(n):
            comps.setdefault(find(par, i), []).append(i)
        C = len(comps)
        T = sum(1 for m in comps.values() if any(x >= h for x in m))
        P = sum(1 for m in comps.values() if all(x >= h for x in m))
        if C >= QUORUM:
            live += 1
            rz += T >= 2
            lo += (C - P) <= 1
    return [round(live / trials, 4), round(rz / trials, 4), round(lo / trials, 4)]


def p3_groups(n, rng):
    order = list(range(n))
    rng.shuffle(order)
    g = [order[i:i + 2] for i in range(0, n - 1, 2)]
    if n % 2 == 1:
        if g:
            g[-1].append(order[-1])
        else:
            g = [[order[0]]]
    return g


def mc_p3(h, s, trials, rng):
    def epoch():
        g = p3_groups(h + s, rng)
        return len(g), sum(1 for m in g if all(x >= h for x in m)), sum(1 for m in g if all(x < h for x in m))
    live = rz = rz2 = lo = sup = 0
    for _ in range(trials):
        C, SS, PH = epoch()
        r = C >= QUORUM and SS >= 2
        rz += r
        if r:
            C2, SS2, _ = epoch()
            rz2 += C2 >= QUORUM and SS2 >= 2
        lo += C >= QUORUM and C - SS <= 1
        live += C >= QUORUM
        sup += PH >= QUORUM
    t = float(trials)
    return [round(live / t, 4), round(rz / t, 4), round(rz2 / t, 4), round(lo / t, 4), round(sup / t, 4)]


def monte_carlo(trials=5000, seed=2462):
    rng = random.Random(seed)
    p2, p3 = {}, {}
    for h in range(2, 9):
        for s in range(0, 5):
            p2['%d,%d' % (h, s)] = mc_p2(h, s, trials, rng)
            p3['%d,%d' % (h, s)] = mc_p3(h, s, trials, rng)
    check('mc_p2_single_sybil_never_raises', all(p2['%d,1' % h][1] == 0 for h in range(2, 9)))
    p2_live_max = max(p2['%d,0' % h][0] for h in range(2, 9))
    check('mc_p2_inpool_honest_liveness_below_25pct', p2_live_max < 0.25, {'max_live_h2_8': p2_live_max})
    check('mc_p3_honest_liveness_exact', all(p3['%d,0' % h][0] == (1.0 if h >= 6 else 0.0) for h in range(2, 9)),
          {h: p3['%d,0' % h][0] for h in range(2, 9)})
    bad = [k for k, v in p3.items() if int(k.split(',')[1]) <= 3 and (v[1] or v[3])]
    check('mc_p3_zero_unbounded_raise_or_lower_for_s_le_3', not bad, bad[:4])
    s4 = {h: {'raise': p3['%d,4' % h][1], 'raise_2_epoch': p3['%d,4' % h][2], 'lower': p3['%d,4' % h][3]} for h in range(2, 9)}
    return {'trials_per_cell': trials, 'quorum_components': QUORUM, 'p2_inpool_[live,raise,lower]': p2,
            'p3_[live,raise,raise_2epoch,lower,live_if_sybils_suppress]': p3, 'p2_inpool_max_honest_live': p2_live_max,
            'p3_s4_residual': s4}


def honest_fuzz(epochs=200, seed=2462):
    rng = random.Random(seed)
    st = {'epochs': epochs, 'mismatch': 0, 'clears': 0, 'p3_rejects': 0}
    for e in range(epochs):
        pairs = []
        for c in REQ + (['x86_64'] if rng.random() < 0.5 else []):
            for j, mm in enumerate(rng.sample(range(80, 151), rng.randint(3, 5))):
                m = Fr(mm, 100)
                a = 'fz2-%d-%s-%d' % (e, c, j)
                it = R.item(c, a, m, a + '-vp')
                pairs.append((it, R.rec(it, a + '-vp', peer_m=m - Fr(rng.randint(0, 3), 100))))
        za, _, _ = R.z5_score(R.Z5.init(), pairs)
        zb, _, rej = p3_score(R.Z5.init(), pairs)
        st['p3_rejects'] += len(rej)
        if (za['ref'], za['first'], za['veto_clears']) != (zb['ref'], zb['first'], zb['veto_clears']):
            st['mismatch'] += 1
        st['clears'] += int(za['veto_clears'])
    check('p3_equals_z5_on_honest_fuzz', st['mismatch'] == 0 and st['p3_rejects'] == 0 and 0 < st['clears'] < epochs, st)
    return st


def main():
    rep = {'gate': 'RT-Z5.2', 'target': 'RT-Z5.1 counter-rule P2 (T2460), proposed for SIT-BIP-0002 Z5.2'}
    try:
        ok = check('modules_loaded', load())
    except Exception:
        ok = check('modules_loaded', False, traceback.format_exc()[-600:])
    if ok:
        try:
            rep['target_class'] = TARGET
            rep['probe'] = probe()
            rep['a1_sybils_with_distinct_honest_peers'] = r1 = a1()
            rep['a1b_p3_within_tau_bound'] = a1b()
            rep['a2_sybils_as_drawn_peers_only'] = a2()
            rep['a3_magnitude'] = a3(r1['p2_factor'])
            rep['z3'] = z3_lemmas()
            rep['monte_carlo'] = monte_carlo()
            rep['p3_honest_equivalence'] = honest_fuzz()
        except Exception:
            check('run_completed', False, traceback.format_exc()[-800:])
    fails = [c for c in CHECKS if not c['ok']]
    token = 'RTZ52_P2_ONE_SIDED_RAISE_P3_TWO_SIDED_MATCHED' if not fails else 'RTZ52_FAIL'
    rep.update({
        'p3_rule': 'P3.1 reject unless every row and each component (ref, first) has max(own,peer) <= 1.1*min(own,peer), score max; P3.2 V2 random perfect matching per class (one triple if odd), quorum counts groups; P3.3 raises apply only if two consecutive epochs show them.',
        'veto_effect': 'Veto stands. Blockers: (1) real arm64/apple_m/riscv64 reports (T-R65-K2-XCPU), which must also show same-class spread < tau; (2) Z5.2 must adopt P3.1-P3.3 or equivalent, not P2 alone; (3) V2 must emit peer_ok, peer exact ratios and the matching draw.',
        'scope': 'Deterministic intake-policy analysis + Monte Carlo of peer-draw graphs; no timing. 0 consensus bytes; no F10 price, cap or Z4 freeze changed. Loads RT-Z5.1/Z5/Z4/K1 unmodified.',
        'checks_passed': len(CHECKS) - len(fails),
        'checks_total': len(CHECKS),
        'failures': [{'name': c['name'], 'detail': str(c['detail'])[:600]} for c in fails],
        'token': token,
        'runtime_s': round(time.time() - T0, 2),
    })
    print(json.dumps(rep, indent=1, default=str))
    a1r = rep.get('a1_sybils_with_distinct_honest_peers', {})
    a3r = rep.get('a3_magnitude', {})
    mcr = rep.get('monte_carlo', {})
    print('%s: RT-Z5.2 | %s | a1_p2_raised=%s a3_factor=%s a3_over_cap=%s | p2_inpool_live_max=%s | %d/%d checks' % (
        'PASS' if not fails else 'FAIL', token, a1r.get('p2_raised_rows'), a3r.get('p2_factor'),
        a3r.get('p2_ovip_first_exceeds_z4_cap_395009'), mcr.get('p2_inpool_max_honest_live'),
        rep['checks_passed'], rep['checks_total']))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
