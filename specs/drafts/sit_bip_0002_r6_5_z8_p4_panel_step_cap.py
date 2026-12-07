#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Z8: adopt Red-Team counter-rule P4 (RT-Z6.1, T2483) on top of Z7, add a checked panel
draw and a 21/20 step cap on every confirmed raise.

Z7 (T2481) adopted P3. RT-Z6.1 then showed that one drawn peer lets never-submitting Sybil peers raise prices
(1/25 per epoch at f = 1/5) and grief veto lifts (64/125). Z8 imports P4 instead of competing:
  Z8.1 = P4.1 + P4.2 verbatim: RT-Z6.1 p4_admit() is imported, not copied. V2 draws K = 5 distinct peers;
       a report is admitted only if >= 3 agree with own within 21/20; score = max(own, median of the 5).
  Z8.2 panel draw made checkable: exactly 5 peer ids, distinct, none equal to the reporter, none in the
       reporter's Z7.2 match_group, all from the report's draw_epoch and cpu_class, positive integer ratios.
       Violations reject with panel_size, panel_duplicate, panel_self, panel_in_match_group,
       panel_epoch_split, panel_class_mismatch or panel_ratio.
  Z8.3 = P4.3 verbatim against the committed price c: a raise event needs >= 3 admitted scores above
       21/20 * c and at least half of all admitted scores; candidate = 3rd-highest admitted score.
  Z8.4 = P3.3 / Z7.3 two-epoch confirmation plus a step cap:
       applied = min(max(c, min(prev, now)), floor(21 c / 20)).
       A Sybil quorum that wins one lucky pair of epochs moves a price by at most 5%, not by its chosen ratio;
       an honest slower class still converges because each confirmed epoch adds one step.
Scope: veto-lift intake only, 0 consensus bytes; F10 prices, 395,009 WU cap and Z4 freeze unchanged. Trusts the
V2 arch field, draw randomness and peer-ratio record, and a bounded Sybil share of the peer pool (threshold()
reports the largest share each pool size tolerates).
'''
import hashlib, importlib.util, json, random, subprocess, sys, time, traceback
from fractions import Fraction as Fr
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RT61_PATH = ROOT / 'implementation' / 'redteam' / 'rt_z61_z6_sybil_verifier_raise_grief_gate.py'
Z7_PATH = HERE / 'sit_bip_0002_r6_5_z7_p3_matched_intake.py'
RT61_TOKEN = 'RTZ61_Z6_SYBIL_VERIFIER_RAISE_AND_GRIEF'
Z7_TOKEN = 'Z7_P3_MATCHED_INTAKE_ADOPTED'
EPOCHS = 520
BIG = 1500
CHECKS = []
M = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load():
    global M
    spec = importlib.util.spec_from_file_location('rtz61_for_z8', str(RT61_PATH))
    M = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(M)
    need = ('p4_admit', 'p4_raise_event', 'agree', 'exact', 'hyper_tail', 'binom_tail_f',
            'two_consec_within', 'mc_ok', 'z3_lemmas')
    return all(hasattr(M, n) for n in need) and (M.K, M.MAJ, M.POOL, M.H) == (5, 3, 20, 3)


def mkrep(agent, own, ratios, ids=None, group=None, epoch='e', cls='arm64'):
    if ids is None:
        ids = ['%s-p%d' % (agent, i) for i in range(len(ratios))]
    return {'agent': agent, 'own': own, 'cpu_class': cls, 'draw_epoch': epoch,
            'match_group': list(group) if group else [agent, agent + '-m'],
            'panel': [{'id': i, 'ratio': r, 'draw_epoch': epoch, 'cpu_class': cls} for i, r in zip(ids, ratios)]}


def draw_reason(rep):
    panel = rep.get('panel')
    if not isinstance(panel, list) or len(panel) != M.K:
        return 'panel_size'
    ids = [p.get('id') for p in panel]
    if len(set(ids)) != len(ids):
        return 'panel_duplicate'
    if rep.get('agent') in ids:
        return 'panel_self'
    if set(ids) & set(rep.get('match_group') or []):
        return 'panel_in_match_group'
    if any(p.get('draw_epoch') != rep.get('draw_epoch') for p in panel):
        return 'panel_epoch_split'
    if any(p.get('cpu_class') != rep.get('cpu_class') for p in panel):
        return 'panel_class_mismatch'
    for p in panel:
        r = p.get('ratio')
        if not isinstance(r, int) or isinstance(r, bool) or r <= 0:
            return 'panel_ratio'
    return None


def z8_admit(rep):
    why = draw_reason(rep)
    if why:
        return None, why
    sc = M.p4_admit(rep['own'], [p['ratio'] for p in rep['panel']])
    if sc is None:
        return None, 'p4_panel_disagree'
    return sc, None


def above(x, c):
    return 20 * x > 21 * c


def z8_raise_event(scores, c):
    hi = sorted((x for x in scores if above(x, c)), reverse=True)
    if len(hi) >= 3 and 2 * len(hi) >= len(scores):
        return hi[2]
    return None


def z8_commit(c, pend, cand, cap=True):
    if cand is None:
        return c, None
    if pend is None:
        return c, cand
    a = max(c, min(pend, cand))
    if cap:
        a = min(a, (21 * c) // 20)
    return a, cand


def step_ladder(c0, target):
    lad = [c0]
    while lad[-1] < target:
        lad.append((21 * lad[-1]) // 20)
    return lad


def applies_at_least(p, E, k):
    st = {(0, False): 1.0}
    for _ in range(E):
        new = {}
        for (n, last), pr in st.items():
            new[(n, False)] = new.get((n, False), 0.0) + pr * (1 - p)
            n2 = min(k, n + (1 if last else 0))
            new[(n2, True)] = new.get((n2, True), 0.0) + pr * p
        st = new
    return sum(pr for (n, _l), pr in st.items() if n >= k)


def units():
    out = {}
    r = mkrep('u0', 980, [1300, 1300, 990, 970, 1000])
    out['honest_two_griefers'] = z8_admit(r)
    check('unit_honest_survives_two_griefers_same_as_p4',
          z8_admit(r)[0] == M.p4_admit(980, [1300, 1300, 990, 970, 1000]) == 1000, out['honest_two_griefers'])
    r = mkrep('u1', BIG, [BIG, BIG, 990, 970, 1000])
    check('unit_sybil_two_sybil_peers_rejected', z8_admit(r) == (None, 'p4_panel_disagree'), z8_admit(r))
    r = mkrep('u2', BIG, [BIG, BIG, BIG, 970, 1000])
    check('unit_sybil_three_sybil_peers_admitted_at_own', z8_admit(r) == (BIG, None), z8_admit(r))
    lad = step_ladder(1000, 1200)
    check('unit_ladder_1000_to_1200_is_4_steps', lad == [1000, 1050, 1102, 1157, 1214], lad)
    out['ladder_to_1_2x'] = lad
    c, p = z8_commit(1000, None, 1500)
    c2, p2 = z8_commit(c, p, 1500)
    c3, _ = z8_commit(1000, 1500, 1500, cap=False)
    check('unit_one_epoch_never_applies_two_epochs_cap_1050', c == 1000 and c2 == 1050 and c3 == 1500, [c, c2, c3])
    return out


def forged():
    a = 'f0'
    ok_ids = ['pool%d' % i for i in range(5)]
    vals = [990, 980, 970, 1000, 960]
    cases = {}
    cases['panel_size'] = mkrep(a, 980, vals[:4], ids=ok_ids[:4])
    cases['panel_duplicate'] = mkrep(a, 980, vals, ids=['pool0', 'pool0', 'pool2', 'pool3', 'pool4'])
    cases['panel_self'] = mkrep(a, 980, vals, ids=[a, 'pool1', 'pool2', 'pool3', 'pool4'])
    cases['panel_in_match_group'] = mkrep(a, 980, vals, ids=[a + '-m', 'pool1', 'pool2', 'pool3', 'pool4'])
    r = mkrep(a, 980, vals, ids=ok_ids)
    r['panel'][0]['draw_epoch'] = 'other'
    cases['panel_epoch_split'] = r
    r = mkrep(a, 980, vals, ids=ok_ids)
    r['panel'][1]['cpu_class'] = 'x86_64'
    cases['panel_class_mismatch'] = r
    r = mkrep(a, 980, vals, ids=ok_ids)
    r['panel'][2]['ratio'] = 0
    cases['panel_ratio'] = r
    got = {k: z8_admit(v)[1] for k, v in cases.items()}
    check('forged_panels_each_rejected_with_own_reason', all(got[k] == k for k in cases), got)
    valid = z8_admit(mkrep(a, 980, vals, ids=ok_ids))
    check('forged_control_valid_panel_admitted', valid == (980, None), valid)
    return got


def equivalence(n=20000, seed=2487):
    rng = random.Random(seed)
    pool = list(range(M.LO, M.HI + 1)) + [1100, 1300, BIG]
    mism = 0
    for i in range(n):
        own = rng.choice(pool)
        peers = [rng.choice(pool) for _ in range(5)]
        ids = ['q%d' % j for j in rng.sample(range(40), 5)]
        if z8_admit(mkrep('e%d' % i, own, peers, ids=ids))[0] != M.p4_admit(own, peers):
            mism += 1
    rmis = 0
    for i in range(n):
        s = [rng.choice(pool) for _ in range(rng.randint(0, 14))]
        if (z8_raise_event(s, 1000) is not None) != M.p4_raise_event(s):
            rmis += 1
    check('equiv_admit_matches_rtz61_p4_on_valid_panels', mism == 0, mism)
    check('equiv_raise_event_matches_rtz61_p4_at_c_1000', rmis == 0, rmis)
    return {'admit_cases': n, 'admit_mismatch': mism, 'raise_cases': n, 'raise_mismatch': rmis}


def exact_part():
    b, t = M.exact(4, 2), M.exact(4, 10)
    check('exact_p4_per_report_31_969', b['p4'] == Fr(31, 969), str(b['p4']))
    check('exact_p4_raise_two_sybil_reporters_0', b['p4_raise'] == 0, str(b['p4_raise']))
    check('exact_p4_lift_938_969_cubed', b['p4_lift'] == Fr(938, 969) ** 3, float(b['p4_lift']))
    return {'p4': str(b['p4']), 'p4_raise_sr2': str(b['p4_raise']), 'p4_raise_sr10': float(t['p4_raise']),
            'p4_lift': float(b['p4_lift'])}


def lifetime():
    p = float(M.exact(4, 10)['p4_raise'])
    two = M.two_consec_within(p, EPOCHS)
    one = applies_at_least(p, EPOCHS, 1)
    check('dp_one_apply_equals_rtz61_two_consecutive', abs(one - two) < 1e-12, [one, two])
    k = len(step_ladder(1000, 1200)) - 1
    capk = applies_at_least(p, EPOCHS, k)
    check('cap_reaching_1_2x_lt_1e_6_over_520_epochs', capk < 1e-6, capk)
    check('cap_reaching_1_2x_1000x_below_uncapped', capk * 1000 < two, [capk, two])
    return {'p_raise_epoch_sr10_f_1_5': p, 'uncapped_1_5x_within_520': two, 'steps_to_1_2x': k,
            'capped_1_2x_within_520': capk}


def sim_rep(rng, agent, own, kind, s_v, e, X, lo, hi):
    idx = rng.sample(range(M.POOL), M.K)
    ratios = []
    for i in idx:
        if i < s_v and kind == 'sybil':
            ratios.append(X)
        elif i < s_v and kind == 'grief_target':
            ratios.append(M.GRIEF)
        else:
            ratios.append(rng.randint(lo, hi))
    return mkrep(agent, own, ratios, ids=['pool%d' % i for i in idx], epoch='e%d' % e)


def run_life(rng, n_h, lo, hi, s_v, s_r, X, E, cap):
    c, pend = 1000, None
    first, last, applies, steps_ok, events, min_h = None, None, 0, True, [], n_h
    for e in range(E):
        scores, hok = [], 0
        for j in range(n_h):
            sc, _ = z8_admit(sim_rep(rng, 'h%d' % j, rng.randint(lo, hi), 'honest', s_v, e, X, lo, hi))
            if sc is not None:
                scores.append(sc)
                hok += 1
        for j in range(s_r):
            sc, _ = z8_admit(sim_rep(rng, 's%d' % j, X, 'sybil', s_v, e, X, lo, hi))
            if sc is not None:
                scores.append(sc)
        min_h = min(min_h, hok)
        cand = z8_raise_event(scores, c)
        events.append(cand is not None)
        nc, pend = z8_commit(c, pend, cand, cap)
        if nc > c:
            applies += 1
            last = e
            if first is None:
                first = e
            if cap and 20 * nc > 21 * c:
                steps_ok = False
        if nc < c:
            steps_ok = False
        c = nc
    return {'first': first, 'last': last, 'applies': applies, 'final': c, 'steps_ok': steps_ok,
            'events': events, 'min_h': min_h}


def mc_part():
    out = {}
    pA = float(M.exact(5, 10)['p4_raise'])
    expA = M.two_consec_within(pA, 52)
    hits_c = hits_n = 0
    same_first, ladder_ok, steps_ok = True, True, True
    max_c = max_n = 1000
    for s in range(400):
        rc = run_life(random.Random(10000 + s), M.H, M.LO, M.HI, 5, 10, BIG, 52, True)
        rn = run_life(random.Random(10000 + s), M.H, M.LO, M.HI, 5, 10, BIG, 52, False)
        if rc['first'] != rn['first']:
            same_first = False
        hits_c += rc['first'] is not None
        hits_n += rn['first'] is not None
        c = 1000
        for _ in range(rc['applies']):
            c = (21 * c) // 20
        if c != rc['final']:
            ladder_ok = False
        steps_ok = steps_ok and rc['steps_ok'] and rn['steps_ok']
        max_c = max(max_c, rc['final'])
        max_n = max(max_n, rn['final'])
    okA, zA = M.mc_ok(hits_c, 400, expA)
    out['A_f_1_4_sr10_52_epochs'] = {'runs': 400, 'hits_capped': hits_c, 'hits_uncapped': hits_n, 'exact': expA,
                                     'z': zA, 'max_final_capped': max_c, 'max_final_uncapped': max_n}
    check('mcA_first_raise_rate_matches_exact', okA, out['A_f_1_4_sr10_52_epochs'])
    check('mcA_cap_and_nocap_identical_first_raise', same_first and hits_c == hits_n, [hits_c, hits_n])
    check('mcA_capped_finals_on_21_20_ladder', ladder_ok and steps_ok)
    check('mcA_capped_max_below_uncapped_1_5x', hits_n == 0 or (max_c < max_n == BIG), [max_c, max_n])
    pB = float(M.exact(4, 10)['p4_raise'])
    expB = M.two_consec_within(pB, EPOCHS)
    hitsB, maxB = 0, 1000
    for s in range(100):
        r = run_life(random.Random(20000 + s), M.H, M.LO, M.HI, 4, 10, BIG, EPOCHS, True)
        hitsB += r['first'] is not None
        maxB = max(maxB, r['final'])
    okB, zB = M.mc_ok(hitsB, 100, expB)
    out['B_f_1_5_sr10_520_epochs'] = {'runs': 100, 'hits': hitsB, 'exact': expB, 'z': zB, 'max_final': maxB}
    check('mcB_520_epoch_raise_rate_matches_exact', okB, out['B_f_1_5_sr10_520_epochs'])
    check('mcB_capped_max_final_le_1102', maxB <= 1102, maxB)
    return out


def legit():
    bad, cap_last, nocap_last, finals, nfinals = [], [], [], [], []
    for s in range(50):
        r = run_life(random.Random(30000 + s), 6, 1100, 1140, 0, 0, None, 12, True)
        n = run_life(random.Random(30000 + s), 6, 1100, 1140, 0, 0, None, 12, False)
        ok = (r['first'] in (1, 2, 3) and 1086 <= r['final'] <= 1140 and not any(r['events'][-3:])
              and r['steps_ok'] and r['min_h'] == 6 and n['first'] in (1, 2, 3))
        if not ok:
            bad.append({'seed': s, 'first': r['first'], 'final': r['final'], 'tail': r['events'][-3:]})
        cap_last.append(r['last'])
        nocap_last.append(n['last'])
        finals.append(r['final'])
        nfinals.append(n['final'])
    check('legit_slow_class_converges_under_cap', not bad, bad[:3])
    return {'runs': 50, 'true_ratio_permille': [1100, 1140], 'capped_last_apply_epoch_max': max(x for x in cap_last if x is not None),
            'uncapped_last_apply_epoch_max': max(x for x in nocap_last if x is not None),
            'capped_final_range': [min(finals), max(finals)], 'uncapped_final_range': [min(nfinals), max(nfinals)]}


def honest_only():
    r = run_life(random.Random(2488), M.H, M.LO, M.HI, 0, 0, None, 200, True)
    check('honest_only_200_epochs_no_event_all_admitted',
          not any(r['events']) and r['min_h'] == M.H and r['final'] == 1000, {'final': r['final'], 'min_h': r['min_h']})
    return {'epochs': 200, 'events': sum(r['events']), 'final': r['final']}


def grief(N=20000):
    rng = random.Random(2489)
    hits = 0
    for n in range(N):
        ok = 0
        for j in range(M.H):
            sc, _ = z8_admit(sim_rep(rng, 'h%d' % j, rng.randint(M.LO, M.HI), 'grief_target', 4, n, None, M.LO, M.HI))
            ok += sc is not None
        hits += ok == M.H
    exp = M.exact(4, 0)['p4_lift']
    good, z = M.mc_ok(hits, N, exp)
    res = {'n': N, 'lift_hits': hits, 'exact': float(exp), 'z': z}
    check('grief_f_1_5_lift_matches_938_969_cubed', good, res)
    return res


def threshold():
    out = {}
    for P in (20, 40, 100):
        star2 = starc = None
        for s_v in range(0, P // 2 + 1):
            p4 = float(M.hyper_tail(P, s_v, M.K, M.MAJ))
            pr = M.binom_tail_f(10, p4, 3)
            if star2 is None and M.two_consec_within(pr, EPOCHS) >= 0.01:
                star2 = s_v - 1
            if starc is None and applies_at_least(pr, EPOCHS, 4) >= 0.01:
                starc = s_v - 1
            if star2 is not None and starc is not None:
                break
        star2 = P // 2 if star2 is None else star2
        starc = P // 2 if starc is None else starc
        out[str(P)] = {'uncapped_max_sybil': star2, 'uncapped_max_share': str(Fr(star2, P)),
                       'capped_1_2x_max_sybil': starc, 'capped_1_2x_max_share': str(Fr(starc, P))}
    check('threshold_pool20_tolerates_4_sybil_peers_uncapped', out['20']['uncapped_max_sybil'] >= 4, out['20'])
    check('threshold_cap_never_tolerates_fewer',
          all(v['capped_1_2x_max_sybil'] >= v['uncapped_max_sybil'] for v in out.values()), out)
    return out


def z3_part():
    import z3
    c, p, n = z3.Reals('c p n')
    k = z3.RealVal('21/20')
    a0 = z3.If(p < n, p, n)
    a1 = z3.If(a0 > c, a0, c)
    a = z3.If(a1 < k * c, a1, k * c)
    pre = z3.And(c > 0, p > c, n > c)
    res = {}
    for name, bad in (('step_above_21_20_c', a > k * c), ('below_committed', a < c),
                      ('above_either_candidate', z3.Or(a > p, a > n))):
        s = z3.Solver()
        s.add(pre, bad)
        res[name] = str(s.check())
    rl = M.z3_lemmas()
    res['rtz61_L2_p4_score_le_21_20_H'] = rl.get('L2')
    res['rtz61_L4_two_griefers_cannot_reject'] = rl.get('L4')
    check('z3_z8_step_cap_lemmas_unsat',
          all(res[x] == 'unsat' for x in ('step_above_21_20_c', 'below_committed', 'above_either_candidate')), res)
    check('z3_rtz61_L2_L4_unsat', res['rtz61_L2_p4_score_le_21_20_H'] == 'unsat'
          and res['rtz61_L4_two_griefers_cannot_reject'] == 'unsat', res)
    return res


def replay(path, token, label):
    p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True, timeout=900, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else None
    check(label, p.returncode == 0 and last is not None and last.startswith('PASS: ') and token in last,
          last if last else p.stderr[-300:])
    return {'returncode': p.returncode, 'status_line': last}


def main():
    rep = {'draft': 'SIT-BIP-0002 R6.5-Z8', 'adopts': 'RT-Z6.1 P4.1-P4.4 (T2483) on top of Z7 (T2481)',
           'supersedes': 'Z6 single-peer check (T2471, failed 21/23, reverted)'}
    try:
        ok = check('modules_loaded', load())
        rep['rtz61_sha256'] = hashlib.sha256(RT61_PATH.read_bytes()).hexdigest()
        rep['z7_sha256'] = hashlib.sha256(Z7_PATH.read_bytes()).hexdigest()
    except Exception:
        ok = check('modules_loaded', False, traceback.format_exc()[-600:])
    if ok:
        try:
            rep['units'] = units()
            rep['forged_panels'] = forged()
            rep['equivalence'] = equivalence()
            rep['exact'] = exact_part()
            rep['lifetime'] = lifetime()
            rep['monte_carlo'] = mc_part()
            rep['legit_slow_class'] = legit()
            rep['honest_only'] = honest_only()
            rep['grief'] = grief()
            rep['pool_threshold_sr10_520'] = threshold()
            rep['z3'] = z3_part()
            rep['replays'] = {'rt_z61': replay(RT61_PATH, RT61_TOKEN, 'rtz61_replay_passes_unchanged'),
                              'z7': replay(Z7_PATH, Z7_TOKEN, 'z7_replay_passes_unchanged')}
        except Exception:
            check('run_completed', False, traceback.format_exc()[-900:])
    fails = [c for c in CHECKS if not c['ok']]
    passed, total = len(CHECKS) - len(fails), len(CHECKS)
    token = 'Z8_P4_PANEL_STEP_CAPPED_INTAKE' if not fails else 'Z8_FAIL'
    rep.update({
        'rules': {'Z8.1': 'P4.1+P4.2 verbatim (imported RT-Z6.1 p4_admit: 5 distinct peers, >=3 agree within 21/20, score max(own, median)).',
                  'Z8.2': 'Panel record checkable: 5 distinct ids, not self, not in Z7.2 match_group, same draw_epoch and cpu_class, positive int ratios.',
                  'Z8.3': 'P4.3 verbatim vs committed c: >=3 scores above 21/20 c and >= half of admitted; candidate = 3rd-highest.',
                  'Z8.4': 'Z7.3 two-epoch confirmation; applied = min(max(c, min(prev, now)), floor(21c/20)).'},
        'veto_effect': 'Answers RT-Z6.1 (adopts P4 unchanged, adds panel provenance and step cap). Remaining R6.5 blockers: physical arm64/apple_m/riscv64 reports with same-class spread < 21/20; V2 emitting peer_ok, peer_ratios, match_group, match_epoch and the 5-peer panel with draw_epoch.',
        'scope': 'Veto-lift intake only; 0 consensus bytes; F10 prices, 395,009 WU cap and Z4 freeze unchanged. Model trusts V2 arch, draw randomness and peer-ratio record; Sybil tolerance depends on pool share (see pool_threshold).',
        'checks_passed': passed, 'checks_total': total,
        'failures': [{'name': c['name'], 'detail': str(c['detail'])[:600]} for c in fails],
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    lt = rep.get('lifetime', {})
    print('%s: SIT-BIP-0002 R6.5-Z8 | %s | uncapped_1.5x_520=%s capped_1.2x_520=%s | %d/%d checks' % (
        'PASS' if not fails else 'FAIL', token, lt.get('uncapped_1_5x_within_520'), lt.get('capped_1_2x_within_520'),
        passed, total))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
