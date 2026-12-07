#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-X1P: adopt RT-Q3D.15's X1-H' intake scope on top of X1H.

RT-Q3D.15 (T2400) showed two gaps that X1H (T2403) leaves open:
  F1  X1 intake() keys prices by all 12 F10 rows, so three reports in one allowed class raise
      OV-Ip-pkc-skc without OV-Ip-pkc (2436 -> 2537 vs 2436). That breaks A1.1's rule that
      merged ids carry one price.
  F1b X1 also moves rows A1 deferred (q31-SHAKE first 41363 -> 41414).
X1P adopts X1-H' as written:
  X1P.1 cpu_class must be exactly one of arm64, apple_m, riscv64, x86_64 (unchanged from X1H.1).
  X1P.2 intake is keyed by the 7 A1-enabled verifier ids only. An alias always takes its parent's
        price. Deferred ids and their aliases accept no reports; changing them needs a new
        frozen table by soft fork.
  X1P.3 lifetime ceiling L = max(F10, min(ceil(1.25 x F10), 399,000)); reaching L escalates to
        Red-Team; exceeding it needs a new frozen table. 399,000 (X1H.4) <= RT's
        S_CAP = 400,000 - T_MIN = 399,551, so every X1-H' invariant still holds; OV-Ip first is
        the only one of the 14 enabled ceilings that differs (399,000 vs 399,551).
  X1P.4 raise-only; first = max(first, ref).
X1 intake() runs unmodified underneath. 0 consensus bytes. No F10 price changes.
'''
import importlib.util, json, random, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
X1_PATH = HERE / 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py'
X1H_PATH = HERE / 'sit_bip_0002_r6_5_x1h_lifetime_ceiling.py'
RT15_PATH = ROOT / 'implementation' / 'redteam' / 'rt_q3d15_a1_x1_alias_relay_gate.py'
RT15_TOKEN = 'RTQ3D15_A1_ACCEPTED_X1_ALIAS_SPLIT_X1H_RELAY_GAP_X1HP_BOUNDED'
F10_SHA16 = 'c7357f17e5963429'
F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
ROWS = list(F10_REF)
A1_ENABLED = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'QRUOV-1q127L3-aes', 'MAYO-3', 'QRUOV-1q31L3-aes']
ALIAS = {'OV-Ip-pkc-skc': 'OV-Ip-pkc', 'OV-Is-pkc-skc': 'OV-Is-pkc'}
DEFERRED = ['OV-Is', 'OV-Is-pkc', 'OV-Is-pkc-skc', 'QRUOV-1q31L3-shake']
FROZEN = [r for r in ROWS if r not in A1_ENABLED and ALIAS.get(r) not in A1_ENABLED]
ALLOWED = ('arm64', 'apple_m', 'riscv64', 'x86_64')
SHAKE = 'QRUOV-1q31L3-shake'
BLOCK_WU = 4000000
STD_TX_WU = 400000
STD_CHARGE_MAX = 399000
RT_T_MIN = 449
RT_S_CAP = 399551
CHECKS = []
X1 = RT = X1H = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def ceil125(b):
    return (5 * b + 3) // 4


def life(b0):
    return max(b0, min(ceil125(b0), STD_CHARGE_MAX))


L_REF = {r: life(F10_REF[r]) for r in A1_ENABLED}
L_FIRST = {r: life(F10_FIRST[r]) for r in A1_ENABLED}


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def x1p_intake(cur_ref, cur_first, reports):
    kept = [r for r in reports if isinstance(r.get('cpu_class'), str) and r['cpu_class'] in ALLOWED]
    er = {r: cur_ref[r] for r in A1_ENABLED}
    ef = {r: cur_first[r] for r in A1_ENABLED}
    o = X1.intake(dict(er), dict(ef), kept)
    lifeesc, nr, nf = [], {}, {}
    for field, cur, lim, dst in (('ref', er, L_REF, nr), ('first', ef, L_FIRST, nf)):
        for row in A1_ENABLED:
            p = o[field][row]
            if p >= lim[row] and p > cur[row]:
                lifeesc.append([field, row, p, lim[row]])
            dst[row] = max(cur[row], min(p, lim[row]))
    for row in A1_ENABLED:
        nf[row] = max(nf[row], nr[row])
    ref, first = dict(cur_ref), dict(cur_first)
    ref.update(nr)
    first.update(nf)
    for a, p in ALIAS.items():
        if p in A1_ENABLED:
            ref[a], first[a] = ref[p], first[p]
    return {'ref': ref, 'first': first, 'escalated_ref': o.get('escalated_ref', []),
            'escalated_first': o.get('escalated_first', []), 'escalated_lifetime': lifeesc,
            'rejected_class': len(reports) - len(kept)}


def own_invariants(pr, pf, r2, f2):
    bad = []
    for r in A1_ENABLED:
        if not (pr[r] <= r2[r] <= L_REF[r]):
            bad.append(['ref', r])
        if not (pf[r] <= f2[r] <= L_FIRST[r] and f2[r] >= r2[r]):
            bad.append(['first', r])
        if max(r2[r], f2[r]) > STD_CHARGE_MAX:
            bad.append(['std', r])
    for a, p in ALIAS.items():
        if r2[a] != r2[p] or f2[a] != f2[p]:
            bad.append(['alias', a])
    for r in FROZEN:
        if r2[r] != F10_REF[r] or f2[r] != F10_FIRST[r]:
            bad.append(['frozen', r])
    return bad


def replay_rt15():
    if not check('rt15_source_present', RT15_PATH.exists(), str(RT15_PATH)):
        return {}
    p = subprocess.run([sys.executable, str(RT15_PATH)], capture_output=True, text=True, timeout=900, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS:') or l.startswith('FAIL:')]
    check('rt15_exit_0', p.returncode == 0, p.returncode)
    check('rt15_token', RT15_TOKEN in p.stdout, lines[-1] if lines else None)
    return {'returncode': p.returncode, 'status_line': lines[-1] if lines else None}


def scenarios():
    res = {}
    reps = RT.bumped('OV-Ip-pkc-skc', 'ref', 100, 'arm64', 'alias')
    oh = X1H.x1h_intake(dict(F10_REF), dict(F10_FIRST), reps)
    pair_h = [oh['ref']['OV-Ip-pkc'], oh['ref']['OV-Ip-pkc-skc']]
    check('c1_x1h_alias_split_reproduced', pair_h[0] != pair_h[1], pair_h)
    o = x1p_intake(dict(F10_REF), dict(F10_FIRST), reps)
    pair_p = [o['ref']['OV-Ip-pkc'], o['ref']['OV-Ip-pkc-skc']]
    check('s1_x1p_alias_tracks_parent', pair_p[0] == pair_p[1] == F10_REF['OV-Ip-pkc'], pair_p)
    res['alias_pair_ref'] = {'x1h': pair_h, 'x1p': pair_p}
    reps2 = RT.bumped(SHAKE, 'first', 50, 'x86_64', 'defer')
    oh2 = X1H.x1h_intake(dict(F10_REF), dict(F10_FIRST), reps2)
    check('c2_x1h_moves_deferred_shake', oh2['first'][SHAKE] > F10_FIRST[SHAKE], oh2['first'][SHAKE])
    o2 = x1p_intake(dict(F10_REF), dict(F10_FIRST), reps2)
    check('s2_x1p_freezes_deferred_shake', o2['first'][SHAKE] == F10_FIRST[SHAKE] and o2['ref'][SHAKE] == F10_REF[SHAKE])
    res['shake_first'] = {'f10': F10_FIRST[SHAKE], 'x1h': oh2['first'][SHAKE], 'x1p': o2['first'][SHAKE]}
    hon = []
    for i, v in enumerate((1145, 1146, 1150)):
        rf = dict(F10_REF)
        rf['MAYO-2'] = v
        hon.append({'cpu_class': 'arm64', 'submitter': 'h%d' % i, 'ref': rf, 'first': dict(F10_FIRST)})
    o3 = x1p_intake(dict(F10_REF), dict(F10_FIRST), hon)
    check('s3_honest_quorum_admitted_no_escalation', o3['ref']['MAYO-2'] == 1146 and not o3['escalated_lifetime'], o3['ref']['MAYO-2'])
    o4 = x1p_intake(dict(F10_REF), dict(F10_FIRST), RT.sybils('zz-sybil', F10_REF, F10_FIRST, 'f'))
    check('s4_invented_class_rejected', o4['ref'] == F10_REF and o4['first'] == F10_FIRST and o4['rejected_class'] == 3)
    o5 = x1p_intake(dict(F10_REF), dict(F10_FIRST), RT.sybils('riscv64', F10_REF, F10_FIRST, 'u'))
    enabled_at_l = all(o5['ref'][r] == L_REF[r] and o5['first'][r] == L_FIRST[r] for r in A1_ENABLED)
    check('s5_at_cap_epoch_lands_on_ceiling_and_escalates_14', enabled_at_l and len(o5['escalated_lifetime']) == 14, len(o5['escalated_lifetime']))
    check('s5_at_cap_epoch_invariants', own_invariants(F10_REF, F10_FIRST, o5['ref'], o5['first']) == [])
    a = RT.attack(x1p_intake, 'riscv64', 60, track_invariants=True)
    check('s6_rt_attack_rt_invariants_hold', a['n_violations'] == 0, a['violations'])
    check('s6_rt_attack_no_enabled_row_over_relay', all(v is None for v in a['std_epoch'].values()), a['std_epoch'])
    check('s6_rt_attack_ovip_first_at_399000', a['final_first']['OV-Ip'] == STD_CHARGE_MAX, a['final_first']['OV-Ip'])
    check('s6_rt_attack_escalates_every_epoch', a['esc_life'] == 60 * 2 * len(A1_ENABLED), a['esc_life'])
    check('s6_rt_attack_shake_frozen', a['final_first'][SHAKE] == F10_FIRST[SHAKE] and a['final_ref'][SHAKE] == F10_REF[SHAKE])
    res['rt_attack_60'] = {'ovip_first_final': a['final_first']['OV-Ip'], 'lifetime_escalations': a['esc_life'],
                           'violations': a['n_violations']}
    return res


def fuzz(trials=150, epochs=25):
    rng = random.Random(2404)
    pool = list(ALLOWED) + ['zz-a', 'ARM64']
    viol = rtviol = above = bad_diff = diff_epochs = esc_trials = 0
    for t in range(trials):
        cr, cf = dict(F10_REF), dict(F10_FIRST)
        esc = False
        for e in range(epochs):
            reps = []
            for c in rng.sample(pool, rng.randint(1, 3)):
                for k in range(rng.randint(0, 4)):
                    reps.append({'cpu_class': c, 'submitter': 'h-%s-%d-%d' % (c, k, e),
                                 'ref': {r: max(1, int(F10_REF[r] * rng.uniform(0.95, 1.08))) for r in ROWS},
                                 'first': {r: max(1, int(F10_FIRST[r] * rng.uniform(0.95, 1.08))) for r in ROWS}})
                for k in range(rng.randint(0, 4)):
                    reps.append({'cpu_class': c, 'submitter': 's-%s-%d-%d' % (c, k, e),
                                 'ref': {r: max(1, int(cr[r] * rng.uniform(1.0, 3.0))) for r in ROWS},
                                 'first': {r: max(1, int(cf[r] * rng.uniform(1.0, 3.0))) for r in ROWS}})
            o = x1p_intake(dict(cr), dict(cf), reps)
            ort = RT.x1hp_intake(dict(cr), dict(cf), reps)
            viol += len(own_invariants(cr, cf, o['ref'], o['first']))
            rtviol += len(RT.invariants_ok(cr, cf, o['ref'], o['first']))
            diffs = []
            for r in ROWS:
                for f in ('ref', 'first'):
                    if o[f][r] > ort[f][r]:
                        above += 1
                    if o[f][r] != ort[f][r]:
                        diffs.append([f, r])
            if diffs:
                diff_epochs += 1
                if diffs != [['first', 'OV-Ip']] or o['first']['OV-Ip'] != STD_CHARGE_MAX:
                    bad_diff += 1
            esc = esc or bool(o['escalated_lifetime'])
            cr, cf = o['ref'], o['first']
        esc_trials += esc
    check('fuzz_x1p_own_invariants', viol == 0, viol)
    check('fuzz_x1p_passes_rt15_invariants_ok', rtviol == 0, rtviol)
    check('fuzz_x1p_never_above_x1hp', above == 0, above)
    check('fuzz_only_ovip_first_differs_from_x1hp', bad_diff == 0, bad_diff)
    check('fuzz_exercises_difference_and_escalation', diff_epochs > 0 and esc_trials > 0, [diff_epochs, esc_trials])
    return {'trials': trials, 'epochs': epochs, 'own_violations': viol, 'rt15_invariant_violations': rtviol,
            'above_x1hp': above, 'epochs_differing_from_x1hp': diff_epochs, 'bad_differences': bad_diff,
            'trials_with_lifetime_escalation': esc_trials}


def z3_lemmas():
    out = {}
    b = z3.Int('b')
    ce = (5 * b + 3) / 4
    lp = z3.If(ce < STD_CHARGE_MAX, ce, STD_CHARGE_MAX)
    lh = z3.If(ce < RT_S_CAP, ce, RT_S_CAP)

    def run(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    out['x1p_ceiling_plus_tmin_over_relay'] = run(b >= 1, b <= STD_CHARGE_MAX, lp + RT_T_MIN > STD_TX_WU)
    out['x1p_ceiling_above_x1hp'] = run(b >= 1, lp > lh)
    out['differ_below_319200'] = run(b >= 1, b <= 319200, lp != lh)
    out['ctrl_differ_at_ovip_first'] = run(b == F10_FIRST['OV-Ip'], lp != lh)
    check('z3_x1p_never_over_relay', out['x1p_ceiling_plus_tmin_over_relay'] == 'unsat')
    check('z3_x1p_le_x1hp', out['x1p_ceiling_above_x1hp'] == 'unsat')
    check('z3_identical_up_to_319200', out['differ_below_319200'] == 'unsat')
    check('z3_ctrl_ovip_first_differs', out['ctrl_differ_at_ovip_first'] == 'sat')
    out['version'] = z3.get_version_string()
    return out


def main():
    global X1, RT, X1H
    report = {'spec': 'SIT-BIP-0002 R6.5-X1P', 'base': 'F10 (sha16 %s); intake = X1 (T2377) unmodified; adopts RT-Q3D.15 X1-H prime scope' % F10_SHA16}
    try:
        X1 = load(X1_PATH, 'x1_for_x1p')
        RT = load(RT15_PATH, 'rt15_for_x1p')
        RT.X1 = X1
        X1H = load(X1H_PATH, 'x1h_for_x1p')
        X1H.X1 = X1
        ok = check('modules_loaded', hasattr(X1, 'intake') and hasattr(RT, 'x1hp_intake') and hasattr(X1H, 'x1h_intake'))
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    if ok:
        check('x1_cap_equals_ceil125', all(X1.cap_of(v) == ceil125(v) for v in (1, 1041, 41363, 321441)))
        check('rt15_literals_match', RT.F10_REF == F10_REF and RT.F10_FIRST == F10_FIRST and RT.EXP_ENABLED == A1_ENABLED
              and RT.EXP_ALIAS == ALIAS and sorted(RT.EXP_DEFERRED) == sorted(DEFERRED) and tuple(RT.ALLOWED) == ALLOWED)
        check('rt15_frozen_rows_match', sorted(RT.FROZEN_ROWS) == sorted(FROZEN), FROZEN)
        check('rt15_constants', RT.T_MIN_WU == RT_T_MIN and RT.S_CAP == RT_S_CAP)
        check('x1h_cap_constant_matches', X1H.STD_CHARGE_MAX == STD_CHARGE_MAX)
        check('cap_below_rt_s_cap_and_relay', STD_CHARGE_MAX <= RT_S_CAP and STD_CHARGE_MAX + RT_T_MIN <= STD_TX_WU)
        cmp = {}
        for r in A1_ENABLED:
            for f, L in (('ref', L_REF), ('first', L_FIRST)):
                h = RT.lim(f, r)
                if L[r] != h:
                    cmp[f + ':' + r] = [L[r], h]
                check('ceiling_le_x1hp_%s_%s' % (f, r), L[r] <= h, [L[r], h])
        check('only_ovip_first_ceiling_differs', cmp == {'first:OV-Ip': [399000, 399551]}, cmp)
        check('ceilings_match_x1h_on_enabled', all(L_REF[r] == X1H.L_REF[r] and L_FIRST[r] == X1H.L_FIRST[r] for r in A1_ENABLED))
        reach = {}
        for r in A1_ENABLED:
            reach[r + ':ref'] = round(6 * L_REF[r] / (5 * F10_REF[r]), 4)
            reach[r + ':first'] = round(6 * L_FIRST[r] / (5 * F10_FIRST[r]), 4)
        worst = min(reach, key=reach.get)
        check('a2_min_reach_ovip_first_ge_1p489', worst == 'OV-Ip:first' and reach[worst] >= 1.489, [worst, reach[worst]])
        report['ceilings'] = {'ref': L_REF, 'first': L_FIRST, 'differs_from_x1hp': cmp,
                              'frozen_rows': FROZEN, 'alias_of': ALIAS}
        report['a2_lifetime_reach'] = {'min_entry': worst, 'min': reach[worst], 'per_entry': reach}
        report['ovip_first_spends_per_block'] = {'f10': BLOCK_WU // F10_FIRST['OV-Ip'], 'x1p_worst': BLOCK_WU // L_FIRST['OV-Ip'],
                                                 'x1hp_worst': BLOCK_WU // RT_S_CAP}
        report['scenarios'] = scenarios()
        report['fuzz'] = fuzz()
        report['z3'] = z3_lemmas()
        report['rt15_replay'] = replay_rt15()
    failures = [c['name'] for c in CHECKS if not c['ok']]
    token = 'X1P_ALIAS_DEFERRED_FREEZE_ADOPTED' if not failures else 'X1P_FAIL'
    report.update({
        'rules': {
            'X1P.1': 'cpu_class must equal one of arm64, apple_m, riscv64, x86_64 byte for byte.',
            'X1P.2': 'Intake keyed by the 7 A1-enabled ids only; aliases copy the parent price; deferred ids and their aliases (OV-Is, OV-Is-pkc, OV-Is-pkc-skc, q31-SHAKE) accept no reports and change only via a new frozen table.',
            'X1P.3': 'L = max(F10, min(ceil(1.25*F10), 399,000)); reaching L escalates to Red-Team; beyond L needs a new frozen table by soft fork. 399,000 <= RT-Q3D.15 S_CAP 399,551.',
            'X1P.4': 'Raise-only; first = max(first, ref). A2: a class is safe iff 5*adm <= 6*L on the 7 enabled rows.'
        },
        'red_team_handoff': 'Adopts RT-Q3D.15 X1-H prime scope verbatim with X1H.4 cap (stricter by 551 WU on OV-Ip first only). Remaining veto item: cross-CPU timing reports (T-412, T-R65-F9-XCPU) on the 7 enabled rows.',
        'scope': 'Deterministic; no timing. Runs X1 intake(), RT-Q3D.15 x1hp_intake/invariants_ok/attack and X1H x1h_intake unmodified. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS),
        'failures': failures, 'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    print('X1P_CEIL_REF = %r' % L_REF)
    print('X1P_CEIL_FIRST = %r' % L_FIRST)
    print('%s: SIT-BIP-0002 R6.5-X1P | %s | enabled=7 frozen=%d | ovip_first_ceiling=%d | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, len(FROZEN), L_FIRST['OV-Ip'], report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
