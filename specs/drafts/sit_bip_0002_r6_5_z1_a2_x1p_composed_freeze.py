#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Z1: compose the A2 cross-CPU veto gate with X1P intake, then freeze R6.5.

A2 (T2397) is the function Red-Team will use to lift the cross-CPU veto. It predates X1P (T2404)
and still differs from it in two places:
  G1  a2_gate() classifies every cpu_class it is given. X1P.1 accepts only arm64, apple_m,
      riscv64 and x86_64. So three reports under an invented name can mark a class UNSAFE and
      block the veto, and through raw X1 intake they also raise prices.
  G2  a2_gate() judges SAFE_AFTER_X1 against raw X1 prices. X1 caps OV-Ip first at
      ceil(1.25 x 321,441) = 401,802 WU. X1P caps it at 399,000 WU (X1H.4). For an admitted
      OV-Ip first value between 478,801 and 482,162 WU, A2 says SAFE_AFTER_X1 and clears the veto
      on a table that no standard transaction can relay. X1P cannot reach that price, so the class
      is really UNSAFE.
Z1 rules:
  Z1.1 Reports whose cpu_class is not byte-for-byte one of the four allowed names are dropped
       before dedup, before classification and before pricing.
  Z1.2 A2's third verdict uses X1P's table (each row clamped to L = max(F10, min(ceil(1.25 F10),
       399,000))), not raw X1's.
  Z1.3 The veto clears iff arm64, apple_m and riscv64 each have quorum on all 14 enabled entries
       and no allowed class is UNSAFE. Everything else in A2 is unchanged (quorum 3, admitted =
       second-highest distinct-submitter value, 5*adm <= 6*price).
  Z1.4 Freeze (directive 9): the R6.5 price and intake rules are fixed under FREEZE_SHA16. After
       this, prices change only through Z1 intake or a new frozen table by soft fork.
0 consensus bytes. No F10 price changes.
'''
import hashlib, importlib.util, json, random, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
A2_PATH = HERE / 'sit_bip_0002_r6_5_a2_cross_cpu_safety_envelope.py'
X1_PATH = HERE / 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py'
X1P_PATH = HERE / 'sit_bip_0002_r6_5_x1p_alias_deferred_freeze.py'
A2_TOKEN = 'A2_XCPU_ENVELOPE_READY'
X1P_TOKEN = 'X1P_ALIAS_DEFERRED_FREEZE_ADOPTED'
F10_SHA16 = 'c7357f17e5963429'
F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
ENABLED = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'QRUOV-1q127L3-aes', 'MAYO-3', 'QRUOV-1q31L3-aes']
ALIAS = {'OV-Ip-pkc-skc': 'OV-Ip-pkc', 'OV-Is-pkc-skc': 'OV-Is-pkc'}
DEFERRED = ['OV-Is', 'OV-Is-pkc', 'OV-Is-pkc-skc', 'QRUOV-1q31L3-shake']
ALLOWED = ('arm64', 'apple_m', 'riscv64', 'x86_64')
REQUIRED = ('arm64', 'apple_m', 'riscv64')
QUORUM = 3
STD_TX_WU = 400000
STD_CHARGE_MAX = 399000
T_MIN = 449
X1_OVIP_FIRST_CAP = 401802
WIN_LO, WIN_HI = 478801, 482162
FIELDS = ('ref', 'first')
ENTRIES = [(r, f) for f in FIELDS for r in ENABLED]
RANK = {'COVERED': 0, 'SAFE_NO_RAISE': 1, 'SAFE_AFTER_X1P': 2, 'INSUFFICIENT': 3, 'UNSAFE': 4}
MAP = {'COVERED': 'COVERED', 'SAFE_NO_RAISE': 'SAFE_NO_RAISE', 'SAFE_AFTER_X1': 'SAFE_AFTER_X1P',
       'INSUFFICIENT': 'INSUFFICIENT', 'UNSAFE': 'UNSAFE'}
BASE = {'ref': {r: F10_REF[r] for r in ENABLED}, 'first': {r: F10_FIRST[r] for r in ENABLED}}
CHECKS = []
A2 = X1 = X1P = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def ceil125(b):
    return (5 * b + 3) // 4


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()


def z1_gate(reports):
    allowed = [r for r in reports if isinstance(r.get('cpu_class'), str) and r['cpu_class'] in ALLOWED]
    kept, dropped = X1.collapse(allowed)
    o = X1P.x1p_intake(dict(F10_REF), dict(F10_FIRST), allowed)
    table = {f: {r: o[f][r] for r in ENABLED} for f in FIELDS}
    classes = {}
    for c in sorted(set(REQUIRED) | {r['cpu_class'] for r in kept}):
        ent = {}
        for row, f in ENTRIES:
            p = BASE[f][row]
            adm, n = A2.admitted(kept, c, row, f)
            if adm is None:
                v = 'INSUFFICIENT'
            elif adm <= p:
                v = 'COVERED'
            elif 5 * adm <= 6 * p:
                v = 'SAFE_NO_RAISE'
            elif 5 * adm <= 6 * table[f][row]:
                v = 'SAFE_AFTER_X1P'
            else:
                v = 'UNSAFE'
            ent[row + '/' + f] = {'n': n, 'admitted': adm, 'verdict': v}
        worst = max((e['verdict'] for e in ent.values()), key=lambda v: RANK[v])
        classes[c] = {'worst': worst, 'entries': ent}
    req_ok = all(RANK[classes[c]['worst']] <= 2 for c in REQUIRED)
    no_unsafe = all(i['worst'] != 'UNSAFE' for i in classes.values())
    changed = {row + '/' + f: [BASE[f][row], table[f][row]] for row, f in ENTRIES if table[f][row] != BASE[f][row]}
    return {'classes': classes, 'veto_clears': req_ok and no_unsafe,
            'needs_table_raise': any(e['verdict'] == 'SAFE_AFTER_X1P' for i in classes.values() for e in i['entries'].values()),
            'table': table, 'changed': changed, 'rejected_class': len(reports) - len(allowed),
            'dropped': dropped, 'escalated_lifetime': o['escalated_lifetime']}


def replay(path, token, name):
    p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else None
    check(name + '_exit_0', p.returncode == 0, p.returncode)
    check(name + '_pass_token', last is not None and last.startswith('PASS: ') and token in last, last)
    return {'returncode': p.returncode, 'status_line': last}


def scenarios():
    res = {}
    z = z1_gate([])
    check('s0_no_reports_keeps_veto', not z['veto_clears'] and all(i['worst'] == 'INSUFFICIENT' for i in z['classes'].values()))
    reps = A2.baseline()
    a, z = A2.a2_gate(X1, reps), z1_gate(reps)
    check('s1_baseline_both_clear_no_change', a['veto_clears'] and z['veto_clears'] and not z['changed'] and not a['x1_changed'])

    reps = A2.baseline() + A2.trio('zz-fake', ref_vals={'MAYO-1': (3000, 3100, 3200)})
    a, z = A2.a2_gate(X1, reps), z1_gate(reps)
    a_fake = a['classes'].get('zz-fake', {}).get('worst')
    check('g1_a2_invented_class_blocks_veto', (not a['veto_clears']) and a_fake == 'UNSAFE', a_fake)
    check('g1_a2_invented_class_raises_price', a['x1_changed'].get('MAYO-1/ref') == [1997, 2497], a['x1_changed'])
    check('g1_z1_drops_invented_class', z['veto_clears'] and z['rejected_class'] == 3 and not z['changed'] and 'zz-fake' not in z['classes'])
    res['g1_invented_class'] = {'a2_veto_clears': a['veto_clears'], 'a2_changed': a['x1_changed'],
                                'z1_veto_clears': z['veto_clears'], 'z1_rejected': z['rejected_class']}

    reps = A2.baseline(skip=('arm64',)) + A2.trio('arm64', first_vals={'OV-Ip': (470000, 480000, 490000)})
    a, z = A2.a2_gate(X1, reps), z1_gate(reps)
    ea, ez = a['classes']['arm64']['entries']['OV-Ip/first'], z['classes']['arm64']['entries']['OV-Ip/first']
    check('g2_a2_clears_on_over_relay_table', a['veto_clears'] and ea['verdict'] == 'SAFE_AFTER_X1' and a['x1_table']['first']['OV-Ip'] == X1_OVIP_FIRST_CAP, [ea, a['x1_table']['first']['OV-Ip']])
    check('g2_a2_table_breaks_relay', a['x1_table']['first']['OV-Ip'] + T_MIN > STD_TX_WU)
    check('g2_z1_unsafe_keeps_veto', (not z['veto_clears']) and ez['verdict'] == 'UNSAFE' and z['table']['first']['OV-Ip'] == STD_CHARGE_MAX and len(z['escalated_lifetime']) > 0, [ez, z['table']['first']['OV-Ip']])
    res['g2_ovip_first_480000'] = {'a2': [ea['verdict'], a['x1_table']['first']['OV-Ip'], a['veto_clears']],
                                   'z1': [ez['verdict'], z['table']['first']['OV-Ip'], z['veto_clears']]}

    reps = A2.baseline(skip=('arm64',)) + A2.trio('arm64', first_vals={'OV-Ip': (470000, 478800, 490000)})
    a, z = A2.a2_gate(X1, reps), z1_gate(reps)
    ez = z['classes']['arm64']['entries']['OV-Ip/first']
    check('e1_478800_safe_in_both', a['veto_clears'] and z['veto_clears'] and ez['verdict'] == 'SAFE_AFTER_X1P' and z['table']['first']['OV-Ip'] == STD_CHARGE_MAX, ez)
    check('e1_a2_still_adopts_401802', a['x1_table']['first']['OV-Ip'] == X1_OVIP_FIRST_CAP)
    res['e1_478800'] = {'a2_table': a['x1_table']['first']['OV-Ip'], 'z1_table': z['table']['first']['OV-Ip']}

    reps = A2.baseline(skip=('arm64',)) + A2.trio('arm64', first_vals={'OV-Ip': (470000, 482163, 490000)})
    a, z = A2.a2_gate(X1, reps), z1_gate(reps)
    check('e2_482163_unsafe_in_both', (not a['veto_clears']) and (not z['veto_clears']))

    reps = A2.baseline(skip=('arm64',)) + A2.trio('arm64', ref_vals={'MAYO-2': (1100, 1150, 1200)})
    a, z = A2.a2_gate(X1, reps), z1_gate(reps)
    check('s3_honest_mayo2_agree', a['veto_clears'] and z['veto_clears'] and z['classes']['arm64']['entries']['MAYO-2/ref']['verdict'] == 'SAFE_NO_RAISE' and z['table']['ref']['MAYO-2'] == 1150)
    reps = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'QRUOV-1q127L3-aes': (29000, 30000, 31000)})
    a, z = A2.a2_gate(X1, reps), z1_gate(reps)
    check('s4_q127_raise_agree', a['veto_clears'] and z['veto_clears'] and z['table']['first']['QRUOV-1q127L3-aes'] == 30000 and z['needs_table_raise'])
    reps = A2.baseline() + A2.trio('x86_64', ref_vals={'MAYO-1': (3000, 3100, 3200)})
    a, z = A2.a2_gate(X1, reps), z1_gate(reps)
    check('r1_allowed_class_unsafe_still_blocks', (not a['veto_clears']) and (not z['veto_clears']) and z['classes']['x86_64']['worst'] == 'UNSAFE')
    res['r1_residual'] = 'Sybils inside an allowed class can still hold the veto open with UNSAFE reports; A2 says escalate and retime, and Z1 keeps that.'
    return res


def fuzz(trials=1500):
    rng = random.Random(2405)
    extras = ['x86_64', 'zz-fake', 'ARM64']
    st = {'trials': trials, 'unexplained': 0, 'window_trials': 0, 'fake_trials': 0, 'a2_cleared': 0,
          'z1_cleared': 0, 'a2_cleared_over_relay': 0, 'z1_cleared_over_relay': 0, 'z1_cleared_unsafe_entry': 0,
          'veto_disagree_vs_raw_a2': 0}
    for t in range(trials):
        reps = []
        classes = [c for c in REQUIRED if rng.random() < 0.9] + [c for c in extras if rng.random() < 0.5]
        for c in classes:
            hi = rng.choice((1.05, 1.2, 1.3))
            for k in range(rng.randint(2, 5)):
                r = {x: max(1, int(F10_REF[x] * rng.uniform(0.9, hi))) for x in ENABLED if rng.random() > 0.005}
                f = {x: max(1, int(F10_FIRST[x] * rng.uniform(0.9, hi))) for x in ENABLED if rng.random() > 0.005}
                reps.append({'cpu_class': c, 'submitter': '%s-%d' % (c, k), 'ref': r, 'first': f})
        if rng.random() < 0.25:
            c = rng.choice(REQUIRED)
            w = rng.randint(WIN_LO, WIN_HI)
            for j, v in enumerate((w + 3000, w, w - 2000)):
                f = dict(BASE['first'])
                f['OV-Ip'] = v
                reps.append({'cpu_class': c, 'submitter': '%s-w%d' % (c, j), 'ref': dict(BASE['ref']), 'first': f})
        if rng.random() < 0.2:
            for j, v in enumerate((3000, 3100, 3200)):
                r = dict(BASE['ref'])
                r['MAYO-1'] = v
                reps.append({'cpu_class': 'zz-fake', 'submitter': 'zf%d' % j, 'ref': r, 'first': dict(BASE['first'])})
        allowed = [r for r in reps if r['cpu_class'] in ALLOWED]
        st['fake_trials'] += len(allowed) < len(reps)
        a = A2.a2_gate(X1, reps)
        af = A2.a2_gate(X1, allowed)
        z = z1_gate(reps)
        kept, _ = X1.collapse(allowed)
        window = False
        for c in {r['cpu_class'] for r in kept}:
            adm = A2.admitted(kept, c, 'OV-Ip', 'first')[0]
            if adm is not None and WIN_LO <= adm <= WIN_HI:
                window = True
        st['window_trials'] += window
        bad = set(z['classes']) != set(af['classes'])
        if not bad:
            for c, info in z['classes'].items():
                for key, e in info['entries'].items():
                    va = MAP[af['classes'][c]['entries'][key]['verdict']]
                    if e['verdict'] != va and not (window and key == 'OV-Ip/first' and va == 'SAFE_AFTER_X1P' and e['verdict'] == 'UNSAFE'):
                        bad = True
        if not window and z['veto_clears'] != af['veto_clears']:
            bad = True
        st['unexplained'] += bad
        st['veto_disagree_vs_raw_a2'] += a['veto_clears'] != z['veto_clears']
        if a['veto_clears']:
            st['a2_cleared'] += 1
            if max(a['x1_table'][f][r] for r, f in ENTRIES) > STD_CHARGE_MAX:
                st['a2_cleared_over_relay'] += 1
        if z['veto_clears']:
            st['z1_cleared'] += 1
            if max(z['table'][f][r] for r, f in ENTRIES) > STD_CHARGE_MAX:
                st['z1_cleared_over_relay'] += 1
            for info in z['classes'].values():
                for key, e in info['entries'].items():
                    row, f = key.split('/')
                    if e['admitted'] is not None and 5 * e['admitted'] > 6 * z['table'][f][row]:
                        st['z1_cleared_unsafe_entry'] += 1
    check('fuzz_all_differences_explained', st['unexplained'] == 0, st['unexplained'])
    check('fuzz_z1_never_clears_over_relay', st['z1_cleared_over_relay'] == 0, st['z1_cleared_over_relay'])
    check('fuzz_z1_cleared_implies_envelope', st['z1_cleared_unsafe_entry'] == 0, st['z1_cleared_unsafe_entry'])
    check('fuzz_ctrl_a2_clears_over_relay', st['a2_cleared_over_relay'] > 0, st['a2_cleared_over_relay'])
    check('fuzz_exercised_window_and_fake', st['window_trials'] > 0 and st['fake_trials'] > 0 and st['z1_cleared'] > 0, [st['window_trials'], st['fake_trials'], st['z1_cleared']])
    return st


def z3_lemmas():
    out = {}
    adm = z3.Int('adm')
    b = z3.Int('b')

    def run(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    win = z3.And(5 * adm > 6 * STD_CHARGE_MAX, 5 * adm <= 6 * X1_OVIP_FIRST_CAP)
    out['window_nonempty'] = run(win)
    out['window_below_478801'] = run(win, adm < WIN_LO)
    out['window_above_482162'] = run(win, adm > WIN_HI)
    ce = (5 * b + 3) / 4
    out['clamp_binds_below_319201'] = run(b >= 1, b <= 319200, z3.If(ce < STD_CHARGE_MAX, ce, STD_CHARGE_MAX) != ce)
    out['z1_table_plus_tmin_over_relay'] = run(b >= 1, b <= STD_CHARGE_MAX, b + T_MIN > STD_TX_WU)
    check('z3_window_nonempty', out['window_nonempty'] == 'sat')
    check('z3_window_exact_bounds', out['window_below_478801'] == 'unsat' and out['window_above_482162'] == 'unsat')
    check('z3_clamp_only_above_319200', out['clamp_binds_below_319201'] == 'unsat')
    check('z3_z1_table_relays', out['z1_table_plus_tmin_over_relay'] == 'unsat')
    out['version'] = z3.get_version_string()
    return out


def main():
    global A2, X1, X1P
    report = {'spec': 'SIT-BIP-0002 R6.5-Z1', 'base': 'F10 (sha16 %s); A2 (T2397) classification + X1P (T2404) intake' % F10_SHA16}
    try:
        X1 = load(X1_PATH, 'x1_for_z1')
        A2 = load(A2_PATH, 'a2_for_z1')
        X1P = load(X1P_PATH, 'x1p_for_z1')
        X1P.X1 = X1
        ok = check('modules_loaded', hasattr(A2, 'a2_gate') and hasattr(X1P, 'x1p_intake') and hasattr(X1, 'collapse'))
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    freeze_sha16 = None
    if ok:
        check('a2_literals_match', A2.ENABLED == ENABLED and tuple(A2.REQUIRED_CLASSES) == REQUIRED and A2.QUORUM == QUORUM and A2.F10_SHA16 == F10_SHA16)
        check('x1p_literals_match', X1P.A1_ENABLED == ENABLED and tuple(X1P.ALLOWED) == ALLOWED and X1P.ALIAS == ALIAS and sorted(X1P.DEFERRED) == sorted(DEFERRED) and X1P.F10_REF == F10_REF and X1P.F10_FIRST == F10_FIRST)
        check('x1_ovip_first_cap_401802', X1.cap_of(F10_FIRST['OV-Ip']) == X1_OVIP_FIRST_CAP)
        check('x1p_ovip_first_ceiling_399000', X1P.L_FIRST['OV-Ip'] == STD_CHARGE_MAX)
        others = {r + '/' + f: [ceil125(BASE[f][r]), (X1P.L_REF if f == 'ref' else X1P.L_FIRST)[r]] for r, f in ENTRIES if not (r == 'OV-Ip' and f == 'first')}
        check('only_ovip_first_differs_x1_vs_x1p', all(v[0] == v[1] for v in others.values()), {k: v for k, v in others.items() if v[0] != v[1]})
        report['scenarios'] = scenarios()
        report['fuzz'] = fuzz()
        report['z3'] = z3_lemmas()
        report['a2_replay'] = replay(A2_PATH, A2_TOKEN, 'a2')
        report['x1p_replay'] = replay(X1P_PATH, X1P_TOKEN, 'x1p')
        frozen = {'f10_sha16': F10_SHA16, 'f10_ref': F10_REF, 'f10_first': F10_FIRST, 'enabled': ENABLED,
                  'alias_of': ALIAS, 'deferred': DEFERRED, 'allowed_classes': list(ALLOWED),
                  'required_classes': list(REQUIRED), 'quorum': QUORUM,
                  'admitted': 'second-highest value among >=3 distinct-submitter reports per class',
                  'lifetime_ceiling_ref': X1P.L_REF, 'lifetime_ceiling_first': X1P.L_FIRST,
                  'std_charge_max': STD_CHARGE_MAX, 'safety': '5*adm <= 6*price; third verdict uses X1P table'}
        freeze_sha16 = hashlib.sha256(canon(frozen)).hexdigest()[:16]
        report['frozen_r65_record'] = frozen
        report['freeze_sha16'] = freeze_sha16
    failures = [c['name'] for c in CHECKS if not c['ok']]
    token = 'Z1_A2_X1P_COMPOSED_R65_FROZEN' if not failures else 'Z1_FAIL'
    report.update({
        'rules': {
            'Z1.1': 'Drop reports whose cpu_class is not byte-for-byte arm64, apple_m, riscv64 or x86_64 before dedup, classification and pricing.',
            'Z1.2': 'A2 third verdict: safe iff 5*adm <= 6*X1P_table (L-clamped; OV-Ip first <= 399,000), not raw X1.',
            'Z1.3': 'Veto clears iff arm64, apple_m, riscv64 have quorum on all 14 enabled entries and no allowed class is UNSAFE.',
            'Z1.4': 'R6.5 frozen under freeze_sha16; prices change only via Z1 intake or a new frozen table by soft fork.'
        },
        'red_team_handoff': 'Score T-412 / T-R65-F9-XCPU reports with z1_gate(), not a2_gate(). Lift the cross-CPU veto when veto_clears is true and adopt z1 table if needs_table_raise. UNSAFE means escalate and retime.',
        'scope': 'Deterministic; no timing. Runs A2 a2_gate/admitted/trio/baseline, X1 collapse/intake and X1P x1p_intake unmodified. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS),
        'failures': failures, 'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-Z1 | %s | window=%d..%d | freeze_sha16=%s | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, WIN_LO, WIN_HI, freeze_sha16, report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
