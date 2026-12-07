#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Z2: make the Z1 veto gate stateful (RT-Q3D.16 A2-H, finding G3) and keep X1P's 399,000 WU cap.

Z1 (T2409) closed RT-Q3D.16 G1 (relay gap) and G2 (self-named class). Like A2, it starts every call
from F10 and keeps no memory. RT-Q3D.16 G3: an x86_64 quorum at 1,457 WU raises MAYO-2 ref to 1,302 WU
in epoch 1. When x86_64 skips epoch 2, a stateless gate prices MAYO-2 ref at 1,041 WU again, so that
class runs at 1.40x its price and the adopted raise is undone.
Z2 rules (A2-H verbatim except the cap):
  Z2.1 Gate state = (adopted ref/first table, per-class admitted memory). Initial state = F10, empty memory.
  Z2.2 Each epoch: drop non-allowed classes (Z1.1), then run X1P intake from the adopted table (raise-only,
       aliases copy the parent, deferred rows frozen, lifetime ceiling L with OV-Ip first <= 399,000).
       The intake output becomes the adopted table.
  Z2.3 Memory: a fresh quorum (>= 3 distinct submitters) for (class, field, row) replaces the stored
       admitted value. Otherwise the stored value persists.
  Z2.4 Each stored value is judged against (previous price, new price) with A2's ladder. The veto clears iff
       arm64, apple_m and riscv64 have a stored value on all 14 entries with none UNSAFE, and no allowed
       class is UNSAFE.
Difference from A2-H: the cap is 399,000 instead of 399,551. Z2 therefore marks OV-Ip first UNSAFE for stored
values of 478,801..479,461 WU, where A2-H says safe at a 399,551 WU price. Everywhere else Z2 equals A2-H.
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
Z1_PATH = HERE / 'sit_bip_0002_r6_5_z1_a2_x1p_composed_freeze.py'
RT16_PATH = ROOT / 'implementation' / 'redteam' / 'rt_q3d16_a2_veto_lift_gate_attack.py'
Z1_TOKEN = 'Z1_A2_X1P_COMPOSED_R65_FROZEN'
RT16_TOKEN = 'RTQ3D16_A2_RELAY_GAP_FAKE_CLASS_STATELESS_A2H_BOUNDED'
F10_SHA16 = 'c7357f17e5963429'
Z1_FREEZE_SHA16 = 'e758f54ca5b25652'
F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
ENABLED = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'QRUOV-1q127L3-aes', 'MAYO-3', 'QRUOV-1q31L3-aes']
ALLOWED = ('arm64', 'apple_m', 'riscv64', 'x86_64')
REQUIRED = ('arm64', 'apple_m', 'riscv64')
QUORUM = 3
STD_TX_WU = 400000
STD_CHARGE_MAX = 399000
RT_S_CAP = 399551
T_MIN = 449
WIN_LO = (6 * STD_CHARGE_MAX) // 5 + 1
WIN_HI = (6 * RT_S_CAP) // 5
FIELDS = ('ref', 'first')
ENTRIES = [(r, f) for f in FIELDS for r in ENABLED]
RANK = {'COVERED': 0, 'SAFE_NO_RAISE': 1, 'SAFE_AFTER_X1P': 2, 'INSUFFICIENT': 3, 'UNSAFE': 4}
CHECKS = []
A2 = X1 = X1P = Z1 = RT16 = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':')).encode()


def init_state():
    return {'ref': dict(F10_REF), 'first': dict(F10_FIRST), 'mem': {}}


def advance(z):
    return {'ref': z['ref'], 'first': z['first'], 'mem': z['mem']}


def enabled_table(z):
    return {f: {r: z[f][r] for r in ENABLED} for f in FIELDS}


def verdict(a, cur, new):
    if a is None:
        return 'INSUFFICIENT'
    if a <= cur:
        return 'COVERED'
    if 5 * a <= 6 * cur:
        return 'SAFE_NO_RAISE'
    if 5 * a <= 6 * new:
        return 'SAFE_AFTER_X1P'
    return 'UNSAFE'


def z2_gate(state, reports):
    allowed = [r for r in reports if isinstance(r.get('cpu_class'), str) and r['cpu_class'] in ALLOWED]
    kept, dropped = X1.collapse(allowed)
    o = X1P.x1p_intake(state['ref'], state['first'], allowed)
    mem = dict(state['mem'])
    fresh = 0
    for c in ALLOWED:
        for row, f in ENTRIES:
            a, n = A2.admitted(kept, c, row, f)
            if a is not None:
                mem[(c, f, row)] = a
                fresh += 1
    cur = {'ref': state['ref'], 'first': state['first']}
    new = {'ref': o['ref'], 'first': o['first']}
    classes = {}
    for c in ALLOWED:
        ent = {row + '/' + f: verdict(mem.get((c, f, row)), cur[f][row], new[f][row]) for row, f in ENTRIES}
        classes[c] = {'worst': max(ent.values(), key=lambda v: RANK[v]), 'entries': ent}
    clears = all(RANK[classes[c]['worst']] <= 2 for c in REQUIRED) and all(classes[c]['worst'] != 'UNSAFE' for c in ALLOWED)
    return {'ref': o['ref'], 'first': o['first'], 'mem': mem, 'veto_clears': clears, 'classes': classes,
            'fresh_quorum_entries': fresh, 'escalated_lifetime': o['escalated_lifetime'],
            'rejected_class': len(reports) - len(allowed), 'dropped': dropped}


def replay(path, token, name, must=None):
    p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else None
    check(name + '_exit_0', p.returncode == 0, p.returncode if p.returncode == 0 else p.stderr[-300:])
    ok = last is not None and last.startswith('PASS: ') and token in last and (must is None or must in last)
    check(name + '_pass_token', ok, last)
    return {'returncode': p.returncode, 'status_line': last}


def scenarios():
    res = {}
    s = init_state()
    z = z2_gate(s, [])
    check('s0_no_reports_keeps_veto', (not z['veto_clears']) and z['ref'] == F10_REF and z['first'] == F10_FIRST and not z['mem'])
    reps = A2.baseline()
    z, y = z2_gate(s, reps), Z1.z1_gate(reps)
    check('s1_baseline_clears_like_z1', z['veto_clears'] and y['veto_clears'] and z['ref'] == F10_REF and z['first'] == F10_FIRST and len(z['mem']) == 3 * len(ENTRIES), len(z['mem']))

    reps = A2.baseline() + A2.trio('zz-fake', ref_vals={'MAYO-1': (3000, 3100, 3200)})
    z, y = z2_gate(s, reps), Z1.z1_gate(reps)
    check('g2_invented_class_dropped_no_memory', z['veto_clears'] and y['veto_clears'] and z['rejected_class'] == 3 and z['ref'] == F10_REF and z['first'] == F10_FIRST and all(k[0] in ALLOWED for k in z['mem']))

    win = {}
    for tag, w in (('edge', WIN_LO - 1), ('lo', WIN_LO), ('mid', 479000), ('hi', WIN_HI), ('above', WIN_HI + 1)):
        reps = A2.baseline(skip=('arm64',)) + A2.trio('arm64', first_vals={'OV-Ip': (470000, w, 490000)})
        z, y = z2_gate(s, reps), Z1.z1_gate(reps)
        h = RT16.a2h_gate(F10_REF, F10_FIRST, {}, reps)
        win[tag] = {'adm': w, 'z2_clears': z['veto_clears'], 'z2_verdict': z['classes']['arm64']['entries']['OV-Ip/first'],
                    'z2_ovip_first': z['first']['OV-Ip'], 'z2_lifetime_escalations': len(z['escalated_lifetime']),
                    'z1_clears': y['veto_clears'], 'a2h_clears': h['veto_clears'], 'a2h_ovip_first': h['first']['OV-Ip']}
    e = win['edge']
    check('g1_edge_478800_all_clear', e['z2_clears'] and e['z1_clears'] and e['a2h_clears'] and e['z2_verdict'] == 'SAFE_AFTER_X1P' and e['z2_ovip_first'] == STD_CHARGE_MAX and e['a2h_ovip_first'] == RT_S_CAP and e['z2_lifetime_escalations'] > 0, e)
    check('g1_window_z2_unsafe_a2h_safe', all((not win[k]['z2_clears']) and win[k]['z2_verdict'] == 'UNSAFE' and (not win[k]['z1_clears']) and win[k]['a2h_clears'] and win[k]['z2_ovip_first'] == STD_CHARGE_MAX for k in ('lo', 'mid', 'hi')), [win[k] for k in ('lo', 'mid', 'hi')])
    a = win['above']
    check('g1_above_window_all_hold', (not a['z2_clears']) and (not a['z1_clears']) and (not a['a2h_clears']), a)
    res['ovip_first_window'] = win

    e1 = A2.baseline() + A2.trio('x86_64', ref_vals={'MAYO-2': (1400, 1457, 1500)})
    e2 = A2.baseline()
    za = z2_gate(s, e1)
    zb = z2_gate(advance(za), e2)
    y1, y2 = Z1.z1_gate(e1), Z1.z1_gate(e2)
    hm = zb['mem'].get(('x86_64', 'ref', 'MAYO-2'))
    check('g3_ctrl_z1_stateless_lowers_raise', y1['veto_clears'] and y1['table']['ref']['MAYO-2'] == 1302 and y2['veto_clears'] and y2['table']['ref']['MAYO-2'] == 1041 and 5 * 1457 > 6 * 1041, [y1['table']['ref']['MAYO-2'], y2['table']['ref']['MAYO-2']])
    check('g3_z2_keeps_raise_and_memory', za['veto_clears'] and za['ref']['MAYO-2'] == 1302 and zb['veto_clears'] and zb['ref']['MAYO-2'] == 1302 and hm == 1457 and 5 * hm <= 6 * zb['ref']['MAYO-2'], [za['ref']['MAYO-2'], zb['ref']['MAYO-2'], hm])
    res['g3_mayo2_ref'] = {'z1_epoch1': y1['table']['ref']['MAYO-2'], 'z1_epoch2': y2['table']['ref']['MAYO-2'],
                           'z2_epoch1': za['ref']['MAYO-2'], 'z2_epoch2': zb['ref']['MAYO-2'], 'x86_memory': hm}

    u1 = A2.baseline() + A2.trio('x86_64', ref_vals={'MAYO-1': (3000, 3100, 3200)})
    u3 = A2.baseline() + A2.trio('x86_64')
    ua = z2_gate(s, u1)
    ub = z2_gate(advance(ua), e2)
    uc = z2_gate(advance(ub), u3)
    ha = RT16.a2h_gate(F10_REF, F10_FIRST, {}, u1)
    hb = RT16.a2h_gate(ha['ref'], ha['first'], ha['mem'], e2)
    hc = RT16.a2h_gate(hb['ref'], hb['first'], hb['mem'], u3)
    seq = [ua['veto_clears'], ub['veto_clears'], uc['veto_clears']]
    check('g3b_stale_unsafe_holds_until_requote', seq == [False, False, True] and [ha['veto_clears'], hb['veto_clears'], hc['veto_clears']] == seq and y2['veto_clears'] and uc['ref']['MAYO-1'] == 2497, [seq, uc['ref']['MAYO-1']])
    ro = all(ub[f][r] >= ua[f][r] and uc[f][r] >= ub[f][r] for f in FIELDS for r in F10_REF)
    check('g3b_raise_only_across_epochs', ro)
    res['g3b_stale_unsafe'] = {'z2_veto_by_epoch': seq, 'z1_epoch2_clears': y2['veto_clears'], 'mayo1_ref_after': uc['ref']['MAYO-1']}
    return res


def fuzz(trials=200, epochs=8):
    rng = random.Random(2410)
    st = {'trials': trials, 'epochs': epochs, 'z2_clear_epochs': 0, 'a2h_clear_epochs': 0, 'invariant_violations': 0,
          'violation_samples': [], 'fake_influenced': 0, 'table_mismatch_vs_a2h': 0, 'memory_mismatch_vs_a2h': 0,
          'z2_clears_a2h_not': 0, 'a2h_clears_z2_not_window': 0, 'unexplained_veto_diff': 0,
          'epoch0_mismatch_vs_z1': 0, 'z1_stateless_lowering_epochs': 0, 'window_epochs': 0,
          'lifetime_escalation_epochs': 0, 'injected_epochs': 0}
    for t in range(trials):
        truth = {c: {(f, r): rng.uniform(0.85, 1.45) for f in FIELDS for r in ENABLED} for c in ALLOWED}
        zs = init_state()
        hs = (dict(F10_REF), dict(F10_FIRST), {})
        z1_adopted = None
        for ep in range(epochs):
            tag = 't%de%d' % (t, ep)
            reps = []
            for c in REQUIRED:
                if rng.random() < 0.85:
                    reps += RT16.honest(rng, c, truth[c], rng.randint(3, 4), tag)
            if rng.random() < 0.5:
                reps += RT16.honest(rng, 'x86_64', truth['x86_64'], rng.randint(3, 4), tag)
            if rng.random() < 0.15:
                st['injected_epochs'] += 1
                c = rng.choice(REQUIRED)
                w = rng.randint(WIN_LO - 3000, WIN_HI + 3000)
                for j, v in enumerate((w + 4000, w, w - 4000)):
                    fv = {r: F10_FIRST[r] for r in ENABLED}
                    fv['OV-Ip'] = v
                    reps.append({'cpu_class': c, 'submitter': '%s-inj-%s-%d' % (c, tag, j), 'ref': {r: F10_REF[r] for r in ENABLED}, 'first': fv})
            mode = rng.choice(['none', 'block', 'raise'])
            allr = reps + (RT16.fake_reports(mode) if mode != 'none' else [])
            z = z2_gate(zs, allr)
            z0 = z2_gate(zs, reps)
            if (z['ref'], z['first'], z['veto_clears'], z['mem']) != (z0['ref'], z0['first'], z0['veto_clears'], z0['mem']):
                st['fake_influenced'] += 1
            h = RT16.a2h_gate(hs[0], hs[1], hs[2], allr)
            bad = RT16.a2h_violations(zs['ref'], zs['first'], z)
            if z['first']['OV-Ip'] > STD_CHARGE_MAX:
                bad.append(['z2_cap', 'OV-Ip'])
            if any(k[0] not in ALLOWED for k in z['mem']):
                bad.append(['class', 'mem'])
            if bad:
                st['invariant_violations'] += len(bad)
                if len(st['violation_samples']) < 5:
                    st['violation_samples'].append([t, ep, bad[:3]])
            tab_ok = (all(z['ref'][r] == h['ref'][r] for r in F10_REF)
                      and all(z['first'][r] == h['first'][r] for r in F10_REF if r != 'OV-Ip')
                      and z['first']['OV-Ip'] == min(h['first']['OV-Ip'], STD_CHARGE_MAX))
            st['table_mismatch_vs_a2h'] += int(not tab_ok)
            st['memory_mismatch_vs_a2h'] += int(z['mem'] != h['mem'])
            window = any(WIN_LO <= v <= WIN_HI for k, v in z['mem'].items() if k[1] == 'first' and k[2] == 'OV-Ip')
            st['window_epochs'] += int(window)
            if z['veto_clears'] and not h['veto_clears']:
                st['z2_clears_a2h_not'] += 1
            if h['veto_clears'] and not z['veto_clears']:
                if window:
                    st['a2h_clears_z2_not_window'] += 1
                else:
                    st['unexplained_veto_diff'] += 1
            y = Z1.z1_gate(allr)
            if ep == 0 and (y['veto_clears'] != z['veto_clears'] or y['table'] != enabled_table(z)):
                st['epoch0_mismatch_vs_z1'] += 1
            if y['veto_clears']:
                if z1_adopted is not None and any(y['table'][f][r] < z1_adopted[f][r] for r, f in ENTRIES):
                    st['z1_stateless_lowering_epochs'] += 1
                z1_adopted = y['table']
            st['z2_clear_epochs'] += int(z['veto_clears'])
            st['a2h_clear_epochs'] += int(h['veto_clears'])
            st['lifetime_escalation_epochs'] += int(bool(z['escalated_lifetime']))
            zs = advance(z)
            hs = (h['ref'], h['first'], h['mem'])
    check('fuzz_zero_invariant_violations', st['invariant_violations'] == 0, st['violation_samples'])
    check('fuzz_inert_to_self_named_class', st['fake_influenced'] == 0, st['fake_influenced'])
    check('fuzz_tables_equal_a2h_except_ovip_first_cap', st['table_mismatch_vs_a2h'] == 0, st['table_mismatch_vs_a2h'])
    check('fuzz_memory_equal_a2h', st['memory_mismatch_vs_a2h'] == 0, st['memory_mismatch_vs_a2h'])
    check('fuzz_z2_never_clears_where_a2h_holds', st['z2_clears_a2h_not'] == 0, st['z2_clears_a2h_not'])
    check('fuzz_all_veto_differences_in_window', st['unexplained_veto_diff'] == 0, st['unexplained_veto_diff'])
    check('fuzz_epoch0_equals_z1', st['epoch0_mismatch_vs_z1'] == 0, st['epoch0_mismatch_vs_z1'])
    check('fuzz_live', st['z2_clear_epochs'] > 0 and st['injected_epochs'] > 0, [st['z2_clear_epochs'], st['injected_epochs']])
    return st


def z3_lemmas():
    out = {}
    a, t, t2, b, p = z3.Ints('a t t2 b p')

    def run(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    out['stateful_raise_only_loses_bound'] = run(t > 0, t2 >= t, 5 * a <= 6 * t, 5 * a > 6 * t2)
    cb = (5 * b + 3) / 4
    out['ctrl_stateless_reset_breaks_bound'] = run(b > 0, a > b, 5 * a <= 6 * cb, 5 * a > 6 * b)
    win = z3.And(5 * a > 6 * STD_CHARGE_MAX, 5 * a <= 6 * RT_S_CAP)
    out['window_nonempty'] = run(win)
    out['window_below_lo'] = run(win, a < WIN_LO)
    out['window_above_hi'] = run(win, a > WIN_HI)
    out['z2_price_over_relay'] = run(p >= 1, p <= STD_CHARGE_MAX, p + T_MIN > STD_TX_WU)
    check('z3_stateful_raise_only_keeps_1p2', out['stateful_raise_only_loses_bound'] == 'unsat')
    check('z3_ctrl_stateless_reset_breaks_1p2', out['ctrl_stateless_reset_breaks_bound'] == 'sat')
    check('z3_window_nonempty', out['window_nonempty'] == 'sat')
    check('z3_window_exact_478801_479461', out['window_below_lo'] == 'unsat' and out['window_above_hi'] == 'unsat' and WIN_LO == 478801 and WIN_HI == 479461, [WIN_LO, WIN_HI])
    check('z3_z2_price_relays', out['z2_price_over_relay'] == 'unsat')
    out['version'] = z3.get_version_string()
    return out


def main():
    global A2, X1, X1P, Z1, RT16
    report = {'spec': 'SIT-BIP-0002 R6.5-Z2', 'base': 'F10 (sha16 %s); Z1 (freeze %s) + RT-Q3D.16 A2-H state rule' % (F10_SHA16, Z1_FREEZE_SHA16)}
    try:
        X1 = load(X1_PATH, 'x1_for_z2')
        A2 = load(A2_PATH, 'a2_for_z2')
        X1P = load(X1P_PATH, 'x1p_for_z2')
        X1P.X1 = X1
        Z1 = load(Z1_PATH, 'z1_for_z2')
        Z1.X1, Z1.A2, Z1.X1P = X1, A2, X1P
        RT16 = load(RT16_PATH, 'rt16_for_z2')
        RT16.X1, RT16.A2 = X1, A2
        ok = check('modules_loaded', hasattr(Z1, 'z1_gate') and hasattr(RT16, 'a2h_gate') and hasattr(X1P, 'x1p_intake') and hasattr(A2, 'admitted'))
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    freeze_sha16 = None
    if ok:
        check('literals_match_z1_x1p_rt16', Z1.F10_REF == F10_REF and Z1.F10_FIRST == F10_FIRST and Z1.ENABLED == ENABLED and tuple(Z1.ALLOWED) == ALLOWED and tuple(Z1.REQUIRED) == REQUIRED and Z1.QUORUM == QUORUM and X1P.F10_REF == F10_REF and X1P.F10_FIRST == F10_FIRST and RT16.F10_REF == F10_REF and RT16.F10_FIRST == F10_FIRST and RT16.ENABLED == ENABLED and tuple(RT16.ALLOWED) == ALLOWED and tuple(RT16.REQUIRED) == REQUIRED)
        check('caps_399000_vs_rt_399551', X1P.L_FIRST['OV-Ip'] == STD_CHARGE_MAX and RT16.S_CAP == RT_S_CAP and RT16.T_MIN_WU == T_MIN and RT16.OVIP_MAX_SAFE_ADM == WIN_HI, [X1P.L_FIRST['OV-Ip'], RT16.S_CAP, RT16.OVIP_MAX_SAFE_ADM])
        diff = {r + '/' + f: [(X1P.L_REF if f == 'ref' else X1P.L_FIRST)[r], RT16.lim(f, r)] for r, f in ENTRIES if (X1P.L_REF if f == 'ref' else X1P.L_FIRST)[r] != RT16.lim(f, r)}
        check('only_ovip_first_ceiling_differs', list(diff) == ['OV-Ip/first'], diff)
        report['scenarios'] = scenarios()
        report['fuzz'] = fuzz()
        report['z3'] = z3_lemmas()
        report['z1_replay'] = replay(Z1_PATH, Z1_TOKEN, 'z1', must='freeze_sha16=' + Z1_FREEZE_SHA16)
        report['rt16_replay'] = replay(RT16_PATH, RT16_TOKEN, 'rt16')
        frozen = {'parent_z1_freeze_sha16': Z1_FREEZE_SHA16, 'f10_sha16': F10_SHA16, 'enabled': ENABLED,
                  'allowed_classes': list(ALLOWED), 'required_classes': list(REQUIRED), 'quorum': QUORUM,
                  'lifetime_ceiling_ref': X1P.L_REF, 'lifetime_ceiling_first': X1P.L_FIRST, 'std_charge_max': STD_CHARGE_MAX,
                  'state': 'adopted table = X1P intake output each epoch; per (class, field, row) admitted value replaced only by a fresh quorum',
                  'safety': 'stored value a vs previous price c and new price n: COVERED a<=c; SAFE_NO_RAISE 5a<=6c; SAFE_AFTER_X1P 5a<=6n; else UNSAFE'}
        freeze_sha16 = hashlib.sha256(canon(frozen)).hexdigest()[:16]
        report['frozen_r65_record'] = frozen
        report['freeze_sha16'] = freeze_sha16
    failures = [c['name'] for c in CHECKS if not c['ok']]
    token = 'Z2_STATEFUL_A2H_X1P_R65_FROZEN' if not failures else 'Z2_FAIL'
    report.update({
        'rules': {
            'Z2.1': 'Gate state = (adopted ref/first table, per-class admitted memory); initial state F10 and empty memory.',
            'Z2.2': 'Each epoch: drop non-allowed classes, run X1P intake from the adopted table (raise-only, alias = parent, deferred frozen, OV-Ip first <= 399,000); the output becomes the adopted table.',
            'Z2.3': 'A fresh quorum for (class, field, row) replaces the stored admitted value; otherwise it persists.',
            'Z2.4': 'Veto clears iff arm64, apple_m, riscv64 have stored values on all 14 entries, none UNSAFE, and no allowed class is UNSAFE.'
        },
        'red_team_handoff': 'Adopts RT-Q3D.16 A2-H verbatim except the cap: 399,000 (X1P) instead of 399,551, so Z2 holds the veto for OV-Ip first stored values 478,801..479,461 WU where A2-H clears. Score T-412 / T-R65-F9-XCPU epochs with z2_gate(state, reports) and carry its returned state.',
        'scope': 'Deterministic; no timing. Runs Z1 z1_gate, X1P x1p_intake, X1 collapse, A2 admitted/trio/baseline and RT-Q3D.16 a2h_gate/a2h_violations/honest/fake_reports unmodified. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS),
        'failures': failures, 'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-Z2 | %s | window=%d..%d | freeze_sha16=%s | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, WIN_LO, WIN_HI, freeze_sha16, report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
