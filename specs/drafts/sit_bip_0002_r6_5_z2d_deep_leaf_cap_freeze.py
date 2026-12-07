#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Z2D: Z2's stateful veto gate with RT-Q3D.17's depth-aware OV-Ip cap (X1-D).

RT-Q3D.17 (T2412): Z2/X1P cap OV-Ip first spends at 399,000 WU using RT-Q3D.15's T_MIN (449 WU),
which prices only a depth-0 control block. BIP-341 control blocks are 33+32*d bytes for d <= 128,
fixed when the output is funded. At 399,000 WU, the smallest spend of a depth-18 leaf is 400,027 WU,
so every OV-Ip leaf at depth 18..128 becomes nonstandard by automatic intake, with no owner action.

Z2D rules:
  Z2D.1 Lifetime ceiling L = max(F10, min(ceil(1.25*F10), S_D)), S_D = 400,000 - T_MAX = 395,453 WU,
        where T_MAX = 4,547 WU is the non-charged weight of the smallest 1-in-1-out depth-128 spend.
        Only OV-Ip's first-spend ceiling changes (399,000 -> 395,453).
  Z2D.2 Gate state and memory rules: Z2.1-Z2.4 verbatim (Z2's z2_gate runs unmodified, bound to an
        X1P instance whose only change is that constant, exactly as RT-Q3D.17 builds X1-D).
  Z2D.3 Consequence: a stored OV-Ip first value a is SAFE_AFTER only if 5a <= 6*395,453, so Z2D holds
        the veto for a in 474,544..479,461 where A2-H clears (Z2's window 478,801..479,461 is a subset).
Deterministic; no timing. 0 consensus bytes. No F10 price changed.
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
Z2_PATH = HERE / 'sit_bip_0002_r6_5_z2_stateful_a2h_freeze.py'
RT16_PATH = ROOT / 'implementation' / 'redteam' / 'rt_q3d16_a2_veto_lift_gate_attack.py'
RT17_PATH = ROOT / 'implementation' / 'redteam' / 'rt_q3d17_x1p_deep_leaf_relay_strand_gate.py'
Z2_TOKEN = 'Z2_STATEFUL_A2H_X1P_R65_FROZEN'
Z2_FREEZE_SHA16 = '11f460bde5c48700'
RT17_TOKEN = 'RTQ3D17_X1P_STRANDS_DEPTH18_X1D_BOUNDED'
F10_SHA16 = 'c7357f17e5963429'
STD_TX_WU = 400000
BLOCK_WU = 4000000
MAX_DEPTH = 128
T_MAX = 4547
S_D = STD_TX_WU - T_MAX
Z2_CAP = 399000
RT_S_CAP = 399551
WIN_LO = (6 * S_D) // 5 + 1
WIN_HI = (6 * RT_S_CAP) // 5
Z2_WIN_LO = (6 * Z2_CAP) // 5 + 1
CHECKS = []
X1 = A2 = XP = XD = Z2D = Z2C = RT16 = RT17 = None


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


def gate(state, reports):
    return Z2D.z2_gate(state, reports)


def stranded(price):
    return [d for d in range(MAX_DEPTH + 1) if price + RT17.overhead(d) > STD_TX_WU]


def deep_strand(z):
    return any(max(z['ref'][r], z['first'][r]) + T_MAX > STD_TX_WU for r in Z2D.ENABLED)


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
    F10_REF, F10_FIRST = Z2D.F10_REF, Z2D.F10_FIRST
    s = Z2D.init_state()
    z = gate(s, [])
    check('s0_no_reports_keeps_veto', (not z['veto_clears']) and z['ref'] == F10_REF and z['first'] == F10_FIRST and not z['mem'])
    z = gate(s, A2.baseline())
    check('s1_baseline_clears_at_f10', z['veto_clears'] and z['ref'] == F10_REF and z['first'] == F10_FIRST)
    reps = A2.baseline() + A2.trio('zz-fake', ref_vals={'MAYO-1': (3000, 3100, 3200)})
    z = gate(s, reps)
    check('g2_invented_class_dropped', z['veto_clears'] and z['rejected_class'] == 3 and z['ref'] == F10_REF and all(k[0] in Z2D.ALLOWED for k in z['mem']))

    win = {}
    for tag, w in (('edge', WIN_LO - 1), ('lo', WIN_LO), ('mid', 477000), ('z2_edge', Z2_WIN_LO - 1), ('hi', WIN_HI), ('above', WIN_HI + 1)):
        reps = A2.baseline(skip=('arm64',)) + A2.trio('arm64', first_vals={'OV-Ip': (470000, w, 490000)})
        d, c = gate(s, reps), Z2C.z2_gate(s, reps)
        h = RT16.a2h_gate(F10_REF, F10_FIRST, {}, reps)
        win[tag] = {'adm': w, 'z2d_clears': d['veto_clears'], 'z2d_verdict': d['classes']['arm64']['entries']['OV-Ip/first'],
                    'z2d_ovip_first': d['first']['OV-Ip'], 'z2d_stranded_depths': len(stranded(d['first']['OV-Ip'])),
                    'z2_clears': c['veto_clears'], 'z2_ovip_first': c['first']['OV-Ip'],
                    'z2_min_stranded_depth': (stranded(c['first']['OV-Ip']) or [None])[0],
                    'a2h_clears': h['veto_clears']}
    e = win['edge']
    check('edge_474543_all_clear_at_s_d', e['z2d_clears'] and e['z2d_verdict'] == 'SAFE_AFTER_X1P' and e['z2d_ovip_first'] == S_D and e['z2_clears'] and e['a2h_clears'], e)
    check('window_lo_mid_z2edge_z2d_holds_others_clear', all((not win[k]['z2d_clears']) and win[k]['z2d_verdict'] == 'UNSAFE' and win[k]['z2d_ovip_first'] == S_D and win[k]['z2_clears'] and win[k]['a2h_clears'] for k in ('lo', 'mid', 'z2_edge')), [win[k] for k in ('lo', 'mid', 'z2_edge')])
    hi = win['hi']
    check('window_hi_z2d_and_z2_hold_a2h_clears', (not hi['z2d_clears']) and (not hi['z2_clears']) and hi['a2h_clears'], hi)
    ab = win['above']
    check('above_window_all_hold', (not ab['z2d_clears']) and (not ab['z2_clears']) and (not ab['a2h_clears']), ab)
    check('z2d_no_depth_stranded_in_any_window_case', all(v['z2d_stranded_depths'] == 0 for v in win.values()), {k: v['z2d_stranded_depths'] for k, v in win.items()})
    check('ctrl_z2_399000_strands_from_depth18', e['z2_ovip_first'] == Z2_CAP and e['z2_min_stranded_depth'] == 18 and stranded(Z2_CAP) == list(range(18, MAX_DEPTH + 1)), e['z2_min_stranded_depth'])
    res['ovip_first_window'] = win

    e1 = A2.baseline() + A2.trio('x86_64', ref_vals={'MAYO-2': (1400, 1457, 1500)})
    e2 = A2.baseline()
    da = gate(s, e1)
    db = gate(Z2D.advance(da), e2)
    hm = db['mem'].get(('x86_64', 'ref', 'MAYO-2'))
    check('g3_z2d_keeps_raise_and_memory', da['veto_clears'] and da['ref']['MAYO-2'] == 1302 and db['veto_clears'] and db['ref']['MAYO-2'] == 1302 and hm == 1457 and 5 * hm <= 6 * 1302, [da['ref']['MAYO-2'], db['ref']['MAYO-2'], hm])
    u1 = A2.baseline() + A2.trio('x86_64', ref_vals={'MAYO-1': (3000, 3100, 3200)})
    u3 = A2.baseline() + A2.trio('x86_64')
    ua = gate(s, u1); ub = gate(Z2D.advance(ua), e2); uc = gate(Z2D.advance(ub), u3)
    ca = Z2C.z2_gate(s, u1); cb = Z2C.z2_gate(Z2C.advance(ca), e2); cc = Z2C.z2_gate(Z2C.advance(cb), u3)
    seq = [ua['veto_clears'], ub['veto_clears'], uc['veto_clears']]
    check('g3b_stale_unsafe_holds_until_requote_like_z2', seq == [False, False, True] and seq == [ca['veto_clears'], cb['veto_clears'], cc['veto_clears']] and uc['ref']['MAYO-1'] == 2497, [seq, uc['ref']['MAYO-1']])
    res['g3'] = {'mayo2_ref_epochs': [da['ref']['MAYO-2'], db['ref']['MAYO-2']], 'x86_memory': hm, 'stale_unsafe_veto_by_epoch': seq}
    return res


def fuzz(trials=200, epochs=8):
    rng = random.Random(2418)
    EN, ALLOWED, REQUIRED, FIELDS = Z2D.ENABLED, Z2D.ALLOWED, Z2D.REQUIRED, Z2D.FIELDS
    F10_REF, F10_FIRST = Z2D.F10_REF, Z2D.F10_FIRST
    st = {'trials': trials, 'epochs': epochs, 'invariant_violations': 0, 'violation_samples': [], 'z2d_deep_strand_epochs': 0,
          'z2_deep_strand_epochs': 0, 'fake_influenced': 0, 'table_mismatch': 0, 'memory_mismatch': 0,
          'z2d_clears_other_holds': 0, 'unexplained_veto_diff': 0, 'window_explained_holds': 0,
          'z2d_clear_epochs': 0, 'injected_epochs': 0, 'z2d_at_cap_epochs': 0}
    for t in range(trials):
        truth = {c: {(f, r): rng.uniform(0.85, 1.45) for f in FIELDS for r in EN} for c in ALLOWED}
        ds, cs = Z2D.init_state(), Z2C.init_state()
        hs = (dict(F10_REF), dict(F10_FIRST), {})
        for ep in range(epochs):
            tag = 'd%de%d' % (t, ep)
            reps = []
            for c in REQUIRED:
                if rng.random() < 0.85:
                    reps += RT16.honest(rng, c, truth[c], rng.randint(3, 4), tag)
            if rng.random() < 0.5:
                reps += RT16.honest(rng, 'x86_64', truth['x86_64'], rng.randint(3, 4), tag)
            if rng.random() < 0.2:
                st['injected_epochs'] += 1
                c = rng.choice(REQUIRED)
                w = rng.randint(WIN_LO - 3000, WIN_HI + 3000)
                for j, v in enumerate((w + 4000, w, w - 4000)):
                    fv = {r: F10_FIRST[r] for r in EN}
                    fv['OV-Ip'] = v
                    reps.append({'cpu_class': c, 'submitter': '%s-inj-%s-%d' % (c, tag, j), 'ref': {r: F10_REF[r] for r in EN}, 'first': fv})
            mode = rng.choice(['none', 'block', 'raise'])
            allr = reps + (RT16.fake_reports(mode) if mode != 'none' else [])
            d = gate(ds, allr)
            d0 = gate(ds, reps)
            if (d['ref'], d['first'], d['veto_clears'], d['mem']) != (d0['ref'], d0['first'], d0['veto_clears'], d0['mem']):
                st['fake_influenced'] += 1
            c = Z2C.z2_gate(cs, allr)
            h = RT16.a2h_gate(hs[0], hs[1], hs[2], allr)
            bad = RT16.a2h_violations(ds['ref'], ds['first'], d)
            if d['first']['OV-Ip'] > S_D:
                bad.append(['z2d_cap', 'OV-Ip'])
            if deep_strand(d):
                bad.append(['depth128_relay'])
                st['z2d_deep_strand_epochs'] += 1
            if bad:
                st['invariant_violations'] += len(bad)
                if len(st['violation_samples']) < 5:
                    st['violation_samples'].append([t, ep, bad[:3]])
            st['z2_deep_strand_epochs'] += int(deep_strand(c))
            st['z2d_at_cap_epochs'] += int(d['first']['OV-Ip'] == S_D)
            tab_ok = (all(d['ref'][r] == c['ref'][r] == h['ref'][r] for r in F10_REF)
                      and all(d['first'][r] == c['first'][r] == h['first'][r] for r in F10_REF if r != 'OV-Ip')
                      and d['first']['OV-Ip'] == min(c['first']['OV-Ip'], S_D) == min(h['first']['OV-Ip'], S_D))
            st['table_mismatch'] += int(not tab_ok)
            st['memory_mismatch'] += int(not (d['mem'] == c['mem'] == h['mem']))
            window = any(WIN_LO <= v <= WIN_HI for k, v in d['mem'].items() if k[1] == 'first' and k[2] == 'OV-Ip')
            if d['veto_clears'] and not (c['veto_clears'] and h['veto_clears']):
                st['z2d_clears_other_holds'] += 1
            if (c['veto_clears'] or h['veto_clears']) and not d['veto_clears']:
                if window:
                    st['window_explained_holds'] += 1
                else:
                    st['unexplained_veto_diff'] += 1
            st['z2d_clear_epochs'] += int(d['veto_clears'])
            ds, cs = Z2D.advance(d), Z2C.advance(c)
            hs = (h['ref'], h['first'], h['mem'])
    check('fuzz_zero_invariant_violations', st['invariant_violations'] == 0, st['violation_samples'])
    check('fuzz_zero_depth128_strands', st['z2d_deep_strand_epochs'] == 0, st['z2d_deep_strand_epochs'])
    check('fuzz_ctrl_z2_deep_strands_reproduce', st['z2_deep_strand_epochs'] > 0, st['z2_deep_strand_epochs'])
    check('fuzz_inert_to_self_named_class', st['fake_influenced'] == 0, st['fake_influenced'])
    check('fuzz_tables_equal_except_ovip_first_min_s_d', st['table_mismatch'] == 0, st['table_mismatch'])
    check('fuzz_memory_equal_z2_and_a2h', st['memory_mismatch'] == 0, st['memory_mismatch'])
    check('fuzz_z2d_never_clears_where_z2_or_a2h_holds', st['z2d_clears_other_holds'] == 0, st['z2d_clears_other_holds'])
    check('fuzz_all_veto_differences_in_window', st['unexplained_veto_diff'] == 0, st['unexplained_veto_diff'])
    check('fuzz_live', st['z2d_clear_epochs'] > 0 and st['injected_epochs'] > 0 and st['z2d_at_cap_epochs'] > 0, [st['z2d_clear_epochs'], st['injected_epochs'], st['z2d_at_cap_epochs']])
    return st


def z3_lemmas():
    out = {}
    d, p, a, t, t2 = z3.Ints('d p a t t2')
    cb = 33 + 32 * d
    ov = RT17.NONCB_WU + z3.If(cb < 253, 1, z3.If(cb <= 65535, 3, 5)) + cb
    dom = z3.And(d >= 0, d <= MAX_DEPTH)

    def run(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    out['z2d_price_strands_any_depth'] = run(dom, p >= 1, p <= S_D, p + ov > STD_TX_WU)
    out['ctrl_s_d_plus1_depth128_strands'] = run(d == MAX_DEPTH, p == S_D + 1, p + ov > STD_TX_WU)
    out['ctrl_z2_cap_depth18_strands'] = run(d == 18, p == Z2_CAP, p + ov > STD_TX_WU)
    win = z3.And(5 * a > 6 * S_D, 5 * a <= 6 * RT_S_CAP)
    out['window_nonempty'] = run(win)
    out['window_below_lo'] = run(win, a < WIN_LO)
    out['window_above_hi'] = run(win, a > WIN_HI)
    out['z2_window_outside_z2d_window'] = run(5 * a > 6 * Z2_CAP, 5 * a <= 6 * RT_S_CAP, z3.Not(win))
    out['raise_only_loses_1p2_bound'] = run(t > 0, t2 >= t, 5 * a <= 6 * t, 5 * a > 6 * t2)
    check('z3_no_price_le_s_d_strands_any_depth', out['z2d_price_strands_any_depth'] == 'unsat')
    check('z3_s_d_is_tight', out['ctrl_s_d_plus1_depth128_strands'] == 'sat')
    check('z3_ctrl_z2_cap_strands_depth18', out['ctrl_z2_cap_depth18_strands'] == 'sat')
    check('z3_window_exact_474544_479461', out['window_nonempty'] == 'sat' and out['window_below_lo'] == 'unsat' and out['window_above_hi'] == 'unsat' and WIN_LO == 474544 and WIN_HI == 479461, [WIN_LO, WIN_HI])
    check('z3_z2_window_subset', out['z2_window_outside_z2d_window'] == 'unsat')
    check('z3_raise_only_keeps_1p2', out['raise_only_loses_1p2_bound'] == 'unsat')
    out['version'] = z3.get_version_string()
    return out


def main():
    global X1, A2, XP, XD, Z2D, Z2C, RT16, RT17
    report = {'spec': 'SIT-BIP-0002 R6.5-Z2D', 'base': 'Z2 (freeze %s) + RT-Q3D.17 X1-D cap; F10 sha16 %s' % (Z2_FREEZE_SHA16, F10_SHA16)}
    try:
        X1 = load(X1_PATH, 'x1_z2d')
        A2 = load(A2_PATH, 'a2_z2d')
        XP = load(X1P_PATH, 'x1p_z2d')
        XP.X1 = X1
        XD = load(X1P_PATH, 'x1d_z2d')
        XD.X1 = X1
        XD.STD_CHARGE_MAX = S_D
        XD.L_REF = {r: XD.life(XD.F10_REF[r]) for r in XD.A1_ENABLED}
        XD.L_FIRST = {r: XD.life(XD.F10_FIRST[r]) for r in XD.A1_ENABLED}
        Z2D = load(Z2_PATH, 'z2_for_z2d')
        Z2D.X1, Z2D.A2, Z2D.X1P = X1, A2, XD
        Z2C = load(Z2_PATH, 'z2c_for_z2d')
        Z2C.X1, Z2C.A2, Z2C.X1P = X1, A2, XP
        RT16 = load(RT16_PATH, 'rt16_z2d')
        RT16.X1, RT16.A2 = X1, A2
        RT17 = load(RT17_PATH, 'rt17_z2d')
        ok = check('modules_loaded', hasattr(Z2D, 'z2_gate') and hasattr(RT16, 'a2h_gate') and hasattr(RT17, 'overhead') and hasattr(XD, 'x1p_intake'))
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    freeze_sha16 = None
    if ok:
        try:
            check('constants_match_rt17', RT17.T_MAX == T_MAX and RT17.S_D == S_D == 395453 and RT17.overhead(0) == 449 and RT17.overhead(MAX_DEPTH) == T_MAX, [RT17.T_MAX, RT17.S_D])
            check('literals_match_z2_x1p_rt16', Z2D.F10_REF == XD.F10_REF == RT16.F10_REF and Z2D.F10_FIRST == XD.F10_FIRST == RT16.F10_FIRST and Z2D.ENABLED == XD.A1_ENABLED == RT16.ENABLED and Z2D.STD_CHARGE_MAX == Z2_CAP == XP.L_FIRST['OV-Ip'] and RT16.S_CAP == RT_S_CAP)
            diff = {}
            for f, lp, ld in (('ref', XP.L_REF, XD.L_REF), ('first', XP.L_FIRST, XD.L_FIRST)):
                for r in XD.A1_ENABLED:
                    if lp[r] != ld[r]:
                        diff[f + ':' + r] = [lp[r], ld[r]]
            check('only_ovip_first_ceiling_changes', diff == {'first:OV-Ip': [Z2_CAP, S_D]}, diff)
            worst = {r: max(XD.L_REF[r], XD.L_FIRST[r]) + T_MAX for r in XD.A1_ENABLED}
            check('every_enabled_ceiling_relays_at_depth128', all(v <= STD_TX_WU for v in worst.values()), worst)
            per_block = {'f10': BLOCK_WU // XD.F10_FIRST['OV-Ip'], 'z2': BLOCK_WU // Z2_CAP, 'z2d': BLOCK_WU // S_D}
            check('ovip_first_spends_per_block_unchanged_at_10', per_block['z2d'] == per_block['z2'] == 10, per_block)
            report['ceilings'] = {'ref': XD.L_REF, 'first': XD.L_FIRST, 'depth128_worst_spend': worst, 'ovip_first_spends_per_block': per_block,
                                  'ovip_first_headroom_over_f10': round(S_D / XD.F10_FIRST['OV-Ip'] - 1, 4)}
            report['scenarios'] = scenarios()
            report['fuzz'] = fuzz()
            report['z3'] = z3_lemmas()
            report['rt17_replay'] = replay(RT17_PATH, RT17_TOKEN, 'rt17', must='S_D=%d' % S_D)
            report['z2_replay'] = replay(Z2_PATH, Z2_TOKEN, 'z2', must='freeze_sha16=' + Z2_FREEZE_SHA16)
            frozen = {'parent_z2_freeze_sha16': Z2_FREEZE_SHA16, 'f10_sha16': F10_SHA16, 'enabled': Z2D.ENABLED,
                      'allowed_classes': list(Z2D.ALLOWED), 'required_classes': list(Z2D.REQUIRED), 'quorum': Z2D.QUORUM,
                      'lifetime_ceiling_ref': XD.L_REF, 'lifetime_ceiling_first': XD.L_FIRST, 'std_charge_max': S_D,
                      't_max_depth128_wu': T_MAX,
                      'state': 'Z2.1-Z2.4 verbatim: adopted table = capped X1P intake output each epoch; per (class, field, row) admitted value replaced only by a fresh quorum',
                      'safety': 'stored value a vs previous price c and new price n: COVERED a<=c; SAFE_NO_RAISE 5a<=6c; SAFE_AFTER_X1P 5a<=6n; else UNSAFE'}
            freeze_sha16 = hashlib.sha256(canon(frozen)).hexdigest()[:16]
            report['frozen_r65_record'] = frozen
            report['freeze_sha16'] = freeze_sha16
        except Exception as ex:
            check('run_completed', False, repr(ex))
    failures = [c['name'] for c in CHECKS if not c['ok']]
    token = 'Z2D_DEEP_LEAF_CAP_R65_FROZEN' if not failures else 'Z2D_FAIL'
    report.update({
        'rules': {
            'Z2D.1': 'Lifetime ceiling L = max(F10, min(ceil(1.25*F10), 395,453)); 395,453 = 400,000 - 4,547 (smallest depth-128 1-in-1-out non-charged weight). Only OV-Ip first changes.',
            'Z2D.2': 'Gate state, intake, memory and veto rule: Z2.1-Z2.4 unchanged.',
            'Z2D.3': 'Every enabled ceiling + 4,547 <= 400,000, so automatic intake can never make a funded leaf at any BIP-341 depth nonstandard.'
        },
        'red_team_handoff': 'Adopts RT-Q3D.17 X1-D cap on top of RT-Q3D.16 A2-H state rule. Z2D holds the veto for OV-Ip first stored values 474,544..479,461 WU where A2-H clears. Score T-412 / T-R65-F9-XCPU epochs with Z2D (z2_gate bound to the X1-D intake) and carry its state. Remaining veto item: real cross-CPU reports on the 7 enabled rows.',
        'scope': 'Deterministic; no timing. Runs Z2 z2_gate, X1P x1p_intake (cap constant replaced exactly as RT-Q3D.17 does), X1 collapse, A2 admitted/trio/baseline, RT-Q3D.16 a2h_gate/a2h_violations/honest/fake_reports and RT-Q3D.17 overhead unmodified. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS),
        'failures': failures, 'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-Z2D | %s | cap=%d window=%d..%d | freeze_sha16=%s | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, S_D, WIN_LO, WIN_HI, freeze_sha16, report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
