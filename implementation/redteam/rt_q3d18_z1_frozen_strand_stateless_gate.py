#!/usr/bin/env python3
'''RT-Q3D.18 (Red-Team): attack on SIT-BIP-0002 R6.5-Z1 (T2409), the frozen veto-lift gate.

Z1 asks Red-Team to score cross-CPU reports with z1_gate() and lift the veto when veto_clears.
Two defects, both run against the unmodified z1_gate():
H1 Deep-leaf strand frozen in: Z1 binds A2 to X1P's 399,000 WU OV-Ip first-spend ceiling and
   freezes it (Z1.4). RT-Q3D.17 showed that value makes every funded OV-Ip leaf at Taproot depth
   18..128 nonstandard. One riscv64 quorum at 401,802 WU clears Z1's veto and adopts 399,000 WU;
   the depth-18 spend is 400,027 WU. Z1's own relay lemma uses the depth-0 T_MIN (449 WU).
H2 Stateless: z1_gate always runs x1p_intake from F10 and classifies only this epoch's reports.
   (a) A MAYO-2 raise adopted for an x86_64 quorum at 1.40x is priced back at 1,041 WU once x86_64
   skips an epoch, and the veto clears with that class over the 1.2x bound. (b) An adopted
   399,000 WU OV-Ip first price falls to 321,441 WU on the next baseline epoch (breaks X1P.4).
Counter-rule Z1-D: Z1 with (i) the X1P lifetime ceiling 400,000 - T_MAX(depth 128) = 395,453 WU
(RT-Q3D.17 X1-D) and (ii) state: intake runs from the currently adopted table, and per-class
admitted values persist until a newer quorum in that class replaces them. All else as Z1.
Deterministic; no timing; 0 consensus bytes; no F10 price changed.
'''
import importlib.util, json, random, re, subprocess, sys, time, hashlib
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
D = ROOT / 'specs' / 'drafts'
A2_PATH = D / 'sit_bip_0002_r6_5_a2_cross_cpu_safety_envelope.py'
X1_PATH = D / 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py'
X1P_PATH = D / 'sit_bip_0002_r6_5_x1p_alias_deferred_freeze.py'
Z1_PATH = D / 'sit_bip_0002_r6_5_z1_a2_x1p_composed_freeze.py'
RT17_PATH = HERE / 'rt_q3d17_x1p_deep_leaf_relay_strand_gate.py'
Z1_TOKEN = 'Z1_A2_X1P_COMPOSED_R65_FROZEN'
F10_SHA16 = 'c7357f17e5963429'
F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
ENABLED = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'QRUOV-1q127L3-aes', 'MAYO-3', 'QRUOV-1q31L3-aes']
ALIAS = {'OV-Ip-pkc-skc': 'OV-Ip-pkc', 'OV-Is-pkc-skc': 'OV-Is-pkc'}
FIELDS = ('ref', 'first')
ENTRIES = [(r, f) for f in FIELDS for r in ENABLED]
BASE = {'ref': F10_REF, 'first': F10_FIRST}
ALLOWED = ('arm64', 'apple_m', 'riscv64', 'x86_64')
REQUIRED = ('arm64', 'apple_m', 'riscv64')
FAKE = 'zz-sybil'
STD_TX_WU = 400000
Z1_CAP = 399000
S_D = 395453
T_MAX = 4547
Z1D_WIN_LO = (6 * S_D) // 5 + 1
Z1_SAFE_MAX = (6 * Z1_CAP) // 5
RANK = {'COVERED': 0, 'SAFE_NO_RAISE': 1, 'SAFE_AFTER_X1D': 2, 'INSUFFICIENT': 3, 'UNSAFE': 4}
CHECKS = []
A2 = X1 = X1P = XD = Z1 = RT17 = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def ceil125(b):
    return (5 * b + 3) // 4


def verdict(a, cur, new):
    if a is None:
        return 'INSUFFICIENT'
    if a <= cur:
        return 'COVERED'
    if 5 * a <= 6 * cur:
        return 'SAFE_NO_RAISE'
    if 5 * a <= 6 * new:
        return 'SAFE_AFTER_X1D'
    return 'UNSAFE'


def init_state():
    return {'ref': dict(F10_REF), 'first': dict(F10_FIRST), 'mem': {}}


def nxt(d):
    return {'ref': dict(d['ref']), 'first': dict(d['first']), 'mem': dict(d['mem'])}


def z1d_gate(state, reports):
    allowed = [r for r in reports if isinstance(r.get('cpu_class'), str) and r['cpu_class'] in ALLOWED]
    kept, dropped = X1.collapse(allowed)
    o = XD.x1p_intake(dict(state['ref']), dict(state['first']), allowed)
    cur = {'ref': state['ref'], 'first': state['first']}
    new = {'ref': o['ref'], 'first': o['first']}
    mem = dict(state['mem'])
    for c in ALLOWED:
        for row, f in ENTRIES:
            a, n = A2.admitted(kept, c, row, f)
            if a is not None:
                mem[(c, f, row)] = a
    worst = {}
    for c in ALLOWED:
        vs = [verdict(mem.get((c, f, row)), cur[f][row], new[f][row]) for row, f in ENTRIES]
        worst[c] = max(vs, key=lambda v: RANK[v])
    clears = all(RANK[worst[c]] <= 2 for c in REQUIRED) and all(worst[c] != 'UNSAFE' for c in ALLOWED)
    return {'ref': new['ref'], 'first': new['first'], 'mem': mem, 'worst': worst, 'veto_clears': clears,
            'lifetime_escalations': o['escalated_lifetime'], 'rejected_class': len(reports) - len(allowed)}


def worst_price(d):
    return max(max(d['ref'][r], d['first'][r]) for r in ENABLED)


def h1():
    reps = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (400000, 401802, 410000)})
    z = Z1.z1_gate(reps)
    p = z['table']['first']['OV-Ip']
    sd = RT17.stranded(p)
    d = z1d_gate(init_state(), reps)
    sdd = RT17.stranded(worst_price(d))
    res = {'z1_veto_clears': z['veto_clears'], 'z1_ovip_first': p, 'z1_min_stranded_depth': sd[0] if sd else None,
           'z1_stranded_depths': len(sd), 'z1_depth17_spend_wu': p + RT17.overhead(17), 'z1_depth18_spend_wu': p + RT17.overhead(18),
           'z1_depth128_spend_wu': p + T_MAX, 'z1d_veto_clears': d['veto_clears'], 'z1d_ovip_first': d['first']['OV-Ip'],
           'z1d_depth128_spend_wu': d['first']['OV-Ip'] + T_MAX, 'z1d_stranded_depths': len(sdd),
           'z1d_lifetime_escalations': len(d['lifetime_escalations'])}
    check('h1_z1_clears_and_adopts_399000', z['veto_clears'] and z['needs_table_raise'] and p == Z1_CAP, res)
    check('h1_z1_strands_depths_18_to_128', sd == list(range(18, 129)), res)
    check('h1_z1d_clears_at_s_d_no_depth_stranded', d['veto_clears'] and d['first']['OV-Ip'] == S_D and sdd == [] and len(d['lifetime_escalations']) > 0, res)
    return res


def window():
    out = {}
    for tag, w in (('w476000', 476000), ('ctrl_474543', Z1D_WIN_LO - 1), ('ctrl_478801', Z1_SAFE_MAX + 1)):
        reps = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (470000, w, 490000)})
        z = Z1.z1_gate(reps)
        d = z1d_gate(init_state(), reps)
        out[tag] = {'admitted': w, 'z1_clears': z['veto_clears'], 'z1_verdict': z['classes']['riscv64']['entries']['OV-Ip/first']['verdict'],
                    'z1_ovip_first': z['table']['first']['OV-Ip'], 'z1d_clears': d['veto_clears'], 'z1d_worst_riscv64': d['worst']['riscv64'],
                    'z1d_ovip_first': d['first']['OV-Ip']}
    a, b, c = out['w476000'], out['ctrl_474543'], out['ctrl_478801']
    check('w_z1_clears_476000_z1d_unsafe', a['z1_clears'] and a['z1_ovip_first'] == Z1_CAP and (not a['z1d_clears']) and a['z1d_worst_riscv64'] == 'UNSAFE', a)
    check('w_ctrl_474543_both_clear', b['z1_clears'] and b['z1d_clears'] and b['z1d_ovip_first'] == S_D, b)
    check('w_ctrl_478801_both_keep_veto', (not c['z1_clears']) and (not c['z1d_clears']), c)
    return out


def h2():
    e1 = A2.baseline() + A2.trio('x86_64', ref_vals={'MAYO-2': (1400, 1457, 1500)})
    e2 = A2.baseline()
    za, zb = Z1.z1_gate(e1), Z1.z1_gate(e2)
    ent = za['classes']['x86_64']['entries']['MAYO-2/ref']
    adm = ent['admitted']
    p1, p2 = za['table']['ref']['MAYO-2'], zb['table']['ref']['MAYO-2']
    d1 = z1d_gate(init_state(), e1)
    d2 = z1d_gate(nxt(d1), e2)
    m = d2['mem'].get(('x86_64', 'ref', 'MAYO-2'))
    res = {'a': {'x86_admitted': adm, 'x86_ratio_vs_f10': round(adm / F10_REF['MAYO-2'], 4) if adm else None,
                 'z1_epoch1_price': p1, 'z1_epoch1_verdict': ent['verdict'], 'z1_epoch2_price': p2, 'z1_epoch2_clears': zb['veto_clears'],
                 'z1_epoch2_x86_ratio': round(adm / p2, 4) if adm else None, 'z1d_epoch1_price': d1['ref']['MAYO-2'],
                 'z1d_epoch2_price': d2['ref']['MAYO-2'], 'z1d_epoch2_clears': d2['veto_clears'], 'z1d_epoch2_x86_memory': m}}
    check('h2a_z1_epoch1_raises_mayo2_ref', za['veto_clears'] and ent['verdict'] == 'SAFE_AFTER_X1P' and adm == 1457 and p1 == 1302, res['a'])
    check('h2a_z1_epoch2_forgets_raise_breaks_1p2', zb['veto_clears'] and p2 == 1041 and p2 < p1 and 5 * adm > 6 * p2, res['a'])
    check('h2a_z1d_keeps_raise_and_bound', d1['veto_clears'] and d2['veto_clears'] and d2['ref']['MAYO-2'] == 1302 and m is not None and 5 * m <= 6 * d2['ref']['MAYO-2'], res['a'])
    e1b = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (400000, 401802, 410000)})
    zc, zd = Z1.z1_gate(e1b), Z1.z1_gate(e2)
    da = z1d_gate(init_state(), e1b)
    db = z1d_gate(nxt(da), e2)
    res['b'] = {'z1_epoch1_ovip_first': zc['table']['first']['OV-Ip'], 'z1_epoch2_ovip_first': zd['table']['first']['OV-Ip'],
                'z1_epoch2_clears': zd['veto_clears'], 'z1d_epoch1_ovip_first': da['first']['OV-Ip'],
                'z1d_epoch2_ovip_first': db['first']['OV-Ip'], 'z1d_epoch2_clears': db['veto_clears']}
    check('h2b_z1_drops_adopted_ovip_first_raise', zc['veto_clears'] and zc['table']['first']['OV-Ip'] == Z1_CAP and zd['veto_clears'] and zd['table']['first']['OV-Ip'] == F10_FIRST['OV-Ip'], res['b'])
    check('h2b_z1d_raise_only', da['first']['OV-Ip'] == S_D and db['first']['OV-Ip'] == S_D and db['veto_clears'], res['b'])
    return res


def honest(rng, cls, truth, n, tag):
    out = []
    for k in range(n):
        ref = {r: max(1, int(F10_REF[r] * truth[('ref', r)] * rng.uniform(0.97, 1.03))) for r in ENABLED}
        first = {r: max(1, int(F10_FIRST[r] * truth[('first', r)] * rng.uniform(0.97, 1.03))) for r in ENABLED}
        out.append({'cpu_class': cls, 'submitter': '%s-%s-%d' % (cls, tag, k), 'ref': ref, 'first': first})
    return out


def fake_reports(mode, tag):
    out = []
    for i in range(3):
        k = 2 if mode == 'block' else 1
        ref = {r: (k * F10_REF[r] + i) if mode == 'block' else (ceil125(F10_REF[r]) - i) for r in ENABLED}
        first = {r: (k * F10_FIRST[r] + i) if mode == 'block' else (ceil125(F10_FIRST[r]) - i) for r in ENABLED}
        out.append({'cpu_class': FAKE, 'submitter': 'zz-%s-%s-%d' % (mode, tag, i), 'ref': ref, 'first': first})
    return out


def z1d_violations(prev, d):
    bad = [list(x) for x in XD.own_invariants(prev['ref'], prev['first'], d['ref'], d['first'])]
    for r in F10_REF:
        if d['ref'][r] < prev['ref'][r] or d['first'][r] < prev['first'][r]:
            bad.append(['lowered', r])
    if RT17.stranded(worst_price(d)):
        bad.append(['deep_strand', worst_price(d)])
    if d['veto_clears']:
        for (c, f, r), a in d['mem'].items():
            if 5 * a > 6 * d[f][r]:
                bad.append(['unsafe_clear', c, f, r])
    return bad


def fuzz(trials=200, epochs=8):
    rng = random.Random(2418)
    st = {'trials': trials, 'epochs': epochs, 'z1_clear_epochs': 0, 'z1_lowering_epochs': 0, 'z1_deep_strand_epochs': 0,
          'z1_stale_unsafe_clear_epochs': 0, 'z1d_clear_epochs': 0, 'z1d_violations': 0, 'z1d_fake_influenced_epochs': 0,
          'z1d_lifetime_escalation_epochs': 0, 'z1d_violation_samples': []}
    for t in range(trials):
        truth = {c: {(f, r): rng.uniform(0.85, 1.45) for f in FIELDS for r in ENABLED} for c in ALLOWED}
        adopted = {f: {r: BASE[f][r] for r in ENABLED} for f in FIELDS}
        hist = {}
        s = init_state()
        for ep in range(epochs):
            tag = 't%de%d' % (t, ep)
            reps = []
            for c in REQUIRED:
                if rng.random() < 0.85:
                    reps += honest(rng, c, truth[c], rng.randint(3, 4), tag)
            if rng.random() < 0.5:
                reps += honest(rng, 'x86_64', truth['x86_64'], rng.randint(3, 4), tag)
            mode = rng.choice(['none', 'block', 'raise'])
            allr = reps + (fake_reports(mode, tag) if mode != 'none' else [])
            z = Z1.z1_gate(allr)
            kept, _ = X1.collapse(reps)
            for c in ALLOWED:
                for row, f in ENTRIES:
                    a, _n = A2.admitted(kept, c, row, f)
                    if a is not None:
                        hist[(c, f, row)] = a
            if z['veto_clears']:
                st['z1_clear_epochs'] += 1
                tab = z['table']
                if any(max(tab['ref'][r], tab['first'][r]) + T_MAX > STD_TX_WU for r in ENABLED):
                    st['z1_deep_strand_epochs'] += 1
                if z['needs_table_raise']:
                    if any(tab[f][r] < adopted[f][r] for r, f in ENTRIES):
                        st['z1_lowering_epochs'] += 1
                    adopted = {f: dict(tab[f]) for f in FIELDS}
                if any(5 * a > 6 * adopted[f][r] for (c, f, r), a in hist.items()):
                    st['z1_stale_unsafe_clear_epochs'] += 1
            d = z1d_gate(s, allr)
            d0 = z1d_gate(s, reps)
            if (d['ref'], d['first'], d['veto_clears'], d['mem']) != (d0['ref'], d0['first'], d0['veto_clears'], d0['mem']):
                st['z1d_fake_influenced_epochs'] += 1
            bad = z1d_violations(s, d)
            if bad:
                st['z1d_violations'] += len(bad)
                if len(st['z1d_violation_samples']) < 5:
                    st['z1d_violation_samples'].append([t, ep, bad[:3]])
            if d['veto_clears']:
                st['z1d_clear_epochs'] += 1
            if d['lifetime_escalations']:
                st['z1d_lifetime_escalation_epochs'] += 1
            s = nxt(d)
    check('fuzz_z1_deep_strand_reproduces', st['z1_deep_strand_epochs'] > 0, st['z1_deep_strand_epochs'])
    check('fuzz_z1_lowers_adopted_table', st['z1_lowering_epochs'] > 0, st['z1_lowering_epochs'])
    check('fuzz_z1_clears_with_stale_class_over_1p2', st['z1_stale_unsafe_clear_epochs'] > 0, st['z1_stale_unsafe_clear_epochs'])
    check('fuzz_z1d_zero_violations', st['z1d_violations'] == 0, st['z1d_violation_samples'])
    check('fuzz_z1d_inert_to_self_named_class', st['z1d_fake_influenced_epochs'] == 0, st['z1d_fake_influenced_epochs'])
    check('fuzz_z1d_live', st['z1d_clear_epochs'] > 0, st['z1d_clear_epochs'])
    return st


def agree(trials=600):
    rng = random.Random(2419)
    st = {'trials': trials, 'unexplained': 0, 'window_trials': 0, 'veto_disagree_in_window': 0, 'z1_cleared': 0, 'z1d_cleared': 0, 'samples': []}
    for t in range(trials):
        reps = []
        classes = [c for c in REQUIRED if rng.random() < 0.9] + [c for c in ('x86_64', FAKE) if rng.random() < 0.5]
        for c in classes:
            hi = rng.choice((1.05, 1.2, 1.3, 1.45))
            for k in range(rng.randint(2, 5)):
                r = {x: max(1, int(F10_REF[x] * rng.uniform(0.9, hi))) for x in ENABLED}
                f = {x: max(1, int(F10_FIRST[x] * rng.uniform(0.9, hi))) for x in ENABLED}
                reps.append({'cpu_class': c, 'submitter': '%s-%d' % (c, k), 'ref': r, 'first': f})
        if rng.random() < 0.3:
            c = rng.choice(REQUIRED)
            w = rng.randint(Z1D_WIN_LO - 3000, Z1_SAFE_MAX + 3000)
            for j, v in enumerate((w + 3000, w, w - 2000)):
                f = dict(F10_FIRST)
                f['OV-Ip'] = v
                reps.append({'cpu_class': c, 'submitter': '%s-w%d' % (c, j), 'ref': dict(F10_REF), 'first': f})
        z = Z1.z1_gate(reps)
        d = z1d_gate(init_state(), reps)
        allowed = [r for r in reps if r['cpu_class'] in ALLOWED]
        kept, _ = X1.collapse(allowed)
        win = False
        for c in ALLOWED:
            a = A2.admitted(kept, c, 'OV-Ip', 'first')[0]
            if a is not None and Z1D_WIN_LO <= a <= Z1_SAFE_MAX:
                win = True
        st['window_trials'] += win
        bad = []
        for r, f in ENTRIES:
            zt, dt = z['table'][f][r], d[f][r]
            if (r, f) == ('OV-Ip', 'first'):
                if dt != min(zt, S_D):
                    bad.append(['table', r, f, zt, dt])
            elif dt != zt:
                bad.append(['table', r, f, zt, dt])
        if z['veto_clears'] != d['veto_clears']:
            if win and z['veto_clears'] and not d['veto_clears']:
                st['veto_disagree_in_window'] += 1
            else:
                bad.append(['veto', z['veto_clears'], d['veto_clears']])
        st['z1_cleared'] += z['veto_clears']
        st['z1d_cleared'] += d['veto_clears']
        if bad:
            st['unexplained'] += 1
            if len(st['samples']) < 5:
                st['samples'].append([t, bad[:3]])
    check('agree_all_differences_explained', st['unexplained'] == 0, st['samples'])
    check('agree_window_exercised', st['window_trials'] > 0 and st['veto_disagree_in_window'] > 0 and st['z1d_cleared'] > 0, [st['window_trials'], st['veto_disagree_in_window'], st['z1d_cleared']])
    return st


def z3_lemmas():
    out = {}
    d, p, a, b, t, t2 = z3.Ints('d p a b t t2')
    cb = 33 + 32 * d
    ov = RT17.NONCB_WU + z3.If(cb < 253, 1, 3) + cb
    dr = z3.And(d >= 0, d <= 128)

    def run(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    out['z1_cap_depth_le17_strands'] = run(dr, d <= 17, Z1_CAP + ov > STD_TX_WU)
    out['z1_cap_depth18_strands'] = run(dr, d == 18, Z1_CAP + ov > STD_TX_WU)
    out['z1d_any_price_any_depth_strands'] = run(dr, p >= 1, p <= S_D, p + ov > STD_TX_WU)
    out['ctrl_z1d_plus1_depth128_strands'] = run(d == 128, S_D + 1 + ov > STD_TX_WU)
    win = z3.And(5 * a > 6 * S_D, 5 * a <= 6 * Z1_CAP)
    out['window_nonempty'] = run(win)
    out['window_below_474544'] = run(win, a < Z1D_WIN_LO)
    out['window_above_478800'] = run(win, a > Z1_SAFE_MAX)
    cbb = (5 * b + 3) / 4
    out['stateless_reset_reopens_1p2'] = run(b > 0, a > b, 5 * a <= 6 * cbb, 5 * a > 6 * b)
    out['memory_raise_only_loses_safety'] = run(t > 0, t2 >= t, 5 * a <= 6 * t, 5 * a > 6 * t2)
    out['version'] = z3.get_version_string()
    check('z3_z1_cap_safe_le17', out['z1_cap_depth_le17_strands'] == 'unsat')
    check('z3_z1_cap_strands_18', out['z1_cap_depth18_strands'] == 'sat')
    check('z3_z1d_no_strand', out['z1d_any_price_any_depth_strands'] == 'unsat')
    check('z3_z1d_tight', out['ctrl_z1d_plus1_depth128_strands'] == 'sat')
    check('z3_window_exact', out['window_nonempty'] == 'sat' and out['window_below_474544'] == 'unsat' and out['window_above_478800'] == 'unsat')
    check('z3_stateless_reopens_bound', out['stateless_reset_reopens_1p2'] == 'sat')
    check('z3_memory_preserves_bound', out['memory_raise_only_loses_safety'] == 'unsat')
    return out


def replay_z1():
    p = subprocess.run([sys.executable, str(Z1_PATH)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else ''
    check('z1_replay_exit_0', p.returncode == 0, p.returncode)
    check('z1_replay_pass_token', last.startswith('PASS: ') and Z1_TOKEN in last, last[-220:])
    m = re.search(r'freeze_sha16=([0-9a-f]{16})', last)
    return {'returncode': p.returncode, 'status_line': last[-220:], 'freeze_sha16': m.group(1) if m else None}


def freezes(parsed):
    rec = {'f10_sha16': Z1.F10_SHA16, 'f10_ref': Z1.F10_REF, 'f10_first': Z1.F10_FIRST, 'enabled': Z1.ENABLED,
           'alias_of': Z1.ALIAS, 'deferred': Z1.DEFERRED, 'allowed_classes': list(Z1.ALLOWED),
           'required_classes': list(Z1.REQUIRED), 'quorum': Z1.QUORUM,
           'admitted': 'second-highest value among >=3 distinct-submitter reports per class',
           'lifetime_ceiling_ref': X1P.L_REF, 'lifetime_ceiling_first': X1P.L_FIRST,
           'std_charge_max': Z1.STD_CHARGE_MAX, 'safety': '5*adm <= 6*price; third verdict uses X1P table'}
    z1sha = hashlib.sha256(Z1.canon(rec)).hexdigest()[:16]
    check('z1_freeze_record_reconstructed', parsed is not None and z1sha == parsed, [z1sha, parsed])
    check('z1_frozen_cap_strands_depth18', rec['std_charge_max'] == Z1_CAP and RT17.stranded(Z1_CAP)[:1] == [18], rec['std_charge_max'])
    drec = dict(rec)
    drec.update({'lifetime_ceiling_first': XD.L_FIRST, 'std_charge_max': S_D, 'relay_overhead_wu': T_MAX,
                 'safety': '5*adm <= 6*price; third verdict uses X1-D table',
                 'state': 'intake from currently adopted table; per-class admitted values persist until a newer quorum in that class'})
    return {'z1_freeze_sha16': z1sha, 'z1d_freeze_sha16': hashlib.sha256(Z1.canon(drec)).hexdigest()[:16], 'z1d_record': drec}


def main():
    global A2, X1, X1P, XD, Z1, RT17
    rep = {'gate': 'RT-Q3D.18', 'target': 'SIT-BIP-0002 R6.5-Z1 (T2409) z1_gate unmodified', 'f10_sha16': F10_SHA16,
           'constants': {'Z1_CAP': Z1_CAP, 'S_D': S_D, 'T_MAX': T_MAX, 'Z1D_WIN_LO': Z1D_WIN_LO, 'Z1_SAFE_MAX': Z1_SAFE_MAX}}
    try:
        X1 = load(X1_PATH, 'x1_rt18')
        A2 = load(A2_PATH, 'a2_rt18')
        X1P = load(X1P_PATH, 'x1p_rt18')
        X1P.X1 = X1
        XD = load(X1P_PATH, 'x1d_rt18')
        XD.X1 = X1
        XD.STD_CHARGE_MAX = S_D
        XD.L_REF = {r: XD.life(XD.F10_REF[r]) for r in XD.A1_ENABLED}
        XD.L_FIRST = {r: XD.life(XD.F10_FIRST[r]) for r in XD.A1_ENABLED}
        Z1 = load(Z1_PATH, 'z1_rt18')
        Z1.A2, Z1.X1, Z1.X1P = A2, X1, X1P
        RT17 = load(RT17_PATH, 'rt17_rt18')
        ok = check('modules_loaded', hasattr(Z1, 'z1_gate') and hasattr(XD, 'x1p_intake') and hasattr(A2, 'admitted') and hasattr(RT17, 'stranded'))
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    if ok:
        try:
            check('z1_literals', Z1.STD_CHARGE_MAX == Z1_CAP and Z1.T_MIN == 449 and Z1.ENABLED == ENABLED and tuple(Z1.ALLOWED) == ALLOWED and tuple(Z1.REQUIRED) == REQUIRED and Z1.F10_SHA16 == F10_SHA16 and Z1.F10_REF == F10_REF and Z1.F10_FIRST == F10_FIRST)
            check('rt17_constants', RT17.T_MAX == T_MAX and RT17.S_D == S_D and RT17.overhead(0) == Z1.T_MIN)
            check('z1_relay_lemma_is_depth0_only', Z1.STD_CHARGE_MAX + Z1.T_MIN <= STD_TX_WU and Z1.STD_CHARGE_MAX + RT17.overhead(18) > STD_TX_WU)
            diff = {}
            for f, lp, ld in (('ref', X1P.L_REF, XD.L_REF), ('first', X1P.L_FIRST, XD.L_FIRST)):
                for r in ENABLED:
                    if lp[r] != ld[r]:
                        diff[f + ':' + r] = [lp[r], ld[r]]
            check('x1d_only_ovip_first_ceiling_differs', diff == {'first:OV-Ip': [Z1_CAP, S_D]}, diff)
            rep['h1_deep_leaf_strand'] = h1()
            rep['window'] = window()
            rep['h2_stateless'] = h2()
            rep['fuzz'] = fuzz()
            rep['agreement'] = agree()
            rep['z3'] = z3_lemmas()
            rep['z1_replay'] = replay_z1()
            rep['freeze'] = freezes(rep['z1_replay']['freeze_sha16'])
        except Exception as ex:
            check('run_completed', False, repr(ex))
    failures = [c for c in CHECKS if not c['ok']]
    token = 'RTQ3D18_Z1_FROZEN_STRAND_STATELESS_Z1D_BOUNDED' if not failures else 'RTQ3D18_FAIL'
    rep.update({
        'z1d_rule': 'Z1 unchanged except: (i) X1P lifetime ceiling uses 400000 - T_MAX(depth 128) = 395453 WU (X1-D); (ii) intake runs from the currently adopted table and each allowed class keeps its latest admitted value per entry until a newer quorum in that class replaces it; entries are classified from that memory against the adopted and new tables.',
        'veto_effect': 'Veto stands. New blocker: z1_gate must not lift the cross-CPU veto until Architect adopts Z1-D (395,453 WU cap so no funded OV-Ip leaf at any BIP-341 depth strands; stateful intake and per-class memory so adopted raises are never undone and a skipping class cannot clear over 1.2x). Z1 freeze_sha16 must be replaced by the Z1-D record. Still open: real T-412 / T-R65-F9-XCPU reports for the 7 enabled rows.',
        'scope': 'Deterministic; no timing. Runs unmodified Z1 z1_gate, A2 baseline/trio/admitted, X1 collapse/intake, X1P x1p_intake and RT-Q3D.17 overhead/stranded. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS), 'failures': failures,
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    h = rep.get('h1_deep_leaf_strand', {})
    print('%s: RT-Q3D.18 | %s | z1_ovip_first=%s min_stranded_depth=%s z1d=%s | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, h.get('z1_ovip_first'), h.get('z1_min_stranded_depth'), h.get('z1d_ovip_first'),
        rep['checks_passed'], rep['checks_total']))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
