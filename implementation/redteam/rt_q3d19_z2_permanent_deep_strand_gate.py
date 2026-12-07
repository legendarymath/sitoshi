#!/usr/bin/env python3
'''RT-Q3D.19 (Red-Team): attack on SIT-BIP-0002 R6.5-Z2 (T2415), the stateful veto-lift gate.

Z2 adopts RT-Q3D.16 A2-H statefulness (closing RT-Q3D.18 H2) but keeps X1P's 399,000 WU OV-Ip
first-spend ceiling. Because Z2 is raise-only, RT-Q3D.18's H1 deep-leaf strand is no longer a
one-epoch event. Once one quorum pushes OV-Ip first to 399,000 WU, funded leaves at Taproot depths
18..128 (depth 18 = 400,027 WU) stay nonstandard in every later epoch. No Z2 rule can lower the
price again; only a new soft fork could. Z2's relay lemma (z3_z2_price_relays) prices only the
depth-0 control block (T_MIN = 449 WU).
Counter-rule Z2-D: Z2's code unchanged; the X1P lifetime ceiling becomes 400,000 - T_MAX(depth 128)
= 395,453 WU (RT-Q3D.17 X1-D). Both gates are Z2.z2_gate unmodified; Z2-D only swaps the X1P instance.
Deterministic; no timing; 0 consensus bytes; no F10 price changed.
'''
import hashlib, importlib.util, json, random, re, subprocess, sys, time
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
Z2_PATH = D / 'sit_bip_0002_r6_5_z2_stateful_a2h_freeze.py'
RT16_PATH = HERE / 'rt_q3d16_a2_veto_lift_gate_attack.py'
RT17_PATH = HERE / 'rt_q3d17_x1p_deep_leaf_relay_strand_gate.py'
Z2_TOKEN = 'Z2_STATEFUL_A2H_X1P_R65_FROZEN'
Z2_FREEZE = '11f460bde5c48700'
F10_SHA16 = 'c7357f17e5963429'
F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
ENABLED = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'QRUOV-1q127L3-aes', 'MAYO-3', 'QRUOV-1q31L3-aes']
FIELDS = ('ref', 'first')
ENTRIES = [(r, f) for f in FIELDS for r in ENABLED]
ALL_ENTRIES = [(r, f) for f in FIELDS for r in F10_REF]
ALLOWED = ('arm64', 'apple_m', 'riscv64', 'x86_64')
REQUIRED = ('arm64', 'apple_m', 'riscv64')
STD_TX_WU = 400000
Z2_CAP = 399000
S_D = 395453
T_MAX = 4547
WIN_LO = (6 * S_D) // 5 + 1
WIN_HI = (6 * Z2_CAP) // 5
X1_RAW_OVIP_FIRST = 401802
EPOCHS = 6
CHECKS = []
A2 = X1 = X1P = XD = Z1 = Z2 = Z2D = RT16 = RT17 = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def init():
    return {'ref': dict(F10_REF), 'first': dict(F10_FIRST), 'mem': {}}


def nxt(z):
    return {'ref': dict(z['ref']), 'first': dict(z['first']), 'mem': dict(z['mem'])}


def worst(t):
    return max(max(t['ref'][r], t['first'][r]) for r in ENABLED)


def strand(t):
    return RT17.stranded(worst(t))


def setup():
    global A2, X1, X1P, XD, Z1, Z2, Z2D, RT16, RT17
    X1 = load(X1_PATH, 'x1_rt19')
    A2 = load(A2_PATH, 'a2_rt19')
    X1P = load(X1P_PATH, 'x1p_rt19')
    X1P.X1 = X1
    XD = load(X1P_PATH, 'x1d_rt19')
    XD.X1 = X1
    XD.STD_CHARGE_MAX = S_D
    XD.L_REF = {r: XD.life(XD.F10_REF[r]) for r in XD.A1_ENABLED}
    XD.L_FIRST = {r: XD.life(XD.F10_FIRST[r]) for r in XD.A1_ENABLED}
    Z1 = load(Z1_PATH, 'z1_rt19')
    Z1.A2, Z1.X1, Z1.X1P = A2, X1, X1P
    RT16 = load(RT16_PATH, 'rt16_rt19')
    RT16.X1, RT16.A2 = X1, A2
    Z2 = load(Z2_PATH, 'z2_rt19')
    Z2.X1, Z2.A2, Z2.X1P, Z2.Z1, Z2.RT16 = X1, A2, X1P, Z1, RT16
    Z2D = load(Z2_PATH, 'z2d_rt19')
    Z2D.X1, Z2D.A2, Z2D.X1P, Z2D.Z1, Z2D.RT16 = X1, A2, XD, Z1, RT16
    Z2D.STD_CHARGE_MAX = S_D
    RT17 = load(RT17_PATH, 'rt17_rt19')
    return (hasattr(Z2, 'z2_gate') and hasattr(XD, 'x1p_intake') and hasattr(A2, 'admitted')
            and hasattr(RT17, 'stranded') and hasattr(RT16, 'honest') and hasattr(Z1, 'z1_gate'))


def literals():
    check('z2_literals', Z2.STD_CHARGE_MAX == Z2_CAP and Z2.T_MIN == 449 and Z2.F10_REF == F10_REF and Z2.F10_FIRST == F10_FIRST
          and Z2.ENABLED == ENABLED and tuple(Z2.ALLOWED) == ALLOWED and tuple(Z2.REQUIRED) == REQUIRED and Z2.F10_SHA16 == F10_SHA16)
    check('rt17_constants', RT17.T_MAX == T_MAX and RT17.S_D == S_D and RT17.overhead(0) == Z2.T_MIN)
    check('z2_relay_lemma_is_depth0_only', Z2_CAP + Z2.T_MIN <= STD_TX_WU and Z2_CAP + RT17.overhead(18) > STD_TX_WU,
          [Z2_CAP + Z2.T_MIN, Z2_CAP + RT17.overhead(18)])
    diff = {}
    for f, lp, ld in (('ref', X1P.L_REF, XD.L_REF), ('first', X1P.L_FIRST, XD.L_FIRST)):
        for r in ENABLED:
            if lp[r] != ld[r]:
                diff[f + ':' + r] = [lp[r], ld[r]]
    check('z2d_only_ovip_first_ceiling_differs', diff == {'first:OV-Ip': [Z2_CAP, S_D]}, diff)
    check('z2_cap_strands_depths_18_to_128', RT17.stranded(Z2_CAP) == list(range(18, 129)) and RT17.stranded(S_D) == [],
          [RT17.stranded(Z2_CAP)[:1], len(RT17.stranded(Z2_CAP))])


def h1_permanence():
    e1 = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (400000, X1_RAW_OVIP_FIRST, 410000)})
    eb = A2.baseline()
    seq = {'z2': [], 'z2d': [], 'z1': []}
    s2, sd = init(), init()
    esc0 = None
    for ep in range(EPOCHS):
        reps = e1 if ep == 0 else eb
        a = Z2.z2_gate(s2, reps)
        b = Z2D.z2_gate(sd, reps)
        c = Z1.z1_gate(reps)
        if ep == 0:
            esc0 = len(b['escalated_lifetime'])
        sa, sb = strand(a), strand(b)
        ct = c['table']
        sc = RT17.stranded(max(max(ct['ref'][r], ct['first'][r]) for r in ENABLED))
        seq['z2'].append({'clears': a['veto_clears'], 'ovip_first': a['first']['OV-Ip'], 'stranded': len(sa), 'min_depth': sa[0] if sa else None})
        seq['z2d'].append({'clears': b['veto_clears'], 'ovip_first': b['first']['OV-Ip'], 'stranded': len(sb)})
        seq['z1'].append({'clears': c['veto_clears'], 'ovip_first': ct['first']['OV-Ip'], 'stranded': len(sc)})
        s2, sd = nxt(a), nxt(b)
    z2s = sum(1 for e in seq['z2'] if e['stranded'])
    z1s = sum(1 for e in seq['z1'] if e['stranded'])
    z2ds = sum(1 for e in seq['z2d'] if e['stranded'])
    res = {'epochs': EPOCHS, 'z2_stranded_epochs': z2s, 'z1_stranded_epochs': z1s, 'z2d_stranded_epochs': z2ds,
           'depth18_spend_at_z2_cap': Z2_CAP + RT17.overhead(18), 'depth128_spend_at_z2d_cap': S_D + T_MAX,
           'z2d_epoch0_lifetime_escalations': esc0, 'by_epoch': seq}
    z0 = seq['z2'][0]
    check('h1_z2_epoch0_clears_adopts_399000_strands_18_128', z0['clears'] and z0['ovip_first'] == Z2_CAP and z0['min_depth'] == 18 and z0['stranded'] == 111, z0)
    check('h1_z2_strand_permanent_every_epoch', all(e['clears'] and e['ovip_first'] == Z2_CAP and e['stranded'] == 111 for e in seq['z2']), z2s)
    check('h1_ctrl_z1_strand_lasts_one_epoch', seq['z1'][0]['stranded'] == 111 and all(e['stranded'] == 0 and e['ovip_first'] == F10_FIRST['OV-Ip'] for e in seq['z1'][1:]), z1s)
    check('h1_z2d_clears_at_s_d_never_strands', all(e['clears'] and e['ovip_first'] == S_D and e['stranded'] == 0 for e in seq['z2d']) and esc0 > 0, seq['z2d'][0])
    return res


def window():
    out = {}
    for tag, w in (('w476000', 476000), ('ctrl_474543', WIN_LO - 1), ('ctrl_478801', WIN_HI + 1)):
        reps = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (470000, w, 490000)})
        a = Z2.z2_gate(init(), reps)
        b = Z2D.z2_gate(init(), reps)
        out[tag] = {'admitted': w, 'z2_clears': a['veto_clears'], 'z2_verdict': a['classes']['riscv64']['entries']['OV-Ip/first'],
                    'z2_ovip_first': a['first']['OV-Ip'], 'z2_stranded': len(strand(a)), 'z2d_clears': b['veto_clears'],
                    'z2d_verdict': b['classes']['riscv64']['entries']['OV-Ip/first'], 'z2d_ovip_first': b['first']['OV-Ip'],
                    'z2d_stranded': len(strand(b))}
    a, b, c = out['w476000'], out['ctrl_474543'], out['ctrl_478801']
    check('w_476000_z2_clears_and_strands_z2d_unsafe', a['z2_clears'] and a['z2_verdict'] == 'SAFE_AFTER_X1P' and a['z2_ovip_first'] == Z2_CAP and a['z2_stranded'] == 111
          and (not a['z2d_clears']) and a['z2d_verdict'] == 'UNSAFE', a)
    check('w_ctrl_474543_both_clear_z2d_no_strand', b['z2_clears'] and b['z2d_clears'] and b['z2d_ovip_first'] == S_D and b['z2d_stranded'] == 0, b)
    check('w_ctrl_478801_both_hold', (not c['z2_clears']) and (not c['z2d_clears']), c)
    return out


def h2_credit():
    e1 = A2.baseline() + A2.trio('x86_64', ref_vals={'MAYO-2': (1400, 1457, 1500)})
    e2 = A2.baseline()
    a1 = Z2.z2_gate(init(), e1)
    a2 = Z2.z2_gate(nxt(a1), e2)
    b1 = Z2D.z2_gate(init(), e1)
    b2 = Z2D.z2_gate(nxt(b1), e2)
    res = {'z2': [a1['ref']['MAYO-2'], a2['ref']['MAYO-2']], 'z2d': [b1['ref']['MAYO-2'], b2['ref']['MAYO-2']],
           'x86_memory': a2['mem'].get(('x86_64', 'ref', 'MAYO-2'))}
    check('h2_closed_z2_and_z2d_keep_mayo2_raise', res['z2'] == [1302, 1302] and res['z2d'] == [1302, 1302] and res['x86_memory'] == 1457
          and a2['veto_clears'] and b2['veto_clears'], res)
    return res


def fuzz(trials=200, epochs=8):
    rng = random.Random(241919)
    st = {'trials': trials, 'epochs': epochs, 'injected_epochs': 0, 'z2_strand_epochs': 0, 'z2_strand_trials': 0,
          'z2_strand_with_clear_epochs': 0, 'z2_unstrand_events': 0, 'z2_clear_epochs': 0, 'z2d_clear_epochs': 0,
          'z2d_deep_strand_epochs': 0, 'z2d_violations': 0, 'z2d_violation_samples': [], 'z2d_fake_influenced': 0,
          'table_mismatch_non_ovip_first': 0, 'ovip_first_not_min_cap': 0, 'memory_mismatch': 0,
          'veto_diff_explained': 0, 'veto_diff_unexplained': 0, 'z2d_clears_z2_not': 0}
    for t in range(trials):
        truth = {c: {(f, r): rng.uniform(0.85, 1.45) for f in FIELDS for r in ENABLED} for c in ALLOWED}
        s2, sd = init(), init()
        before = False
        for ep in range(epochs):
            tag = 'rt19t%de%d' % (t, ep)
            reps = []
            for c in REQUIRED:
                if rng.random() < 0.85:
                    reps += RT16.honest(rng, c, truth[c], rng.randint(3, 4), tag)
            if rng.random() < 0.5:
                reps += RT16.honest(rng, 'x86_64', truth['x86_64'], rng.randint(3, 4), tag)
            if rng.random() < 0.25:
                st['injected_epochs'] += 1
                c = rng.choice(REQUIRED)
                w = rng.randint(WIN_LO - 3000, (6 * X1_RAW_OVIP_FIRST) // 5 + 3000)
                for j, v in enumerate((w + 4000, w, w - 4000)):
                    fv = {r: F10_FIRST[r] for r in ENABLED}
                    fv['OV-Ip'] = v
                    reps.append({'cpu_class': c, 'submitter': '%s-inj-%s-%d' % (c, tag, j), 'ref': {r: F10_REF[r] for r in ENABLED}, 'first': fv})
            mode = rng.choice(['none', 'block', 'raise'])
            allr = reps + (RT16.fake_reports(mode) if mode != 'none' else [])
            a = Z2.z2_gate(s2, allr)
            b = Z2D.z2_gate(sd, allr)
            b0 = Z2D.z2_gate(sd, reps)
            if (b['ref'], b['first'], b['veto_clears'], b['mem']) != (b0['ref'], b0['first'], b0['veto_clears'], b0['mem']):
                st['z2d_fake_influenced'] += 1
            sa = strand(a)
            if sa:
                st['z2_strand_epochs'] += 1
                st['z2_strand_with_clear_epochs'] += int(a['veto_clears'])
                if not before:
                    st['z2_strand_trials'] += 1
            elif before:
                st['z2_unstrand_events'] += 1
            before = before or bool(sa)
            bad = []
            if strand(b):
                st['z2d_deep_strand_epochs'] += 1
                bad.append(['deep_strand', worst(b)])
            if b['first']['OV-Ip'] > S_D:
                bad.append(['cap', b['first']['OV-Ip']])
            for r, f in ALL_ENTRIES:
                if b[f][r] < sd[f][r]:
                    bad.append(['lowered', f, r])
            if b['veto_clears']:
                for (c, f, r), v in b['mem'].items():
                    if 5 * v > 6 * b[f][r]:
                        bad.append(['unsafe_clear', c, f, r])
            if any(k[0] not in ALLOWED for k in b['mem']):
                bad.append(['class', 'mem'])
            if bad:
                st['z2d_violations'] += len(bad)
                if len(st['z2d_violation_samples']) < 5:
                    st['z2d_violation_samples'].append([t, ep, bad[:3]])
            if any(a[f][r] != b[f][r] for r, f in ALL_ENTRIES if (r, f) != ('OV-Ip', 'first')):
                st['table_mismatch_non_ovip_first'] += 1
            if b['first']['OV-Ip'] != min(a['first']['OV-Ip'], S_D):
                st['ovip_first_not_min_cap'] += 1
            st['memory_mismatch'] += int(a['mem'] != b['mem'])
            if a['veto_clears'] != b['veto_clears']:
                if b['veto_clears']:
                    st['z2d_clears_z2_not'] += 1
                if any(a['classes'][c]['entries']['OV-Ip/first'] != b['classes'][c]['entries']['OV-Ip/first'] for c in ALLOWED):
                    st['veto_diff_explained'] += 1
                else:
                    st['veto_diff_unexplained'] += 1
            st['z2_clear_epochs'] += int(a['veto_clears'])
            st['z2d_clear_epochs'] += int(b['veto_clears'])
            s2, sd = nxt(a), nxt(b)
    check('fuzz_z2_deep_strand_reproduces', st['z2_strand_epochs'] > 0 and st['z2_strand_with_clear_epochs'] > 0, [st['z2_strand_epochs'], st['z2_strand_with_clear_epochs']])
    check('fuzz_z2_strand_never_reverts', st['z2_unstrand_events'] == 0, st['z2_unstrand_events'])
    check('fuzz_z2d_zero_violations', st['z2d_violations'] == 0, st['z2d_violation_samples'])
    check('fuzz_z2d_inert_to_self_named_class', st['z2d_fake_influenced'] == 0, st['z2d_fake_influenced'])
    check('fuzz_tables_equal_except_ovip_first_cap', st['table_mismatch_non_ovip_first'] == 0 and st['ovip_first_not_min_cap'] == 0,
          [st['table_mismatch_non_ovip_first'], st['ovip_first_not_min_cap']])
    check('fuzz_memory_equal', st['memory_mismatch'] == 0, st['memory_mismatch'])
    check('fuzz_veto_diffs_only_ovip_first_z2d_stricter', st['veto_diff_unexplained'] == 0 and st['z2d_clears_z2_not'] == 0,
          [st['veto_diff_unexplained'], st['z2d_clears_z2_not']])
    check('fuzz_live', st['z2d_clear_epochs'] > 0 and st['injected_epochs'] > 0, [st['z2d_clear_epochs'], st['injected_epochs']])
    return st


def z3_lemmas():
    out = {}
    d, p, q, a = z3.Ints('d p q a')
    cb = 33 + 32 * d
    ov = RT17.NONCB_WU + z3.If(cb < 253, 1, 3) + cb
    dr = z3.And(d >= 0, d <= 128)

    def run(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    out['z2_cap_depth_le17_strands'] = run(dr, d <= 17, Z2_CAP + ov > STD_TX_WU)
    out['z2_cap_depth18_strands'] = run(dr, d == 18, Z2_CAP + ov > STD_TX_WU)
    out['raise_only_after_cap_relays_depth18'] = run(d == 18, p == Z2_CAP, q >= p, q + ov <= STD_TX_WU)
    out['z2d_any_price_any_depth_strands'] = run(dr, p >= 1, p <= S_D, p + ov > STD_TX_WU)
    out['ctrl_z2d_plus1_depth128_strands'] = run(d == 128, S_D + 1 + ov > STD_TX_WU)
    win = z3.And(5 * a > 6 * S_D, 5 * a <= 6 * Z2_CAP)
    out['window_nonempty'] = run(win)
    out['window_below_lo'] = run(win, a < WIN_LO)
    out['window_above_hi'] = run(win, a > WIN_HI)
    out['version'] = z3.get_version_string()
    check('z3_z2_cap_safe_le17', out['z2_cap_depth_le17_strands'] == 'unsat')
    check('z3_z2_cap_strands_18', out['z2_cap_depth18_strands'] == 'sat')
    check('z3_z2_strand_irreversible_under_raise_only', out['raise_only_after_cap_relays_depth18'] == 'unsat')
    check('z3_z2d_no_strand', out['z2d_any_price_any_depth_strands'] == 'unsat')
    check('z3_z2d_tight', out['ctrl_z2d_plus1_depth128_strands'] == 'sat')
    check('z3_window_exact_474544_478800', out['window_nonempty'] == 'sat' and out['window_below_lo'] == 'unsat' and out['window_above_hi'] == 'unsat'
          and WIN_LO == 474544 and WIN_HI == 478800, [WIN_LO, WIN_HI])
    return out


def replay_z2():
    p = subprocess.run([sys.executable, str(Z2_PATH)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else ''
    check('z2_replay_exit_0', p.returncode == 0, p.returncode if p.returncode == 0 else p.stderr[-300:])
    check('z2_replay_pass_token', last.startswith('PASS: ') and Z2_TOKEN in last, last[-220:])
    m = re.search(r'freeze_sha16=([0-9a-f]{16})', last)
    return {'returncode': p.returncode, 'status_line': last[-220:], 'freeze_sha16': m.group(1) if m else None}


def freezes(parsed):
    rec = {'parent_z1_freeze_sha16': Z2.Z1_FREEZE_SHA16, 'f10_sha16': Z2.F10_SHA16, 'enabled': Z2.ENABLED,
           'allowed_classes': list(Z2.ALLOWED), 'required_classes': list(Z2.REQUIRED), 'quorum': Z2.QUORUM,
           'lifetime_ceiling_ref': X1P.L_REF, 'lifetime_ceiling_first': X1P.L_FIRST, 'std_charge_max': Z2.STD_CHARGE_MAX,
           'state': 'adopted table = X1P intake output each epoch; per (class, field, row) admitted value replaced only by a fresh quorum',
           'safety': 'stored value a vs previous price c and new price n: COVERED a<=c; SAFE_NO_RAISE 5a<=6c; SAFE_AFTER_X1P 5a<=6n; else UNSAFE'}
    z2sha = hashlib.sha256(Z2.canon(rec)).hexdigest()[:16]
    check('z2_freeze_record_reconstructed', parsed is not None and z2sha == parsed == Z2_FREEZE, [z2sha, parsed])
    check('z2_frozen_cap_strands_depth18', rec['std_charge_max'] == Z2_CAP and RT17.stranded(Z2_CAP)[:1] == [18], rec['std_charge_max'])
    drec = dict(rec)
    drec.update({'parent_z2_freeze_sha16': Z2_FREEZE, 'lifetime_ceiling_ref': XD.L_REF, 'lifetime_ceiling_first': XD.L_FIRST,
                 'std_charge_max': S_D, 'relay_overhead_wu': T_MAX,
                 'relay_rule': 'OV-Ip first ceiling = 400000 - T_MAX(BIP-341 depth 128) so no funded leaf at any depth strands'})
    return {'z2_freeze_sha16': z2sha, 'z2d_freeze_sha16': hashlib.sha256(Z2.canon(drec)).hexdigest()[:16], 'z2d_record': drec}


def main():
    rep = {'gate': 'RT-Q3D.19', 'target': 'SIT-BIP-0002 R6.5-Z2 (T2415) z2_gate unmodified', 'f10_sha16': F10_SHA16,
           'constants': {'Z2_CAP': Z2_CAP, 'S_D': S_D, 'T_MAX': T_MAX, 'WIN_LO': WIN_LO, 'WIN_HI': WIN_HI}}
    try:
        ok = check('modules_loaded', setup())
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    if ok:
        try:
            literals()
            rep['h1_permanent_strand'] = h1_permanence()
            rep['window'] = window()
            rep['h2_closed_by_z2'] = h2_credit()
            rep['fuzz'] = fuzz()
            rep['z3'] = z3_lemmas()
            rep['z2_replay'] = replay_z2()
            rep['freeze'] = freezes(rep['z2_replay']['freeze_sha16'])
        except Exception as ex:
            check('run_completed', False, repr(ex))
    failures = [c for c in CHECKS if not c['ok']]
    token = 'RTQ3D19_Z2_PERMANENT_DEEP_STRAND_Z2D_BOUNDED' if not failures else 'RTQ3D19_FAIL'
    rep.update({
        'z2d_rule': 'Z2 unchanged (stateful A2-H intake, per-class memory, Z2.4 veto rule) except the X1P lifetime ceiling for OV-Ip first spends is 400000 - T_MAX(depth 128) = 395453 WU (X1-D).',
        'veto_effect': 'Veto stands. Z2 closes RT-Q3D.18 H2 (stateless reset), credited. Blocker: Z2 freezes a 399,000 WU OV-Ip first-spend ceiling, and because Z2 is raise-only, one quorum at or above 474,544 WU admitted strands every funded OV-Ip leaf at Taproot depth 18-128 for every later epoch. Architect must adopt Z2-D (395,453 WU ceiling, Z2 code otherwise verbatim) and replace freeze 11f460bde5c48700 with the Z2-D record. Still open: real T-412 / T-R65-F9-XCPU reports for the 7 enabled rows.',
        'scope': 'Deterministic; no timing. Runs unmodified Z2 z2_gate (twice: X1P and X1-D instances), Z1 z1_gate, A2 baseline/trio/admitted, X1 collapse, X1P x1p_intake, RT-Q3D.16 honest/fake_reports and RT-Q3D.17 overhead/stranded. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS), 'failures': failures,
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    h = rep.get('h1_permanent_strand', {})
    print('%s: RT-Q3D.19 | %s | z2_cap=%d strand_epochs z2=%s/%d z1=%s/%d z2d=%s | S_D=%d | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, Z2_CAP, h.get('z2_stranded_epochs'), EPOCHS, h.get('z1_stranded_epochs'), EPOCHS,
        h.get('z2d_stranded_epochs'), S_D, rep['checks_passed'], rep['checks_total']))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
