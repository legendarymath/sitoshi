#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Z4: adopt RT-Q3D.21's terminal fee-input envelope (Z2D-F, OV-Ip first cap 395,009 WU).

RT-Q3D.21 (T2432): Z2D (395,453 WU) and Z2D-C (395,281 WU) leave an OV-Ip leaf that needs one native
segwit fee input plus a change output nonstandard at Taproot depths 115-128 (Z2D) or 120-128 (Z2D-C),
permanently once a quorum raises the price, because Z2 is raise-only. Red-Team declared this envelope
terminal: it is the last shape-based cap objection to R6.5.

Z4 rules:
  Z4.1 OV-Ip first-spend lifetime ceiling = 400,000 - 4,547 - 172 - 272 = 395,009 WU (one PQ input at
       BIP-341 depth 0..128, payment <= 43 B, change <= 43 B, <= 1 native segwit single-key fee input).
       No other ceiling changes. Still 10 OV-Ip first spends per 4,000,000 WU block.
  Z4.2 Gate, state and memory: Z2.1-Z2.4 verbatim (Z2 z2_gate bound to an X1P instance at 395,009).
  Z4.3 Report schema and epoch scoring: Z3.2/Z3.3 verbatim (Z3 validate/score_epoch/state JSON, rebound
       to the Z4.2 gate). K1 reports therefore score under Z4 with no format change.
  Z4.4 Consequence: Z4 holds the veto for stored OV-Ip first values 474,011..474,543 WU where Z2D clears.
Deterministic; no timing. 0 consensus bytes. No F10 price changed.
'''
import copy, hashlib, importlib.util, json, random, subprocess, sys, time, traceback
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RTD = ROOT / 'implementation' / 'redteam'
A2_PATH = HERE / 'sit_bip_0002_r6_5_a2_cross_cpu_safety_envelope.py'
X1_PATH = HERE / 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py'
X1P_PATH = HERE / 'sit_bip_0002_r6_5_x1p_alias_deferred_freeze.py'
Z2_PATH = HERE / 'sit_bip_0002_r6_5_z2_stateful_a2h_freeze.py'
Z3_PATH = HERE / 'sit_bip_0002_r6_5_z3_z1d_equivalence_report_schema_freeze.py'
RT21_PATH = RTD / 'rt_q3d21_z2dc_fee_input_envelope_gate.py'
Z3_TOKEN = 'Z3_Z1D_EQUIV_SCHEMA_R65_FROZEN'
Z3_FREEZE_SHA16 = '775a4bf35c3daacf'
RT21_TOKEN = 'RTQ3D21_Z2DC_FEE_INPUT_BLOCK_Z2DF_TERMINAL'
STD_TX_WU = 400000
BLOCK_WU = 4000000
MAX_DEPTH = 128
T_MAX = 4547
OUT_MAX = 43
CHANGE_WU = 4 * OUT_MAX
FEE_P2WPKH = 272
FEE_P2TR = 231
S_D = 395453
CAP_F = STD_TX_WU - T_MAX - CHANGE_WU - FEE_P2WPKH
WIN_LO = (6 * CAP_F) // 5 + 1
WIN_HI = (6 * S_D) // 5
X1_RAW = 401802
EPOCHS = 6
CHECKS = []
X1 = A2 = XD = XF = GD = G = Z3M = RT21 = RT16 = RT17 = None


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


def x1p_at(name, cap):
    m = load(X1P_PATH, name)
    m.X1 = X1
    m.STD_CHARGE_MAX = cap
    m.L_REF = {r: m.life(m.F10_REF[r]) for r in m.A1_ENABLED}
    m.L_FIRST = {r: m.life(m.F10_FIRST[r]) for r in m.A1_ENABLED}
    return m


def gate_at(name, xp, cap):
    g = load(Z2_PATH, name)
    g.X1, g.A2, g.X1P = X1, A2, xp
    g.STD_CHARGE_MAX = cap
    return g


# Public R6.5 interface (Z4.3): Z3 schema and scoring, bound to the Z4.2 gate.
def validate(r):
    return Z3M.validate(r)


def score_epoch(state, reports):
    return Z3M.score_epoch(state, reports)


def state_to_json(s):
    return Z3M.state_to_json(s)


def state_from_json(j):
    return Z3M.state_from_json(j)


def roundtrip(s):
    return state_from_json(json.loads(json.dumps(state_to_json(s))))


def snap(z):
    return {'ref': dict(z['ref']), 'first': dict(z['first']), 'mem': dict(z['mem'])}


def ove(d, out=OUT_MAX, fee=FEE_P2WPKH):
    return RT17.overhead(d) + 4 * out + fee


def blocked(price, out=OUT_MAX, fee=FEE_P2WPKH):
    return [d for d in range(MAX_DEPTH + 1) if price + ove(d, out, fee) > STD_TX_WU]


def worst(z):
    return max(max(z['ref'][r], z['first'][r]) for r in G.ENABLED)


def setup():
    global X1, A2, XD, XF, GD, G, Z3M, RT21, RT16, RT17
    X1 = load(X1_PATH, 'x1_z4')
    A2 = load(A2_PATH, 'a2_z4')
    XD = x1p_at('x1d_z4', S_D)
    XF = x1p_at('x1f_z4', CAP_F)
    GD = gate_at('z2d_gate_z4', XD, S_D)
    G = gate_at('z4_gate', XF, CAP_F)
    Z3M = load(Z3_PATH, 'z3_schema_z4')
    Z3M.G = G
    RT21 = load(RT21_PATH, 'rt21_z4')
    ok = RT21.setup()
    RT16, RT17 = RT21.R.RT16, RT21.R.RT17
    return (bool(ok) and hasattr(G, 'z2_gate') and hasattr(Z3M, 'score_epoch') and hasattr(Z3M, 'malformed')
            and hasattr(RT21, 'GE') and hasattr(RT17, 'overhead') and hasattr(RT16, 'honest'))


def model():
    out = {}
    check('literals_match_z2_x1p_rt21',
          G.F10_REF == GD.F10_REF == XF.F10_REF == RT21.R.F10_REF and G.F10_FIRST == GD.F10_FIRST == XF.F10_FIRST == RT21.R.F10_FIRST
          and list(G.ENABLED) == list(XF.A1_ENABLED) == list(RT21.R.ENABLED) and CAP_F == RT21.CAP_E == 395009
          and RT21.S_D == S_D and RT21.T_MAX == T_MAX and RT21.FEE_MAX == FEE_P2WPKH and RT21.CHANGE_WU == CHANGE_WU,
          [CAP_F, RT21.CAP_E])
    check('z4_ceilings_equal_rt21_z2df', XF.L_REF == RT21.XE.L_REF and XF.L_FIRST == RT21.XE.L_FIRST and XF.L_FIRST['OV-Ip'] == CAP_F,
          XF.L_FIRST.get('OV-Ip'))
    diff = {}
    for f, ld, lf in (('ref', XD.L_REF, XF.L_REF), ('first', XD.L_FIRST, XF.L_FIRST)):
        for r in XF.A1_ENABLED:
            if ld[r] != lf[r]:
                diff[f + ':' + r] = [ld[r], lf[r]]
    check('only_ovip_first_ceiling_changes_vs_z2d', diff == {'first:OV-Ip': [S_D, CAP_F]}, diff)
    w = {r: max(XF.L_REF[r], XF.L_FIRST[r]) + T_MAX + CHANGE_WU + FEE_P2WPKH for r in XF.A1_ENABLED}
    check('every_ceiling_relays_full_envelope_at_depth128', all(v <= STD_TX_WU for v in w.values()), w)
    zenc = all(RT17.overhead(d) == RT17.NONCB_WU + (1 if 33 + 32 * d < 253 else 3) + 33 + 32 * d for d in range(MAX_DEPTH + 1))
    check('overhead_matches_z3_encoding_all_depths', zenc and RT17.overhead(0) == 449 and RT17.overhead(MAX_DEPTH) == T_MAX,
          [RT17.overhead(0), RT17.overhead(MAX_DEPTH)])
    pb = BLOCK_WU // CAP_F
    check('ovip_first_spends_per_block_still_10', pb == 10, pb)
    pay, chg, fees = [31, 32, 34, 43], [0, 31, 32, 34, 43], [0, FEE_P2TR, FEE_P2WPKH]
    n = over_f = over_d = mx = 0
    for d in range(MAX_DEPTH + 1):
        for po in pay:
            for co in chg:
                for fe in fees:
                    ov = RT17.overhead(d) + 4 * (po - 43) + 4 * co + fe
                    n += 1
                    mx = max(mx, CAP_F + ov)
                    over_f += int(CAP_F + ov > STD_TX_WU)
                    over_d += int(S_D + ov > STD_TX_WU)
    check('envelope_7740_shapes_zero_blocked_at_cap', n == 7740 and over_f == 0 and mx == STD_TX_WU and over_d > 0, [n, over_f, over_d, mx])
    rr = RT21.record()
    rec = rr['z2df_record']
    check('rt21_z2df_record_matches', rec['std_charge_max'] == CAP_F and rec['lifetime_ceiling_first'] == XF.L_FIRST
          and rec['lifetime_ceiling_ref'] == XF.L_REF, rr['z2df_record_sha16'])
    out['ceilings'] = {'ref': XF.L_REF, 'first': XF.L_FIRST, 'depth128_full_envelope_wu': w, 'ovip_first_spends_per_block': pb,
                       'ovip_first_headroom_over_f10': round(CAP_F / XF.F10_FIRST['OV-Ip'] - 1, 4)}
    out['envelope'] = {'shapes': n, 'blocked_at_z4': over_f, 'blocked_at_z2d': over_d, 'max_wu_at_z4': mx}
    out['rt21_record_sha16'] = rr['z2df_record_sha16']
    return out, rr


def scenarios():
    res = {}
    s0 = G.init_state()
    z, rej = score_epoch(s0, [])
    check('s0_no_reports_keeps_veto', (not z['veto_clears']) and z['ref'] == G.F10_REF and z['first'] == G.F10_FIRST and not z['mem'] and not rej)
    zb, rej = score_epoch(s0, A2.baseline())
    check('s1_baseline_clears_at_f10', zb['veto_clears'] and zb['ref'] == G.F10_REF and zb['first'] == G.F10_FIRST and not rej)
    z, _ = score_epoch(s0, A2.baseline() + A2.trio('zz-fake', ref_vals={'MAYO-1': (3000, 3100, 3200)}))
    check('s2_invented_class_dropped', z['veto_clears'] and z['rejected_class'] == 3 and z['ref'] == G.F10_REF
          and all(k[0] in G.ALLOWED for k in z['mem']))
    bad = Z3M.malformed('z4')
    nb = len(A2.baseline())
    z, rej = score_epoch(s0, A2.baseline() + [r for _, _, r in bad])
    codes = sorted([c for i, c in rej])
    want = sorted([c for _, c, _ in bad])
    check('s3_malformed_rejected_with_z3_codes_and_inert', codes == want and all(i >= nb for i, _ in rej)
          and z['ref'] == zb['ref'] and z['first'] == zb['first'] and z['mem'] == zb['mem'] and z['veto_clears'] == zb['veto_clears'],
          [codes, want])

    win = {}
    for tag, w in (('cap_edge', WIN_LO - 1), ('lo', WIN_LO), ('mid', 474200), ('hi', WIN_HI), ('above', WIN_HI + 1)):
        reps = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (470000, w, 490000)})
        f, _ = score_epoch(G.init_state(), reps)
        d = GD.z2_gate(GD.init_state(), reps)
        win[tag] = {'adm': w, 'z4_clears': f['veto_clears'], 'z4_verdict': f['classes']['riscv64']['entries']['OV-Ip/first'],
                    'z4_ovip_first': f['first']['OV-Ip'], 'z4_blocked_depths': len(blocked(worst(f))),
                    'z2d_clears': d['veto_clears'], 'z2d_ovip_first': d['first']['OV-Ip'], 'z2d_blocked_depths': len(blocked(worst(d)))}
    e = win['cap_edge']
    check('w_474010_z4_clears_at_cap', e['z4_clears'] and e['z2d_clears'] and e['z4_ovip_first'] == CAP_F and e['z4_blocked_depths'] == 0, e)
    check('w_474011_474543_z4_holds_z2d_clears', all((not win[k]['z4_clears']) and win[k]['z4_verdict'] == 'UNSAFE' and win[k]['z2d_clears']
          for k in ('lo', 'mid', 'hi')), [win[k] for k in ('lo', 'mid', 'hi')])
    check('w_474544_both_hold', (not win['above']['z4_clears']) and (not win['above']['z2d_clears']), win['above'])
    check('w_z4_never_blocks_envelope', all(v['z4_blocked_depths'] == 0 for v in win.values()), {k: v['z4_blocked_depths'] for k, v in win.items()})
    check('w_ctrl_z2d_blocks_fee_change_at_474200', win['mid']['z2d_blocked_depths'] > 0, win['mid'])
    res['ovip_first_window'] = win

    e1 = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (400000, X1_RAW, 410000)})
    eb = A2.baseline()
    s = G.init_state()
    seq = []
    for ep in range(EPOCHS):
        z, rej = score_epoch(s, e1 if ep == 0 else eb)
        seq.append({'clears': z['veto_clears'], 'ovip_first': z['first']['OV-Ip'], 'wpkh_fee_p2tr_change_blocked': len(blocked(worst(z))),
                    'tr_fee_p2tr_change_blocked': len(blocked(worst(z), OUT_MAX, FEE_P2TR)), 'rejected': len(rej)})
        s = roundtrip(snap(z))
    check('h1_x1_quorum_moves_ovip_to_cap_and_relays_every_epoch', all(e['clears'] and e['ovip_first'] == CAP_F
          and e['wpkh_fee_p2tr_change_blocked'] == 0 and e['tr_fee_p2tr_change_blocked'] == 0 and e['rejected'] == 0 for e in seq), seq[0])
    res['x1_quorum_epochs'] = seq

    e1 = A2.baseline() + A2.trio('x86_64', ref_vals={'MAYO-2': (1400, 1457, 1500)})
    da, _ = score_epoch(G.init_state(), e1)
    db, _ = score_epoch(roundtrip(snap(da)), A2.baseline())
    hm = db['mem'].get(('x86_64', 'ref', 'MAYO-2'))
    check('g3_skip_epoch_keeps_mayo2_raise_across_json_state', da['veto_clears'] and db['veto_clears'] and da['ref']['MAYO-2'] == 1302
          and db['ref']['MAYO-2'] == 1302 and hm == 1457, [da['ref']['MAYO-2'], db['ref']['MAYO-2'], hm])
    res['g3'] = {'mayo2_ref_epochs': [da['ref']['MAYO-2'], db['ref']['MAYO-2']], 'x86_memory': hm}
    return res


def fuzz(trials=300, epochs=8):
    rng = random.Random(2435)
    EN, ALLOWED, REQUIRED, FIELDS = list(G.ENABLED), tuple(G.ALLOWED), tuple(G.REQUIRED), G.FIELDS
    allent = [(r, f) for f in FIELDS for r in G.F10_REF]
    st = {'trials': trials, 'epochs': epochs, 'mismatch': 0, 'mismatch_samples': [], 'violations': 0, 'violation_samples': [],
          'fake_or_malformed_influenced': 0, 'malformed_epochs': 0, 'malformed_not_rejected': 0, 'z2d_table_mismatch': 0,
          'z2d_memory_mismatch': 0, 'z4_clears_z2d_holds': 0, 'z2d_blocked_epochs': 0, 'z4_clear_epochs': 0,
          'z4_at_cap_epochs': 0, 'injected_epochs': 0}

    def key(z):
        return (z['ref'], z['first'], z['mem'], z['veto_clears'], {c: z['classes'][c]['worst'] for c in ALLOWED})
    for t in range(trials):
        truth = {k: {(f, r): rng.uniform(0.85, 1.45) for f in FIELDS for r in EN} for k in ALLOWED}
        sf, se, sd = G.init_state(), G.init_state(), GD.init_state()
        for ep in range(epochs):
            tag = 'z4t%de%d' % (t, ep)
            reps = []
            for k in REQUIRED:
                if rng.random() < 0.85:
                    reps += RT16.honest(rng, k, truth[k], rng.randint(3, 4), tag)
            if rng.random() < 0.5:
                reps += RT16.honest(rng, 'x86_64', truth['x86_64'], rng.randint(3, 4), tag)
            if rng.random() < 0.3:
                st['injected_epochs'] += 1
                k = rng.choice(REQUIRED)
                w = rng.randint(WIN_LO - 3000, (6 * X1_RAW) // 5 + 3000)
                for j, v in enumerate((w + 4000, w, w - 4000)):
                    fv = {r: G.F10_FIRST[r] for r in EN}
                    fv['OV-Ip'] = v
                    reps.append({'cpu_class': k, 'submitter': '%s-inj-%s-%d' % (k, tag, j), 'ref': {r: G.F10_REF[r] for r in EN}, 'first': fv})
            mode = rng.choice(['none', 'block', 'raise'])
            extra = RT16.fake_reports(mode) if mode != 'none' else []
            bad = []
            if rng.random() < 0.25:
                st['malformed_epochs'] += 1
                bad = [r for _, _, r in Z3M.malformed(tag)]
            allr = reps + extra + bad
            f, rej = score_epoch(roundtrip(sf), allr)
            ridx = {i for i, _ in rej}
            st['malformed_not_rejected'] += sum(1 for i in range(len(reps) + len(extra), len(allr)) if i not in ridx)
            good = [r for i, r in enumerate(allr) if i not in ridx]
            e = RT21.GE.z2_gate(copy.deepcopy(se), good)
            d = GD.z2_gate(copy.deepcopy(sd), good)
            f0, _ = score_epoch(roundtrip(sf), reps)
            if key(f) != key(e):
                st['mismatch'] += 1
                if len(st['mismatch_samples']) < 3:
                    st['mismatch_samples'].append([t, ep])
            if (f['ref'], f['first'], f['mem'], f['veto_clears']) != (f0['ref'], f0['first'], f0['mem'], f0['veto_clears']):
                st['fake_or_malformed_influenced'] += 1
            badv = []
            if blocked(worst(f)):
                badv.append(['envelope_block', worst(f)])
            if f['first']['OV-Ip'] > CAP_F:
                badv.append(['cap', f['first']['OV-Ip']])
            for r, fl in allent:
                if f[fl][r] < sf[fl][r]:
                    badv.append(['lowered', fl, r])
            if f['veto_clears']:
                for (k, fl, r), v in f['mem'].items():
                    if 5 * v > 6 * f[fl][r]:
                        badv.append(['unsafe_clear', k, fl, r])
            if any(k[0] not in ALLOWED for k in f['mem']):
                badv.append(['class'])
            if badv:
                st['violations'] += len(badv)
                if len(st['violation_samples']) < 5:
                    st['violation_samples'].append([t, ep, badv[:3]])
            if (any(f[fl][r] != d[fl][r] for r, fl in allent if (r, fl) != ('OV-Ip', 'first'))
                    or f['first']['OV-Ip'] != min(d['first']['OV-Ip'], CAP_F)):
                st['z2d_table_mismatch'] += 1
            st['z2d_memory_mismatch'] += int(f['mem'] != d['mem'])
            st['z4_clears_z2d_holds'] += int(f['veto_clears'] and not d['veto_clears'])
            st['z2d_blocked_epochs'] += int(bool(blocked(worst(d))))
            st['z4_clear_epochs'] += int(f['veto_clears'])
            st['z4_at_cap_epochs'] += int(f['first']['OV-Ip'] == CAP_F)
            sf, se, sd = snap(f), snap(e), snap(d)
    check('fuzz_z4_equals_rt21_z2df_every_epoch', st['mismatch'] == 0, st['mismatch_samples'])
    check('fuzz_zero_invariant_violations', st['violations'] == 0, st['violation_samples'])
    check('fuzz_fake_and_malformed_inert', st['fake_or_malformed_influenced'] == 0 and st['malformed_not_rejected'] == 0 and st['malformed_epochs'] > 0,
          [st['fake_or_malformed_influenced'], st['malformed_not_rejected'], st['malformed_epochs']])
    check('fuzz_tables_equal_z2d_except_ovip_first_min_cap', st['z2d_table_mismatch'] == 0 and st['z2d_memory_mismatch'] == 0,
          [st['z2d_table_mismatch'], st['z2d_memory_mismatch']])
    check('fuzz_z4_never_clears_where_z2d_holds', st['z4_clears_z2d_holds'] == 0, st['z4_clears_z2d_holds'])
    check('fuzz_ctrl_z2d_fee_change_blocks_reproduce', st['z2d_blocked_epochs'] > 0, st['z2d_blocked_epochs'])
    check('fuzz_live', st['z4_clear_epochs'] > 0 and st['injected_epochs'] > 0 and st['z4_at_cap_epochs'] > 0,
          [st['z4_clear_epochs'], st['injected_epochs'], st['z4_at_cap_epochs']])
    return st


def z3_lemmas():
    out = {}
    d, p, o, f, a = z3.Ints('d p o f a')
    cb = 33 + 32 * d
    ovz = RT17.NONCB_WU + z3.If(cb < 253, 1, 3) + cb + 4 * o + f
    dr = z3.And(d >= 0, d <= MAX_DEPTH)

    def run(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    out['z4_any_envelope_shape_exceeds'] = run(dr, o >= 0, o <= OUT_MAX, f >= 0, f <= FEE_P2WPKH, p >= 1, p <= CAP_F, p + ovz > STD_TX_WU)
    out['ctrl_cap_plus1_full_envelope_exceeds'] = run(d == MAX_DEPTH, o == OUT_MAX, f == FEE_P2WPKH, p == CAP_F + 1, p + ovz > STD_TX_WU)
    out['z2d_fee_change_depth114_exceeds'] = run(d == 114, o == OUT_MAX, f == FEE_P2WPKH, p == S_D, p + ovz > STD_TX_WU)
    out['z2d_fee_change_depth115_exceeds'] = run(d == 115, o == OUT_MAX, f == FEE_P2WPKH, p == S_D, p + ovz > STD_TX_WU)
    win = z3.And(5 * a > 6 * CAP_F, 5 * a <= 6 * S_D)
    out['window_nonempty'] = run(win)
    out['window_below_lo'] = run(win, a < WIN_LO)
    out['window_above_hi'] = run(win, a > WIN_HI)
    out['version'] = z3.get_version_string()
    check('z3_no_price_le_cap_blocks_any_envelope_shape', out['z4_any_envelope_shape_exceeds'] == 'unsat')
    check('z3_cap_is_tight', out['ctrl_cap_plus1_full_envelope_exceeds'] == 'sat')
    check('z3_ctrl_z2d_blocks_from_depth115', out['z2d_fee_change_depth114_exceeds'] == 'unsat' and out['z2d_fee_change_depth115_exceeds'] == 'sat')
    check('z3_window_exact_474011_474543', out['window_nonempty'] == 'sat' and out['window_below_lo'] == 'unsat' and out['window_above_hi'] == 'unsat'
          and WIN_LO == 474011 and WIN_HI == 474543, [WIN_LO, WIN_HI])
    return out


def replay(path, token, name, must=None):
    p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else None
    check(name + '_exit_0', p.returncode == 0, p.returncode if p.returncode == 0 else p.stderr[-300:])
    ok = last is not None and last.startswith('PASS: ') and token in last and (must is None or must in last)
    check(name + '_pass_token', ok, last)
    return {'returncode': p.returncode, 'status_line': last}


def main():
    report = {'spec': 'SIT-BIP-0002 R6.5-Z4', 'base': 'Z3 freeze %s + RT-Q3D.21 Z2D-F terminal envelope' % Z3_FREEZE_SHA16,
              'constants': {'CAP_F': CAP_F, 'S_D': S_D, 'T_MAX': T_MAX, 'CHANGE_WU': CHANGE_WU, 'FEE_P2WPKH': FEE_P2WPKH,
                            'WIN_LO': WIN_LO, 'WIN_HI': WIN_HI}}
    try:
        ok = check('modules_loaded', setup())
    except Exception as ex:
        ok = check('modules_loaded', False, traceback.format_exc()[-600:])
    freeze_sha16 = None
    st = {}
    if ok:
        try:
            m, rr = model()
            report['model'] = m
            report['scenarios'] = scenarios()
            st = fuzz()
            report['fuzz'] = st
            report['z3'] = z3_lemmas()
            report['rt21_replay'] = replay(RT21_PATH, RT21_TOKEN, 'rt21', must='Z2D-F=%d' % CAP_F)
            report['z3_replay'] = replay(Z3_PATH, Z3_TOKEN, 'z3', must='freeze_sha16=' + Z3_FREEZE_SHA16)
            frozen = {'parent_z3_freeze_sha16': Z3_FREEZE_SHA16, 'adopts': 'RT-Q3D.21 Z2D-F verbatim',
                      'rt21_record_sha16': rr['z2df_record_sha16'], 'ovip_first_cap_wu': CAP_F,
                      'cap_derivation_wu': [STD_TX_WU, T_MAX, CHANGE_WU, FEE_P2WPKH],
                      'lifetime_ceiling_ref': XF.L_REF, 'lifetime_ceiling_first': XF.L_FIRST,
                      'relay_envelope': rr['z2df_record']['relay_envelope'],
                      'enabled': list(G.ENABLED), 'allowed_classes': list(G.ALLOWED), 'required_classes': list(G.REQUIRED), 'quorum': G.QUORUM,
                      'report_fields': list(Z3M.REPORT_FIELDS), 'submitter_len': [1, Z3M.MAX_SUBMITTER], 'value_range': [1, BLOCK_WU],
                      'rows': sorted(G.F10_REF), 'reject_codes': sorted({c for n, c, r in Z3M.malformed('f')}),
                      'state_json': '{ref:{row:int}, first:{row:int}, mem:{class|field|row:int}}',
                      'veto_hold_window_vs_z2d': [WIN_LO, WIN_HI]}
            freeze_sha16 = hashlib.sha256(canon(frozen)).hexdigest()[:16]
            report['frozen_r65_record'] = frozen
            report['freeze_sha16'] = freeze_sha16
        except Exception as ex:
            check('run_completed', False, traceback.format_exc()[-600:])
    failures = [c for c in CHECKS if not c['ok']]
    token = 'Z4_Z2DF_FEE_ENVELOPE_R65_FROZEN' if not failures else 'Z4_FAIL'
    report.update({
        'rules': {
            'Z4.1': 'OV-Ip first-spend lifetime ceiling = 400,000 - 4,547 - 172 - 272 = 395,009 WU; no other ceiling changes; 10 OV-Ip first spends per block.',
            'Z4.2': 'Gate, state and memory: Z2.1-Z2.4 verbatim (Z2 z2_gate bound to the X1P instance at 395,009); identical to RT-Q3D.21 Z2D-F.',
            'Z4.3': 'Report schema and scoring: Z3.2/Z3.3 verbatim, rebound to the Z4.2 gate; K1 reports need no format change.',
            'Z4.4': 'R6.5 frozen under freeze_sha16; Red-Team declared this envelope terminal (no further shape-based cap objection).'
        },
        'red_team_handoff': 'Z4 is RT-Q3D.21 Z2D-F with Z3 schema. Score T-412 / T-R65-F9-XCPU / T-R65-K1-XCPU epochs with this file score_epoch(), persist state_to_json() between runs, lift the cross-CPU veto when veto_clears is true. Remaining item: real arm64 / apple_m / riscv64 reports on the 7 enabled rows.',
        'scope': 'Deterministic; no timing. Runs Z2 z2_gate, X1P x1p_intake (cap constant replaced), X1 collapse, A2 baseline/trio/admitted, Z3 validate/score_epoch/state JSON/malformed, RT-Q3D.21 setup/GE/record and RT-Q3D.17 overhead unmodified. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS), 'failures': failures,
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-Z4 | %s | cap=%d window=%d..%d epochs=%d mismatches=%s | freeze_sha16=%s | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, CAP_F, WIN_LO, WIN_HI, st.get('trials', 0) * st.get('epochs', 0), st.get('mismatch'),
        freeze_sha16, report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
