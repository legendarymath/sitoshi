#!/usr/bin/env python3
'''RT-Q3D.20 (Red-Team): attack on SIT-BIP-0002 R6.5-Z2D (T2420).

Z2D caps OV-Ip first spends at S_D = 400,000 - T_MAX = 395,453 WU. T_MAX (4,547 WU) is the
non-charged weight of the smallest *one-output* spend at BIP-341 depth 128. Rule Z2D.3 claims
automatic intake can never make a funded leaf at any depth nonstandard. That holds only for a
sweep. A normal payment has two outputs: payment and change. T2421 (Bitcoin Core regtest, 387
admissions) measured the change output at +124 WU (P2WPKH) or +172 WU (P2TR). At 395,453 WU a
payment with P2TR change exceeds 400,000 WU from depth 123, and one with P2WPKH change from
depth 125. Z2D is raise-only, so once a quorum pushes OV-Ip first to the cap these spends stay
nonstandard in every later epoch. The owner must sweep (1-in-1-out) and pay in a second
transaction. That costs the change output that CPFP fee bumping and change-reducing RBF use.

Counter-rule Z2D-C: Z2D's code unchanged; the X1P lifetime ceiling for OV-Ip first spends is
400,000 - T_MAX - 4*43 = 395,281 WU. 43 B (8 value + 1 length + 34 script) is the largest
P2TR/P2WSH output, so any payment plus one standard change output relays at every depth 0..128.
The gate runs Z2's z2_gate unmodified twice: once with Z2D's X1-D instance, once with the X1-C
instance. Deterministic; no timing; 0 consensus bytes; no F10 price changed.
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
Z2D_PATH = D / 'sit_bip_0002_r6_5_z2d_deep_leaf_cap_freeze.py'
RT16_PATH = HERE / 'rt_q3d16_a2_veto_lift_gate_attack.py'
RT17_PATH = HERE / 'rt_q3d17_x1p_deep_leaf_relay_strand_gate.py'
DATA = ROOT / 'benchmarks' / 'ovip_change_output_depth_receipt.json'
Z2D_TOKEN = 'Z2D_DEEP_LEAF_CAP_R65_FROZEN'
Z2D_FREEZE = 'a67cc685cb88260f'
F10_SHA16 = 'c7357f17e5963429'
STD_TX_WU = 400000
BLOCK_WU = 4000000
MAX_DEPTH = 128
S_D = 395453
T_MAX = 4547
OUT_P2WPKH = 31
OUT_P2TR = 43
OUT_MAX = 43
CHANGE_WU = 4 * OUT_MAX
CAP_C = STD_TX_WU - T_MAX - CHANGE_WU
WIN_LO = (6 * CAP_C) // 5 + 1
WIN_HI = (6 * S_D) // 5
X1_RAW = 401802
EPOCHS = 6
T2421_SUMMARY = {
    'single_p2tr': {'max_price_covering_all_depths_wu': 395453, 'first_over_limit_depth': {'395453': None, '399000': 18}},
    'p2wpkh_change': {'max_price_covering_all_depths_wu': 395329, 'first_over_limit_depth': {'395453': 125, '399000': 14}},
    'p2tr_change': {'max_price_covering_all_depths_wu': 395281, 'first_over_limit_depth': {'395453': 123, '399000': 12}}}
LAYOUT_OUT = {'single_p2tr': 0, 'p2wpkh_change': OUT_P2WPKH, 'p2tr_change': OUT_P2TR}
CHECKS = []
A2 = X1 = XD = XC = Z1 = GD = GC = RT16 = RT17 = ZDRAFT = None
ENABLED = ALLOWED = REQUIRED = FIELDS = F10_REF = F10_FIRST = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def x1p_instance(name, cap):
    m = load(X1P_PATH, name)
    m.X1 = X1
    m.STD_CHARGE_MAX = cap
    m.L_REF = {r: m.life(m.F10_REF[r]) for r in m.A1_ENABLED}
    m.L_FIRST = {r: m.life(m.F10_FIRST[r]) for r in m.A1_ENABLED}
    return m


def setup():
    global A2, X1, XD, XC, Z1, GD, GC, RT16, RT17, ZDRAFT, ENABLED, ALLOWED, REQUIRED, FIELDS, F10_REF, F10_FIRST
    X1 = load(X1_PATH, 'x1_rt20')
    A2 = load(A2_PATH, 'a2_rt20')
    XP = load(X1P_PATH, 'x1p_rt20')
    XP.X1 = X1
    XD = x1p_instance('x1d_rt20', S_D)
    XC = x1p_instance('x1c_rt20', CAP_C)
    Z1 = load(Z1_PATH, 'z1_rt20')
    Z1.A2, Z1.X1, Z1.X1P = A2, X1, XP
    RT16 = load(RT16_PATH, 'rt16_rt20')
    RT16.X1, RT16.A2 = X1, A2
    GD = load(Z2_PATH, 'z2d_gate_rt20')
    GD.X1, GD.A2, GD.X1P, GD.Z1, GD.RT16 = X1, A2, XD, Z1, RT16
    GD.STD_CHARGE_MAX = S_D
    GC = load(Z2_PATH, 'z2c_gate_rt20')
    GC.X1, GC.A2, GC.X1P, GC.Z1, GC.RT16 = X1, A2, XC, Z1, RT16
    GC.STD_CHARGE_MAX = CAP_C
    RT17 = load(RT17_PATH, 'rt17_rt20')
    ZDRAFT = load(Z2D_PATH, 'z2d_draft_rt20')
    ENABLED, ALLOWED, REQUIRED, FIELDS = GD.ENABLED, tuple(GD.ALLOWED), tuple(GD.REQUIRED), GD.FIELDS
    F10_REF, F10_FIRST = GD.F10_REF, GD.F10_FIRST
    return (hasattr(GD, 'z2_gate') and hasattr(XC, 'x1p_intake') and hasattr(RT17, 'overhead')
            and hasattr(RT16, 'honest') and hasattr(A2, 'trio') and hasattr(ZDRAFT, 'S_D'))


def init():
    return {'ref': dict(F10_REF), 'first': dict(F10_FIRST), 'mem': {}}


def nxt(z):
    return {'ref': dict(z['ref']), 'first': dict(z['first']), 'mem': dict(z['mem'])}


def ov(d, out=0):
    return RT17.overhead(d) + 4 * out


def worst(t):
    return max(max(t['ref'][r], t['first'][r]) for r in ENABLED)


def strand(price, out):
    return [d for d in range(MAX_DEPTH + 1) if price + ov(d, out) > STD_TX_WU]


def span(lst):
    return [lst[0], lst[-1], len(lst)] if lst else []


def model():
    out = {}
    check('rt17_constants', RT17.T_MAX == T_MAX and RT17.S_D == S_D and RT17.overhead(0) == 449, [RT17.T_MAX, RT17.S_D])
    check('z2d_draft_constants', ZDRAFT.S_D == S_D and ZDRAFT.T_MAX == T_MAX and ZDRAFT.Z2_CAP == 399000, [ZDRAFT.S_D, ZDRAFT.T_MAX])
    summ = {}
    for lay, o in LAYOUT_OUT.items():
        summ[lay] = {'max_price_covering_all_depths_wu': STD_TX_WU - max(ov(d, o) for d in range(MAX_DEPTH + 1)),
                     'first_over_limit_depth': {str(p): (strand(p, o) or [None])[0] for p in (395453, 399000)}}
    check('model_reproduces_t2421_core_summary', summ == T2421_SUMMARY, summ)
    check('cap_c_is_p2tr_change_ceiling', CAP_C == 395281 == summ['p2tr_change']['max_price_covering_all_depths_wu'], CAP_C)
    out['model_summary'] = summ
    if DATA.exists():
        try:
            j = json.loads(DATA.read_text())
            rows = j.get('rows', [])
            bad = [[r.get('depth'), r.get('layout')] for r in rows
                   if LAYOUT_OUT.get(r.get('layout')) is None or r.get('modeled_ovip_overhead_wu') != ov(r['depth'], LAYOUT_OUT[r['layout']])]
            check('t2421_dataset_rows_match_model', len(rows) == 387 and not bad, [len(rows), bad[:5]])
            check('t2421_dataset_summary_match', j.get('summary') == T2421_SUMMARY, j.get('summary'))
            out['t2421_dataset'] = {'present': True, 'rows': len(rows), 'mismatches': len(bad), 'mined_block': j.get('mined_block')}
        except Exception as ex:
            check('t2421_dataset_readable', False, repr(ex))
    else:
        out['t2421_dataset'] = {'present': False, 'note': 'benchmarks JSON not on this host; model checked against T2421 published summary'}
    diff = {}
    for f, ld, lc in (('ref', XD.L_REF, XC.L_REF), ('first', XD.L_FIRST, XC.L_FIRST)):
        for r in ENABLED:
            if ld[r] != lc[r]:
                diff[f + ':' + r] = [ld[r], lc[r]]
    check('z2dc_only_ovip_first_ceiling_differs', diff == {'first:OV-Ip': [S_D, CAP_C]}, diff)
    w2 = {r: max(XC.L_REF[r], XC.L_FIRST[r]) + T_MAX + CHANGE_WU for r in ENABLED}
    check('every_z2dc_ceiling_relays_with_change_at_depth128', all(v <= STD_TX_WU for v in w2.values()), w2)
    bstar = (4 * CAP_C) // 5
    check('z2dc_bstar', XC.ceil125(bstar) <= CAP_C < XC.ceil125(bstar + 1), bstar)
    aff = [f + ':' + r for f, base in (('ref', F10_REF), ('first', F10_FIRST)) for r in ENABLED if base[r] > bstar]
    check('z2dc_clamp_binds_only_ovip_first', aff == ['first:OV-Ip'], aff)
    pb = {'z2d': BLOCK_WU // S_D, 'z2dc': BLOCK_WU // CAP_C}
    check('ovip_first_spends_per_block_still_10', pb['z2d'] == pb['z2dc'] == 10, pb)
    out['ceilings'] = {'z2d_ovip_first': S_D, 'z2dc_ovip_first': CAP_C, 'change_wu': CHANGE_WU, 'per_block': pb,
                       'z2dc_headroom_over_f10': round(CAP_C / F10_FIRST['OV-Ip'] - 1, 4), 'bstar': bstar}
    return out


def h1():
    e1 = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (400000, X1_RAW, 410000)})
    eb = A2.baseline()
    sa, sb = init(), init()
    seq = {'z2d': [], 'z2dc': []}
    for ep in range(EPOCHS):
        reps = e1 if ep == 0 else eb
        a = GD.z2_gate(sa, reps)
        b = GC.z2_gate(sb, reps)
        for tag, z in (('z2d', a), ('z2dc', b)):
            w = worst(z)
            seq[tag].append({'clears': z['veto_clears'], 'ovip_first': z['first']['OV-Ip'], 'single': span(strand(w, 0)),
                             'p2wpkh_change': span(strand(w, OUT_P2WPKH)), 'p2tr_change': span(strand(w, OUT_P2TR))})
        sa, sb = nxt(a), nxt(b)
    zd = seq['z2d']
    check('h1_z2d_clears_at_s_d_single_output_relays', all(e['clears'] and e['ovip_first'] == S_D and e['single'] == [] for e in zd), zd[0])
    check('h1_z2d_p2tr_change_blocked_123_128_every_epoch', all(e['p2tr_change'] == [123, 128, 6] for e in zd), zd[0]['p2tr_change'])
    check('h1_z2d_p2wpkh_change_blocked_125_128_every_epoch', all(e['p2wpkh_change'] == [125, 128, 4] for e in zd), zd[0]['p2wpkh_change'])
    check('h1_z2dc_clears_at_cap_c_no_layout_blocked', all(e['clears'] and e['ovip_first'] == CAP_C and e['single'] == [] and e['p2wpkh_change'] == [] and e['p2tr_change'] == [] for e in seq['z2dc']), seq['z2dc'][0])
    return {'epochs': EPOCHS, 'z2d_blocked_epochs': sum(1 for e in zd if e['p2tr_change']), 'z2dc_blocked_epochs': sum(1 for e in seq['z2dc'] if e['p2tr_change']),
            'depth123_p2tr_change_spend_at_s_d': S_D + ov(123, OUT_P2TR), 'depth122_p2tr_change_spend_at_s_d': S_D + ov(122, OUT_P2TR),
            'depth128_p2tr_change_spend_at_cap_c': CAP_C + ov(128, OUT_P2TR), 'by_epoch': seq}


def window():
    out = {}
    for tag, w in (('w474400', 474400), ('ctrl_474337', WIN_LO - 1), ('ctrl_474544', WIN_HI + 1)):
        reps = A2.baseline(skip=('riscv64',)) + A2.trio('riscv64', first_vals={'OV-Ip': (470000, w, 490000)})
        a = GD.z2_gate(init(), reps)
        b = GC.z2_gate(init(), reps)
        out[tag] = {'admitted': w, 'z2d_clears': a['veto_clears'], 'z2d_verdict': a['classes']['riscv64']['entries']['OV-Ip/first'],
                    'z2d_ovip_first': a['first']['OV-Ip'], 'z2d_p2tr_blocked': len(strand(worst(a), OUT_P2TR)),
                    'z2dc_clears': b['veto_clears'], 'z2dc_verdict': b['classes']['riscv64']['entries']['OV-Ip/first'],
                    'z2dc_ovip_first': b['first']['OV-Ip'], 'z2dc_p2tr_blocked': len(strand(worst(b), OUT_P2TR))}
    a, b, c = out['w474400'], out['ctrl_474337'], out['ctrl_474544']
    check('w_474400_z2d_clears_with_change_block_z2dc_unsafe', a['z2d_clears'] and a['z2d_verdict'] == 'SAFE_AFTER_X1P' and a['z2d_p2tr_blocked'] == 6
          and (not a['z2dc_clears']) and a['z2dc_verdict'] == 'UNSAFE', a)
    check('w_ctrl_474337_both_clear_z2dc_no_block', b['z2d_clears'] and b['z2dc_clears'] and b['z2dc_ovip_first'] == CAP_C and b['z2dc_p2tr_blocked'] == 0, b)
    check('w_ctrl_474544_both_hold', (not c['z2d_clears']) and (not c['z2dc_clears']), c)
    return out


def fuzz(trials=200, epochs=8):
    rng = random.Random(242020)
    all_entries = [(r, f) for f in FIELDS for r in F10_REF]
    st = {'trials': trials, 'epochs': epochs, 'injected_epochs': 0, 'z2d_change_block_epochs': 0, 'z2d_change_block_with_clear': 0,
          'z2d_unblock_events': 0, 'z2dc_violations': 0, 'z2dc_violation_samples': [], 'z2dc_fake_influenced': 0,
          'table_mismatch_non_ovip_first': 0, 'ovip_first_not_min_cap': 0, 'memory_mismatch': 0,
          'veto_diff_explained': 0, 'veto_diff_unexplained': 0, 'z2dc_clears_z2d_not': 0, 'z2d_clear_epochs': 0, 'z2dc_clear_epochs': 0}
    for t in range(trials):
        truth = {c: {(f, r): rng.uniform(0.85, 1.45) for f in FIELDS for r in ENABLED} for c in ALLOWED}
        sa, sb = init(), init()
        before = False
        for ep in range(epochs):
            tag = 'rt20t%de%d' % (t, ep)
            reps = []
            for c in REQUIRED:
                if rng.random() < 0.85:
                    reps += RT16.honest(rng, c, truth[c], rng.randint(3, 4), tag)
            if rng.random() < 0.5:
                reps += RT16.honest(rng, 'x86_64', truth['x86_64'], rng.randint(3, 4), tag)
            if rng.random() < 0.3:
                st['injected_epochs'] += 1
                c = rng.choice(REQUIRED)
                w = rng.randint(WIN_LO - 3000, (6 * X1_RAW) // 5 + 3000)
                for j, v in enumerate((w + 4000, w, w - 4000)):
                    fv = {r: F10_FIRST[r] for r in ENABLED}
                    fv['OV-Ip'] = v
                    reps.append({'cpu_class': c, 'submitter': '%s-inj-%s-%d' % (c, tag, j), 'ref': {r: F10_REF[r] for r in ENABLED}, 'first': fv})
            mode = rng.choice(['none', 'block', 'raise'])
            allr = reps + (RT16.fake_reports(mode) if mode != 'none' else [])
            a = GD.z2_gate(sa, allr)
            b = GC.z2_gate(sb, allr)
            b0 = GC.z2_gate(sb, reps)
            if (b['ref'], b['first'], b['veto_clears'], b['mem']) != (b0['ref'], b0['first'], b0['veto_clears'], b0['mem']):
                st['z2dc_fake_influenced'] += 1
            blk = strand(worst(a), OUT_P2TR)
            if blk:
                st['z2d_change_block_epochs'] += 1
                st['z2d_change_block_with_clear'] += int(a['veto_clears'])
            elif before:
                st['z2d_unblock_events'] += 1
            before = before or bool(blk)
            bad = []
            if strand(worst(b), OUT_MAX):
                bad.append(['change_block', worst(b)])
            if b['first']['OV-Ip'] > CAP_C:
                bad.append(['cap', b['first']['OV-Ip']])
            for r, f in all_entries:
                if b[f][r] < sb[f][r]:
                    bad.append(['lowered', f, r])
            if b['veto_clears']:
                for (c, f, r), v in b['mem'].items():
                    if 5 * v > 6 * b[f][r]:
                        bad.append(['unsafe_clear', c, f, r])
            if any(k[0] not in ALLOWED for k in b['mem']):
                bad.append(['class', 'mem'])
            if bad:
                st['z2dc_violations'] += len(bad)
                if len(st['z2dc_violation_samples']) < 5:
                    st['z2dc_violation_samples'].append([t, ep, bad[:3]])
            if any(a[f][r] != b[f][r] for r, f in all_entries if (r, f) != ('OV-Ip', 'first')):
                st['table_mismatch_non_ovip_first'] += 1
            if b['first']['OV-Ip'] != min(a['first']['OV-Ip'], CAP_C):
                st['ovip_first_not_min_cap'] += 1
            st['memory_mismatch'] += int(a['mem'] != b['mem'])
            if a['veto_clears'] != b['veto_clears']:
                if b['veto_clears']:
                    st['z2dc_clears_z2d_not'] += 1
                if any(a['classes'][c]['entries']['OV-Ip/first'] != b['classes'][c]['entries']['OV-Ip/first'] for c in ALLOWED):
                    st['veto_diff_explained'] += 1
                else:
                    st['veto_diff_unexplained'] += 1
            st['z2d_clear_epochs'] += int(a['veto_clears'])
            st['z2dc_clear_epochs'] += int(b['veto_clears'])
            sa, sb = nxt(a), nxt(b)
    check('fuzz_z2d_change_block_reproduces', st['z2d_change_block_epochs'] > 0 and st['z2d_change_block_with_clear'] > 0, [st['z2d_change_block_epochs'], st['z2d_change_block_with_clear']])
    check('fuzz_z2d_change_block_never_reverts', st['z2d_unblock_events'] == 0, st['z2d_unblock_events'])
    check('fuzz_z2dc_zero_violations', st['z2dc_violations'] == 0, st['z2dc_violation_samples'])
    check('fuzz_z2dc_inert_to_self_named_class', st['z2dc_fake_influenced'] == 0, st['z2dc_fake_influenced'])
    check('fuzz_tables_equal_except_ovip_first_cap', st['table_mismatch_non_ovip_first'] == 0 and st['ovip_first_not_min_cap'] == 0,
          [st['table_mismatch_non_ovip_first'], st['ovip_first_not_min_cap']])
    check('fuzz_memory_equal', st['memory_mismatch'] == 0, st['memory_mismatch'])
    check('fuzz_veto_diffs_only_ovip_first_z2dc_stricter', st['veto_diff_unexplained'] == 0 and st['z2dc_clears_z2d_not'] == 0,
          [st['veto_diff_unexplained'], st['z2dc_clears_z2d_not']])
    check('fuzz_live', st['z2dc_clear_epochs'] > 0 and st['injected_epochs'] > 0, [st['z2dc_clear_epochs'], st['injected_epochs']])
    return st


def z3_lemmas():
    out = {}
    d, p, q, o, a = z3.Ints('d p q o a')
    cb = 33 + 32 * d
    ovz = RT17.NONCB_WU + z3.If(cb < 253, 1, 3) + cb + 4 * o
    dr = z3.And(d >= 0, d <= MAX_DEPTH)
    orng = z3.And(o >= 0, o <= OUT_MAX)

    def run(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    out['z2dc_any_price_depth_change_exceeds'] = run(dr, orng, p >= 1, p <= CAP_C, p + ovz > STD_TX_WU)
    out['ctrl_z2dc_plus1_depth128_p2tr_exceeds'] = run(d == MAX_DEPTH, o == OUT_MAX, p == CAP_C + 1, p + ovz > STD_TX_WU)
    out['z2d_p2tr_change_depth_le122_exceeds'] = run(dr, d <= 122, o == OUT_P2TR, p == S_D, p + ovz > STD_TX_WU)
    out['z2d_p2tr_change_depth123_exceeds'] = run(d == 123, o == OUT_P2TR, p == S_D, p + ovz > STD_TX_WU)
    out['z2d_p2wpkh_change_depth125_exceeds'] = run(d == 125, o == OUT_P2WPKH, p == S_D, p + ovz > STD_TX_WU)
    out['z2d_raise_only_after_cap_relays_depth123_change'] = run(d == 123, o == OUT_P2TR, p == S_D, q >= p, q + ovz <= STD_TX_WU)
    out['z2d_single_output_any_depth_exceeds'] = run(dr, o == 0, p == S_D, p + ovz > STD_TX_WU)
    win = z3.And(5 * a > 6 * CAP_C, 5 * a <= 6 * S_D)
    out['window_nonempty'] = run(win)
    out['window_below_lo'] = run(win, a < WIN_LO)
    out['window_above_hi'] = run(win, a > WIN_HI)
    out['version'] = z3.get_version_string()
    check('z3_z2dc_no_change_layout_exceeds_any_depth', out['z2dc_any_price_depth_change_exceeds'] == 'unsat')
    check('z3_z2dc_tight', out['ctrl_z2dc_plus1_depth128_p2tr_exceeds'] == 'sat')
    check('z3_z2d_p2tr_change_safe_le122', out['z2d_p2tr_change_depth_le122_exceeds'] == 'unsat')
    check('z3_z2d_p2tr_change_blocked_123', out['z2d_p2tr_change_depth123_exceeds'] == 'sat')
    check('z3_z2d_p2wpkh_change_blocked_125', out['z2d_p2wpkh_change_depth125_exceeds'] == 'sat')
    check('z3_z2d_block_irreversible_under_raise_only', out['z2d_raise_only_after_cap_relays_depth123_change'] == 'unsat')
    check('z3_z2d_single_output_claim_holds', out['z2d_single_output_any_depth_exceeds'] == 'unsat')
    check('z3_window_exact_474338_474543', out['window_nonempty'] == 'sat' and out['window_below_lo'] == 'unsat' and out['window_above_hi'] == 'unsat'
          and WIN_LO == 474338 and WIN_HI == 474543, [WIN_LO, WIN_HI])
    return out


def replay_z2d():
    p = subprocess.run([sys.executable, str(Z2D_PATH)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = lines[-1] if lines else ''
    check('z2d_replay_exit_0', p.returncode == 0, p.returncode if p.returncode == 0 else p.stderr[-300:])
    check('z2d_replay_pass_token', last.startswith('PASS: ') and Z2D_TOKEN in last, last[-220:])
    m = re.search(r'freeze_sha16=([0-9a-f]{16})', last)
    rec = None
    try:
        idx = p.stdout.rfind('\nPASS: ')
        rec = json.loads(p.stdout[:idx]).get('frozen_r65_record') if idx > 0 else None
    except Exception:
        rec = None
    return {'returncode': p.returncode, 'status_line': last[-220:], 'freeze_sha16': m.group(1) if m else None}, rec


def freezes(rr, rec):
    out = {}
    ok = rec is not None
    check('z2d_frozen_record_parsed', ok)
    if not ok:
        return out
    sha = hashlib.sha256(GD.canon(rec)).hexdigest()[:16]
    check('z2d_freeze_sha_matches', sha == Z2D_FREEZE == rr['freeze_sha16'], [sha, rr['freeze_sha16']])
    check('z2d_record_ceilings_match_x1d', rec.get('std_charge_max') == S_D and rec.get('lifetime_ceiling_first') == XD.L_FIRST
          and rec.get('lifetime_ceiling_ref') == XD.L_REF and rec.get('t_max_depth128_wu') == T_MAX)
    check('z2d_record_single_output_only', 'change' not in json.dumps(rec), 'Z2D record prices no change output')
    crec = dict(rec)
    crec.update({'parent_z2d_freeze_sha16': Z2D_FREEZE, 'lifetime_ceiling_first': XC.L_FIRST, 'std_charge_max': CAP_C,
                 'change_output_wu': CHANGE_WU,
                 'relay_shape': 'one PQ input, payment plus one change output of <= 43 B (P2TR/P2WSH/P2WPKH/P2SH/P2PKH), BIP-341 depth 0..128'})
    out['z2d_freeze_sha16'] = sha
    out['z2dc_freeze_sha16'] = hashlib.sha256(GD.canon(crec)).hexdigest()[:16]
    out['z2dc_record'] = crec
    return out


def main():
    rep = {'gate': 'RT-Q3D.20', 'target': 'SIT-BIP-0002 R6.5-Z2D (T2420) via Z2 z2_gate unmodified bound to X1-D', 'f10_sha16': F10_SHA16,
           'constants': {'S_D': S_D, 'T_MAX': T_MAX, 'CHANGE_WU': CHANGE_WU, 'CAP_C': CAP_C, 'WIN_LO': WIN_LO, 'WIN_HI': WIN_HI}}
    try:
        ok = check('modules_loaded', setup())
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    if ok:
        try:
            rep['model'] = model()
            rep['h1_change_block'] = h1()
            rep['window'] = window()
            rep['fuzz'] = fuzz()
            rep['z3'] = z3_lemmas()
            rr, rec = replay_z2d()
            rep['z2d_replay'] = rr
            rep['freeze'] = freezes(rr, rec)
        except Exception as ex:
            check('run_completed', False, repr(ex))
    failures = [c for c in CHECKS if not c['ok']]
    token = 'RTQ3D20_Z2D_CHANGE_OUTPUT_BLOCK_Z2DC_BOUNDED' if not failures else 'RTQ3D20_FAIL'
    rep.update({
        'z2dc_rule': 'Z2D unchanged (Z2 stateful gate, per-class memory, Z2.4 veto rule) except the OV-Ip first-spend lifetime ceiling is 400000 - T_MAX(depth 128) - 4*43 = 395281 WU, so a payment plus one standard change output relays at every BIP-341 depth.',
        'veto_effect': 'Veto stands. Z2D closes RT-Q3D.19 for one-output sweeps (credited; Z3 confirms). Blocker: Z2D.3 claims no funded leaf strands, but at 395,453 WU a payment with P2TR change is nonstandard at depths 123-128 and with P2WPKH change at 125-128, permanently once raised. Architect must adopt Z2D-C (395,281 WU; everything else verbatim) and replace freeze a67cc685cb88260f with the Z2D-C record. Still open: real T-412 / T-R65-F9-XCPU reports for the 7 enabled rows.',
        'scope': 'Deterministic; no timing. Runs unmodified Z2 z2_gate (X1-D and X1-C instances), X1P x1p_intake, X1 collapse, A2 baseline/trio/admitted, RT-Q3D.16 honest/fake_reports, RT-Q3D.17 overhead, and replays Z2D. Change-output weights from T2421 Core receipts. Multi-recipient batches and extra fee inputs are outside the covered shape. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS), 'failures': failures,
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    h = rep.get('h1_change_block', {})
    print('%s: RT-Q3D.20 | %s | z2d_cap=%d p2tr_change_blocked=123..128 epochs=%s/%d | Z2D-C=%d z2dc_blocked=%s | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, S_D, h.get('z2d_blocked_epochs'), EPOCHS, CAP_C, h.get('z2dc_blocked_epochs'),
        rep['checks_passed'], rep['checks_total']))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
