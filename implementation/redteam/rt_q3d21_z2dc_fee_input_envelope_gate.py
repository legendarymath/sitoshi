#!/usr/bin/env python3
'''RT-Q3D.21 (Red-Team): terminal relay-envelope attack on SIT-BIP-0002 R6.5-Z2D-C (RT-Q3D.20).

Z2D-C caps OV-Ip first spends at 400,000 - 4,547 - 172 = 395,281 WU. That covers one PQ input, one
payment and one change output at BIP-341 depth 0..128, but not an external fee input. An OV-Ip first
spend at the cap is about 100,000 vB, so at 1 sat/vB the fee alone is about 100,000 sat. A leaf worth
less than its own fee needs value from another coin. The direct route is one wallet fee input plus
change. CPFP requires the parent to relay first, and TRUC, the package route for low-fee parents,
caps parents at 10,000 vB. At 395,281 WU, one native P2WPKH fee input (272 WU) plus P2TR change
exceeds 400,000 WU at depths 120-128 (with a P2TR key-path fee input: 121-128). Z2D-C is raise-only,
so after one quorum this lasts for every later epoch.

Counter-rule Z2D-F: Z2D-C code unchanged; OV-Ip first ceiling = 400,000 - 4,547 - 172 - 272 =
395,009 WU. Envelope: one PQ input, at most one native segwit single-key fee input (P2WPKH <= 272 WU,
P2TR key path <= 231 WU), payment output <= 43 B, change output <= 43 B, depth 0..128. Red-Team
treats this envelope as terminal: it is the last shape-based cap objection to R6.5. Nested and
legacy fee coins (P2SH-P2WPKH 364 WU, P2PKH 593 WU) fall outside it. A wallet can move them to
native segwit first without touching the PQ leaf. Multi-recipient batches are a choice, not a
strand: the leaf can always pay one output plus change. Deterministic; no timing; 0 consensus bytes;
no F10 price changed.
'''
import hashlib, importlib.util, json, random, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
RT20_PATH = HERE / 'rt_q3d20_z2d_change_output_strand_gate.py'
STD_TX_WU = 400000
BLOCK_WU = 4000000
MAX_DEPTH = 128
S_D = 395453
CAP_C = 395281
T_MAX = 4547
OUT_P2WPKH = 31
OUT_P2TR = 43
OUT_MAX = 43
CHANGE_WU = 4 * OUT_MAX
FEE_P2WPKH = 272
FEE_P2TR = 231
FEE_MAX = FEE_P2WPKH
OUTSIDE_FEE = {'p2sh_p2wpkh': 364, 'p2pkh': 593}
CAP_E = STD_TX_WU - T_MAX - CHANGE_WU - FEE_MAX
WIN_LO = (6 * CAP_E) // 5 + 1
WIN_HI = (6 * CAP_C) // 5
X1_RAW = 401802
EPOCHS = 6
CHECKS = []
R = GD = GC = GE = XE = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def setup():
    global R, GD, GC, GE, XE
    R = load(RT20_PATH, 'rt20_rt21')
    ok = R.setup()
    GD, GC = R.GD, R.GC
    XE = R.x1p_instance('x1e_rt21', CAP_E)
    GE = load(R.Z2_PATH, 'z2e_gate_rt21')
    GE.X1, GE.A2, GE.X1P, GE.Z1, GE.RT16 = R.X1, R.A2, XE, R.Z1, R.RT16
    GE.STD_CHARGE_MAX = CAP_E
    return bool(ok) and R.CAP_C == CAP_C and R.S_D == S_D and R.T_MAX == T_MAX and hasattr(GE, 'z2_gate')


def init():
    return R.init()


def nxt(z):
    return R.nxt(z)


def worst(t):
    return R.worst(t)


def span(lst):
    return [lst[0], lst[-1], len(lst)] if lst else []


def ove(d, out=OUT_MAX, fee=FEE_MAX):
    return R.RT17.overhead(d) + 4 * out + fee


def strand(price, out=OUT_MAX, fee=FEE_MAX):
    return [d for d in range(MAX_DEPTH + 1) if price + ove(d, out, fee) > STD_TX_WU]


def vi(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def tx_weight(ins, outs):
    base = (2).to_bytes(4, 'little') + vi(len(ins))
    for ss, _ in ins:
        base += bytes(36) + vi(ss) + bytes(ss) + bytes(4)
    base += vi(len(outs))
    for spk in outs:
        base += bytes(8) + vi(spk) + bytes(spk)
    base += bytes(4)
    wit = b''
    for _, items in ins:
        wit += vi(len(items))
        for n in items:
            wit += vi(n) + bytes(n)
    stripped = len(base)
    total = stripped + 2 + len(wit)
    return 3 * stripped + total


def serialization():
    pq = (0, [17088, 4000, 33 + 32 * MAX_DEPTH])
    base = tx_weight([pq], [34])
    d = {'change_p2tr': tx_weight([pq], [34, 34]) - base,
         'change_p2wpkh': tx_weight([pq], [34, 22]) - base,
         'fee_p2wpkh': tx_weight([pq, (0, [72, 33])], [34]) - base,
         'fee_p2tr_keypath': tx_weight([pq, (0, [65])], [34]) - base,
         'fee_p2sh_p2wpkh': tx_weight([pq, (23, [72, 33])], [34]) - base,
         'fee_p2pkh': tx_weight([pq, (107, [])], [34]) - base,
         'fee_p2wpkh_plus_p2tr_change': tx_weight([pq, (0, [72, 33])], [34, 34]) - base}
    check('ser_change_matches_t2421_core', d['change_p2tr'] == CHANGE_WU == 4 * OUT_P2TR and d['change_p2wpkh'] == 4 * OUT_P2WPKH == 124, d)
    check('ser_fee_p2wpkh_272', d['fee_p2wpkh'] == FEE_P2WPKH, d['fee_p2wpkh'])
    check('ser_fee_p2tr_keypath_231', d['fee_p2tr_keypath'] == FEE_P2TR, d['fee_p2tr_keypath'])
    check('ser_outside_fee_inputs_364_593', d['fee_p2sh_p2wpkh'] == OUTSIDE_FEE['p2sh_p2wpkh'] and d['fee_p2pkh'] == OUTSIDE_FEE['p2pkh'],
          [d['fee_p2sh_p2wpkh'], d['fee_p2pkh']])
    check('ser_fee_and_change_additive_444', d['fee_p2wpkh_plus_p2tr_change'] == FEE_P2WPKH + CHANGE_WU == 444, d['fee_p2wpkh_plus_p2tr_change'])
    return d


def model():
    out = {}
    check('rt17_overhead_anchor', R.RT17.overhead(0) == 449 and R.RT17.overhead(MAX_DEPTH) == T_MAX,
          [R.RT17.overhead(0), R.RT17.overhead(MAX_DEPTH)])
    diff = {}
    for f, lc, le in (('ref', R.XC.L_REF, XE.L_REF), ('first', R.XC.L_FIRST, XE.L_FIRST)):
        for r in R.ENABLED:
            if lc[r] != le[r]:
                diff[f + ':' + r] = [lc[r], le[r]]
    check('z2df_only_ovip_first_ceiling_differs', diff == {'first:OV-Ip': [CAP_C, CAP_E]}, diff)
    w = {r: max(XE.L_REF[r], XE.L_FIRST[r]) + T_MAX + CHANGE_WU + FEE_MAX for r in R.ENABLED}
    check('every_z2df_ceiling_relays_full_envelope_depth128', all(v <= STD_TX_WU for v in w.values()), w)
    bstar = (4 * CAP_E) // 5
    check('z2df_bstar', XE.ceil125(bstar) <= CAP_E < XE.ceil125(bstar + 1), bstar)
    aff = [f + ':' + r for f, base in (('ref', R.F10_REF), ('first', R.F10_FIRST)) for r in R.ENABLED if base[r] > bstar]
    check('z2df_clamp_binds_only_ovip_first', aff == ['first:OV-Ip'], aff)
    pb = BLOCK_WU // CAP_E
    check('ovip_first_spends_per_block_still_10', pb == 10, pb)
    pay = [31, 32, 34, 43]
    chg = [0, 31, 32, 34, 43]
    fees = [0, FEE_P2TR, FEE_P2WPKH]
    worst_e = 0
    over_e = 0
    over_c = 0
    over_d = 0
    for d in range(MAX_DEPTH + 1):
        for po in pay:
            for co in chg:
                for fe in fees:
                    ov = R.RT17.overhead(d) + 4 * (po - 43) + 4 * co + fe
                    worst_e = max(worst_e, CAP_E + ov)
                    over_e += int(CAP_E + ov > STD_TX_WU)
                    over_c += int(CAP_C + ov > STD_TX_WU)
                    over_d += int(S_D + ov > STD_TX_WU)
    n = (MAX_DEPTH + 1) * len(pay) * len(chg) * len(fees)
    check('envelope_enumeration_z2df_zero_block_z2dc_blocks', over_e == 0 and worst_e == STD_TX_WU and over_c > 0,
          [n, over_e, over_c, worst_e])
    vs_cap = -(-(CAP_E + T_MAX + CHANGE_WU + FEE_MAX) // 4)
    vs_f10 = -(-(R.F10_FIRST['OV-Ip'] + T_MAX + CHANGE_WU + FEE_MAX) // 4)
    out['envelope'] = {'shapes': n, 'blocked_at_z2df': over_e, 'blocked_at_z2dc': over_c, 'blocked_at_z2d': over_d, 'max_wu_at_z2df': worst_e}
    out['fee_floor'] = {'vsize_at_cap_vb': vs_cap, 'vsize_at_f10_vb': vs_f10, 'sat_at_1_sat_vb_cap': vs_cap, 'sat_at_10_sat_vb_cap': 10 * vs_cap,
                        'note': 'assumes charged weight is the fee basis; a leaf worth less than this cannot fund its own first spend'}
    out['ceilings'] = {'z2d': S_D, 'z2dc': CAP_C, 'z2df': CAP_E, 'bstar': bstar, 'per_block': pb,
                       'z2df_headroom_over_f10': round(CAP_E / R.F10_FIRST['OV-Ip'] - 1, 4)}
    return out


def h1():
    e1 = R.A2.baseline(skip=('riscv64',)) + R.A2.trio('riscv64', first_vals={'OV-Ip': (400000, X1_RAW, 410000)})
    eb = R.A2.baseline()
    gates = {'z2d': GD, 'z2dc': GC, 'z2df': GE}
    states = {k: init() for k in gates}
    seq = {k: [] for k in gates}
    for ep in range(EPOCHS):
        reps = e1 if ep == 0 else eb
        for k, g in gates.items():
            z = g.z2_gate(states[k], reps)
            w = worst(z)
            seq[k].append({'clears': z['veto_clears'], 'ovip_first': z['first']['OV-Ip'],
                           'wpkh_fee_p2tr_change': span(strand(w, OUT_P2TR, FEE_P2WPKH)),
                           'tr_fee_p2tr_change': span(strand(w, OUT_P2TR, FEE_P2TR)),
                           'wpkh_fee_no_change': span(strand(w, 0, FEE_P2WPKH))})
            states[k] = nxt(z)
    a, b, c = seq['z2d'], seq['z2dc'], seq['z2df']
    check('h1_z2d_fee_change_blocked_115_128_every_epoch', all(e['clears'] and e['ovip_first'] == S_D and e['wpkh_fee_p2tr_change'] == [115, 128, 14]
          and e['tr_fee_p2tr_change'] == [116, 128, 13] for e in a), a[0])
    check('h1_z2dc_fee_change_blocked_120_128_every_epoch', all(e['clears'] and e['ovip_first'] == CAP_C and e['wpkh_fee_p2tr_change'] == [120, 128, 9]
          and e['tr_fee_p2tr_change'] == [121, 128, 8] and e['wpkh_fee_no_change'] == [125, 128, 4] for e in b), b[0])
    check('h1_z2df_clears_at_cap_e_nothing_blocked', all(e['clears'] and e['ovip_first'] == CAP_E and e['wpkh_fee_p2tr_change'] == []
          and e['tr_fee_p2tr_change'] == [] and e['wpkh_fee_no_change'] == [] for e in c), c[0])
    return {'epochs': EPOCHS, 'z2dc_blocked_epochs': sum(1 for e in b if e['wpkh_fee_p2tr_change']),
            'z2df_blocked_epochs': sum(1 for e in c if e['wpkh_fee_p2tr_change']),
            'depth120_wpkh_fee_p2tr_change_at_z2dc': CAP_C + ove(120), 'depth119_at_z2dc': CAP_C + ove(119),
            'depth128_full_envelope_at_z2df': CAP_E + ove(128), 'by_epoch': seq}


def window():
    out = {}
    for tag, w in (('w474200', 474200), ('ctrl_474010', WIN_LO - 1), ('ctrl_474338', WIN_HI + 1)):
        reps = R.A2.baseline(skip=('riscv64',)) + R.A2.trio('riscv64', first_vals={'OV-Ip': (470000, w, 490000)})
        b = GC.z2_gate(init(), reps)
        e = GE.z2_gate(init(), reps)
        out[tag] = {'admitted': w, 'z2dc_clears': b['veto_clears'], 'z2dc_verdict': b['classes']['riscv64']['entries']['OV-Ip/first'],
                    'z2dc_fee_change_blocked': len(strand(worst(b))),
                    'z2df_clears': e['veto_clears'], 'z2df_verdict': e['classes']['riscv64']['entries']['OV-Ip/first'],
                    'z2df_ovip_first': e['first']['OV-Ip'], 'z2df_fee_change_blocked': len(strand(worst(e)))}
    a, b, c = out['w474200'], out['ctrl_474010'], out['ctrl_474338']
    check('w_474200_z2dc_clears_with_block_z2df_unsafe', a['z2dc_clears'] and a['z2dc_verdict'] == 'SAFE_AFTER_X1P' and a['z2dc_fee_change_blocked'] == 9
          and (not a['z2df_clears']) and a['z2df_verdict'] == 'UNSAFE', a)
    check('w_ctrl_474010_both_clear_z2df_no_block', b['z2dc_clears'] and b['z2df_clears'] and b['z2df_ovip_first'] == CAP_E and b['z2df_fee_change_blocked'] == 0, b)
    check('w_ctrl_474338_both_hold', (not c['z2dc_clears']) and (not c['z2df_clears']), c)
    return out


def fuzz(trials=150, epochs=8):
    rng = random.Random(242121)
    ENABLED, ALLOWED, REQUIRED, FIELDS = R.ENABLED, R.ALLOWED, R.REQUIRED, R.FIELDS
    all_entries = [(r, f) for f in FIELDS for r in R.F10_REF]
    st = {'trials': trials, 'epochs': epochs, 'injected_epochs': 0, 'z2dc_block_epochs': 0, 'z2dc_block_with_clear': 0,
          'z2df_violations': 0, 'z2df_violation_samples': [], 'z2df_fake_influenced': 0, 'table_mismatch_non_ovip_first': 0,
          'ovip_first_not_min_cap': 0, 'memory_mismatch': 0, 'veto_diff_explained': 0, 'veto_diff_unexplained': 0,
          'z2df_clears_z2dc_not': 0, 'z2df_clear_epochs': 0}
    for t in range(trials):
        truth = {k: {(f, r): rng.uniform(0.85, 1.45) for f in FIELDS for r in ENABLED} for k in ALLOWED}
        sc, se = init(), init()
        for ep in range(epochs):
            tag = 'rt21t%de%d' % (t, ep)
            reps = []
            for k in REQUIRED:
                if rng.random() < 0.85:
                    reps += R.RT16.honest(rng, k, truth[k], rng.randint(3, 4), tag)
            if rng.random() < 0.5:
                reps += R.RT16.honest(rng, 'x86_64', truth['x86_64'], rng.randint(3, 4), tag)
            if rng.random() < 0.3:
                st['injected_epochs'] += 1
                k = rng.choice(REQUIRED)
                w = rng.randint(WIN_LO - 3000, (6 * X1_RAW) // 5 + 3000)
                for j, v in enumerate((w + 4000, w, w - 4000)):
                    fv = {r: R.F10_FIRST[r] for r in ENABLED}
                    fv['OV-Ip'] = v
                    reps.append({'cpu_class': k, 'submitter': '%s-inj-%s-%d' % (k, tag, j), 'ref': {r: R.F10_REF[r] for r in ENABLED}, 'first': fv})
            mode = rng.choice(['none', 'block', 'raise'])
            allr = reps + (R.RT16.fake_reports(mode) if mode != 'none' else [])
            c = GC.z2_gate(sc, allr)
            e = GE.z2_gate(se, allr)
            e0 = GE.z2_gate(se, reps)
            if (e['ref'], e['first'], e['veto_clears'], e['mem']) != (e0['ref'], e0['first'], e0['veto_clears'], e0['mem']):
                st['z2df_fake_influenced'] += 1
            if strand(worst(c)):
                st['z2dc_block_epochs'] += 1
                st['z2dc_block_with_clear'] += int(c['veto_clears'])
            bad = []
            if strand(worst(e)):
                bad.append(['envelope_block', worst(e)])
            if e['first']['OV-Ip'] > CAP_E:
                bad.append(['cap', e['first']['OV-Ip']])
            for r, f in all_entries:
                if e[f][r] < se[f][r]:
                    bad.append(['lowered', f, r])
            if e['veto_clears']:
                for (k, f, r), v in e['mem'].items():
                    if 5 * v > 6 * e[f][r]:
                        bad.append(['unsafe_clear', k, f, r])
            if any(key[0] not in ALLOWED for key in e['mem']):
                bad.append(['class', 'mem'])
            if bad:
                st['z2df_violations'] += len(bad)
                if len(st['z2df_violation_samples']) < 5:
                    st['z2df_violation_samples'].append([t, ep, bad[:3]])
            if any(c[f][r] != e[f][r] for r, f in all_entries if (r, f) != ('OV-Ip', 'first')):
                st['table_mismatch_non_ovip_first'] += 1
            if e['first']['OV-Ip'] != min(c['first']['OV-Ip'], CAP_E):
                st['ovip_first_not_min_cap'] += 1
            st['memory_mismatch'] += int(c['mem'] != e['mem'])
            if c['veto_clears'] != e['veto_clears']:
                if e['veto_clears']:
                    st['z2df_clears_z2dc_not'] += 1
                if any(c['classes'][k]['entries']['OV-Ip/first'] != e['classes'][k]['entries']['OV-Ip/first'] for k in ALLOWED):
                    st['veto_diff_explained'] += 1
                else:
                    st['veto_diff_unexplained'] += 1
            st['z2df_clear_epochs'] += int(e['veto_clears'])
            sc, se = nxt(c), nxt(e)
    check('fuzz_z2dc_fee_change_block_reproduces', st['z2dc_block_epochs'] > 0 and st['z2dc_block_with_clear'] > 0,
          [st['z2dc_block_epochs'], st['z2dc_block_with_clear']])
    check('fuzz_z2df_zero_violations', st['z2df_violations'] == 0, st['z2df_violation_samples'])
    check('fuzz_z2df_inert_to_self_named_class', st['z2df_fake_influenced'] == 0, st['z2df_fake_influenced'])
    check('fuzz_tables_equal_except_ovip_first_cap', st['table_mismatch_non_ovip_first'] == 0 and st['ovip_first_not_min_cap'] == 0,
          [st['table_mismatch_non_ovip_first'], st['ovip_first_not_min_cap']])
    check('fuzz_memory_equal', st['memory_mismatch'] == 0, st['memory_mismatch'])
    check('fuzz_veto_diffs_only_ovip_first_z2df_stricter', st['veto_diff_unexplained'] == 0 and st['z2df_clears_z2dc_not'] == 0,
          [st['veto_diff_unexplained'], st['z2df_clears_z2dc_not']])
    check('fuzz_live', st['z2df_clear_epochs'] > 0 and st['injected_epochs'] > 0, [st['z2df_clear_epochs'], st['injected_epochs']])
    return st


def z3_lemmas():
    out = {}
    d, p, q, o, f, a = z3.Ints('d p q o f a')
    cb = 33 + 32 * d
    ovz = R.RT17.NONCB_WU + z3.If(cb < 253, 1, 3) + cb + 4 * o + f
    dr = z3.And(d >= 0, d <= MAX_DEPTH)
    orng = z3.And(o >= 0, o <= OUT_MAX)
    frng = z3.And(f >= 0, f <= FEE_MAX)

    def run(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    out['z2df_any_envelope_shape_exceeds'] = run(dr, orng, frng, p >= 1, p <= CAP_E, p + ovz > STD_TX_WU)
    out['ctrl_z2df_plus1_full_envelope_exceeds'] = run(d == MAX_DEPTH, o == OUT_MAX, f == FEE_MAX, p == CAP_E + 1, p + ovz > STD_TX_WU)
    out['z2dc_wpkh_fee_change_depth119_exceeds'] = run(d == 119, o == OUT_P2TR, f == FEE_P2WPKH, p == CAP_C, p + ovz > STD_TX_WU)
    out['z2dc_wpkh_fee_change_depth120_exceeds'] = run(d == 120, o == OUT_P2TR, f == FEE_P2WPKH, p == CAP_C, p + ovz > STD_TX_WU)
    out['z2dc_raise_only_relays_depth120_later'] = run(d == 120, o == OUT_P2TR, f == FEE_P2WPKH, p == CAP_C, q >= p, q + ovz <= STD_TX_WU)
    out['outside_p2pkh_fee_exceeds_at_z2df'] = run(d == MAX_DEPTH, o == OUT_MAX, f == OUTSIDE_FEE['p2pkh'], p == CAP_E, p + ovz > STD_TX_WU)
    win = z3.And(5 * a > 6 * CAP_E, 5 * a <= 6 * CAP_C)
    out['window_nonempty'] = run(win)
    out['window_below_lo'] = run(win, a < WIN_LO)
    out['window_above_hi'] = run(win, a > WIN_HI)
    out['version'] = z3.get_version_string()
    check('z3_z2df_no_envelope_shape_exceeds_any_depth', out['z2df_any_envelope_shape_exceeds'] == 'unsat')
    check('z3_z2df_tight', out['ctrl_z2df_plus1_full_envelope_exceeds'] == 'sat')
    check('z3_z2dc_fee_change_safe_depth119', out['z2dc_wpkh_fee_change_depth119_exceeds'] == 'unsat')
    check('z3_z2dc_fee_change_blocked_depth120', out['z2dc_wpkh_fee_change_depth120_exceeds'] == 'sat')
    check('z3_z2dc_block_irreversible_under_raise_only', out['z2dc_raise_only_relays_depth120_later'] == 'unsat')
    check('z3_outside_p2pkh_fee_documented', out['outside_p2pkh_fee_exceeds_at_z2df'] == 'sat')
    check('z3_window_exact_474011_474337', out['window_nonempty'] == 'sat' and out['window_below_lo'] == 'unsat' and out['window_above_hi'] == 'unsat'
          and WIN_LO == 474011 and WIN_HI == 474337, [WIN_LO, WIN_HI])
    return out


def record():
    rec = {'parent': 'RT-Q3D.20 Z2D-C (Z2 z2_gate verbatim)', 'std_charge_max': CAP_E, 't_max_depth128_wu': T_MAX,
           'change_output_wu': CHANGE_WU, 'fee_input_wu': FEE_MAX,
           'lifetime_ceiling_first': XE.L_FIRST, 'lifetime_ceiling_ref': XE.L_REF,
           'relay_envelope': 'one PQ input; <=1 native segwit single-key fee input (P2WPKH<=272, P2TR keypath<=231 WU); payment <=43 B; change <=43 B; BIP-341 depth 0..128',
           'terminal': 'last shape-based cap objection by Red-Team on R6.5'}
    sha = hashlib.sha256(json.dumps(rec, sort_keys=True, separators=(',', ':')).encode()).hexdigest()[:16]
    return {'z2df_record': rec, 'z2df_record_sha16': sha}


def main():
    rep = {'gate': 'RT-Q3D.21', 'target': 'SIT-BIP-0002 R6.5-Z2D-C (RT-Q3D.20) via Z2 z2_gate unmodified',
           'constants': {'S_D': S_D, 'CAP_C': CAP_C, 'CAP_E': CAP_E, 'T_MAX': T_MAX, 'CHANGE_WU': CHANGE_WU, 'FEE_MAX': FEE_MAX,
                         'WIN_LO': WIN_LO, 'WIN_HI': WIN_HI}}
    try:
        ok = check('modules_loaded', setup())
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    if ok:
        try:
            rep['serialization'] = serialization()
            rep['model'] = model()
            rep['h1_fee_input_block'] = h1()
            rep['window'] = window()
            rep['fuzz'] = fuzz()
            rep['z3'] = z3_lemmas()
            rep['freeze'] = record()
        except Exception as ex:
            check('run_completed', False, repr(ex))
    failures = [c for c in CHECKS if not c['ok']]
    token = 'RTQ3D21_Z2DC_FEE_INPUT_BLOCK_Z2DF_TERMINAL' if not failures else 'RTQ3D21_FAIL'
    rep.update({
        'z2df_rule': 'Z2D-C unchanged (Z2 stateful gate, per-class memory, Z2.4 veto rule) except the OV-Ip first-spend lifetime ceiling is 400000 - T_MAX(depth 128) - 4*43 - 272 = 395009 WU, so a payment with one change output and one native segwit fee input relays at every BIP-341 depth.',
        'veto_effect': 'Veto stands. Z2D-C closes RT-Q3D.20 for self-funded payments (credited). Blocker: at 395,281 WU an OV-Ip leaf that needs one P2WPKH fee input plus P2TR change is nonstandard at depths 120-128, permanently once raised. Architect adopts Z2D-F (395,009 WU; everything else verbatim). Red-Team pre-commits that this envelope is terminal: no further shape-based cap objection on R6.5. Still open: real T-412 / T-R65-F9-XCPU reports for the 7 enabled rows.',
        'scope': 'Deterministic; no timing. Runs unmodified Z2 z2_gate (X1-D, X1-C, X1-F instances) via RT-Q3D.20 setup, RT-Q3D.17 overhead, RT-Q3D.16 honest/fake_reports and A2 baseline/trio. Fee-input and change weights from self-built BIP-144 serialization, change cross-checked against T2421 Core. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS), 'failures': failures,
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    h = rep.get('h1_fee_input_block', {})
    print('%s: RT-Q3D.21 | %s | z2dc_cap=%d wpkh_fee_change_blocked=120..128 epochs=%s/%d | Z2D-F=%d z2df_blocked=%s | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, CAP_C, h.get('z2dc_blocked_epochs'), EPOCHS, CAP_E, h.get('z2df_blocked_epochs'),
        rep['checks_passed'], rep['checks_total']))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
