#!/usr/bin/env python3
'''RT-Q3D.17: X1P's 399,000 WU OV-Ip first-spend ceiling strands deep-leaf outputs.

RT-Q3D.15's T_MIN (449 WU) prices only a depth-0 control block (33 B). BIP-341 allows a
control block of 33 + 32*d bytes for d <= 128, and a leaf's depth is fixed when the output
is funded. Under F10 (OV-Ip first 321,441 WU) every depth 0..128 relays under the
400,000 WU standard limit. An automatic X1 raise to X1P's lifetime ceiling (399,000) makes
every OV-Ip leaf at depth >= 18 nonstandard with no action by its owner; RT-Q3D.15 / A2-H's
own 399,551 ceiling strands every depth >= 1. A miner can still include such a spend, so
this is not confiscation, but it is a silent footgun (ethos rule 0).

Fix X1-D: lifetime ceiling = max(F10, min(ceil(1.25*F10), 400,000 - T_MAX)) where
T_MAX = non-charged weight of the smallest 1-in-1-out spend at depth 128 = 4,547 WU,
so S_D = 395,453. Only OV-Ip's first-spend ceiling changes. X1-D is X1P's x1p_intake
unmodified with that one constant replaced.
Deterministic; no timing; 0 consensus bytes; no F10 price changed.
'''
import importlib.util, json, random, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
X1_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py'
X1P_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_x1p_alias_deferred_freeze.py'
RT15_PATH = HERE / 'rt_q3d15_a1_x1_alias_relay_gate.py'
STD_TX_WU = 400000
BLOCK_WU = 4000000
MAX_DEPTH = 128
# RT-Q3D.15 T_MIN without its control-block item: 94 stripped bytes x4, marker+flag,
# witness stack count, leaf-script item 1+35.
NONCB_WU = 376 + 2 + 1 + 36
CHECKS = []


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def cb_len(d):
    return 33 + 32 * d


def cs_len(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def overhead(d):
    n = cb_len(d)
    return NONCB_WU + cs_len(n) + n


T_MAX = overhead(MAX_DEPTH)
S_D = STD_TX_WU - T_MAX


def stranded(price):
    return [d for d in range(MAX_DEPTH + 1) if price + overhead(d) > STD_TX_WU]


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def z3_lemmas():
    out = {}
    d = z3.Int('d')
    p = z3.Int('p')
    cb = 33 + 32 * d
    ov = NONCB_WU + z3.If(cb < 253, 1, 3) + cb

    def run(*cs):
        s = z3.Solver()
        s.add(d >= 0, d <= MAX_DEPTH, *cs)
        return str(s.check())
    out['x1p_depth_le17_stranded'] = run(d <= 17, 399000 + ov > STD_TX_WU)
    out['x1p_depth18_stranded'] = run(d == 18, 399000 + ov > STD_TX_WU)
    out['rt15_s_cap_depth1_stranded'] = run(d == 1, 399551 + ov > STD_TX_WU)
    out['f10_any_depth_stranded'] = run(321441 + ov > STD_TX_WU)
    out['x1d_any_depth_stranded'] = run(S_D + ov > STD_TX_WU)
    out['ctrl_x1d_plus1_depth128_stranded'] = run(d == MAX_DEPTH, S_D + 1 + ov > STD_TX_WU)
    out['any_price_le_s_d_strands'] = run(p >= 1, p <= S_D, p + ov > STD_TX_WU)
    out['version'] = z3.get_version_string()
    return out


def fuzz(XP, XD, RT, trials=200, epochs=25):
    rng = random.Random(2417)
    pool = list(XP.ALLOWED) + ['zz-a', 'ARM64']
    EN = XP.A1_ENABLED
    res = {'trials': trials, 'epochs': epochs, 'x1d_invariant_violations': 0, 'x1d_rt15_invariant_violations': 0,
           'x1d_deep_strand_epochs': 0, 'x1p_deep_strand_epochs': 0, 'x1p_deep_strand_trials': 0,
           'non_ovip_first_mismatches': 0}
    for t in range(trials):
        pr, pf = dict(XP.F10_REF), dict(XP.F10_FIRST)
        dr, df = dict(pr), dict(pf)
        hit = False
        for e in range(epochs):
            reps = []
            for c in rng.sample(pool, rng.randint(1, 3)):
                for k in range(rng.randint(0, 4)):
                    reps.append({'cpu_class': c, 'submitter': 'h-%s-%d-%d' % (c, k, e),
                                 'ref': {r: max(1, int(XP.F10_REF[r] * rng.uniform(0.95, 1.08))) for r in XP.ROWS},
                                 'first': {r: max(1, int(XP.F10_FIRST[r] * rng.uniform(0.95, 1.08))) for r in XP.ROWS}})
                for k in range(rng.randint(0, 4)):
                    reps.append({'cpu_class': c, 'submitter': 's-%s-%d-%d' % (c, k, e),
                                 'ref': {r: max(1, int(dr[r] * rng.uniform(1.0, 3.0))) for r in XP.ROWS},
                                 'first': {r: max(1, int(df[r] * rng.uniform(1.0, 3.0))) for r in XP.ROWS}})
            o = XP.x1p_intake(dict(pr), dict(pf), reps)
            q = XD.x1p_intake(dict(dr), dict(df), reps)
            res['x1d_invariant_violations'] += len(XD.own_invariants(dr, df, q['ref'], q['first']))
            res['x1d_rt15_invariant_violations'] += len(RT.invariants_ok(dr, df, q['ref'], q['first']))
            if any(max(q['ref'][r], q['first'][r]) + T_MAX > STD_TX_WU for r in EN):
                res['x1d_deep_strand_epochs'] += 1
            if any(max(o['ref'][r], o['first'][r]) + T_MAX > STD_TX_WU for r in EN):
                res['x1p_deep_strand_epochs'] += 1
                hit = True
            for r in XP.ROWS:
                if o['ref'][r] != q['ref'][r] or (r != 'OV-Ip' and o['first'][r] != q['first'][r]):
                    res['non_ovip_first_mismatches'] += 1
            pr, pf, dr, df = o['ref'], o['first'], q['ref'], q['first']
        res['x1p_deep_strand_trials'] += int(hit)
    return res


def run(rep, X1, RT, XP, XD):
    EN = XP.A1_ENABLED
    F1 = XP.F10_FIRST
    check('literals_match_rt15', XP.F10_FIRST == RT.F10_FIRST and XP.F10_REF == RT.F10_REF and list(EN) == list(RT.EXP_ENABLED))
    check('rt15_t_min_is_depth0_overhead', RT.T_MIN_WU == overhead(0) == 449, [RT.T_MIN_WU, overhead(0)])
    check('constants', XP.STD_CHARGE_MAX == 399000 and RT.S_CAP == 399551 and T_MAX == 4547 and S_D == 395453,
          [XP.STD_CHARGE_MAX, RT.S_CAP, T_MAX, S_D])
    worst_f10 = max(max(XP.F10_REF[r], F1[r]) for r in EN)
    check('f10_all_depths_relay', stranded(worst_f10) == [], {'ovip_first_depth128_wu': F1['OV-Ip'] + T_MAX})

    a = RT.attack(XP.x1p_intake, 'riscv64', 60)
    pxp = a['final_first']['OV-Ip']
    sx = stranded(pxp)
    check('x1p_attack_reaches_399000', pxp == 399000 == XP.L_FIRST['OV-Ip'], pxp)
    check('x1p_strands_depth_18_to_128', sx == list(range(18, MAX_DEPTH + 1)), [sx[:1], len(sx)])
    check('x1p_depth17_still_relays', pxp + overhead(17) <= STD_TX_WU, pxp + overhead(17))
    srt = stranded(RT.S_CAP)
    check('rt15_a2h_s_cap_strands_depth_1_to_128', srt == list(range(1, MAX_DEPTH + 1)), [srt[:1], len(srt)])
    rep['x1p'] = {'ovip_first_after_60_epochs': pxp, 'min_stranded_depth': sx[0] if sx else None,
                  'stranded_depths': len(sx), 'depth17_spend_wu': pxp + overhead(17), 'depth18_spend_wu': pxp + overhead(18),
                  'depth128_spend_wu': pxp + T_MAX, 'x1_escalations': a['esc_x1'], 'lifetime_escalations': a['esc_life']}
    rep['rt15_a2h_s_cap'] = {'cap': RT.S_CAP, 'min_stranded_depth': srt[0] if srt else None, 'stranded_depths': len(srt),
                             'depth1_spend_wu': RT.S_CAP + overhead(1)}

    d = RT.attack(XD.x1p_intake, 'riscv64', 60)
    pxd = d['final_first']['OV-Ip']
    check('x1d_attack_saturates_at_s_d', pxd == S_D == XD.L_FIRST['OV-Ip'], pxd)
    worst_d = max(max(d['final_ref'][r], d['final_first'][r]) for r in EN)
    check('x1d_no_depth_stranded_after_attack', stranded(worst_d) == [], worst_d + T_MAX)
    check('x1d_escalates_at_ceiling', d['esc_life'] > 0, d['esc_life'])
    diff = {}
    for f, lp, ld in (('ref', XP.L_REF, XD.L_REF), ('first', XP.L_FIRST, XD.L_FIRST)):
        for r in EN:
            if lp[r] != ld[r]:
                diff[f + ':' + r] = [lp[r], ld[r]]
    check('x1d_only_ovip_first_ceiling_differs', diff == {'first:OV-Ip': [399000, S_D]}, diff)
    bstar = (4 * S_D) // 5
    check('x1d_bstar', XD.ceil125(bstar) <= S_D < XD.ceil125(bstar + 1), bstar)
    affected = [f + ':' + r for f, base in (('ref', XP.F10_REF), ('first', F1)) for r in EN if base[r] > bstar]
    check('x1d_clamp_binds_only_ovip_first', affected == ['first:OV-Ip'], affected)
    per_block = {'f10': BLOCK_WU // F1['OV-Ip'], 'x1p_worst': BLOCK_WU // 399000, 'x1d_worst': BLOCK_WU // S_D}
    check('x1d_first_spends_per_block_unchanged', per_block['x1d_worst'] == per_block['x1p_worst'] == 10, per_block)
    reach = {r: round(6 * XD.L_FIRST[r] / (5 * F1[r]), 4) for r in EN}
    check('x1d_ovip_reach_over_1p25', reach['OV-Ip'] > 1.25, reach['OV-Ip'])
    rep['x1d'] = {'rule': 'X1P with STD_CHARGE_MAX = 400000 - T_MAX(depth 128) = %d; every other X1P clause unchanged' % S_D,
                  'ovip_first_ceiling': S_D, 'headroom_over_f10': round(S_D / F1['OV-Ip'] - 1, 4), 'bstar': bstar,
                  'first_spends_per_block': per_block, 'a2_reach_first': reach,
                  'ceilings_first': {r: XD.L_FIRST[r] for r in EN}, 'ceilings_ref': {r: XD.L_REF[r] for r in EN}}

    zz = z3_lemmas()
    rep['z3'] = zz
    check('z3_x1p_depth_le17_safe', zz['x1p_depth_le17_stranded'] == 'unsat')
    check('z3_x1p_depth18_stranded', zz['x1p_depth18_stranded'] == 'sat')
    check('z3_rt15_depth1_stranded', zz['rt15_s_cap_depth1_stranded'] == 'sat')
    check('z3_f10_no_strand', zz['f10_any_depth_stranded'] == 'unsat')
    check('z3_x1d_no_strand', zz['x1d_any_depth_stranded'] == 'unsat')
    check('z3_x1d_tight', zz['ctrl_x1d_plus1_depth128_stranded'] == 'sat')
    check('z3_any_price_le_s_d_safe', zz['any_price_le_s_d_strands'] == 'unsat')

    fz = fuzz(XP, XD, RT)
    rep['fuzz'] = fz
    check('fuzz_x1d_zero_violations', fz['x1d_invariant_violations'] == 0 and fz['x1d_rt15_invariant_violations'] == 0, fz)
    check('fuzz_x1d_zero_deep_strands', fz['x1d_deep_strand_epochs'] == 0, fz['x1d_deep_strand_epochs'])
    check('fuzz_x1p_deep_strands_reproduce', fz['x1p_deep_strand_trials'] > 0, fz['x1p_deep_strand_trials'])
    check('fuzz_only_ovip_first_differs', fz['non_ovip_first_mismatches'] == 0, fz['non_ovip_first_mismatches'])


def main():
    rep = {'gate': 'RT-Q3D.17',
           'targets': 'SIT-BIP-0002 R6.5-X1P (T2404) x1p_intake unmodified; RT-Q3D.15 X1-H prime S_CAP 399,551 (reused by RT-Q3D.16 A2-H)',
           'constants': {'NONCB_WU': NONCB_WU, 'T_MIN_depth0_WU': overhead(0), 'T_MAX_depth128_WU': T_MAX,
                         'S_D_WU': S_D, 'STD_TX_WU': STD_TX_WU, 'MAX_DEPTH': MAX_DEPTH}}
    try:
        X1 = load(X1_PATH, 'x1_rt17')
        RT = load(RT15_PATH, 'rt15_rt17')
        RT.X1 = X1
        XP = load(X1P_PATH, 'x1p_rt17')
        XP.X1 = X1
        XP.RT = RT
        XD = load(X1P_PATH, 'x1d_rt17')
        XD.X1 = X1
        XD.RT = RT
        XD.STD_CHARGE_MAX = S_D
        XD.L_REF = {r: XD.life(XD.F10_REF[r]) for r in XD.A1_ENABLED}
        XD.L_FIRST = {r: XD.life(XD.F10_FIRST[r]) for r in XD.A1_ENABLED}
        ok = check('modules_loaded', hasattr(X1, 'intake') and hasattr(XP, 'x1p_intake') and hasattr(RT, 'attack'))
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    if ok:
        try:
            run(rep, X1, RT, XP, XD)
        except Exception as ex:
            check('run_completed', False, repr(ex))
    failures = [c for c in CHECKS if not c['ok']]
    token = 'RTQ3D17_X1P_STRANDS_DEPTH18_X1D_BOUNDED' if not failures else 'RTQ3D17_FAIL'
    rep.update({
        'veto_effect': 'Veto stands. New blocker: X1P (and RT-Q3D.15/A2-H) lifetime ceiling must be 400000 - T_MAX(depth 128) = 395,453 WU (X1-D) so no funded OV-Ip leaf at any BIP-341 depth becomes nonstandard by automatic intake. Still open: Architect adoption of A2-H using the X1-D cap, and real T-412 / T-R65-F9-XCPU reports for the 7 enabled rows.',
        'scope': 'Deterministic; no timing. Runs unmodified X1 intake(), X1P x1p_intake() and RT-Q3D.15 attack()/invariants_ok(). Overhead model: RT-Q3D.15 T_MIN with control block 33+32d and CompactSize prefix; destination is one P2TR output. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS), 'failures': failures,
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    print('%s: RT-Q3D.17 | %s | x1p_min_stranded_depth=%s S_D=%d T_MAX=%d | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, rep.get('x1p', {}).get('min_stranded_depth'), S_D, T_MAX,
        rep['checks_passed'], rep['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
