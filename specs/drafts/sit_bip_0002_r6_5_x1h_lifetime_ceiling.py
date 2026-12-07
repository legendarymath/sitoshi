#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-X1H: lifetime ceiling for cross-CPU report intake, plus a standardness clamp.

RT-Q3D.14 (T2392) showed X1 (T2377) lets 3 accounts under a self-named cpu_class raise every
R6.5 row 1.25x per epoch with no escalation, compounding until q31-SHAKE first spends exceed
4,000,000 WU after 21 epochs. X1H adopts Red-Team's X1-H counter-rule unchanged:
  X1H.1 cpu_class must be exactly one of arm64, apple_m, riscv64, x86_64.
  X1H.2 every row is capped for life at ceil(1.25 x F10 price), measured from the frozen F10
        table (sha16 c7357f17e5963429), never from the current table.
  X1H.3 any raise that reaches the ceiling escalates to Red-Team; anything past it needs a
        new frozen table deployed by soft fork.
and adds one rule the Red-Team version misses:
  X1H.4 automatic intake never lifts a charge that starts at or below 399,000 WU
        (MAX_STANDARD_TX_WEIGHT 400,000 minus a 1,000 WU reserve for the rest of a 1-in/1-out
        spend) above 399,000 WU. Under plain X1-H, OV-Ip's 321,441 WU first spend may rise to
        401,802 WU and stop relaying as a standard transaction.
X1's intake() runs unmodified underneath. 0 consensus bytes. No F10 price changes.
'''
import ast, importlib.util, json, random, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
X1_PATH = HERE / 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py'
F10_PATH = HERE / 'sit_bip_0002_r6_5_f10_rtq3d11_headroom_seal.py'
RT14_PATH = ROOT / 'implementation' / 'redteam' / 'rt_q3d14_x1_sybil_ratchet_gate.py'
F10_SHA16 = 'c7357f17e5963429'
F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
A1_ENABLED = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'QRUOV-1q127L3-aes', 'MAYO-3', 'QRUOV-1q31L3-aes']
ALLOWED = ('arm64', 'apple_m', 'riscv64', 'x86_64')
BLOCK_WU = 4000000
STD_TX_WU = 400000
TX_RESERVE_WU = 1000
STD_CHARGE_MAX = STD_TX_WU - TX_RESERVE_WU
SHAKE = 'QRUOV-1q31L3-shake'
CHECKS = []
X1 = None
RT = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def ceil125(b):
    return (5 * b + 3) // 4


def life_ceiling(b0):
    return max(b0, min(ceil125(b0), STD_CHARGE_MAX))


L_REF = {r: life_ceiling(v) for r, v in F10_REF.items()}
L_FIRST = {r: life_ceiling(v) for r, v in F10_FIRST.items()}


def min_spend_stripped_bytes():
    # version | 1 input: outpoint, empty scriptSig, sequence | 1 P2TR output | locktime
    parts = [
        (2).to_bytes(4, 'little'), bytes([1]), bytes(32), (0).to_bytes(4, 'little'), bytes([0]),
        (0xfffffffd).to_bytes(4, 'little'), bytes([1]), (1000).to_bytes(8, 'little'),
        bytes([34, 0x51, 0x20]) + bytes(32), (0).to_bytes(4, 'little'),
    ]
    return len(b''.join(parts))


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def replay_f10():
    info = {}
    if not check('f10_source_present', F10_PATH.exists(), str(F10_PATH)):
        return info
    p = subprocess.run([sys.executable, str(F10_PATH)], capture_output=True, text=True,
                       timeout=300, cwd=str(ROOT))
    out = p.stdout
    info['returncode'] = p.returncode
    check('f10_exit_0', p.returncode == 0, p.returncode)
    check('f10_sha16_printed', F10_SHA16 in out)
    ref = first = None
    for line in out.splitlines():
        if line.startswith('F10_REF = '):
            ref = ast.literal_eval(line[len('F10_REF = '):])
        elif line.startswith('F10_FIRST = '):
            first = ast.literal_eval(line[len('F10_FIRST = '):])
    check('f10_ref_literals_equal', ref == F10_REF)
    check('f10_first_literals_equal', first == F10_FIRST)
    return info


def replay_rt14():
    info = {}
    if not check('rt14_source_present', RT14_PATH.exists(), str(RT14_PATH)):
        return info
    p = subprocess.run([sys.executable, str(RT14_PATH)], capture_output=True, text=True,
                       timeout=600, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS:') or l.startswith('FAIL:')]
    info['returncode'] = p.returncode
    info['status_line'] = lines[-1] if lines else None
    check('rt14_exit_0', p.returncode == 0, p.returncode)
    check('rt14_attack_reproduced_on_x1', 'RTQ3D14_X1_SYBIL_RATCHET_CONFIRMED_X1H_BOUNDED' in p.stdout
          and 'to_block=21' in p.stdout, info['status_line'])
    return info


def x1h_intake(cur_ref, cur_first, reports):
    kept = [r for r in reports if isinstance(r.get('cpu_class'), str) and r['cpu_class'] in ALLOWED]
    o = X1.intake(cur_ref, cur_first, kept)
    esc = {}
    for field, lim, cur in (('ref', L_REF, cur_ref), ('first', L_FIRST, cur_first)):
        for row in lim:
            p = o[field][row]
            if p >= lim[row] and p > cur[row]:
                esc.setdefault(row, []).append({'field': field, 'proposed': p, 'ceiling': lim[row]})
            o[field][row] = max(cur[row], min(p, lim[row]))
    for row in o['first']:
        o['first'][row] = max(o['first'][row], o['ref'][row])
    o['escalated_lifetime'] = esc
    o['rejected_class'] = len(reports) - len(kept)
    return o


def sybils(cls, cr, cf, n=3, mult=None, tag='s'):
    rows = list(cr)
    if mult is None:
        f = X1.cap_of
    else:
        f = lambda v: int(v * mult) + 1
    reps = []
    for i in range(n):
        ref = {r: f(cr[r]) for r in rows}
        first = {r: f(cf[r]) for r in rows}
        ref[rows[i % len(rows)]] -= 1
        reps.append({'cpu_class': cls, 'submitter': '%s-%s-%d' % (tag, cls, i), 'ref': ref, 'first': first})
    return reps


def n_esc(o):
    return sum(len(v) for v in o.get('escalated_lifetime', {}).values())


def run_attack(fn, cls, epochs):
    ref, first = dict(F10_REF), dict(F10_FIRST)
    esc = 0
    over_std, over_block = set(), set()
    for e in range(1, epochs + 1):
        o = fn(ref, first, sybils(cls, ref, first, tag='e%d' % e))
        esc += n_esc(o)
        ref, first = o['ref'], o['first']
        for r in ref:
            w = max(ref[r], first[r])
            if w > STD_TX_WU:
                over_std.add(r)
            if w > BLOCK_WU:
                over_block.add(r)
    return {'ref': ref, 'first': first, 'esc': esc, 'over_std': sorted(over_std), 'over_block': sorted(over_block)}


def scenarios():
    res = {}
    o = x1h_intake(F10_REF, F10_FIRST, sybils('zz-sybil', F10_REF, F10_FIRST))
    check('s1_invented_class_rejected', o['ref'] == F10_REF and o['first'] == F10_FIRST and o['rejected_class'] == 3)
    reps = sybils('ARM64', F10_REF, F10_FIRST, tag='u') + sybils('arm64 ', F10_REF, F10_FIRST, tag='w') + sybils('', F10_REF, F10_FIRST, tag='z')
    o = x1h_intake(F10_REF, F10_FIRST, reps)
    check('s2_near_miss_class_names_rejected', o['ref'] == F10_REF and o['first'] == F10_FIRST and o['rejected_class'] == 9)
    o = x1h_intake(F10_REF, F10_FIRST, sybils('riscv64', F10_REF, F10_FIRST))
    check('s3_at_cap_reports_now_escalate_all_24', n_esc(o) == 24, n_esc(o))
    check('s3_at_cap_lands_on_lifetime_ceiling', o['ref'] == L_REF and o['first'] == L_FIRST)
    check('s3_ovip_first_clamped_to_standard', o['first']['OV-Ip'] == STD_CHARGE_MAX, o['first']['OV-Ip'])
    res['one_epoch_at_cap'] = {'ovip_first': o['first']['OV-Ip'], 'shake_first': o['first'][SHAKE], 'escalations': n_esc(o)}
    ort = RT.x1h_intake(F10_REF, F10_FIRST, sybils('riscv64', F10_REF, F10_FIRST))
    check('c1_rt_x1h_puts_ovip_first_over_standard', ort['first']['OV-Ip'] == 401802 and ort['first']['OV-Ip'] > STD_TX_WU, ort['first']['OV-Ip'])
    res['rt_x1h_one_epoch_ovip_first'] = ort['first']['OV-Ip']
    ah = run_attack(x1h_intake, 'riscv64', 60)
    pre_over = sorted(r for r in F10_FIRST if F10_FIRST[r] > STD_TX_WU)
    check('s4_60_epoch_attack_saturates_at_ceiling', ah['ref'] == L_REF and ah['first'] == L_FIRST)
    check('s4_no_row_over_block', ah['over_block'] == [], ah['over_block'])
    check('s4_only_rows_already_nonstandard_at_f10_exceed_400k', ah['over_std'] == pre_over, [ah['over_std'], pre_over])
    check('s4_ceiling_hits_escalated', ah['esc'] > 0, ah['esc'])
    res['x1h_60_epoch_attack'] = {'over_std': ah['over_std'], 'over_block': ah['over_block'], 'escalations': ah['esc']}
    ax = run_attack(X1.intake, 'riscv64', 25)
    check('c2_ctrl_plain_x1_shake_over_block_in_25_epochs', SHAKE in ax['over_block'], ax['over_block'])
    check('c3_ctrl_plain_x1_ovip_nonstandard', 'OV-Ip' in ax['over_std'])
    res['x1_25_epoch_control'] = {'over_std': ax['over_std'], 'over_block': ax['over_block']}
    cr, cf = dict(F10_REF), dict(F10_FIRST)
    first_esc, e1, peak_ok = {}, None, True
    for e in range(1, 13):
        o = x1h_intake(cr, cf, sybils('arm64', cr, cf, mult=1.05, tag='c%d' % e))
        if e == 1:
            e1 = sorted(r for r in o['escalated_lifetime'] if r in A1_ENABLED)
        for r in o['escalated_lifetime']:
            first_esc.setdefault(r, e)
        cr, cf = o['ref'], o['first']
        peak_ok = peak_ok and all(cr[r] <= L_REF[r] and cf[r] <= L_FIRST[r] for r in cr)
    creep = {r: first_esc.get(r) for r in A1_ENABLED}
    check('s5_creep_5pct_no_epoch1_escalation_on_enabled_rows', e1 == [], e1)
    check('s5_creep_escalates_every_enabled_row_by_epoch_10', all(v is not None and v <= 10 for v in creep.values()), creep)
    check('s5_creep_never_passes_ceiling', peak_ok and all(cf[r] == L_FIRST[r] for r in A1_ENABLED))
    res['creep_first_escalation_epoch'] = creep
    hon = []
    for i, v in enumerate((1145, 1146, 1150)):
        rf = dict(F10_REF)
        rf['MAYO-2'] = v
        hon.append({'cpu_class': 'arm64', 'submitter': 'h%d' % i, 'ref': rf, 'first': dict(F10_FIRST)})
    o = x1h_intake(F10_REF, F10_FIRST, hon)
    check('s6_honest_10pct_quorum_admitted_without_escalation', o['ref']['MAYO-2'] == 1146 and not o['escalated_lifetime'], o['ref']['MAYO-2'])
    half = [{'cpu_class': 'x86_64', 'submitter': 'l%d' % i, 'ref': {r: v // 2 for r, v in F10_REF.items()},
             'first': {r: v // 2 + i for r, v in F10_FIRST.items()}} for i in range(3)]
    o = x1h_intake(F10_REF, F10_FIRST, half)
    check('s7_lower_reports_never_drop_prices', o['ref'] == F10_REF and o['first'] == F10_FIRST)
    return res


def fuzz(trials=200, epochs=25):
    rng = random.Random(2398)
    pool = list(ALLOWED) + ['zz-a', 'ARM64']
    viol = above_rt = 0
    rt_nonstd_trials = esc_trials = raised_trials = 0
    for t in range(trials):
        cr, cf = dict(F10_REF), dict(F10_FIRST)
        rt_nonstd = esc = raised = False
        for e in range(epochs):
            reps = []
            for c in rng.sample(pool, rng.randint(1, 3)):
                for k in range(rng.randint(0, 4)):
                    reps.append({'cpu_class': c, 'submitter': 'h-%s-%d-%d' % (c, k, e),
                                 'ref': {r: max(1, int(F10_REF[r] * rng.uniform(0.95, 1.08))) for r in F10_REF},
                                 'first': {r: max(1, int(F10_FIRST[r] * rng.uniform(0.95, 1.08))) for r in F10_FIRST}})
                for k in range(rng.randint(0, 4)):
                    reps.append({'cpu_class': c, 'submitter': 's-%s-%d-%d' % (c, k, e),
                                 'ref': {r: max(1, int(cr[r] * rng.uniform(1.0, 3.0))) for r in F10_REF},
                                 'first': {r: max(1, int(cf[r] * rng.uniform(1.0, 3.0))) for r in F10_FIRST}})
            o = x1h_intake(cr, cf, reps)
            ort = RT.x1h_intake(cr, cf, reps)
            for r in F10_REF:
                if not (cr[r] <= o['ref'][r] <= L_REF[r]):
                    viol += 1
                if not (cf[r] <= o['first'][r] <= L_FIRST[r] and o['first'][r] >= o['ref'][r]):
                    viol += 1
                if o['ref'][r] > ort['ref'][r] or o['first'][r] > ort['first'][r]:
                    above_rt += 1
                if r in A1_ENABLED and max(o['ref'][r], o['first'][r]) > STD_CHARGE_MAX:
                    viol += 1
                if r in A1_ENABLED and max(ort['ref'][r], ort['first'][r]) > STD_TX_WU:
                    rt_nonstd = True
                if max(o['ref'][r], o['first'][r]) > BLOCK_WU:
                    viol += 1
            esc = esc or bool(o['escalated_lifetime'])
            raised = raised or o['ref'] != cr or o['first'] != cf
            cr, cf = o['ref'], o['first']
        rt_nonstd_trials += rt_nonstd
        esc_trials += esc
        raised_trials += raised
    check('fuzz_x1h_raise_only_within_ceiling_standard_and_block', viol == 0, viol)
    check('fuzz_x1h_never_above_rt_x1h', above_rt == 0, above_rt)
    check('fuzz_exercises_raises_and_escalations', raised_trials > 0 and esc_trials > 0, [raised_trials, esc_trials])
    check('fuzz_rt_x1h_makes_enabled_row_nonstandard_somewhere', rt_nonstd_trials > 0, rt_nonstd_trials)
    return {'trials': trials, 'epochs': epochs, 'violations': viol, 'above_rt_x1h': above_rt,
            'trials_with_raise': raised_trials, 'trials_with_escalation': esc_trials,
            'rt_x1h_trials_with_enabled_row_over_400k': rt_nonstd_trials}


def z3_lemmas():
    out = {}
    S = STD_CHARGE_MAX
    b0, c, p = z3.Ints('b0 c p')
    ce = (5 * b0 + 3) / 4
    m = z3.If(ce < S, ce, S)
    L = z3.If(b0 > m, b0, m)
    new = z3.If(p < L, p, L)
    new2 = z3.If(new > c, new, c)
    base = [b0 >= 1, b0 <= BLOCK_WU, c >= b0, c <= L, p >= c]

    def run(extra):
        s = z3.Solver()
        s.add(*base)
        s.add(*extra)
        return str(s.check())
    out['ceiling_bound_raise_only'] = run([z3.Or(new2 < c, new2 > L, new2 > BLOCK_WU)])
    out['standard_rows_stay_standard'] = run([b0 <= S, L > S])
    out['no_silent_arrival_at_ceiling'] = run([new2 == L, new2 > c, p < L])
    out['a2_reach_ge_1p5_when_unclamped'] = run([ce <= S, 4 * L < 5 * b0])
    out['ctrl_rt_x1h_can_exceed_standard'] = run([b0 <= S, ce > STD_TX_WU])
    check('z3_ceiling_bound_raise_only', out['ceiling_bound_raise_only'] == 'unsat')
    check('z3_standard_rows_stay_standard', out['standard_rows_stay_standard'] == 'unsat')
    check('z3_no_silent_arrival_at_ceiling', out['no_silent_arrival_at_ceiling'] == 'unsat')
    check('z3_a2_reach_ge_1p5_when_unclamped', out['a2_reach_ge_1p5_when_unclamped'] == 'unsat')
    check('z3_ctrl_rt_x1h_can_exceed_standard', out['ctrl_rt_x1h_can_exceed_standard'] == 'sat')
    out['version'] = z3.get_version_string()
    return out


def main():
    global X1, RT
    report = {'spec': 'SIT-BIP-0002 R6.5-X1H', 'base': 'F10 (sha16 %s); intake = X1 (T2377) unmodified' % F10_SHA16}
    try:
        X1 = load(X1_PATH, 'x1_intake_for_x1h')
        RT = load(RT14_PATH, 'rt_q3d14_for_x1h')
        RT.X1 = X1
        ok = check('modules_loaded', hasattr(X1, 'intake') and hasattr(RT, 'x1h_intake'))
    except Exception as ex:
        ok = check('modules_loaded', False, repr(ex))
    if ok:
        check('x1_cap_equals_ceil125', all(X1.cap_of(v) == ceil125(v) for v in (1, 4, 1041, 41363, 321441, 412262)))
        check('rt14_f10_literals_match', RT.F10_REF == F10_REF and RT.F10_FIRST == F10_FIRST)
        check('rt14_class_list_matches', tuple(RT.ALLOWED) == ALLOWED)
        check('a1_enabled_rows_in_f10', set(A1_ENABLED) <= set(F10_REF) and len(A1_ENABLED) == 7)
        nb = min_spend_stripped_bytes()
        check('reserve_covers_min_spend_stripped_weight', nb == 94 and TX_RESERVE_WU >= 4 * nb + 2, [nb, 4 * nb + 2])
        check('ovip_first_raw_cap_over_standard', ceil125(F10_FIRST['OV-Ip']) == 401802)
        check('ovip_first_clamped_ceiling', L_FIRST['OV-Ip'] == STD_CHARGE_MAX)
        check('enabled_rows_standard_at_f10', all(F10_FIRST[r] <= STD_CHARGE_MAX for r in A1_ENABLED))
        check('shake_lifetime_ceiling', L_REF[SHAKE] == 51617 and L_FIRST[SHAKE] == 51704, [L_REF[SHAKE], L_FIRST[SHAKE]])
        check('ceilings_ge_f10_le_block', all(F10_REF[r] <= L_REF[r] <= L_FIRST[r] <= BLOCK_WU and F10_FIRST[r] <= L_FIRST[r] for r in F10_REF))
        reach = {}
        for r in A1_ENABLED:
            reach[r + ':ref'] = round(6 * L_REF[r] / (5 * F10_REF[r]), 4)
            reach[r + ':first'] = round(6 * L_FIRST[r] / (5 * F10_FIRST[r]), 4)
        worst = min(reach, key=reach.get)
        check('a2_min_lifetime_reach_ge_1p48', reach[worst] >= 1.48, [worst, reach[worst]])
        report['f10_replay'] = replay_f10()
        report['rt14_replay'] = replay_rt14()
        report['ceilings'] = {'ref': L_REF, 'first': L_FIRST, 'std_charge_max': STD_CHARGE_MAX,
                              'rows_frozen_at_f10_because_already_over_400k': sorted(r for r in F10_FIRST if F10_FIRST[r] > STD_CHARGE_MAX)}
        report['a2_lifetime_reach'] = {'per_entry': reach, 'min_entry': worst, 'min': reach[worst]}
        report['scenarios'] = scenarios()
        report['fuzz'] = fuzz()
        report['z3'] = z3_lemmas()
    failures = [c['name'] for c in CHECKS if not c['ok']]
    token = 'X1H_LIFETIME_CEILING_ADOPTED' if not failures else 'X1H_FAIL'
    report.update({
        'rules': {
            'X1H.1': 'cpu_class must equal one of arm64, apple_m, riscv64, x86_64 byte for byte; other reports are dropped before X1 dedup.',
            'X1H.2': 'Lifetime ceiling L(row) = max(F10, min(ceil(1.25*F10), 399,000)) for ref and first, from the frozen F10 table.',
            'X1H.3': 'If X1 proposes a value >= L above the current price, it is clamped to L and escalated to Red-Team; exceeding L requires a new frozen table by soft fork.',
            'X1H.4': 'Automatic intake never lifts a row from <= 399,000 WU above 399,000 WU (400,000 standard limit minus 1,000 WU reserve). Rows already above at F10 (OV-Is, deferred by A1) get no automatic raise.',
            'X1H.5': 'Raise-only; first = max(first, ref). A2 applies with L in place of the post-X1 table: a class is safe iff 5*adm <= 6*L.'
        },
        'red_team_handoff': 'Adopts RT-Q3D.14 X1-H verbatim plus X1H.4. Residual: sybils inside an allowed class can still overprice a row by at most 25% (OV-Ip first by 24.1%), and every such raise escalates.',
        'scope': 'Deterministic; no timing. TX_RESERVE_WU covers the 94-byte stripped 1-in/1-out P2TR skeleton (376 WU) plus marker; the remaining 622 WU margin for control block and leaf script is a policy choice, not a measurement. Binding of intake output is unchanged from X1. 0 consensus bytes. No F10 price changed.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS),
        'failures': failures, 'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, sort_keys=False, default=str))
    print('X1H_CEIL_REF = %r' % L_REF)
    print('X1H_CEIL_FIRST = %r' % L_FIRST)
    print('%s: SIT-BIP-0002 R6.5-X1H | %s | ovip_first_ceiling=%d | shake_first_ceiling=%d | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, L_FIRST['OV-Ip'], L_FIRST[SHAKE],
        report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
