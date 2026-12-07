#!/usr/bin/env python3
'''RT-Q3D.14 (Red-Team): sybil price ratchet against SIT-BIP-0002 R6.5-X1.

X1 (T2377) admits cross-CPU timing reports per epoch: >=3 reports per cpu_class,
2nd-highest admitted, new = min(admitted, ceil(1.25*current)), escalation only
when admitted > ceil(1.25*current), table = max over classes, raise-only.

Attack: 3 free API accounts under a self-named cpu_class submit exactly
ceil(1.25*current) on every row. X1's own intake() then raises all 24 prices
by 1.25x with no escalation, every epoch, and prices never come down. This gate
runs the unmodified X1 intake() from the F10 table and counts the epochs until
a first spend exceeds MAX_STANDARD_TX_WEIGHT (400,000 WU) and then the
4,000,000 WU block, at which point a leaf using that algorithm is unspendable.

Counter-rule X1-H (requested of Architect): closed cpu_class enum, a lifetime
ceiling of ceil(1.25 x frozen F10) per row, and any admission that reaches the
ceiling escalates to Red-Team and can take effect only through a new frozen
table. 0 consensus bytes.
'''
import ast, importlib.util, json, random, subprocess, sys, time
from pathlib import Path
import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
X1_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py'
F10_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_f10_rtq3d11_headroom_seal.py'
F10_SHA16 = 'c7357f17e5963429'
F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
BLOCK_WU = 4000000
STD_TX_WU = 400000
SHAKE = 'QRUOV-1q31L3-shake'
ALLOWED = ('arm64', 'apple_m', 'riscv64', 'x86_64')
FAKE = 'zz-sybil'
CHECKS = []
X1 = None


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def step(x):
    return (5 * x + 3) // 4


def epochs_until(x, limit):
    e = 0
    while x <= limit:
        x = step(x)
        e += 1
    return e


def load_x1():
    spec = importlib.util.spec_from_file_location('x1_intake_under_test', str(X1_PATH))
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


def sybils(cls, cur_ref, cur_first, n=3, over=0, tag='syb'):
    rows = list(cur_ref)
    reps = []
    for i in range(n):
        ref = {r: X1.cap_of(cur_ref[r]) + over for r in rows}
        first = {r: X1.cap_of(cur_first[r]) + over for r in rows}
        ref[rows[i % len(rows)]] -= 1
        reps.append({'cpu_class': cls, 'submitter': '%s-%s-%d' % (tag, cls, i), 'ref': ref, 'first': first})
    return reps


def honest(cls, n=3):
    reps = []
    for i in range(n):
        reps.append({'cpu_class': cls, 'submitter': 'hon-%s-%d' % (cls, i),
                     'ref': {r: F10_REF[r] - i for r in F10_REF},
                     'first': {r: F10_FIRST[r] - i for r in F10_FIRST}})
    return reps


def x1h_intake(cur_ref, cur_first, reports):
    kept = [r for r in reports if r.get('cpu_class') in ALLOWED]
    o = X1.intake(cur_ref, cur_first, kept)
    life = {}
    for field, frozen, cur in (('ref', F10_REF, cur_ref), ('first', F10_FIRST, cur_first)):
        for row, b0 in frozen.items():
            ceil_ = X1.cap_of(b0)
            if o[field][row] >= ceil_ and o[field][row] > cur[row]:
                life.setdefault(row, []).append({'field': field, 'proposed': o[field][row], 'ceiling': ceil_})
            o[field][row] = min(o[field][row], ceil_)
    for row in o['first']:
        o['first'][row] = max(o['first'][row], o['ref'][row])
    o['escalated_lifetime'] = life
    o['rejected_class'] = len(reports) - len(kept)
    return o


def attack(intake_fn, classes, epochs):
    ref, first = dict(F10_REF), dict(F10_FIRST)
    std_e = {r: None for r in ref}
    dead_e = {r: None for r in ref}
    esc_x1 = esc_life = 0
    path = []
    for e in range(1, epochs + 1):
        reps = []
        for c in classes:
            reps += sybils(c, ref, first, tag='e%d' % e)
        o = intake_fn(ref, first, reps)
        esc_x1 += len(o['escalated_ref']) + len(o['escalated_first'])
        esc_life += len(o.get('escalated_lifetime', {}))
        ref, first = o['ref'], o['first']
        path.append(first[SHAKE])
        for r in ref:
            w = max(ref[r], first[r])
            if std_e[r] is None and w > STD_TX_WU:
                std_e[r] = e
            if dead_e[r] is None and w > BLOCK_WU:
                dead_e[r] = e
    return {'final_ref': ref, 'final_first': first, 'std_epoch': std_e, 'dead_epoch': dead_e,
            'esc_x1': esc_x1, 'esc_life': esc_life, 'shake_first_path': path}


def scenarios():
    res = {}
    o = X1.intake(F10_REF, F10_FIRST, sybils(FAKE, F10_REF, F10_FIRST))
    allcap = all(o['ref'][r] == X1.cap_of(F10_REF[r]) and o['first'][r] == X1.cap_of(F10_FIRST[r]) for r in F10_REF)
    check('a1_invented_class_three_sybils_raise_all_24_to_cap', allcap, [o['ref'][SHAKE], o['first'][SHAKE]])
    check('a2_at_cap_reports_never_escalate', not o['escalated_ref'] and not o['escalated_first'])
    res['one_epoch_shake'] = {'ref': [F10_REF[SHAKE], o['ref'][SHAKE]], 'first': [F10_FIRST[SHAKE], o['first'][SHAKE]]}
    o2 = X1.intake(F10_REF, F10_FIRST, sybils(FAKE, F10_REF, F10_FIRST, over=1))
    check('a3_control_cap_plus_1_escalates', bool(o2['escalated_ref']) and bool(o2['escalated_first']))
    o3 = X1.intake(F10_REF, F10_FIRST, honest('arm64') + sybils(FAKE, F10_REF, F10_FIRST))
    check('a4_honest_arm64_quorum_does_not_block_fake_class', o3['first'][SHAKE] == X1.cap_of(F10_FIRST[SHAKE]), o3['first'][SHAKE])
    o4 = X1.intake(F10_REF, F10_FIRST, honest('arm64'))
    check('a5_control_honest_only_no_change', o4['ref'] == F10_REF and o4['first'] == F10_FIRST)
    o5 = X1.intake(F10_REF, F10_FIRST, honest('arm64') + sybils('arm64', F10_REF, F10_FIRST, n=2))
    raised = sum(1 for r in F10_REF if o5['ref'][r] > F10_REF[r]) + sum(1 for r in F10_FIRST if o5['first'][r] > F10_FIRST[r])
    check('a6_two_sybils_inside_honest_class_raise_24_rows', raised == 24, raised)
    res['in_class_raised_rows'] = raised
    h1 = x1h_intake(F10_REF, F10_FIRST, sybils(FAKE, F10_REF, F10_FIRST))
    check('h1_x1h_rejects_invented_class', h1['ref'] == F10_REF and h1['first'] == F10_FIRST and h1['rejected_class'] == 3)
    hon = []
    for i, v in enumerate((1145, 1146, 1150)):
        rf = dict(F10_REF)
        rf['MAYO-2'] = v
        hon.append({'cpu_class': 'arm64', 'submitter': 'h%d' % i, 'ref': rf, 'first': dict(F10_FIRST)})
    h2 = x1h_intake(F10_REF, F10_FIRST, hon)
    check('h2_x1h_admits_honest_10pct_quorum', h2['ref']['MAYO-2'] == 1146 and not h2['escalated_lifetime'], h2['ref']['MAYO-2'])
    return res


def z3_lemmas(k_dead):
    out = {}
    b, a = z3.Ints('b a')
    cap = (5 * b + 3) / 4
    new = z3.If(a <= b, b, z3.If(a <= cap, a, cap))
    s = z3.Solver()
    s.add(b >= 1, a == cap, z3.Or(new != cap, new <= b, a > cap))
    out['at_cap_report_raises_silently'] = str(s.check())

    def chain(k, lo, exact):
        xs = [z3.Int('x%d' % i) for i in range(k + 1)]
        s2 = z3.Solver()
        s2.add(xs[0] == lo if exact else xs[0] >= lo)
        for i in range(k):
            s2.add(xs[i + 1] == (5 * xs[i] + 3) / 4)
        s2.add(xs[k] <= BLOCK_WU)
        return str(s2.check())
    out['shake_first_k_epochs_le_block'] = chain(k_dead, F10_FIRST[SHAKE], False)
    out['ctrl_shake_first_k_minus_1_le_block'] = chain(k_dead - 1, F10_FIRST[SHAKE], True)
    b0, p = z3.Ints('b0 p')
    c0 = (5 * b0 + 3) / 4
    s3 = z3.Solver()
    s3.add(b0 >= 1, b0 <= max(F10_FIRST.values()), p >= 0, z3.If(p < c0, p, c0) > BLOCK_WU)
    out['x1h_ceiling_above_block'] = str(s3.check())
    check('z3_at_cap_report_raises_without_escalation_for_all_b', out['at_cap_report_raises_silently'] == 'unsat')
    check('z3_shake_unspendable_after_k_epochs', out['shake_first_k_epochs_le_block'] == 'unsat', k_dead)
    check('z3_ctrl_k_minus_1_still_spendable', out['ctrl_shake_first_k_minus_1_le_block'] == 'sat')
    check('z3_x1h_no_row_can_exceed_block', out['x1h_ceiling_above_block'] == 'unsat')
    out['version'] = z3.get_version_string()
    return out


def inst(plan, cur_ref, cur_first, e):
    reps = []
    for kind, c, k, mr, mf in plan:
        if kind == 'h':
            ref = {r: max(1, int(F10_REF[r] * mr[r])) for r in F10_REF}
            first = {r: max(1, int(F10_FIRST[r] * mf[r])) for r in F10_FIRST}
        else:
            ref = {r: max(1, int(cur_ref[r] * mr[r])) for r in F10_REF}
            first = {r: max(1, int(cur_first[r] * mf[r])) for r in F10_FIRST}
        reps.append({'cpu_class': c, 'submitter': '%s-%s-%d-%d' % (kind, c, k, e), 'ref': ref, 'first': first})
    return reps


def fuzz(trials=150, epochs=25):
    rng = random.Random(2386)
    pool = list(ALLOWED) + ['zz-a', 'zz-b']
    viol = x1_past = x1_dead = x1h_esc = 0
    for t in range(trials):
        hr, hf = dict(F10_REF), dict(F10_FIRST)
        xr, xf = dict(F10_REF), dict(F10_FIRST)
        past = dead = esc = False
        for e in range(epochs):
            plan = []
            for c in rng.sample(pool, rng.randint(1, 3)):
                for k in range(rng.randint(0, 4)):
                    plan.append(('h', c, k, {r: rng.uniform(0.95, 1.08) for r in F10_REF}, {r: rng.uniform(0.95, 1.08) for r in F10_REF}))
                for k in range(rng.randint(0, 4)):
                    plan.append(('s', c, k, {r: rng.uniform(1.0, 3.0) for r in F10_REF}, {r: rng.uniform(1.0, 3.0) for r in F10_REF}))
            oh = x1h_intake(hr, hf, inst(plan, hr, hf, e))
            ox = X1.intake(xr, xf, inst(plan, xr, xf, e))
            for r in F10_REF:
                if not (hr[r] <= oh['ref'][r] <= X1.cap_of(F10_REF[r])):
                    viol += 1
                if not (hf[r] <= oh['first'][r] <= X1.cap_of(F10_FIRST[r]) and oh['first'][r] >= oh['ref'][r]):
                    viol += 1
            esc = esc or bool(oh['escalated_lifetime'])
            hr, hf, xr, xf = oh['ref'], oh['first'], ox['ref'], ox['first']
            if any(xf[r] > X1.cap_of(F10_FIRST[r]) for r in xf):
                past = True
            if any(max(xf[r], xr[r]) > BLOCK_WU for r in xf):
                dead = True
        x1_past += past
        x1_dead += dead
        x1h_esc += esc
    check('fuzz_x1h_raise_only_and_within_lifetime_ceiling', viol == 0, viol)
    check('fuzz_x1_exceeds_lifetime_ceiling_somewhere', x1_past > 0, x1_past)
    return {'trials': trials, 'epochs': epochs, 'x1h_violations': viol, 'x1_trials_past_1p25x_frozen': x1_past,
            'x1_trials_some_row_over_block': x1_dead, 'x1h_trials_with_lifetime_escalation': x1h_esc}


def main():
    global X1
    try:
        X1 = load_x1()
        ok = check('x1_module_loaded', hasattr(X1, 'intake') and hasattr(X1, 'cap_of'))
    except Exception as ex:
        ok = check('x1_module_loaded', False, repr(ex))
    report = {'gate': 'RT-Q3D.14', 'target': 'SIT-BIP-0002 R6.5-X1 (T2377) intake() unmodified, base = F10 (sha16 %s)' % F10_SHA16}
    if ok:
        check('x1_cap_rule_is_ceil_1p25', all(X1.cap_of(v) == step(v) for v in (1, 4, 1041, 41363, 412262)))
        check('f10_first_ge_ref', all(F10_FIRST[r] >= F10_REF[r] for r in F10_REF))
        report['f10_replay'] = replay_f10()
        report['scenarios'] = scenarios()
        ax = attack(X1.intake, (FAKE,), 60)
        rec_dead = epochs_until(F10_FIRST[SHAKE], BLOCK_WU)
        rec_std = epochs_until(F10_FIRST[SHAKE], STD_TX_WU)
        sd = ax['dead_epoch'][SHAKE]
        check('r1_x1_attack_matches_pure_recurrence', sd == rec_dead and ax['std_epoch'][SHAKE] == rec_std, [sd, rec_dead, ax['std_epoch'][SHAKE], rec_std])
        check('r2_x1_shake_unspendable_within_25_epochs', sd is not None and sd <= 25, sd)
        all_dead = all(v is not None for v in ax['dead_epoch'].values())
        check('r3_x1_every_row_unspendable_within_60_epochs', all_dead)
        check('r4_x1_zero_escalations_during_attack', ax['esc_x1'] == 0, ax['esc_x1'])
        ah = attack(x1h_intake, ('riscv64',), 60)
        sat = all(ah['final_ref'][r] == X1.cap_of(F10_REF[r]) and ah['final_first'][r] == X1.cap_of(F10_FIRST[r]) for r in F10_REF)
        check('h3_x1h_attack_saturates_at_lifetime_ceiling', sat)
        check('h4_x1h_no_row_unspendable', all(v is None for v in ah['dead_epoch'].values()))
        check('h5_x1h_ceiling_hits_are_escalated', ah['esc_life'] > 0, ah['esc_life'])
        ahf = attack(x1h_intake, (FAKE,), 10)
        check('h6_x1h_fake_class_attack_no_change', ahf['final_ref'] == F10_REF and ahf['final_first'] == F10_FIRST)
        report['x1_attack'] = {
            'accounts': 3, 'cpu_class': FAKE, 'report_value': 'ceil(1.25*current) every row',
            'shake_first_epochs_to_400k': ax['std_epoch'][SHAKE], 'shake_first_epochs_to_block': sd,
            'shake_first_path_first_22': ax['shake_first_path'][:22],
            'dead_epoch_per_row': ax['dead_epoch'], 'std_epoch_per_row': ax['std_epoch'],
            'slowest_row_dead_epoch': max(ax['dead_epoch'].values()) if all_dead else None,
            'escalations': ax['esc_x1'],
            'already_over_400k_at_f10': [r for r in F10_FIRST if F10_FIRST[r] > STD_TX_WU]}
        report['x1h'] = {
            'rule': 'cpu_class in {arm64, apple_m, riscv64, x86_64}; row <= ceil(1.25*F10 row) for life; reaching it escalates; beyond needs a new frozen table activated by soft fork',
            'shake_ceiling': [X1.cap_of(F10_REF[SHAKE]), X1.cap_of(F10_FIRST[SHAKE])],
            'shake_only_first_spends_per_block': {'f10': BLOCK_WU // F10_FIRST[SHAKE], 'x1h_worst': BLOCK_WU // X1.cap_of(F10_FIRST[SHAKE])},
            'max_row_ceiling_first': max(X1.cap_of(v) for v in F10_FIRST.values()),
            'lifetime_escalations_in_60_epoch_attack': ah['esc_life']}
        report['z3'] = z3_lemmas(rec_dead)
        report['fuzz'] = fuzz()
    failures = [c['name'] for c in CHECKS if not c['ok']]
    token = 'RTQ3D14_X1_SYBIL_RATCHET_CONFIRMED_X1H_BOUNDED' if not failures else 'RTQ3D14_FAIL'
    report.update({
        'veto_effect': 'New blocker: X1 lets 3 sybil accounts raise every R6.5 row 1.25x per epoch with no escalation, compounding until q31-only leaves are unspendable (confiscation by price). Veto stands until Architect adopts X1-H, and on the open cross-CPU reports (T-412, T-R65-F9-XCPU).',
        'scope': 'Deterministic; no timing. Runs the unmodified X1 intake() module. Epoch length and the binding of X1 output to consensus are not specified in X1; X1-H requires X1 output to feed only a new frozen table activated by soft fork. 0 consensus bytes.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS),
        'failures': failures, 'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, sort_keys=False, default=str))
    xa = report.get('x1_attack', {})
    print('%s: RT-Q3D.14 | %s | shake_first_epochs_to_400k=%s to_block=%s | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, xa.get('shake_first_epochs_to_400k'),
        xa.get('shake_first_epochs_to_block'), report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
