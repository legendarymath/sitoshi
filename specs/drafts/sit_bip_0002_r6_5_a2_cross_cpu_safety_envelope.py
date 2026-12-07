#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-A2: cross-CPU safety envelope for the 7 verifiers A1 enables.

Red-Team's remaining veto concerns cross-CPU evidence (T-412, T-R65-F9-XCPU). A2 changes no
price. It states exactly what that evidence must show:
  A2.1  Scope: only A1's 7 enabled rows (14 entries: reference + first spend).
        F9 == F10 on every enabled row, so X1 intake and all F9-era reports stay valid.
  A2.2  Envelope: a CPU class is safe at the frozen table iff its admitted work estimate
        (X1: 2nd-highest of >=3 independent reports) satisfies 5*adm <= 6*price on every
        entry. Z3 shows that bound keeps every mixed block <= 1.2x honest work.
  A2.3  Reach: one X1 epoch (raise to admitted, 1.25x cap) restores the bound for any
        admitted value up to floor(6*cap/5), about 1.5x the frozen price.
  A2.4  Veto test: the cross-CPU veto clears when arm64, apple_m and riscv64 each have a
        quorum on all 14 entries and no class is UNSAFE after X1 intake.
Reports are WU normalized by the reporter's own honest-block calibration (X1 schema).
Deterministic; no timing. 0 consensus bytes.

Subprocess reports (A1, X1) are parsed by locating the top-level JSON block ('{' .. '}' lines
written by json.dumps(indent=1)) and the PASS/FAIL summary line, so stray stdout lines
(e.g. native liboqs output) cannot hide a valid report.
'''
import importlib.util, json, os, random, subprocess, sys, time
import z3

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
A1_PATH = os.path.join(HERE, 'sit_bip_0002_r6_5_a1_verifier_set_reduction.py')
X1_PATH = os.path.join(HERE, 'sit_bip_0002_r6_5_x1_cross_cpu_report_intake.py')
BUDGET = 4000000
QUORUM = 3
REQUIRED_CLASSES = ('arm64', 'apple_m', 'riscv64')
F10_SHA16 = 'c7357f17e5963429'
F10_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}
ENABLED = ['OV-Ip', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'QRUOV-1q127L3-aes', 'MAYO-3', 'QRUOV-1q31L3-aes']
DEFERRED = ['OV-Is', 'OV-Is-pkc', 'OV-Is-pkc-skc', 'QRUOV-1q31L3-shake']
FIELDS = ('ref', 'first')
BASE = {'ref': {r: F10_REF[r] for r in ENABLED}, 'first': {r: F10_FIRST[r] for r in ENABLED}}
ENTRIES = [(r, f) for f in FIELDS for r in ENABLED]
RANK = {'COVERED': 0, 'SAFE_NO_RAISE': 1, 'SAFE_AFTER_X1': 2, 'INSUFFICIENT': 3, 'UNSAFE': 4}
CHECKS = []


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def safe_ceiling(p):
    return (6 * p) // 5


def cap_of(b):
    return (5 * b + 3) // 4


def parse_report(stdout):
    '''Return (json_obj_or_None, summary_line, stray_line_count, parse_status).'''
    lines = stdout.splitlines()
    summ = [l for l in lines if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    last = summ[-1] if summ else (lines[-1] if lines else '')
    starts = [i for i, l in enumerate(lines) if l == '{']
    ends = [i for i, l in enumerate(lines) if l == '}']
    if not starts or not ends or ends[-1] <= starts[0]:
        return None, last, len(lines), 'no_top_level_json_block'
    s, e = starts[0], ends[-1]
    try:
        js = json.loads(chr(10).join(lines[s:e + 1]))
    except Exception as exc:
        return None, last, len(lines), 'json_error: ' + str(exc)[:160]
    if not isinstance(js, dict):
        return None, last, len(lines), 'json_not_object'
    stray = len(lines) - (e - s + 1) - len(summ)
    return js, last, stray, 'ok'


def run_tail(path):
    p = subprocess.run([sys.executable, path], cwd=ROOT, capture_output=True, text=True, timeout=1800)
    js, last, stray, status = parse_report(p.stdout)
    return p.returncode, js, last, p.stderr[-400:], stray, status


def load_x1():
    spec = importlib.util.spec_from_file_location('sit_bip_0002_x1', X1_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def admitted(kept, cls, row, field):
    vals = sorted((int(r[field][row]) for r in kept if r['cpu_class'] == cls and row in r.get(field, {})), reverse=True)
    return (vals[1] if len(vals) >= QUORUM else None), len(vals)


def a2_gate(x1, reports):
    kept, dropped = x1.collapse(reports)
    o = x1.intake(x1.F9_REF, x1.F9_FIRST, reports)
    table = {f: {r: o[f][r] for r in ENABLED} for f in FIELDS}
    classes = {}
    for c in sorted(set(REQUIRED_CLASSES) | {r['cpu_class'] for r in kept}):
        ent = {}
        for row, f in ENTRIES:
            p = BASE[f][row]
            adm, n = admitted(kept, c, row, f)
            if adm is None:
                v = 'INSUFFICIENT'
            elif adm <= p:
                v = 'COVERED'
            elif 5 * adm <= 6 * p:
                v = 'SAFE_NO_RAISE'
            elif 5 * adm <= 6 * table[f][row]:
                v = 'SAFE_AFTER_X1'
            else:
                v = 'UNSAFE'
            ent[row + '/' + f] = {'n': n, 'admitted': adm, 'verdict': v, 'escalated': adm is not None and adm > cap_of(p)}
        worst = max((e['verdict'] for e in ent.values()), key=lambda v: RANK[v])
        classes[c] = {'worst': worst, 'entries': ent}
    req_ok = all(RANK[classes[c]['worst']] <= 2 for c in REQUIRED_CLASSES)
    no_unsafe = all(info['worst'] != 'UNSAFE' for info in classes.values())
    needs_x1 = any(e['verdict'] == 'SAFE_AFTER_X1' for info in classes.values() for e in info['entries'].values())
    changed = {row + '/' + f: [BASE[f][row], table[f][row]] for row, f in ENTRIES if table[f][row] != BASE[f][row]}
    return {'classes': classes, 'veto_clears': req_ok and no_unsafe, 'needs_x1_table': needs_x1,
            'x1_table': table, 'x1_changed': changed, 'dropped': dropped, 'kept': len(kept)}


def rep(cls, sub, jitter, ref=None, first=None, extra=None, omit=()):
    r = {k: BASE['ref'][k] - jitter for k in ENABLED if k not in omit}
    f = {k: BASE['first'][k] - jitter for k in ENABLED if k not in omit}
    r.update(ref or {})
    f.update(first or {})
    if extra:
        r.update(extra)
        f.update(extra)
    return {'cpu_class': cls, 'submitter': sub, 'ref': r, 'first': f}


def trio(cls, ref_vals=None, first_vals=None, extra=None, omit=()):
    out = []
    for i in range(3):
        ref = {k: v[i] for k, v in (ref_vals or {}).items()}
        first = {k: v[i] for k, v in (first_vals or {}).items()}
        out.append(rep(cls, cls + '-s' + str(i), i + 1, ref, first, extra, omit))
    return out


def baseline(skip=()):
    out = []
    for c in REQUIRED_CLASSES:
        if c not in skip:
            out += trio(c)
    return out


def scenarios(x1):
    res = {}

    def run(name, reps):
        g = a2_gate(x1, reps)
        res[name] = {'veto_clears': g['veto_clears'], 'needs_x1_table': g['needs_x1_table'],
                     'worst': {c: i['worst'] for c, i in g['classes'].items()}, 'x1_changed': g['x1_changed']}
        return g

    g = run('s1_no_reports', [])
    check('s1_no_evidence_keeps_veto', not g['veto_clears'] and all(i['worst'] == 'INSUFFICIENT' for i in g['classes'].values()))
    g = run('s2_all_classes_at_or_below_f10', baseline())
    check('s2_covered_clears_without_raise', g['veto_clears'] and not g['needs_x1_table'] and not g['x1_changed'] and all(i['worst'] == 'COVERED' for i in g['classes'].values()))
    g = run('s3_arm64_mayo2_ref_plus10pct', baseline(skip=('arm64',)) + trio('arm64', ref_vals={'MAYO-2': (1100, 1150, 1200)}))
    e = g['classes']['arm64']['entries']['MAYO-2/ref']
    check('s3_within_envelope_no_raise_needed', g['veto_clears'] and e['verdict'] == 'SAFE_NO_RAISE' and e['admitted'] == 1150 and g['x1_table']['ref']['MAYO-2'] == 1150, e)
    g = run('s4_riscv_q127_first_plus23pct', baseline(skip=('riscv64',)) + trio('riscv64', first_vals={'QRUOV-1q127L3-aes': (29000, 30000, 31000)}))
    e = g['classes']['riscv64']['entries']['QRUOV-1q127L3-aes/first']
    check('s4_outside_envelope_fixed_by_x1', g['veto_clears'] and g['needs_x1_table'] and e['verdict'] == 'SAFE_AFTER_X1' and not e['escalated'] and g['x1_table']['first']['QRUOV-1q127L3-aes'] == 30000, e)
    g = run('s5_apple_ovip_pkc_first_plus33pct', baseline(skip=('apple_m',)) + trio('apple_m', first_vals={'OV-Ip-pkc': (60000, 62000, 70000)}))
    e = g['classes']['apple_m']['entries']['OV-Ip-pkc/first']
    check('s5_capped_x1_raise_still_restores_bound', g['veto_clears'] and e['verdict'] == 'SAFE_AFTER_X1' and e['escalated'] and g['x1_table']['first']['OV-Ip-pkc'] == cap_of(46730) == 58413, e)
    g = run('s6_arm64_mayo1_plus55pct', baseline(skip=('arm64',)) + trio('arm64', ref_vals={'MAYO-1': (3000, 3100, 3200)}))
    e = g['classes']['arm64']['entries']['MAYO-1/ref']
    check('s6_beyond_x1_reach_keeps_veto', not g['veto_clears'] and e['verdict'] == 'UNSAFE' and g['x1_table']['ref']['MAYO-1'] == 2497, e)
    reps = baseline(skip=('arm64',)) + trio('arm64')
    reps[-1]['ref']['OV-Ip'] = 99999
    g = run('s7_one_outlier', reps)
    check('s7_single_outlier_ignored', g['veto_clears'] and g['classes']['arm64']['entries']['OV-Ip/ref']['verdict'] == 'COVERED')
    one = [rep('arm64', 'solo', i + 1, ref={'MAYO-2': 1300 + i}) for i in range(3)]
    g = run('s8_one_submitter', baseline(skip=('arm64',)) + one)
    check('s8_one_submitter_is_no_quorum', not g['veto_clears'] and g['classes']['arm64']['worst'] == 'INSUFFICIENT' and g['dropped']['same_submitter'] == 2, g['dropped'])
    reps = []
    for c in REQUIRED_CLASSES:
        reps += trio(c, extra={'QRUOV-1q31L3-shake': 999999, 'OV-Is': 999999})
    g = run('s9_deferred_rows_ignored', reps)
    check('s9_deferred_rows_do_not_block', g['veto_clears'] and all(i['worst'] == 'COVERED' for i in g['classes'].values()))
    g = run('s10_riscv_missing_mayo3', baseline(skip=('riscv64',)) + trio('riscv64', omit=('MAYO-3',)))
    check('s10_missing_row_keeps_veto', not g['veto_clears'] and g['classes']['riscv64']['entries']['MAYO-3/ref']['verdict'] == 'INSUFFICIENT')
    g = run('s11_extra_x86_single_report', baseline() + [rep('x86_64', 'x', 1)])
    check('s11_unrequired_class_without_quorum_does_not_block', g['veto_clears'])
    return res


def fuzz(x1, trials=1500):
    rng = random.Random(2392)
    viol = cleared = unsafe = needx1 = 0
    for t in range(trials):
        lo, hi = (0.85, 1.15) if t % 2 == 0 else (0.8, 1.6)
        reps = []
        for c in REQUIRED_CLASSES + ('x86_64',):
            n = rng.randint(2, 5)
            for k in range(n):
                mult = 10 if rng.random() < 0.1 else 1
                ref = {r: max(1, int(BASE['ref'][r] * rng.uniform(lo, hi))) * mult for r in ENABLED}
                first = {r: max(1, int(BASE['first'][r] * rng.uniform(lo, hi))) * mult for r in ENABLED}
                reps.append({'cpu_class': c, 'submitter': c + '-' + str(k), 'ref': ref, 'first': first})
        g = a2_gate(x1, reps)
        if g['veto_clears']:
            cleared += 1
            needx1 += int(g['needs_x1_table'])
            for info in g['classes'].values():
                for key, e in info['entries'].items():
                    if e['admitted'] is None:
                        continue
                    row, f = key.split('/')
                    if 5 * e['admitted'] > 6 * g['x1_table'][f][row]:
                        viol += 1
        if any(i['worst'] == 'UNSAFE' for i in g['classes'].values()):
            unsafe += 1
            if g['veto_clears']:
                viol += 1
    check('fuzz_cleared_tables_keep_every_admitted_within_1p2', viol == 0, viol)
    check('fuzz_exercises_clear_raise_and_unsafe', cleared > 0 and needx1 > 0 and unsafe > 0, [cleared, needx1, unsafe])
    return {'trials': trials, 'violations': viol, 'cleared': cleared, 'cleared_needing_x1': needx1, 'unsafe': unsafe}


def z3_lemmas():
    out = {}

    def block_breaks(over=None):
        ns = [z3.Int('n_%d' % i) for i in range(len(ENTRIES))]
        wo = z3.Int('wo')
        s = z3.Solver()
        s.add(wo >= 0)
        for n in ns:
            s.add(n >= 0)
        s.add(wo + z3.Sum([n * BASE[f][r] for n, (r, f) in zip(ns, ENTRIES)]) <= BUDGET)
        work = []
        for n, (r, f) in zip(ns, ENTRIES):
            v = safe_ceiling(BASE[f][r]) + (1 if over == (r, f) else 0)
            work.append(n * v)
        s.add(5 * (wo + z3.Sum(work)) > 6 * BUDGET)
        return str(s.check())

    out['mixed_block_at_ceiling'] = block_breaks()
    out['ceiling_plus_one'] = {r + '/' + f: block_breaks((r, f)) for r, f in ENTRIES}
    b, a = z3.Ints('b a')
    cap = (5 * b + 3) / 4
    pn = z3.If(a <= cap, a, cap)
    s = z3.Solver()
    s.add(b > 0, a > b, 5 * a <= 6 * cap, 5 * a > 6 * pn)
    out['x1_reach'] = str(s.check())
    c = z3.Solver()
    c.add(b > 0, a > b, 5 * a > 6 * pn)
    out['ctrl_x1_reach_unbounded'] = str(c.check())
    out['version'] = z3.get_version_string()
    return out


def main():
    out = {'spec': 'SIT-BIP-0002 R6.5-A2 cross-CPU safety envelope', 'f10_sha16': F10_SHA16}
    rc, a1, last, err, stray, status = run_tail(A1_PATH)
    out['a1_stdout_parse'] = status
    out['a1_stdout_stray_lines'] = stray
    a1d = a1 or {}
    check('a1_exit0', rc == 0, err if rc else None)
    check('a1_pass_token', 'A1_VERIFIER_SET_REDUCED' in last, last[-200:])
    check('a1_enabled_set_matches', a1d.get('enabled_verifiers') == ENABLED, a1d.get('enabled_verifiers') if a1 else status)
    check('a1_deferred_set_matches', a1d.get('deferred_ids') == DEFERRED, a1d.get('deferred_ids') if a1 else status)
    check('a1_f10_sha16', a1d.get('f10_sha16') == F10_SHA16, a1d.get('f10_sha16') if a1 else status)
    rc, x1j, last, err, xstray, xstatus = run_tail(X1_PATH)
    out['x1_stdout_parse'] = xstatus
    check('x1_exit0', rc == 0, err if rc else None)
    check('x1_ready_token', 'X1_INTAKE_READY' in last, last[-200:])
    x1 = load_x1()
    check('x1_cap_rule_identical', all(x1.cap_of(v) == cap_of(v) for v in list(F10_REF.values()) + list(F10_FIRST.values())))
    check('x1_quorum_identical', x1.QUORUM == QUORUM)
    same = {r: (x1.F9_REF[r], x1.F9_FIRST[r]) == (F10_REF[r], F10_FIRST[r]) for r in ENABLED}
    check('f9_equals_f10_on_all_enabled_rows', all(same.values()), same)
    diff = sorted(r for r in F10_REF if (x1.F9_REF[r], x1.F9_FIRST[r]) != (F10_REF[r], F10_FIRST[r]))
    check('only_f9_f10_difference_is_deferred', diff == ['QRUOV-1q31L3-shake'], diff)

    ceil = {f: {r: safe_ceiling(BASE[f][r]) for r in ENABLED} for f in FIELDS}
    reach = {f: {r: safe_ceiling(cap_of(BASE[f][r])) for r in ENABLED} for f in FIELDS}
    ratios = {r + '/' + f: round(reach[f][r] / BASE[f][r], 4) for r, f in ENTRIES}
    pure = {}
    for r, f in ENTRIES:
        p = BASE[f][r]
        n = BUDGET // p
        pure[r + '/' + f] = round((n * ceil[f][r] + (BUDGET - n * p)) / BUDGET, 4)
    check('pure_row_blocks_at_ceiling_within_cap', all(v <= 1.2 for v in pure.values()), pure)
    min_reach = min(ratios.values())
    check('x1_reach_at_least_1p49_on_every_entry', min_reach >= 1.49, min_reach)
    out['safe_ceiling'] = ceil
    out['x1_reach_ceiling'] = reach
    out['reach_ratio'] = ratios
    out['min_reach'] = min_reach
    out['pure_row_block_work_ratio'] = pure

    z = z3_lemmas()
    out['z3'] = z
    check('z3_mixed_block_at_ceiling_within_1p2', z['mixed_block_at_ceiling'] == 'unsat', z['mixed_block_at_ceiling'])
    check('z3_ceiling_tight_on_some_entry', any(v == 'sat' for v in z['ceiling_plus_one'].values()), z['ceiling_plus_one'])
    check('z3_x1_reach_restores_bound', z['x1_reach'] == 'unsat', z['x1_reach'])
    check('z3_ctrl_reach_is_bounded', z['ctrl_x1_reach_unbounded'] == 'sat', z['ctrl_x1_reach_unbounded'])

    out['scenarios'] = scenarios(x1)
    fz = fuzz(x1)
    out['fuzz'] = fz
    out['rules'] = {
        'A2.1': 'Cross-CPU evidence is required only for A1 enabled rows. F9 == F10 there, so X1 intake and F9-era reports apply unchanged.',
        'A2.2': 'Class c is safe at the frozen table iff for every enabled entry e: 5*adm_c(e) <= 6*price(e), adm = X1 2nd-highest of >=3 distinct-submitter reports.',
        'A2.3': 'If some adm exceeds that bound, adopt the X1 intake table; the class is safe iff 5*adm <= 6*price_after_X1 (reach about 1.5x per epoch). Otherwise UNSAFE.',
        'A2.4': 'Cross-CPU veto clears iff arm64, apple_m, riscv64 each have quorum on all 14 entries and no present class is UNSAFE. Prices change only through X1 (directive 9).'}
    out['red_team_handoff'] = 'Score T-412 / T-R65-F9-XCPU reports with a2_gate() restricted to the 7 enabled rows. Lift the cross-CPU veto when it returns veto_clears = true; adopt x1_table if needs_x1_table. UNSAFE means a slowdown beyond one X1 epoch: escalate and retime.'
    out['scope'] = 'Deterministic; no timing. Assumes reports are WU normalized by the reporter host honest-block calibration and non-PQ weight costs 1 WU of work per WU. 0 consensus bytes. No F10 price changed.'
    passed = sum(1 for c in CHECKS if c['ok'])
    ok = passed == len(CHECKS)
    out['checks_passed'] = passed
    out['checks_total'] = len(CHECKS)
    out['failures'] = [c for c in CHECKS if not c['ok']]
    out['token'] = 'A2_XCPU_ENVELOPE_READY' if ok else 'A2_FAIL'
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    print('A2_SAFE_CEILING_REF = ' + repr(ceil['ref']))
    print('A2_SAFE_CEILING_FIRST = ' + repr(ceil['first']))
    print(('PASS' if ok else 'FAIL') + ': SIT-BIP-0002 R6.5-A2 | ' + out['token'] + ' | enabled=' + str(len(ENABLED)) + ' entries=' + str(len(ENTRIES)) + ' | min_reach=' + str(min_reach) + ' | fuzz_viol=' + str(fz['violations']) + ' | ' + str(passed) + '/' + str(len(CHECKS)) + ' checks')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
