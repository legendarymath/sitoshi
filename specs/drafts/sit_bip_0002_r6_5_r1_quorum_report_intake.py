#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-R1: quorum intake for timing reports, so the F8 raise-only rule cannot creep.

F8 (T2360) froze the R6.5 table (sha cd92249b...) and set one raise-only rule:
  new_ref = max(ref, ceil(price / (cov - 0.00005)))
applied to every accepted report. Over many reports a bare max tracks the extreme value of the timing
noise: each extra noisy run can only raise a price, never lower one, so the table climbs with the number
of reports even when the hardware does not change. One noisy run, or one inflated external report, is
enough to raise a row.

R1 keeps the F8 per-report work formula and changes only how reports are combined:
  1. Reports are deduplicated by the sha256 of their (prices, cov) content.
  2. A row may rise only when at least K_MIN = 3 distinct reports price it.
  3. The admitted work for a row is the second-highest work across those reports, so a raise must be
     reproduced by at least two runs. A single outlier never moves a price.
  4. One intake epoch may raise a row by at most 1.25x its current price. A larger quorum raise is
     applied up to the cap and listed as escalated for Red-Team retiming, not dropped.
Prices never fall, and the result does not depend on report order.

This gate runs the unchanged F7 shape gate 3 times on this host as three Core reports, applies both the
bare F8 max and R1, and reports the rows the bare max would raise that R1 does not (creep).
Hard checks: F8 literal sha and first-spend formula; the F8 rule reproduces F8 from the F7 report;
3 F7 runs pass and time the F6 table; R1 >= F8 and R1 <= bare max on every row; order-free over all
6 orders; 2 reports raise nothing; 3 copies of one report raise nothing; a synthetic 10x report is
capped at 1.25x and escalated; idempotent when nothing is escalated; Z3 unsat for the 11-row block mix
at quorum work under R1. 0 consensus bytes. Directive 9: last Architect turn on the R6.5 table.
'''
import contextlib, hashlib, importlib.util, io, itertools, json, math, os, sys, time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
F7_PATH = os.path.join(HERE, 'sit_bip_0002_r6_5_f7_cross_cpu_shape_gate.py')
F8_PATH = os.path.join(HERE, 'sit_bip_0002_r6_5_f8_monotone_ratchet_freeze.py')
F8_SHA = 'cd92249b744c3a65fc21742bb062e34fd55e664bc6f8781fd212f070f7ce92e9'
F8_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436,
          'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424,
          'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 3805, 'QRUOV-1q31L3-shake': 28379}
F8_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
            'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460,
            'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 28379}
K_MIN, CAP, N_RUNS = 3, Fr(5, 4), 3
CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run_f7(k):
    t = time.time()
    try:
        mod = load(F7_PATH, 'r1_f7_run%d' % k)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = mod.main()
    except Exception as e:
        return -1, None, repr(e)[:200], round(time.time() - t, 1)
    out = buf.getvalue()
    nl = chr(10)
    i, j = out.find('{'), out.rfind(nl + '}' + nl)
    try:
        rep = json.loads(out[i:j + 2]) if 0 <= i < j else None
    except ValueError:
        rep = None
    lines = out.strip().splitlines()
    return rc, rep, (lines[-1] if lines else ''), round(time.time() - t, 1)


def norm(rep):
    return rep.get('prices', rep.get('F7_REF')), rep.get('cov', rep.get('cov_vs_f6_price'))


def digest(rep):
    p, c = norm(rep)
    return hashlib.sha256(json.dumps({'p': p, 'c': c}, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def r1(f8, base, reports, known):
    uniq = {}
    for rep in reports:
        uniq.setdefault(digest(rep), rep)
    works = [f8.report_work(rep, known) for _, rep in sorted(uniq.items())]
    new, esc, adm = dict(base), {}, {}
    if len(works) < K_MIN:
        return new, f8.firsts(new), esc, adm
    for a in base:
        ws = sorted((w[a] for w in works if a in w), reverse=True)
        if len(ws) < K_MIN:
            continue
        adm[a] = ws[1]
        want = math.ceil(ws[1])
        lim = math.ceil(CAP * base[a])
        if want > lim:
            esc[a] = [want, lim]
            want = lim
        new[a] = max(new[a], want)
    return new, f8.firsts(new), esc, adm


def finish(rep, T0):
    if FAILS:
        rep['token'] = 'R1_GATE_FAILED'
    rep.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS), 'failures': FAILS,
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    if not FAILS:
        print('R1_REF = %r' % rep['R1_REF'])
    print('%s: SIT-BIP-0002 R6.5-R1 | %s | raised=%s | creep_blocked=%s | escalated=%s | %d/%d checks' % (
        'PASS' if not FAILS else 'FAIL', rep.get('token'), rep.get('r1_raised_rows'), rep.get('creep_rows_blocked_by_r1'),
        rep.get('escalated'), len(CHECKS) - len(FAILS), len(CHECKS)))
    return 0 if not FAILS else 1


def main():
    T0 = time.time()
    rep = {'gate': 'SIT-BIP-0002 R6.5-R1 (quorum intake: 2nd-highest of >=3 distinct reports, 1.25x epoch cap)',
           'rule': 'work = price/(cov-0.00005) per report (F8); admitted = 2nd-highest over >=3 distinct reports; new_ref = max(ref, min(ceil(admitted), ceil(1.25*ref)))'}
    try:
        f8 = load(F8_PATH, 'r1_f8')
    except Exception as e:
        ck('f8_module_loads', False, repr(e))
        return finish(rep, T0)
    ck('f8_literal_sha', f8.sha(F8_REF, F8_FIRST) == F8_SHA, f8.sha(F8_REF, F8_FIRST))
    ck('f8_first_formula', f8.firsts(F8_REF) == F8_FIRST)
    known = {f8.F6_SHA: f8.F6_REF, F8_SHA: F8_REF}
    rerat = f8.ratchet(f8.F6_REF, [f8.F7_REPORT], known)[0]
    ck('f8_rule_reproduces_f8', rerat == F8_REF, {a: (rerat[a], F8_REF[a]) for a in F8_REF if rerat[a] != F8_REF[a]})
    if FAILS:
        return finish(rep, T0)
    runs, run_info = [], {}
    for k in range(N_RUNS):
        rc, r, last, dt = run_f7(k)
        ok = (rc == 0 and isinstance(r, dict) and len(r.get('cov_vs_f6_price', {})) == 12
              and r.get('f7_table_sha256') == f8.F6_SHA)
        ck('f7_run%d_ok' % k, ok, (rc, last))
        run_info['run%d' % k] = {'rc': rc, 'runtime_s': dt, 'token': (r or {}).get('token'),
                                 'min_cov': (r or {}).get('min_cov'), 'drift_rows': (r or {}).get('drift_rows'),
                                 'max_stress_spread': (r or {}).get('max_stress_spread')}
        if ok:
            runs.append(r)
    rep['f7_runs'] = run_info
    if FAILS:
        return finish(rep, T0)
    reports = [{'prices': r['F7_REF'], 'cov': r['cov_vs_f6_price']} for r in runs]
    rep['cov_by_run'] = [r['cov_vs_f6_price'] for r in runs]
    per_run_work = [f8.report_work(x, known) for x in reports]
    maxw = {a: max(w[a] for w in per_run_work) for a in per_run_work[0]}
    bare_ref, bare_first = f8.ratchet(F8_REF, reports, known)
    r1_ref, r1_first, esc, adm = r1(f8, F8_REF, reports, known)
    ck('eleven_rows_admitted', len(adm) == 11 and 'QRUOV-1q127L3-aes' not in adm, sorted(adm))
    ck('r1_ge_f8', all(r1_ref[a] >= F8_REF[a] and r1_first[a] >= F8_FIRST[a] for a in F8_REF))
    ck('r1_le_bare_max', all(r1_ref[a] <= bare_ref[a] for a in F8_REF))
    ck('order_free_6_orders', all(r1(f8, F8_REF, list(p), known)[0] == r1_ref for p in itertools.permutations(reports)))
    ck('two_reports_raise_nothing', r1(f8, F8_REF, reports[:2], known)[0] == F8_REF)
    ck('three_copies_raise_nothing', r1(f8, F8_REF, [reports[0]] * 3, known)[0] == F8_REF)
    syn = [{'prices': dict(f8.F6_REF), 'cov': {'MAYO-2': 0.1, 'MAYO-1': 1.3 + i / 100.0}} for i in range(3)]
    s_new, _, s_esc, _ = r1(f8, F8_REF, syn, known)
    ck('synthetic_10x_capped_and_escalated', 'MAYO-2' in s_esc and s_new['MAYO-2'] == math.ceil(CAP * F8_REF['MAYO-2'])
       and s_new['MAYO-1'] == F8_REF['MAYO-1'], (s_esc, s_new['MAYO-2']))
    ck('idempotent_when_not_escalated', bool(esc) or r1(f8, r1_ref, reports, known)[0] == r1_ref)
    try:
        z_r1, zver = f8.z3_mix(r1_ref, adm)
        z_f8_q, _ = f8.z3_mix(F8_REF, adm)
        z_r1_max, _ = f8.z3_mix(r1_ref, maxw)
    except Exception as e:
        z_r1, z_f8_q, z_r1_max, zver = 'error', 'error', 'error', repr(e)
    ck('z3_r1_covers_quorum_work', z_r1 == 'unsat' or bool(esc), z_r1)
    raised = {a: [F8_REF[a], r1_ref[a]] for a in F8_REF if r1_ref[a] != F8_REF[a]}
    creep = {a: {'r1': r1_ref[a], 'bare_max': bare_ref[a]} for a in F8_REF if bare_ref[a] > r1_ref[a]}
    r1_sha = f8.sha(r1_ref, r1_first)
    rep.update({
        'quorum_work_wu': {a: round(float(w), 2) for a, w in sorted(adm.items())},
        'max_work_wu': {a: round(float(w), 2) for a, w in sorted(maxw.items())},
        'bare_max_ref': bare_ref,
        'creep_rows_blocked_by_r1': creep,
        'r1_raised_rows': raised,
        'escalated': esc,
        'z3': {'r1_vs_quorum_work': z_r1, 'f8_vs_quorum_work': z_f8_q, 'r1_vs_max_work_info': z_r1_max, 'version': zver},
        'R1_REF': r1_ref, 'R1_FIRST': r1_first, 'r1_table_sha256': r1_sha,
        'q31_first_spend': {'aes': r1_first['QRUOV-1q31L3-aes'], 'shake': r1_first['QRUOV-1q31L3-shake']},
        'token': 'R1_NO_RAISE' if not raised else 'R1_RAISE_ADMITTED',
        'red_team_handoff': 'Retime R1_REF (sha above) once with RT-Q3D.8 incl. q31 rows. External T-R65-F7-XCPU reports enter only through R1: >=3 distinct reports per CPU class, 2nd-highest admitted, 1.25x epoch cap, escalations retimed by Red-Team.',
        'scope': 'One host, 3 unchanged F7 runs (quiet + 2 shared-L3 stress each) as Core reports; anchor-relative work. Raise-only. 0 consensus bytes.'})
    return finish(rep, T0)


if __name__ == '__main__':
    sys.exit(main())
