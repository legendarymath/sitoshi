#!/usr/bin/env python3
'''RT-Q3D.13 (Red-Team): seal rerun of RT-Q3D.11 on the F10 table (sha16 c7357f17e5963429).

F10 (T2381) priced q31-SHAKE at ceil(1.01 x RT-Q3D.11 admitted) = 41,293 ref / 41,363 first WU and left the
other 11 rows at F9. RT-Q3D.12 (T2379) built a pooled-max table (SEAL, sha16 0c4bfddcecfd5ab7, SHAKE
40,992 / 41,060). F10 >= SEAL on every row, so Red-Team takes F10 instead of asking for a 13th table,
provided F10 survives fresh retimes. This gate runs the rerun that F10's handoff asks for:

  I   F9, SEAL and F10 literals re-hash to their printed sha16s; F10 literals match the F10 draft module;
      F10 >= SEAL >= F9 row by row; 11 rows of F10 equal F9.
  A,B RT-Q3D.11 is executed twice in fresh subprocesses with only two module constants rebound:
      T2367_CHANGED = F10 q31 rows and NEXT_SHA16 = F10 sha16. RT-Q3D.11's own sha check, quorum rule
      (2nd-highest of >= 3 distinct non-void reports), stressor-alive check and Z3 mix test are unchanged.
  C   Both invocations must print RTQ3D11_NEXT_SEALED with a valid stress phase, and each admitted value
      must be <= F10. The worst single report is printed against F10 as a stricter diagnostic margin.
  Z   Z3 with per-item work = max(admitted A, admitted B, RT-Q3D.12 pooled max): no mix of the 4 q31 items
      charged <= 4,000,000 WU at F10 may exceed 4,000,000 WU of work (unsat). The same test with work = the
      worst single report is reported as a diagnostic. Control: the SHAKE first-spend item charged 3% below
      its work must admit an over-budget block (sat).
Tokens: RTQ3D13_F10_SEALED | RTQ3D13_F10_RAISE_REQUIRED | RTQ3D13_QUIET_ONLY | RTQ3D13_INPUT_INVALID.
One host. Cross-CPU evidence (T-412, T-R65-F9-XCPU) is out of scope and keeps the veto in place.
0 consensus bytes.
'''
import hashlib, importlib.util, json, math, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
Q11 = ROOT / 'implementation' / 'redteam' / 'rt_q3d11_q31_native_quorum_seal_gate.py'
F10_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_f10_rtq3d11_headroom_seal.py'
B = 4_000_000
QA, QS = 'QRUOV-1q31L3-aes', 'QRUOV-1q31L3-shake'
Q31 = (QA, QS)
F9_SHA16 = '3b445368b3813547'
SEAL12_SHA16 = '0c4bfddcecfd5ab7'
F10_SHA16 = 'c7357f17e5963429'

# T2372 printed F9 table.
F9_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436,
          'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629,
          'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 40846}
F9_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
            'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460,
            'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 40861}
# T2379 printed RT-Q3D.12 SEAL and T2381 printed F10 (only the SHAKE row differs from F9).
SEAL12_REF = dict(F9_REF, **{QS: 40992})
SEAL12_FIRST = dict(F9_FIRST, **{QS: 41060})
F10_REF = dict(F9_REF, **{QS: 41293})
F10_FIRST = dict(F9_FIRST, **{QS: 41363})
# RT-Q3D.12 printed pool maxima (need_ref, need_first); the aes need_first max was truncated in print.
POOL12_MAX = {QA: (5216, None), QS: (40992, 41060)}

DRIVER = chr(10).join([
    'import importlib.util, json, sys',
    'spec = importlib.util.spec_from_file_location(sys.argv[4], sys.argv[1])',
    'm = importlib.util.module_from_spec(spec)',
    'spec.loader.exec_module(m)',
    'm.T2367_CHANGED = {k: tuple(v) for k, v in json.loads(sys.argv[2]).items()}',
    'm.NEXT_SHA16 = sys.argv[3]',
    'm.main()',
])

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:300]))
    return ok


def tsha(ref, first):  # identical to RT-Q3D.10 tsha
    return hashlib.sha256(json.dumps({'ref': ref, 'first': first}, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def cup101(x):
    return -((-x * 101) // 100)


def run_q11(tag):
    t = time.time()
    changed = {QA: [F10_REF[QA], F10_FIRST[QA]], QS: [F10_REF[QS], F10_FIRST[QS]]}
    try:
        p = subprocess.run([sys.executable, '-c', DRIVER, str(Q11), json.dumps(changed), F10_SHA16,
                            'rt_q3d11_for_q13_' + tag], cwd=str(ROOT), capture_output=True, text=True,
                           timeout=420)
    except subprocess.TimeoutExpired:
        return None, {'tag': tag, 'error': 'timeout'}
    rep = None
    for line in p.stdout.splitlines():
        s = line.strip()
        if s.startswith('{') and 'RT-Q3D.11' in s:
            try:
                rep = json.loads(s)
            except Exception:
                pass
    meta = {'tag': tag, 'rc': p.returncode, 'wall_s': round(time.time() - t, 1),
            'token': rep.get('token') if rep else None,
            'q11_failures': (rep or {}).get('failures'),
            'stderr_tail': p.stderr.strip().splitlines()[-3:] if (p.returncode or rep is None) else []}
    return rep, meta


def reports_of(rep):
    '''Non-void q31 reports from one RT-Q3D.11 invocation: {row: [(label, need_ref, need_first)]}.'''
    noise = rep.get('noise') or []
    prn = rep.get('per_report_need') or {}
    out = {a: [] for a in Q31}
    for a in Q31:
        for i, r in enumerate(prn.get(a) or []):
            void = bool(noise[i][3]) if i < len(noise) else True
            if void:
                continue
            out[a].append(('%s/%s' % (r[0], r[1]), int(r[2]), int(r[3])))
    return out


def z3_mix(z3, items):
    s = z3.Solver()
    ns = [z3.Int('n%d' % i) for i in range(len(items))]
    for n in ns:
        s.add(n >= 0)
    s.add(z3.Sum([n * c for n, (_, c, _) in zip(ns, items)]) <= B)
    s.add(z3.Sum([n * w for n, (_, _, w) in zip(ns, items)]) > B)
    return str(s.check())


def items_at(ref, first, work):
    out = []
    for a in Q31:
        out.append((a + '/ref', ref[a], work[a][0]))
        out.append((a + '/first', first[a], work[a][1]))
    return out


def fin(report, token):
    report.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS),
                   'failures': FAILS, 'token': token})
    print(json.dumps(report, separators=(',', ':'), default=str))
    if report.get('next_ref'):
        print('NEXT13_REF = %r' % (report['next_ref'],))
        print('NEXT13_FIRST = %r' % (report['next_first'],))
    print('%s: RT-Q3D.13 | %s | f10_sha16=%s | q11_tokens=%s | margin_worst=%s | %d/%d checks' % (
        'FAIL' if FAILS else 'PASS', token, F10_SHA16, report.get('q11_tokens'),
        report.get('margin_vs_worst_report'), len(CHECKS) - len(FAILS), len(CHECKS)))
    sys.exit(1 if FAILS else 0)


def main():
    T0 = time.time()
    report = {'gate': 'RT-Q3D.13 (RT-Q3D.11 seal rerun on F10 headroom table)'}

    # ---- I ----
    ck('i_q11_present', Q11.exists(), str(Q11))
    ck('i_f10_draft_present', F10_PATH.exists(), str(F10_PATH))
    shas = {'f9': tsha(F9_REF, F9_FIRST), 'seal12': tsha(SEAL12_REF, SEAL12_FIRST), 'f10': tsha(F10_REF, F10_FIRST)}
    ck('i_f9_sha16', shas['f9'].startswith(F9_SHA16), shas['f9'])
    ck('i_seal12_sha16', shas['seal12'].startswith(SEAL12_SHA16), shas['seal12'])
    ck('i_f10_sha16', shas['f10'].startswith(F10_SHA16), shas['f10'])
    ck('i_f10_ge_seal12_ge_f9', all(F10_REF[a] >= SEAL12_REF[a] >= F9_REF[a] and
                                    F10_FIRST[a] >= SEAL12_FIRST[a] >= F9_FIRST[a] for a in F9_REF))
    ck('i_f10_eleven_rows_eq_f9', all((F10_REF[a], F10_FIRST[a]) == (F9_REF[a], F9_FIRST[a])
                                      for a in F9_REF if a != QS))
    if F10_PATH.exists():
        try:
            spec = importlib.util.spec_from_file_location('f10_for_q13', str(F10_PATH))
            fm = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(fm)
            ck('i_f10_draft_literals', fm.F9_REF == F9_REF and fm.F9_FIRST == F9_FIRST and len(fm.F10_PIN) == 1
               and tuple(fm.F10_PIN[QS]) == (F10_REF[QS], F10_FIRST[QS]), getattr(fm, 'F10_PIN', None))
        except Exception as e:
            ck('i_f10_draft_literals', False, repr(e))
    report['table_sha256'] = shas
    if FAILS:
        fin(report, 'RTQ3D13_INPUT_INVALID')

    # ---- A, B ----
    repA, metaA = run_q11('A')
    repB, metaB = run_q11('B')
    report['q11_runs'] = [metaA, metaB]
    ck('r_both_invocations_reported', repA is not None and repB is not None, [metaA, metaB])
    if FAILS:
        fin(report, 'RTQ3D13_INPUT_INVALID')
    for tag, rep in (('A', repA), ('B', repB)):
        ck('r_%s_f10_sha_accepted' % tag, str(rep.get('next_sha256', '')).startswith(F10_SHA16),
           rep.get('next_sha256'))
        ck('r_%s_q11_checks_clean' % tag, not rep.get('failures'), rep.get('failures'))
    if FAILS:
        fin(report, 'RTQ3D13_INPUT_INVALID')
    stress = [bool(repA.get('stress_available')), bool(repB.get('stress_available'))]
    toks = [repA.get('token'), repB.get('token')]
    rA, rB = reports_of(repA), reports_of(repB)
    ck('r_reports_present', all(rA[a] and rB[a] for a in Q31), {a: [len(rA[a]), len(rB[a])] for a in Q31})
    if FAILS:
        fin(report, 'RTQ3D13_INPUT_INVALID')

    # ---- C ----
    allr = {a: rA[a] + rB[a] for a in Q31}
    worst = {a: [max(r[1] for r in allr[a]), max(r[2] for r in allr[a])] for a in Q31}
    margin_worst = {a: [F10_REF[a] - worst[a][0], F10_FIRST[a] - worst[a][1]] for a in Q31}
    adm = {'A': repA.get('admitted_q31') or {}, 'B': repB.get('admitted_q31') or {}}
    adm_ok = all(v.get(a) and v[a][0] is not None and v[a][1] is not None for v in adm.values() for a in Q31)
    adm_max = {a: [max(v[a][0] for v in adm.values()), max(v[a][1] for v in adm.values())] for a in Q31} if adm_ok else None
    adm_covered = bool(adm_ok) and all(adm_max[a][0] <= F10_REF[a] and adm_max[a][1] <= F10_FIRST[a] for a in Q31)

    # ---- Z ----
    import z3
    work_adm, work_worst = {}, {}
    for a in Q31:
        pr, pf = POOL12_MAX[a]
        if adm_ok:
            wr = max(adm_max[a][0], pr)
            work_adm[a] = (wr, max([adm_max[a][1], wr] + ([pf] if pf is not None else [])))
        work_worst[a] = (worst[a][0], max(worst[a][1], worst[a][0]))
    z_adm = z3_mix(z3, items_at(F10_REF, F10_FIRST, work_adm)) if adm_ok else None
    z_worst = z3_mix(z3, items_at(F10_REF, F10_FIRST, work_worst))
    wctl = work_adm[QS][1] if adm_ok else work_worst[QS][1]
    cctl = math.ceil(wctl * 97 / 100)
    s2, x = z3.Solver(), z3.Int('x')
    s2.add(x >= 1, x * cctl <= B, x * wctl > B)
    ctrl = str(s2.check())
    ck('z_ctrl_3pct_under_sat', ctrl == 'sat', (cctl, wctl, ctrl))

    # ---- verdict ----
    sealed_q11 = all(t == 'RTQ3D11_NEXT_SEALED' for t in toks)
    if not all(stress):
        token = 'RTQ3D13_QUIET_ONLY'
    elif sealed_q11 and adm_covered and z_adm == 'unsat':
        token = 'RTQ3D13_F10_SEALED'
    else:
        token = 'RTQ3D13_F10_RAISE_REQUIRED'
    next_ref = next_first = None
    if token == 'RTQ3D13_F10_RAISE_REQUIRED' and adm_ok:
        next_ref, next_first = dict(F10_REF), dict(F10_FIRST)
        for a in Q31:
            if adm_max[a][0] > F10_REF[a] or adm_max[a][1] > F10_FIRST[a]:
                next_ref[a] = max(F10_REF[a], cup101(adm_max[a][0]))
                next_first[a] = max(F10_FIRST[a], next_ref[a], cup101(adm_max[a][1]))
    veto = {
        'RTQ3D13_F10_SEALED': 'On this host F10 (sha16 %s) covered two fresh RT-Q3D.11 invocations with a live stress '
                              'phase. Red-Team lifts the single-host q31 timing blocker and accepts F10 in place of '
                              'SEAL. Veto stands ONLY on cross-CPU evidence (T-412, T-R65-F9-XCPU).' % F10_SHA16,
        'RTQ3D13_F10_RAISE_REQUIRED': 'A fresh admitted value exceeded F10 despite the 1%% headroom: drift, not noise. '
                                      'Timing blocker stands; NEXT13 applies rule H once more (raise-only).',
        'RTQ3D13_QUIET_ONLY': 'At least one invocation had no valid stress phase; cannot seal. Timing blocker stands.',
    }[token]
    shake_first = {'f9': B // F9_FIRST[QS], 'seal12': B // SEAL12_FIRST[QS], 'f10': B // F10_FIRST[QS]}
    if next_first:
        shake_first['next13'] = B // next_first[QS]
    report.update({
        'stress_available': stress, 'q11_tokens': toks,
        'fresh_counts': {a: [len(rA[a]), len(rB[a])] for a in Q31},
        'fresh_A': rA, 'fresh_B': rB,
        'admitted': adm, 'admitted_max': adm_max, 'admitted_covered_by_f10': adm_covered,
        'worst_report': worst, 'margin_vs_worst_report': margin_worst,
        'f10_headroom_over_seal12': {QS: [F10_REF[QS] - SEAL12_REF[QS], F10_FIRST[QS] - SEAL12_FIRST[QS]]},
        'z3': {'f10_admitted_work': z_adm, 'f10_worst_report_work_diag': z_worst, 'ctrl_3pct_under': ctrl,
               'version': z3.get_version_string()},
        'shake_only_first_spend_cap': shake_first,
        'aes_note': 'q31-AES first spend stays 23,802 WU (wire-bound); AES block capacity 148 is unaffected.',
        'next_ref': next_ref, 'next_first': next_first,
        'next_sha16': tsha(next_ref, next_first)[:16] if next_ref else None,
        'veto_effect': veto,
        'scope': 'One host. RT-Q3D.11 executed unchanged twice as subprocesses with only T2367_CHANGED and '
                 'NEXT_SHA16 rebound to F10. Cross-CPU drift is not covered. 0 consensus bytes.',
        'runtime_s': round(time.time() - T0, 1)})
    fin(report, token)


if __name__ == '__main__':
    main()
