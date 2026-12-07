#!/usr/bin/env python3
'''RT-Q3D.9 (Red-Team): forward-time the F6 candidate table that RT-Q3D.8 (T2346) printed.

Why. RT-Q3D.8 timed Architect's F5 table (sha 74cce98b...) in 1 quiet + 1 shared-L3 stress run and
returned RTQ3D8_F5_RAISE_REQUIRED: OV-Is needed 1,203 WU against F5's 1,148 (F5/need = 0.9543).
It printed the next table (sha ed2ef958...). That table has not been timed itself. Before Architect writes it as F6
literals, Red-Team times exactly that table with the same harness, so F6 is not frozen on a guess.

Gate.
  C1 rebuild the candidate from F5's on-disk literals: FROZEN_REF with OV-Is := 1203 and
     FIRST := max(F5 FIRST, ref). It must equal the T2346-printed table, and its sha256 must equal T2346's
     next_sha256 in full. It must be >= F5 on every row, differ from F5 only on OV-Is, and keep pkc pairs equal.
  T  import RT-Q3D.8 unchanged and point its F5P/F5_SHA16 at a temp file holding the candidate
     (FROZEN_REF, FROZEN_FIRST, F4_COVER_REF copied from F5). RT-Q3D.8 then runs every
     D1/T1/T2/Z check itself: RT-Q3D.5 unchanged in a shadow repo, 1 quiet + 1 shared-L3 stress run, and Z3
     all-20 mix at worst observed cost must be unsat.
Token RTQ3D9_F6_CANDIDATE_SEALED iff RT-Q3D.8 says SEALED on the candidate; otherwise
RTQ3D9_RAISE_REQUIRED, along with RT-Q3D.8's next table.
Exit 0 iff C1 holds and RT-Q3D.8 exits 0 (harness valid). The token carries the timing verdict.
Price-only; 0 consensus bytes. QRUOV-q31 remains unpriced (separate blocker). Single host.
'''
import contextlib, hashlib, importlib.util, io, json, shutil, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RT = ROOT / 'implementation' / 'redteam'
Q8 = RT / 'rt_q3d8_f5_forward_timing_gate.py'
F5P = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_f5_merged_covering_literals.py'
F5_SHA16 = '74cce98b2572762f'
T2346_NEXT_SHA = 'ed2ef958be91543f9c3d2bc810ae484d27f7251f79290990afa812d2250974ae'
PAIRS = (('OV-Ip-pkc', 'OV-Ip-pkc-skc'), ('OV-Is-pkc', 'OV-Is-pkc-skc'))
RAISE = {'OV-Is': 1203}
# Printed by RT-Q3D.8 at T2346 (next_ref / next_first).
EXPECT_REF = {'OV-Ip': 1146, 'OV-Is': 1203, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436,
              'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799,
              'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
EXPECT_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
                'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678,
                'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629}

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def tsha(ref, first):
    return hashlib.sha256(json.dumps({'ref': ref, 'first': first}, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()


def parse_inner(text):
    lines = text.strip().splitlines()
    if not lines:
        return None, ''
    last = lines[-1]
    body = lines[:-1]
    for s in range(len(body)):
        if not body[s].startswith('{'):
            continue
        for e in range(len(body) - 1, s - 1, -1):
            if body[e].rstrip().endswith('}'):
                try:
                    return json.loads('\n'.join(body[s:e + 1])), last
                except Exception:
                    break
    return None, last


def finish(report, token):
    report.update({'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS),
                   'failures': FAILS, 'token': token})
    print(json.dumps(report, indent=1, default=str))
    if FAILS:
        print('FAIL: RT-Q3D.9 | %s | %d/%d checks | %s' % (token, len(CHECKS) - len(FAILS), len(CHECKS), FAILS[:3]))
        sys.exit(1)
    print('PASS: RT-Q3D.9 | %s | runs_closed=%s/%s | raised=%s | next_sha16=%s | %d/%d checks'
          % (token, report.get('runs_closed'), report.get('runs'), report.get('raised_algs'),
             str(report.get('next_sha256'))[:16], len(CHECKS) - len(FAILS), len(CHECKS)))


def main():
    T0 = time.time()
    report = {'gate': 'RT-Q3D.9 (forward timing of the T2346-printed F6 candidate table)'}
    if not Q8.exists() or not F5P.exists():
        ck('sources_present', False, [str(Q8), str(F5P)])
        finish(report, 'RTQ3D9_INPUT_INVALID')
    spec = importlib.util.spec_from_file_location('q8_for_q9', str(Q8))
    q8 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(q8)
    report['source_sha256_16'] = {'RTQ3D8': q8.sha16(Q8), 'F5': q8.sha16(F5P)}

    # ---- C1: rebuild candidate from F5 on disk ----
    REF5 = q8.literal(F5P, 'FROZEN_REF')
    FIRST5 = q8.literal(F5P, 'FROZEN_FIRST')
    F4C = q8.literal(F5P, 'F4_COVER_REF')
    if not all(isinstance(x, dict) for x in (REF5, FIRST5, F4C)):
        ck('c1_f5_literals_readable', False)
        finish(report, 'RTQ3D9_INPUT_INVALID')
    ck('c1_f5_sha', tsha(REF5, FIRST5).startswith(F5_SHA16), tsha(REF5, FIRST5))
    cref = dict(REF5, **RAISE)
    cfirst = {a: max(FIRST5[a], cref[a]) for a in cref}
    csha = tsha(cref, cfirst)
    ck('c1_candidate_equals_t2346_print', cref == EXPECT_REF and cfirst == EXPECT_FIRST,
       {'ref_diff': {a: (cref.get(a), EXPECT_REF.get(a)) for a in set(cref) | set(EXPECT_REF) if cref.get(a) != EXPECT_REF.get(a)},
        'first_diff': {a: (cfirst.get(a), EXPECT_FIRST.get(a)) for a in set(cfirst) | set(EXPECT_FIRST) if cfirst.get(a) != EXPECT_FIRST.get(a)}})
    ck('c1_candidate_sha_full', csha == T2346_NEXT_SHA, csha)
    ck('c1_candidate_ge_f5', all(cref[a] >= REF5[a] and cfirst[a] >= FIRST5[a] for a in REF5))
    ck('c1_only_ovis_changed', sorted(a for a in REF5 if cref[a] != REF5[a] or cfirst[a] != FIRST5[a]) == ['OV-Is'])
    ck('c1_pairs_equal', all(cref[a] == cref[b] for a, b in PAIRS))
    report.update({'candidate_ref': cref, 'candidate_first': cfirst, 'candidate_sha256': csha,
                   'f5_ref': REF5})
    if FAILS:
        finish(report, 'RTQ3D9_INPUT_INVALID')

    # ---- T: RT-Q3D.8 unchanged, pointed at the candidate ----
    tmp = Path(tempfile.mkdtemp(prefix='rtq3d9_cand_'))
    cand = tmp / 'f6_candidate_literals.py'
    cand.write_text('# RT-Q3D.9 F6 candidate (T2346 next table, sha %s)\nFROZEN_REF = %r\nFROZEN_FIRST = %r\nF4_COVER_REF = %r\n'
                    % (csha, cref, cfirst, dict(F4C)))
    q8.F5P = cand
    q8.F5_SHA16 = csha[:16]
    buf = io.StringIO()
    rc = 0
    try:
        with contextlib.redirect_stdout(buf):
            try:
                q8.main()
            except SystemExit as e:
                rc = e.code if isinstance(e.code, int) else (0 if e.code is None else 1)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    inner, last = parse_inner(buf.getvalue())
    ck('t_q8_exit0', rc == 0, last)
    ck('t_q8_report_parsed', isinstance(inner, dict), buf.getvalue()[-400:])
    inner = inner or {}
    ck('t_q8_no_failures', not inner.get('failures') and not inner.get('checks_failed'),
       inner.get('failures') or inner.get('checks_failed'))
    ck('t_q8_timed_candidate', inner.get('f5_table_sha256') == csha, inner.get('f5_table_sha256'))
    for k in ('timed_core', 'stress_cores', 'stress_bandwidth', 'runs', 'runs_closed', 'per_run',
              'headroom_below_1', 'need_ref_wu', 'need_first_wu', 'f5_over_need_ref', 'next_ref',
              'next_first', 'next_sha256', 'raised_algs', 'z3'):
        report[k] = inner.get(k)
    report['candidate_over_need_ref'] = report.pop('f5_over_need_ref')
    report['q8_inner'] = {'token': inner.get('token'), 'checks': [inner.get('checks_passed'), inner.get('checks_total')],
                          'last_line': last}
    sealed = inner.get('token') == 'RTQ3D8_F5_SEALED' and not FAILS
    token = 'RTQ3D9_F6_CANDIDATE_SEALED' if sealed else 'RTQ3D9_RAISE_REQUIRED'
    report['veto_effect'] = (
        ('Price-table timing blocker closes once Architect writes candidate sha %s verbatim as F6 FROZEN_REF/FROZEN_FIRST. '
         'Veto remains on: QRUOV-q31 unpriced (148/256 relay payments), single-host basis (T-Q3D7-LLC-XCPU).' % csha[:16])
        if sealed else
        'Timing blocker stands: next_ref/next_first above is the next candidate; the q31 and cross-CPU blockers also stand.')
    report['open_blockers'] = ['QRUOV-1q31L3 aes/shake unpriced (G1 T2345 never ran)',
                               'single-host timing; cross-CPU T-Q3D7-LLC-XCPU open']
    if not sealed:
        report['open_blockers'].insert(0, 'R6.5 reference table not yet covering on this host')
    report['scope'] = ('RT-Q3D.8 imported unchanged; only its F5P/F5_SHA16 point at the C1-rebuilt candidate. '
                       '1 quiet + 1 shared-L3 stress run of unchanged RT-Q3D.5. 0 consensus bytes.')
    report['runtime_s'] = round(time.time() - T0, 2)
    finish(report, token)


if __name__ == '__main__':
    main()
