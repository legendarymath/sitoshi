#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-E3: re-run Red-Team's RT-Q3D.2 block gate at the live E2 charges.

T2291's RT-Q3D receipt priced stale Q4 charges (tau = 1). Red-Team then rewrote the gate in place as
RT-Q3D.2 (T2296): it AST-reads the frozen Q5 charges/tau from E1, runs Q5 and E1 live via
run_report(), and times a Q5 set and an E1 set. E2 (T2295) superseded E1's charges, so E3 tests the
live E2 prices without editing Red-Team's file:
  1. run E2 as a subprocess and take its final charge table (cf, cr, tau, load_factor);
  2. import RT-Q3D.2 unchanged and wrap only its run_report: Q5/E1 live reports are kept (r_hi,
     ml_k, slh_k) and cached across passes, but the E1 report's table is replaced by E2's rows, so
     RT-Q3D.2's 'E1' charge set IS the E2 charge set;
  3. RT-Q3D.2 builds and times its own spread / dense / rr blocks, Falcon baseline and
     Falcon-vs-Falcon noise control, and prices its composed fix
     C_ref = max(sig, Q5, slot, ceil(1471 * tau * max(r_hi, rho_block_max) * lf));
  4. if that fix exceeds an E2 charge, or any slot / frozen-v1.2 block breaks the 1.2x cap, apply the
     fix and re-time once (CPU affinity restored before pass 2);
  5. Z3: with measured per-check work w = 1471*rho*tau (anchors tau = 1), no real-valued mix of the
     10 candidates + ML-DSA-44 + SLH-DSA-128s with sum n*C <= 4,000,000 WU exceeds
     4,000,000*R_CAP Falcon-WU of work; halving the worst charge must make it sat.
Exit 0 iff E2 passes, RT-Q3D.2's harness is valid at the final charges with a parsed live Q5 report,
its slot carries exactly the E2/E3 charges, no slot or frozen-v1.2 block breaks the 1.2x cap, and both
Z3 results are as stated. Q5-set breaks are reported only (Q5 charges are superseded).
Price-only: enables nothing, 0 consensus bytes, v1.2 frozen.
'''
import contextlib, hashlib, importlib.util, io, json, os, subprocess, sys, time
from fractions import Fraction as Fr
from pathlib import Path
from z3 import Real, RealVal, Solver, Sum, get_version_string

ROOT = Path(__file__).resolve().parents[2]
E2 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_e2_block_shaped_enablement_gate.py'
RTQ3D = ROOT / 'implementation' / 'redteam' / 'rt_q3d_native_block_density_gate.py'
B, FA_W = 4_000_000, 1471
R_CAP = Fr(6, 5) / Fr(1179201, 1000000)
# RT-Q3D.1 raises printed by T2291 (Q4 fallback basis), from its receipt and table tail.
T2291_RAISES = {'MAYO-1': 1759, 'MAYO-2': 854, 'MAYO-3': 3814, 'OV-Ip-pkc': 2064,
                'OV-Ip-pkc-skc': 2063, 'OV-Is-pkc': 2275, 'OV-Is-pkc-skc': 2286,
                'QRUOV-1q127L3-aes': 2780}
CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, detail))
    return ok


def json_block(text):
    lines = text.splitlines()
    starts = [i for i, l in enumerate(lines) if l == '{']
    ends = [i for i, l in enumerate(lines) if l == '}']
    if not starts or not ends:
        raise ValueError('no JSON block in output')
    return json.loads(' '.join(lines[starts[0]:ends[-1] + 1]))


def finish(report, T0):
    report.update(checks_passed=len(CHECKS) - len(FAILS), checks_total=len(CHECKS), failures=FAILS,
                  runtime_s=round(time.time() - T0, 2))
    print(json.dumps(report, indent=1, default=str))
    tag = 'PASS' if not FAILS else 'FAIL'
    print('%s: SIT-BIP-0002 R6.5-E3 | %s | %d/%d checks | %s' % (
        tag, report.get('verdict'), len(CHECKS) - len(FAILS), len(CHECKS), report.get('line', '')))
    sys.exit(0 if not FAILS else 1)


def get_aff():
    try:
        return set(os.sched_getaffinity(0))
    except Exception:
        return None


def set_aff(a):
    if a:
        try:
            os.sched_setaffinity(0, a)
        except Exception:
            pass


def run_rtq3d(mod, rows, tag, cache):
    '''Run RT-Q3D.2 main() unchanged, with the E1 report table replaced by `rows`.'''
    orig = cache['orig']

    def patched(path, timeout=300):
        k = str(path)
        if k not in cache['runs']:
            cache['runs'][k] = orig(path, timeout)
        rep, src, tail = cache['runs'][k]
        if Path(path) == Path(mod.E1):
            rep = dict(rep or {})
            rep['table'] = [{'alg': a, 'charge_first_e1_wu': r['cf'], 'charge_ref_e1_wu': r['cr'],
                             'load_factor': str(r['lf'])} for a, r in rows.items()]
            src = '%s|e1_%s' % (tag, src)
        return rep, src, tail

    mod.run_report = patched
    buf, code = io.StringIO(), 0
    with contextlib.redirect_stdout(buf):
        try:
            mod.main()
        except SystemExit as e:
            code = e.code if isinstance(e.code, int) else 1
    out = buf.getvalue()
    if code:
        return None, out[-800:]
    try:
        return json_block(out), None
    except Exception as e:
        return None, 'parse: %s | %s' % (e, out[-400:])


def slot(t):
    return (t.get('by_set') or {}).get('E1')


def gated_breaks(rep):
    s = rep.get('sets', {})
    return list(s.get('E1', {}).get('breaks_cap', [])) + list(s.get('FROZEN_V12', {}).get('breaks_cap', []))


def check_pass(rep, rows_in, name, tag):
    ck(name + '_source', str(rep.get('charges_source', {}).get('e1_live', '')).startswith(tag),
       rep.get('charges_source'))
    algs = sorted(t['alg'] for t in rep.get('table', []))
    ck(name + '_covers_all_e2', algs == sorted(rows_in), algs)
    bad = [(t['alg'], (slot(t) or {}).get('charge_ref_wu'), rows_in[t['alg']]['cr'])
           for t in rep.get('table', []) if t['alg'] in rows_in
           and (slot(t) is None or slot(t)['charge_ref_wu'] != rows_in[t['alg']]['cr'])]
    ck(name + '_slot_charges_match', not bad, bad)
    ck(name + '_z3_premises', rep.get('z3', {}).get('q5_lemma_same_ratio') == 'unsat'
       and rep.get('z3', {}).get('split_price_work_ratio') == 'sat', rep.get('z3'))


def z3_mix(entries, halve=None):
    s = Solver()
    n = {a: Real('n_' + a) for a in entries}
    for v in n.values():
        s.add(v >= 0)
    C = {a: (Fr(e['C']) / 2 if a == halve else Fr(e['C'])) for a, e in entries.items()}
    s.add(Sum([n[a] * RealVal(str(C[a])) for a in n]) <= B)
    s.add(Sum([n[a] * RealVal(str(e['w'])) for a, e in entries.items()]) > RealVal(str(B * R_CAP)))
    return str(s.check())


def main():
    T0 = time.time()
    report = {'gate': 'SIT-BIP-0002 R6.5-E3 (RT-Q3D.2 re-run at live E2 charges)'}
    p = subprocess.run([sys.executable, str(E2)], cwd=str(ROOT), capture_output=True, text=True, timeout=600)
    e2 = {}
    try:
        e2 = json_block(p.stdout)
    except Exception as e:
        ck('e2_parse', False, str(e)[:120])
    ck('e2_rc0', p.returncode == 0, p.returncode)
    ck('e2_verdict', e2.get('verdict') == 'SIT0002_E2_BLOCK_SHAPED_PRICED', e2.get('verdict'))
    rows = {}
    for r in e2.get('table', []):
        try:
            rows[r['alg']] = {'cf': int(r['charge_first_e2_wu']), 'cr': int(r['charge_ref_e2_wu']),
                              'tau': Fr(str(r['tau_q5'])), 'lf': Fr(str(r['load_factor']))}
        except Exception as e:
            ck('e2_row_parse:' + str(r.get('alg')), False, str(e)[:80])
    ck('e2_10_candidates', len(rows) == 10, sorted(rows))
    cover = {}
    for a, w in T2291_RAISES.items():
        c = rows.get(a, {}).get('cr')
        cover[a] = {'t2291_rtq3d1_wu_q4_basis': w, 'e2_ref_wu': c}
        ck('e2_covers_t2291_raise:' + a, c is not None and c >= w, (c, w))
    report['t2291_raise_vs_e2'] = cover
    if FAILS:
        report['verdict'] = 'E3_E2_INPUT_INVALID'
        finish(report, T0)

    report['rtq3d_sha256'] = hashlib.sha256(RTQ3D.read_bytes()).hexdigest()
    spec = importlib.util.spec_from_file_location('rt_q3d_gate', str(RTQ3D))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for attr in ('main', 'run_report', 'E1', 'Q5'):
        ck('rtq3d_has_' + attr, hasattr(mod, attr))
    if FAILS:
        report['verdict'] = 'E3_RTQ3D_INTERFACE_CHANGED'
        finish(report, T0)

    cache = {'orig': mod.run_report, 'runs': {}}
    aff = get_aff()
    p1, err = run_rtq3d(mod, rows, 'e2_live_T2295', cache)
    ck('rtq3d_pass1_harness', p1 is not None, err)
    if p1 is None:
        report['verdict'] = 'E3_RTQ3D_HARNESS_FAILED'
        finish(report, T0)
    q5run = cache['runs'].get(str(mod.Q5))
    ck('rtq3d_q5_live_parsed', q5run is not None and q5run[0] is not None, q5run[1] if q5run else None)
    e1run = cache['runs'].get(str(mod.E1))
    report['e1_live_src'] = e1run[1] if e1run else None
    check_pass(p1, rows, 'rtq3d_pass1', 'e2_live_T2295')
    tau_bad = [(t['alg'], t.get('tau_q5'), float(rows[t['alg']]['tau'])) for t in p1['table'] if t['alg'] in rows
               and (t.get('tau_q5') is None or abs(float(t['tau_q5']) - float(rows[t['alg']]['tau'])) > 1e-4)]
    ck('rtq3d_tau_matches_e2', not tau_bad, tau_bad)

    raises1 = {t['alg']: (int(t['charge_ref_rtq3d2_wu']), int(t['charge_first_rtq3d2_wu'])) for t in p1['table']
               if t['alg'] in rows and int(t['charge_ref_rtq3d2_wu']) > rows[t['alg']]['cr']}
    final_rows = {a: dict(r) for a, r in rows.items()}
    for a, (cr, cf) in raises1.items():
        final_rows[a]['cr'] = cr
        final_rows[a]['cf'] = max(final_rows[a]['cf'], cf, cr)
    p1_breaks = gated_breaks(p1)
    final, passes = p1, 1
    if raises1 or p1_breaks:
        set_aff(aff)
        p2, err = run_rtq3d(mod, final_rows, 'e3_raised', cache)
        ck('rtq3d_pass2_harness', p2 is not None, err)
        if p2 is None:
            report['verdict'] = 'E3_RTQ3D_HARNESS_FAILED'
            finish(report, T0)
        check_pass(p2, final_rows, 'rtq3d_pass2', 'e3_raised')
        final, passes = p2, 2
    unretimed = {}
    if passes == 2:
        for t in final['table']:
            a = t['alg']
            if a in final_rows and int(t['charge_ref_rtq3d2_wu']) > final_rows[a]['cr']:
                unretimed[a] = int(t['charge_ref_rtq3d2_wu'])
                final_rows[a]['cr'] = int(t['charge_ref_rtq3d2_wu'])
                final_rows[a]['cf'] = max(final_rows[a]['cf'], int(t['charge_first_rtq3d2_wu']),
                                          final_rows[a]['cr'])
    final_breaks = gated_breaks(final)
    ck('final_no_cap_break', not final_breaks, final_breaks)

    entries, per_alg = {}, []
    for t in final['table']:
        a = t['alg']
        if a not in final_rows:
            continue
        C = final_rows[a]['cr']
        w = FA_W * Fr(str(t['rho_block_max'])) * rows[a]['tau']
        entries[a] = {'C': C, 'w': w}
        sl = slot(t) or {'shapes': []}
        radv = max((s['R_adv'] for s in sl['shapes'] if s.get('R_adv') is not None), default=None)
        per_alg.append({'alg': a, 'frozen_v12': False, 'e2_ref_wu': rows[a]['cr'], 'e2_first_wu': rows[a]['cf'],
                        'e3_ref_wu': C, 'e3_first_wu': final_rows[a]['cf'],
                        'rtq3d2_fix_ref_wu': t['charge_ref_rtq3d2_wu'], 'tau': t.get('tau_q5'),
                        'load_factor': t.get('load_factor_e1'), 'r_hot_q5_live': t.get('r_hot_q5_live'),
                        'rho_block_max': t['rho_block_max'], 'work_over_charge': round(float(w / C), 4),
                        'R_adv_max_slot': radv,
                        'slot_shape_verdicts': {s['shape']: s['verdict'] for s in sl['shapes']}})
    for an in final.get('anchors_v12', []):
        a, C = an['alg'], int(an['frozen_ref_wu'])
        w = FA_W * Fr(str(an['rho_block_max']))
        entries[a] = {'C': C, 'w': w}
        radv = max((s['R_adv'] for s in an['shapes'] if s.get('R_adv') is not None), default=None)
        per_alg.append({'alg': a, 'frozen_v12': True, 'e3_ref_wu': C, 'rho_block_max': an['rho_block_max'],
                        'need_wu_rtq3d2': an.get('need_wu_rtq3d2'), 'frozen_covers': an.get('frozen_covers'),
                        'work_over_charge': round(float(w / C), 4), 'R_adv_max_slot': radv,
                        'slot_shape_verdicts': {s['shape']: s['verdict'] for s in an['shapes']}})
    ck('z3_entries_12', len(entries) == 12, sorted(entries))
    worst = max(entries, key=lambda a: entries[a]['w'] / entries[a]['C'])
    zm = z3_mix(entries)
    zc = z3_mix(entries, halve=worst)
    ck('z3_mix_unsat', zm == 'unsat', zm)
    ck('z3_control_halved_sat', zc == 'sat', (worst, zc))

    changed = {a: (rows[a]['cr'], final_rows[a]['cr']) for a in rows if final_rows[a]['cr'] != rows[a]['cr']}
    if FAILS:
        verdict = 'E3_RTQ3D_OPEN'
    elif not changed:
        verdict = 'SIT0002_E3_RTQ3D_HOLDS_AT_E2_CHARGES'
    else:
        verdict = 'SIT0002_E3_RTQ3D_HOLDS_AFTER_RAISE'
    report.update({
        'verdict': verdict, 'rtq3d_passes': passes,
        'rtq3d_pass1_verdict': p1['verdict'], 'rtq3d_final_verdict': final['verdict'],
        'pass1_gated_breaks': p1_breaks, 'pass1_q5_set_breaks_reported_only': p1['sets']['Q5']['breaks_cap'],
        'pass1_raises': {a: v[0] for a, v in raises1.items()},
        'unretimed_pass2_raises': unretimed, 'charges_changed_vs_e2': changed,
        'final_gated_breaks': final_breaks, 'final_status_by_set': final.get('status_by_charge_set'),
        'final_exceeds_all_falcon_slot': final['sets']['E1']['exceeds_all_falcon'],
        'frozen_v12_short': final.get('frozen_v12_short'),
        'falcon_ctrl_noise': final.get('falcon_ctrl_noise'), 'pinned_cpu': final.get('pinned_cpu'),
        'R_cap': round(float(R_CAP), 6),
        'worst_work_over_charge': [worst, round(float(entries[worst]['w'] / entries[worst]['C']), 4)],
        'per_alg': sorted(per_alg, key=lambda x: (x['frozen_v12'], x['e3_ref_wu'])),
        'z3': {'mix_real_relaxation': zm, 'control_halved': zc, 'control_alg': worst, 'version': get_version_string()},
        'scope': 'One host, one pinned core (RT-Q3D.2 pinning), liboqs via compiled C. RT-Q3D.2 source imported unchanged; only its run_report is wrapped: live Q5/E1 reports kept (r_hi, ml_k, slh_k) and cached across passes, E1 table replaced by E2 live rows (load_factor and tau rounded to 4 dp by E2). Gate is on the E1 slot (= E2/E3 charges) and frozen v1.2 anchors; Q5-set results reported only. Unretimed pass-2 raises only remove checks from a block. Price-only; enables nothing; 0 consensus bytes; v1.2 frozen. Cross-CPU via T-Q3D-NATIVE-XCPU / T-E1-SMT-LOAD-XCPU. No Core acceptance test.'})
    report['line'] = 'passes %d | pass1 %s gated breaks %d raises %s | final gated breaks %d | changed %s | worst w/C %s %.4f (cap %.5f) | z3 %s control %s' % (
        passes, p1['verdict'], len(p1_breaks), sorted((a, v[0]) for a, v in raises1.items()), len(final_breaks),
        sorted(changed.items()), worst, float(entries[worst]['w'] / entries[worst]['C']), float(R_CAP), zm, zc)
    finish(report, T0)


if __name__ == '__main__':
    main()
