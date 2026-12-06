#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-E4: freeze the T2302 E3 reference charges as fixed constants and re-time them
under Red-Team's RT-Q3D.2 block gate, unchanged.

Why: E2 and E3 recompute charges from live timing on every run, so the cleared price can drift
between runs, as the stale Q4 table did in T2291. E4 pins the E3 result (T2302, pass 2, 0 gated
breaks) as constants and asks RT-Q3D.2 whether those exact constants hold:
  1. run E2 live only to obtain load factors and first-spend floors (never the reference price);
  2. import E3's run_rtq3d wrapper and RT-Q3D.2 unchanged; inject FROZEN_REF into RT-Q3D.2's E1
     slot; RT-Q3D.2 builds/times its own spread, dense and rr 4 MWU blocks, all-Falcon baseline,
     Falcon-vs-Falcon noise control and frozen v1.2 ML-DSA-44 / SLH-DSA-128s anchors;
  3. gate: 0 cap breaks in the slot and the anchors; RT-Q3D.2's own fix rule must not ask for more
     than FROZEN_REF*(1+tol), with tol = max(0.02, measured Falcon noise);
  4. Z3: no real-valued mix of the 10 frozen candidates + 2 anchors within 4,000,000 WU exceeds
     the cap; halving the worst charge must be sat;
  5. QRUOV binding: only QRUOV-1q127L3-aes is priced. Every other enabled liboqs QRUOV profile
     (including the q31 profiles measured in the T2299/T2303 relay blocks) is listed as unpriced
     and is not enableable;
  6. record the SHA-256 of E1, E2, E3, Q5 and RT-Q3D.2 so any later edit invalidates this freeze.
Price-only: enables nothing, 0 consensus bytes, v1.2 frozen.
'''
import hashlib, importlib.util, json, subprocess, sys, time
from fractions import Fraction as Fr
from pathlib import Path
from z3 import get_version_string

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / 'specs' / 'drafts'
E1 = D / 'sit_bip_0002_r6_5_e1_smt_loaded_enablement_gate.py'
E2 = D / 'sit_bip_0002_r6_5_e2_block_shaped_enablement_gate.py'
E3 = D / 'sit_bip_0002_r6_5_e3_rtq3d_rerun_at_e2_charges.py'
RTQ3D = ROOT / 'implementation' / 'redteam' / 'rt_q3d_native_block_density_gate.py'
B, FA_W, ML_REF = 4_000_000, 1471, 3907
R_CAP = Fr(6, 5) / Fr(1179201, 1000000)
# Final E3 reference charges, T2302 receipt line 'changed' (+ QRUOV unchanged from E2 T2295).
FROZEN_REF = {'OV-Ip': 782, 'OV-Is': 1027, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2370,
              'OV-Ip-pkc-skc': 2430, 'OV-Is-pkc': 2756, 'OV-Is-pkc-skc': 2799,
              'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
QRUOV_PRICED = 'QRUOV-1q127L3-aes'
TAG = 'e4_frozen_T2302'
CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, detail))
    return ok


def sha(p):
    try:
        return hashlib.sha256(Path(p).read_bytes()).hexdigest()
    except Exception:
        return None


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def finish(report, T0):
    report.update(checks_passed=len(CHECKS) - len(FAILS), checks_total=len(CHECKS), failures=FAILS,
                  runtime_s=round(time.time() - T0, 2))
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-E4 | %s | %d/%d checks | %s' % (
        'PASS' if not FAILS else 'FAIL', report.get('verdict'), len(CHECKS) - len(FAILS), len(CHECKS),
        report.get('line', '')))
    sys.exit(0 if not FAILS else 1)


def main():
    T0 = time.time()
    report = {'gate': 'SIT-BIP-0002 R6.5-E4 (frozen E3 charges under unchanged RT-Q3D.2)',
              'frozen_ref_wu': FROZEN_REF}
    e3 = load(E3, 'sit_e3')
    for attr in ('run_rtq3d', 'json_block', 'gated_breaks', 'slot', 'z3_mix'):
        ck('e3_has_' + attr, hasattr(e3, attr))
    if FAILS:
        report['verdict'] = 'E4_E3_INTERFACE_CHANGED'
        finish(report, T0)

    p = subprocess.run([sys.executable, str(E2)], cwd=str(ROOT), capture_output=True, text=True, timeout=900)
    e2 = {}
    try:
        e2 = e3.json_block(p.stdout)
    except Exception as ex:
        ck('e2_parse', False, str(ex)[:120])
    ck('e2_rc0', p.returncode == 0, p.returncode)
    live = {}
    for r in e2.get('table', []):
        try:
            live[r['alg']] = {'cf': int(r['charge_first_e2_wu']), 'cr': int(r['charge_ref_e2_wu']),
                              'lf': Fr(str(r['load_factor'])), 'tau': Fr(str(r['tau_q5']))}
        except Exception as ex:
            ck('e2_row:' + str(r.get('alg')), False, str(ex)[:80])
    ck('e2_algs_equal_frozen', sorted(live) == sorted(FROZEN_REF), sorted(live))
    if FAILS:
        report['verdict'] = 'E4_E2_INPUT_INVALID'
        finish(report, T0)
    rows = {a: {'cr': FROZEN_REF[a], 'cf': max(live[a]['cf'], FROZEN_REF[a]), 'lf': live[a]['lf']}
            for a in FROZEN_REF}

    mod = load(RTQ3D, 'rt_q3d_gate_e4')
    for attr in ('main', 'run_report', 'E1', 'Q5'):
        ck('rtq3d_has_' + attr, hasattr(mod, attr))
    if FAILS:
        report['verdict'] = 'E4_RTQ3D_INTERFACE_CHANGED'
        finish(report, T0)
    report['source_sha256'] = {'E1': sha(E1), 'E2': sha(E2), 'E3': sha(E3), 'Q5': sha(mod.Q5),
                               'RTQ3D2': sha(RTQ3D)}
    ck('source_hashes_present', all(report['source_sha256'].values()), report['source_sha256'])

    cache = {'orig': mod.run_report, 'runs': {}}
    rep, err = e3.run_rtq3d(mod, rows, TAG, cache)
    ck('rtq3d_harness', rep is not None, err)
    if rep is None:
        report['verdict'] = 'E4_RTQ3D_HARNESS_FAILED'
        finish(report, T0)
    q5run = cache['runs'].get(str(mod.Q5))
    ck('rtq3d_q5_live_parsed', q5run is not None and q5run[0] is not None)
    ck('rtq3d_slot_source_is_frozen',
       str(rep.get('charges_source', {}).get('e1_live', '')).startswith(TAG), rep.get('charges_source'))
    table = {t['alg']: t for t in rep.get('table', [])}
    ck('rtq3d_covers_all_frozen', sorted(a for a in table if a in FROZEN_REF) == sorted(FROZEN_REF))
    bad = [(a, (e3.slot(table[a]) or {}).get('charge_ref_wu'), FROZEN_REF[a]) for a in FROZEN_REF
           if a in table and (e3.slot(table[a]) or {}).get('charge_ref_wu') != FROZEN_REF[a]]
    ck('rtq3d_slot_equals_frozen', not bad, bad)
    breaks = e3.gated_breaks(rep)
    ck('no_cap_break_slot_or_anchors', not breaks, breaks)

    noise = rep.get('falcon_ctrl_noise')
    noise = float(noise) if isinstance(noise, (int, float)) else 0.0
    tol = max(0.02, noise)
    per_alg, entries, over = [], {}, []
    for a in sorted(FROZEN_REF, key=FROZEN_REF.get):
        t = table.get(a)
        if t is None:
            continue
        fix = int(t['charge_ref_rtq3d2_wu'])
        tau = Fr(str(t.get('tau_q5') if t.get('tau_q5') is not None else live[a]['tau']))
        w = FA_W * Fr(str(t['rho_block_max'])) * tau
        C = FROZEN_REF[a]
        entries[a] = {'C': C, 'w': w}
        if fix > C * (1 + tol):
            over.append((a, C, fix))
        sl = e3.slot(t) or {'shapes': []}
        per_alg.append({'alg': a, 'frozen_ref_wu': C, 'frozen_first_wu': rows[a]['cf'],
                        'e2_live_ref_wu': live[a]['cr'], 'rtq3d2_fix_ref_wu': fix,
                        'fix_over_frozen': round(fix / C, 4), 'rho_block_max': t['rho_block_max'],
                        'work_over_charge': round(float(w / C), 4), 'refs_per_block': B // C,
                        'below_mldsa44_ref': C < ML_REF,
                        'shape_verdicts': {s['shape']: s['verdict'] for s in sl.get('shapes', [])}})
    ck('fix_rule_within_tolerance', not over, {'tol': tol, 'over': over})
    for an in rep.get('anchors_v12', []):
        entries[an['alg']] = {'C': int(an['frozen_ref_wu']), 'w': FA_W * Fr(str(an['rho_block_max']))}
        per_alg.append({'alg': an['alg'], 'frozen_v12': True, 'frozen_ref_wu': int(an['frozen_ref_wu']),
                        'rho_block_max': an['rho_block_max'], 'frozen_covers': an.get('frozen_covers'),
                        'work_over_charge': round(float(FA_W * Fr(str(an['rho_block_max'])) / int(an['frozen_ref_wu'])), 4)})
    ck('z3_entries_12', len(entries) == 12, sorted(entries))
    worst = max(entries, key=lambda a: entries[a]['w'] / entries[a]['C'])
    ck('worst_work_over_charge_le_cap', entries[worst]['w'] / entries[worst]['C'] <= R_CAP,
       (worst, float(entries[worst]['w'] / entries[worst]['C'])))
    zm, zc = e3.z3_mix(entries), e3.z3_mix(entries, halve=worst)
    ck('z3_mix_unsat', zm == 'unsat', zm)
    ck('z3_control_halved_sat', zc == 'sat', (worst, zc))

    qr = {'priced': QRUOV_PRICED}
    try:
        import oqs
        enabled = [m for m in oqs.get_enabled_sig_mechanisms() if 'QRUOV' in m]
        qr.update(enabled=enabled, unpriced_not_enableable=[m for m in enabled if m != QRUOV_PRICED])
        ck('qruov_priced_profile_enabled', QRUOV_PRICED in enabled, enabled)
    except Exception as ex:
        ck('qruov_enumeration', False, str(ex)[:120])
    ck('qruov_only_one_profile_priced', [a for a in FROZEN_REF if 'QRUOV' in a] == [QRUOV_PRICED])

    verdict = 'SIT0002_E4_FROZEN_CHARGES_HOLD_RTQ3D2' if not FAILS else 'E4_RTQ3D_OPEN'
    report.update({
        'verdict': verdict, 'rtq3d_verdict': rep.get('verdict'), 'gated_breaks': breaks,
        'q5_set_breaks_reported_only': rep.get('sets', {}).get('Q5', {}).get('breaks_cap'),
        'falcon_ctrl_noise': noise, 'fix_tolerance': tol, 'R_cap': round(float(R_CAP), 6),
        'worst_work_over_charge': [worst, round(float(entries[worst]['w'] / entries[worst]['C']), 4)],
        'pareto_ref_below_mldsa44': [(a, FROZEN_REF[a]) for a in sorted(FROZEN_REF, key=FROZEN_REF.get)
                                     if FROZEN_REF[a] < ML_REF],
        'per_alg': per_alg, 'qruov_binding': qr,
        'z3': {'mix_real_relaxation': zm, 'control_halved': zc, 'control_alg': worst,
               'version': get_version_string()},
        'scope': 'One host, one pinned core (RT-Q3D.2 pinning), liboqs compiled C. RT-Q3D.2 and E3 imported unchanged; E2 run live only for load factors and first-spend floors. Reference charges are fixed constants from T2302. Price-only; enables nothing; 0 consensus bytes; v1.2 frozen. No Core acceptance test; cross-CPU still via T-Q3D-NATIVE-XCPU.'})
    report['line'] = 'rtq3d %s | gated breaks %d | fix over tol %s | worst w/C %s %.4f (cap %.5f) | qruov unpriced %s | z3 %s control %s' % (
        rep.get('verdict'), len(breaks), over, worst, float(entries[worst]['w'] / entries[worst]['C']),
        float(R_CAP), qr.get('unpriced_not_enableable'), zm, zc)
    finish(report, T0)


if __name__ == '__main__':
    main()
