#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-F1: are the first-spend charges behind E6's frozen table deterministic?

E4 (T2307) froze the 10 MAYO/OV/QRUOV *reference* charges as constants because E2/E3 recomputed
them from live timing each run. E5 (T2312) and E6 (T2315) confirmed those constants under RT-Q3D.3
and RT-Q3D.4 (E6: 24/24, worst need/C MAYO-3/first 0.9570, cap 1.01764). But every harness sets
    charge_first = max(E2 live charge_first, FROZEN_REF)
so the first-spend price still comes from a live E2 run. If that value moves between runs, the
frozen table is incomplete in the same way the Q4 table was before T2291.

F1 changes no price and extends no gate. It:
  1. reads FROZEN_REF from E4 and EXPECT_T2302 from E6 by AST and requires equality;
  2. records SHA-256 of E2, E3, E4, E5, E6 and the RT-Q3D.2/.3/.4 sources;
  3. runs E2 unchanged RUNS times and, per candidate, compares the effective first-spend charge
     max(E2 first, FROZEN_REF) across runs, along with the live E2 reference charge (for contrast);
  4. reports STABLE (bit-identical every run) or DRIFT with relative spread, and prints the
     conservative max-over-runs value per candidate as a candidate FROZEN_FIRST literal for v1.5.
Exit 0 means the harness is valid (inputs match, all runs parse). The stability verdict is
reported, never used as the exit code. Price-only audit: enables nothing, 0 consensus bytes.
'''
import ast, hashlib, importlib.util, json, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / 'specs' / 'drafts'
RT = ROOT / 'implementation' / 'redteam'
E2 = D / 'sit_bip_0002_r6_5_e2_block_shaped_enablement_gate.py'
E3 = D / 'sit_bip_0002_r6_5_e3_rtq3d_rerun_at_e2_charges.py'
E4 = D / 'sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
E5 = D / 'sit_bip_0002_r6_5_e5_frozen_charge_rtq3d3_crosscheck.py'
E6 = D / 'sit_bip_0002_r6_5_e6_frozen_charge_rtq3d4_rrmax_freeze.py'
SRC = {'E2': E2, 'E3': E3, 'E4': E4, 'E5': E5, 'E6': E6,
       'RTQ3D2': RT / 'rt_q3d_native_block_density_gate.py',
       'RTQ3D3': RT / 'rt_q3d3_e2_adjudication_gate.py',
       'RTQ3D4': RT / 'rt_q3d4_rr_max_keys_qruov_profile_gate.py'}
# First-spend charges visible in the E6 (T2315) receipt tail; checked for agreement, reported only.
E6_SEEN_FIRST = {'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629}
RUNS = 3
NL = chr(10)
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


def literal(path, name):
    try:
        tree = ast.parse(Path(path).read_text(encoding='utf-8'))
    except Exception:
        return None
    for node in tree.body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name):
            return ast.literal_eval(node.value)
    return None


def own_json_block(text):
    lines = text.splitlines()
    a = lines.index('{')
    b = len(lines) - 1 - lines[::-1].index('}')
    return json.loads(NL.join(lines[a:b + 1]))


def parser():
    try:
        spec = importlib.util.spec_from_file_location('sit_e3_f1', str(E3))
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        if hasattr(m, 'json_block'):
            return m.json_block, 'e3.json_block'
    except Exception:
        pass
    return own_json_block, 'f1.own_json_block'


def finish(report, T0):
    report.update(checks_passed=len(CHECKS) - len(FAILS), checks_total=len(CHECKS), failures=FAILS,
                  runtime_s=round(time.time() - T0, 2))
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-F1 | %s | %d/%d checks | %s' % (
        'PASS' if not FAILS else 'FAIL', report.get('verdict'), len(CHECKS) - len(FAILS), len(CHECKS),
        report.get('line', '')))
    sys.exit(0 if not FAILS else 1)


def main():
    T0 = time.time()
    report = {'gate': 'SIT-BIP-0002 R6.5-F1 (first-spend charge stability behind the E6 frozen table)'}
    frozen = literal(E4, 'FROZEN_REF')
    expect = literal(E6, 'EXPECT_T2302')
    ck('e4_frozen_parsed', isinstance(frozen, dict) and len(frozen) == 10, frozen)
    ck('e4_equals_e6_expect', frozen == expect, {'e4': frozen, 'e6': expect})
    report['frozen_ref_wu'] = frozen
    report['source_sha256'] = {k: sha(v) for k, v in SRC.items()}
    ck('source_hashes_present', all(report['source_sha256'].values()),
       [k for k, v in report['source_sha256'].items() if not v])
    if FAILS:
        report['verdict'] = 'F1_INPUT_INVALID'
        finish(report, T0)

    jb, jb_name = parser()
    report['parser'] = jb_name
    runs = []
    for i in range(RUNS):
        t = time.time()
        p = subprocess.run([sys.executable, str(E2)], cwd=str(ROOT), capture_output=True, text=True, timeout=900)
        ck('e2_run%d_rc0' % i, p.returncode == 0, p.returncode)
        rep = None
        try:
            rep = jb(p.stdout)
        except Exception as ex:
            ck('e2_run%d_parse' % i, False, str(ex)[:120])
        rows = {}
        for r in (rep or {}).get('table', []):
            try:
                rows[r['alg']] = (int(r['charge_first_e2_wu']), int(r['charge_ref_e2_wu']))
            except Exception as ex:
                ck('e2_run%d_row:%s' % (i, r.get('alg')), False, str(ex)[:80])
        ck('e2_run%d_algs_equal_frozen' % i, sorted(rows) == sorted(frozen), sorted(rows))
        runs.append({'rows': rows, 'secs': round(time.time() - t, 2)})
    if FAILS:
        report['verdict'] = 'F1_E2_HARNESS_FAILED'
        finish(report, T0)

    per, drift, cand, live_ref_moves, e6_mismatch = [], [], {}, [], []
    for a in sorted(frozen, key=frozen.get):
        C = frozen[a]
        live_first = [r['rows'][a][0] for r in runs]
        live_ref = [r['rows'][a][1] for r in runs]
        eff = [max(f, C) for f in live_first]
        stable = len(set(eff)) == 1
        spread = round((max(eff) - min(eff)) / min(eff), 5)
        if not stable:
            drift.append((a, min(eff), max(eff), spread))
        if len(set(live_ref)) > 1:
            live_ref_moves.append(a)
        if a in E6_SEEN_FIRST and E6_SEEN_FIRST[a] not in eff:
            e6_mismatch.append((a, E6_SEEN_FIRST[a], eff))
        cand[a] = max(eff)
        per.append({'alg': a, 'frozen_ref_wu': C, 'live_first_wu': live_first, 'effective_first_wu': eff,
                    'first_is_frozen_ref': all(e == C for e in eff), 'stable': stable,
                    'rel_spread': spread, 'live_ref_wu': live_ref,
                    'live_ref_rel_spread': round((max(live_ref) - min(live_ref)) / min(live_ref), 5)})
        ck('first_ge_ref:' + a, min(eff) >= C, (min(eff), C))

    verdict = ('F1_FIRST_CHARGES_DETERMINISTIC_TABLE_COMPLETE' if not drift
               else 'F1_FIRST_CHARGES_DRIFT_FREEZE_FROZEN_FIRST_IN_V1_5')
    report.update({
        'verdict': verdict, 'runs': RUNS, 'run_secs': [r['secs'] for r in runs],
        'drift': drift, 'live_ref_moves_between_runs': live_ref_moves,
        'e6_receipt_first_mismatch_reported_only': e6_mismatch,
        'candidate_FROZEN_FIRST_max_over_runs': cand, 'per_alg': per,
        'scope': 'Runs E2 unchanged %d times on one host. Audits the first-spend half of the frozen table only; reference charges stay the E4 constants. Candidate FROZEN_FIRST is a proposal for v1.5, not adopted. Enables nothing; 0 consensus bytes; v1.2 frozen.' % RUNS})
    report['line'] = '%d E2 runs | drift %d %s | first==ref %d/10 | live ref moved %d | e6 mismatch %d' % (
        RUNS, len(drift), [d[0] for d in drift], sum(1 for x in per if x['first_is_frozen_ref']),
        len(live_ref_moves), len(e6_mismatch))
    finish(report, T0)


if __name__ == '__main__':
    main()
