#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-E5: check E4's frozen reference charges under Red-Team's RT-Q3D.3 harness.

E4 (T2307) froze the T2302 E3 reference charges and RT-Q3D.2 found 0 gated cap breaks. RT-Q3D.3
(T2306) is Red-Team's second, independent harness. It times shapes RT-Q3D.2 does not: one witness
buffer per input (M3) and references cycling across 2, 4 and 8 disclosed keys (M4, rr2/rr4/rr8).
It was only run at live E2 charges. E5 asks whether the frozen table also holds there.

Method (RT-Q3D.3 source is not edited):
  1. read FROZEN_REF from E4's source by AST and require it to equal the T2302 constants;
  2. load RT-Q3D.3 and wrap only its run_e2(): E2 runs live once (for first-spend floors), then
     every row is replaced by charge_ref = FROZEN_REF and charge_first = max(E2 live first,
     FROZEN_REF). RT-Q3D.3 then pins, builds and times all its own blocks unchanged;
  3. gate: RT-Q3D.3 exits 0; every row reports charge_src e2_live with charge_ref_in == frozen;
     0 cap breaks in any per-input shape; RT-Q3D.3's fix rule asks for no more than
     frozen*(1+tol), tol = max(0.02, measured Falcon noise);
  4. Z3: no integer mix of first spends and references across all 10 candidates within
     4,000,000 WU does more than R_CAP*4,000,000 Falcon-equivalent WU of work (unsat). Pricing
     the worst entry 10% below its cap-binding charge must be sat;
  5. record SHA-256 hashes of E2, E4 and RT-Q3D.3.
Price-only: enables nothing, 0 consensus bytes, v1.2 frozen.
'''
import ast, contextlib, hashlib, importlib.util, io, json, sys, time
from fractions import Fraction as Fr
from pathlib import Path
from z3 import Int, Solver, RealVal, ToReal, Sum, get_version_string

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / 'specs' / 'drafts'
E2 = D / 'sit_bip_0002_r6_5_e2_block_shaped_enablement_gate.py'
E4 = D / 'sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
RTQ3D3 = ROOT / 'implementation' / 'redteam' / 'rt_q3d3_e2_adjudication_gate.py'
B, ML_REF = 4_000_000, 3907
R_CAP = Fr(6, 5) / Fr(1179201, 1000000)
EXPECT_T2302 = {'OV-Ip': 782, 'OV-Is': 1027, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2370,
                'OV-Ip-pkc-skc': 2430, 'OV-Is-pkc': 2756, 'OV-Is-pkc-skc': 2799,
                'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
TAG = 'e5_frozen_T2302'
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


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def e4_frozen():
    try:
        tree = ast.parse(E4.read_text(encoding='utf-8'))
    except Exception:
        return None
    for node in tree.body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id == 'FROZEN_REF'):
            return ast.literal_eval(node.value)
    return None


def json_block(text):
    lines = text.splitlines()
    a = lines.index('{')
    b = len(lines) - 1 - lines[::-1].index('}')
    return json.loads(NL.join(lines[a:b + 1]))


def rv(x):
    x = Fr(x)
    return RealVal('%d/%d' % (x.numerator, x.denominator))


def z3_mix(entries, override=None):
    s = Solver()
    w, n = [], []
    for i, (a, e) in enumerate(sorted(entries.items())):
        cf, cr = e['Cf'], e['C']
        if override and override[0] == a:
            if override[1] == 'first':
                cf = override[2]
            else:
                cr = override[2]
        x, y = Int('f_%d' % i), Int('r_%d' % i)
        s.add(x >= 0, y >= 0)
        w += [cf * x, cr * y]
        n += [rv(e['nf']) * ToReal(x), rv(e['nr']) * ToReal(y)]
    s.add(Sum(w) <= B, Sum(n) > rv(R_CAP * B))
    return str(s.check())


def finish(report, T0):
    report.update(checks_passed=len(CHECKS) - len(FAILS), checks_total=len(CHECKS), failures=FAILS,
                  runtime_s=round(time.time() - T0, 2))
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-E5 | %s | %d/%d checks | %s' % (
        'PASS' if not FAILS else 'FAIL', report.get('verdict'), len(CHECKS) - len(FAILS), len(CHECKS),
        report.get('line', '')))
    sys.exit(0 if not FAILS else 1)


def main():
    T0 = time.time()
    report = {'gate': 'SIT-BIP-0002 R6.5-E5 (E4 frozen charges under unchanged RT-Q3D.3)'}
    frozen = e4_frozen()
    ck('e4_frozen_parsed', frozen is not None)
    ck('e4_frozen_equals_T2302', frozen == EXPECT_T2302, frozen)
    report['frozen_ref_wu'] = frozen
    if FAILS:
        report['verdict'] = 'E5_E4_INPUT_INVALID'
        finish(report, T0)

    mod = load(RTQ3D3, 'rt_q3d3_e5')
    for attr in ('main', 'run_e2', 'ast_consts', 'E2'):
        ck('rtq3d3_has_' + attr, hasattr(mod, attr))
    if FAILS:
        report['verdict'] = 'E5_RTQ3D3_INTERFACE_CHANGED'
        finish(report, T0)
    ck('rtq3d3_targets_same_e2', Path(mod.E2).resolve() == E2.resolve(), str(mod.E2))
    kc = mod.ast_consts(E2, {'CANDS'})
    ck('e2_cands_equal_frozen', sorted(kc.get('CANDS', [])) == sorted(frozen), kc.get('CANDS'))
    report['source_sha256'] = {'E2': sha(E2), 'E4': sha(E4), 'RTQ3D3': sha(RTQ3D3)}
    ck('source_hashes_present', all(report['source_sha256'].values()), report['source_sha256'])
    if FAILS:
        report['verdict'] = 'E5_INPUT_INVALID'
        finish(report, T0)

    orig = mod.run_e2
    state = {}

    def patched():
        rep, src = orig()
        state['e2_src'] = src
        if rep is None:
            return None, src
        live = {}
        for r in rep.get('table', []):
            try:
                live[r['alg']] = int(r['charge_first_e2_wu'])
            except Exception:
                pass
        state['e2_live_first'] = live
        rows = [{'alg': a, 'charge_first_e2_wu': max(live[a], c), 'charge_ref_e2_wu': c}
                for a, c in frozen.items() if a in live]
        return {'table': rows, 'verdict': rep.get('verdict'), 'e2_binds': rep.get('e2_binds')}, TAG + '|' + str(src)

    mod.run_e2 = patched
    buf, code = io.StringIO(), None
    with contextlib.redirect_stdout(buf):
        try:
            mod.main()
        except SystemExit as e:
            code = e.code
    text = buf.getvalue()
    ck('rtq3d3_exit0', code == 0, code)
    lf = state.get('e2_live_first')
    ck('e2_live_parsed_all', lf is not None and sorted(lf) == sorted(frozen), state.get('e2_src'))
    rep = None
    try:
        rep = json_block(text)
    except Exception:
        ck('rtq3d3_json', False, text[-400:])
    if rep is None or FAILS:
        report['verdict'] = 'E5_RTQ3D3_HARNESS_FAILED'
        report['rtq3d3_tail'] = text[-1500:]
        finish(report, T0)

    ck('charge_source_is_frozen', str(rep.get('e2_source', '')).startswith(TAG), rep.get('e2_source'))
    table = {t['alg']: t for t in rep.get('table', [])}
    ck('covers_all_frozen', sorted(table) == sorted(frozen), sorted(table))
    not_inj = [a for a in table if table[a].get('charge_src') != 'e2_live']
    ck('all_rows_injected', not not_inj, not_inj)
    bad = [(a, table[a]['charge_ref_in_wu'], frozen[a]) for a in frozen
           if a in table and int(table[a]['charge_ref_in_wu']) != frozen[a]]
    ck('ref_in_equals_frozen', not bad, bad)

    noise = rep.get('control_noise')
    noise = float(noise) if isinstance(noise, (int, float)) else 0.0
    tol = max(0.02, noise)
    breaks = rep.get('breaks', [])
    ck('no_cap_break_any_shape', not breaks, breaks)

    per, over, entries = [], [], {}
    for a in sorted(frozen, key=frozen.get):
        t = table.get(a)
        if t is None:
            continue
        C, Cf = frozen[a], int(t['charge_first_in_wu'])
        fr, ff = int(t['charge_ref_q3d3_wu']), int(t['charge_first_q3d3_wu'])
        if fr > C * (1 + tol) or ff > Cf * (1 + tol):
            over.append((a, C, fr, Cf, ff))
        nr, nf = Fr(str(t['need_ref_wu'])), Fr(str(t['need_first_wu']))
        entries[a] = {'C': C, 'Cf': Cf, 'nr': nr, 'nf': nf}
        shp = t.get('shapes', [])
        per.append({'alg': a, 'frozen_ref_wu': C, 'first_wu': Cf, 'q3d3_fix_ref_wu': fr, 'q3d3_fix_first_wu': ff,
                    'need_ref_wu': t['need_ref_wu'], 'need_first_wu': t['need_first_wu'],
                    'need_over_ref': round(float(nr / C), 4), 'need_over_first': round(float(nf / Cf), 4),
                    'rho_ref': t.get('rho_ref'), 'rho_first': t.get('rho_first'),
                    'max_R_adv_tau': max([s.get('R_adv_tau') or 0 for s in shp] or [0]),
                    'shape_verdicts': {s['shape']: s['verdict'] for s in shp},
                    'first_step_over_cap': t.get('first_step_over_cap'),
                    'refs_per_block': 1 + (B - Cf) // C, 'below_mldsa44_ref': C < ML_REF})
    ck('fix_rule_within_tolerance', not over, {'tol': tol, 'over': over})
    ck('z3_entries_10', len(entries) == 10, sorted(entries))

    worst = None
    for a, e in entries.items():
        for kind, need, chg in (('ref', e['nr'], e['C']), ('first', e['nf'], e['Cf'])):
            if worst is None or need / chg > worst[2] / worst[3]:
                worst = (a, kind, need, chg)
    wr = worst[2] / worst[3]
    ck('worst_need_over_charge_le_cap', wr <= R_CAP, (worst[0], worst[1], float(wr)))
    zm = z3_mix(entries)
    ctrl_charge = max(1, int(worst[2] / R_CAP * Fr(9, 10)))
    zc = z3_mix(entries, (worst[0], worst[1], ctrl_charge))
    ck('z3_joint_mix_unsat', zm == 'unsat', zm)
    ck('z3_control_10pct_below_cap_sat', zc == 'sat', (worst[:2], ctrl_charge, zc))

    verdict = 'SIT0002_E5_FROZEN_CHARGES_HOLD_RTQ3D3' if not FAILS else 'E5_RTQ3D3_OPEN'
    report.update({
        'verdict': verdict, 'rtq3d3_adjudication': rep.get('adjudication'), 'rtq3d3_breaks': breaks,
        'rtq3d3_rr_breaks_M4': rep.get('rr_breaks_M4'), 'rtq3d3_marginal': rep.get('marginal'),
        'rtq3d3_worst': rep.get('worst'), 'rtq3d3_fixes': rep.get('fixes'), 'rtq3d3_attribution': rep.get('attribution'),
        'control_noise': noise, 'fix_tolerance': tol, 'R_cap': round(float(R_CAP), 6),
        'worst_need_over_charge': [worst[0], worst[1], round(float(wr), 4)], 'per_alg': per,
        'z3': {'joint_mix': zm, 'control': [worst[0], worst[1], ctrl_charge, zc], 'version': get_version_string()},
        'scope': 'One host, one pinned core (RT-Q3D.3 pinning), native OQS_SIG_verify. RT-Q3D.3 imported unchanged; only its run_e2 input is replaced by E4 FROZEN_REF (first = max(E2 live first, frozen)). Price-only; enables nothing; 0 consensus bytes; v1.2 frozen. Cross-CPU rr cache cost via T-Q3D3-RR-CACHE-XCPU.'})
    report['line'] = 'rtq3d3 %s | breaks %d %s | fix over tol %s | worst need/C %s/%s %.4f (cap %.5f) | z3 %s control %s' % (
        rep.get('adjudication'), len(breaks), breaks[:6], over, worst[0], worst[1], float(wr), float(R_CAP), zm, zc)
    finish(report, T0)


if __name__ == '__main__':
    main()
