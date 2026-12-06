#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-E6: E4's frozen reference charges under Red-Team's RT-Q3D.4 (block-maximal key cycling).

E4 (T2307) froze the T2302 reference charges; RT-Q3D.2 found 0 gated breaks. E5 (T2312) ran the same
constants through RT-Q3D.3: 21/21, worst need/C OV-Ip-pkc/ref 0.9705 against the 1.01764 cap.
RT-Q3D.4 (T2310) showed both harnesses cycled at most 8 disclosed keys, while a 4 MWU block can cycle
floor(4,000,000/(C_first+C_ref)) keys (up to ~1,000), and that QRUOV-q31 needs its own price
(~31,134 WU per reference at E2 charges). RT-Q3D.4 was only run at live E2 charges.

Method (RT-Q3D.4 and RT-Q3D.3 sources are not edited):
  1. read FROZEN_REF from E4 by AST; require equality with the T2302 constants and with RT-Q3D.4's
     own E3_REF_T2302 copy for the 9 MAYO/OV entries;
  2. load RT-Q3D.4; wrap its load_q3() so the returned RT-Q3D.3 module's run_e2() runs E2 live once
     (first-spend floors) and then reports charge_ref = FROZEN_REF and charge_first = max(E2 first,
     FROZEN_REF). RT-Q3D.4 then pins, builds and times spread, dense, rr16/64/256 and rr_m_max blocks;
     the q31 probes are timed at the frozen q127 price;
  3. gate: exit 0; e2_source carries the E6 tag; all 10 candidates injected with ref_in == frozen;
     each candidate with m_max >= 2 has an rr_m_max shape timed; 0 cap breaks; fix rule within
     frozen*(1+tol), tol = max(0.02, measured noise); worst need/charge <= R_CAP;
  4. Z3: no integer mix of first spends and references across all 10 candidates within 4,000,000 WU
     exceeds R_CAP*4,000,000 Falcon-equivalent work (unsat); pricing the worst entry 10% below its
     cap-binding charge must be sat. Needs are rounded to 0.1 WU in RT-Q3D.4's output, so 0.05 WU
     is added to every need before the check;
  5. q31 is reported, not gated: it stays unpriced. Dominated if its reference need > 3,907 WU
     (the frozen ML-DSA-44 reference charge);
  6. on PASS, the E4 table is declared frozen (E-series closed under the 6-turn timebox).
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
E5 = D / 'sit_bip_0002_r6_5_e5_frozen_charge_rtq3d3_crosscheck.py'
RT = ROOT / 'implementation' / 'redteam'
RTQ3D3 = RT / 'rt_q3d3_e2_adjudication_gate.py'
RTQ3D4 = RT / 'rt_q3d4_rr_max_keys_qruov_profile_gate.py'
B, ML_REF = 4_000_000, 3907
R_CAP = Fr(6, 5) / Fr(1179201, 1000000)
EXPECT_T2302 = {'OV-Ip': 782, 'OV-Is': 1027, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2370,
                'OV-Ip-pkc-skc': 2430, 'OV-Is-pkc': 2756, 'OV-Is-pkc-skc': 2799,
                'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
Q127 = 'QRUOV-1q127L3-aes'
TAG = 'e6_frozen_T2302'
ROUND_PAD = Fr(1, 20)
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
    print('%s: SIT-BIP-0002 R6.5-E6 | %s | %d/%d checks | %s' % (
        'PASS' if not FAILS else 'FAIL', report.get('verdict'), len(CHECKS) - len(FAILS), len(CHECKS),
        report.get('line', '')))
    sys.exit(0 if not FAILS else 1)


def main():
    T0 = time.time()
    report = {'gate': 'SIT-BIP-0002 R6.5-E6 (E4 frozen charges under unchanged RT-Q3D.4, block-maximal key cycling)'}
    frozen = e4_frozen()
    ck('e4_frozen_parsed', frozen is not None)
    ck('e4_frozen_equals_T2302', frozen == EXPECT_T2302, frozen)
    report['frozen_ref_wu'] = frozen
    if FAILS:
        report['verdict'] = 'E6_E4_INPUT_INVALID'
        finish(report, T0)

    m4 = load(RTQ3D4, 'rt_q3d4_e6')
    for attr in ('main', 'load_q3', 'E3_REF_T2302', 'QRUOV_PRICED', 'QRUOV_Q31'):
        ck('rtq3d4_has_' + attr, hasattr(m4, attr))
    if FAILS:
        report['verdict'] = 'E6_RTQ3D4_INTERFACE_CHANGED'
        finish(report, T0)
    ck('rtq3d4_e3_copy_matches_e4', m4.E3_REF_T2302 == {a: c for a, c in frozen.items() if a != Q127},
       m4.E3_REF_T2302)
    ck('rtq3d4_prices_q127', m4.QRUOV_PRICED == Q127, m4.QRUOV_PRICED)
    report['source_sha256'] = {'E2': sha(E2), 'E4': sha(E4), 'E5': sha(E5), 'RTQ3D3': sha(RTQ3D3), 'RTQ3D4': sha(RTQ3D4)}
    ck('source_hashes_present', all(report['source_sha256'].values()), report['source_sha256'])
    if FAILS:
        report['verdict'] = 'E6_INPUT_INVALID'
        finish(report, T0)

    state = {}
    orig_load = m4.load_q3

    def load_q3_patched():
        q3 = orig_load()
        state['q3_e2_path_ok'] = Path(q3.E2).resolve() == E2.resolve()
        orig_run = q3.run_e2

        def run_e2_frozen():
            rep, src = orig_run()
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

        q3.run_e2 = run_e2_frozen
        return q3

    m4.load_q3 = load_q3_patched
    buf, code = io.StringIO(), None
    with contextlib.redirect_stdout(buf):
        try:
            m4.main()
        except SystemExit as e:
            code = e.code
    text = buf.getvalue()
    ck('rtq3d4_exit0', code == 0, code)
    ck('rtq3d4_targets_same_e2', state.get('q3_e2_path_ok') is True)
    lf = state.get('e2_live_first')
    ck('e2_live_parsed_all', lf is not None and sorted(lf) == sorted(frozen), state.get('e2_src'))
    rep = None
    try:
        rep = json_block(text)
    except Exception:
        ck('rtq3d4_json', False, text[-400:])
    if rep is None or FAILS:
        report['verdict'] = 'E6_RTQ3D4_HARNESS_FAILED'
        report['rtq3d4_tail'] = text[-1500:]
        finish(report, T0)

    ck('charge_source_is_frozen', str(rep.get('e2_source', '')).startswith(TAG), rep.get('e2_source'))
    allrows = {t['alg']: t for t in rep.get('table', [])}
    table = {a: t for a, t in allrows.items() if not t.get('probe_priced_as')}
    ck('covers_all_frozen', sorted(table) == sorted(frozen), sorted(table))
    not_inj = [a for a in table if table[a].get('charge_src') != 'e2_live']
    ck('all_rows_injected', not not_inj, not_inj)
    bad = [(a, table[a]['charge_ref_in_wu'], frozen[a]) for a in frozen
           if a in table and int(table[a]['charge_ref_in_wu']) != frozen[a]]
    ck('ref_in_equals_frozen', not bad, bad)

    missing_rrmax = []
    for a, t in table.items():
        mm = int(t.get('m_max_keys') or 0)
        shapes = {s['shape'] for s in t.get('shapes', [])}
        if mm >= 2 and ('rr%d' % mm) not in shapes:
            missing_rrmax.append((a, mm, sorted(shapes)))
    ck('rr_m_max_timed_every_candidate', not missing_rrmax, missing_rrmax)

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
        fr, ff = int(t['charge_ref_q3d4_wu']), int(t['charge_first_q3d4_wu'])
        if fr > C * (1 + tol) or ff > Cf * (1 + tol):
            over.append((a, C, fr, Cf, ff))
        nr = Fr(str(t['need_ref_wu'])) + ROUND_PAD
        nf = Fr(str(t['need_first_wu'])) + ROUND_PAD
        entries[a] = {'C': C, 'Cf': Cf, 'nr': nr, 'nf': nf}
        shp = t.get('shapes', [])
        per.append({'alg': a, 'frozen_ref_wu': C, 'first_wu': Cf, 'q3d4_fix_ref_wu': fr, 'q3d4_fix_first_wu': ff,
                    'need_ref_wu': t['need_ref_wu'], 'need_first_wu': t['need_first_wu'],
                    'need_over_ref': round(float(nr / C), 4), 'need_over_first': round(float(nf / Cf), 4),
                    'm_max_keys': t.get('m_max_keys'), 'rr_max_key_bytes': t.get('rr_max_key_bytes'),
                    'rho_dense': t.get('rho_dense'), 'rho_rr_max': t.get('rho_rr_max'),
                    'rho_growth_rrtop_over_dense': t.get('rho_growth_rrtop_over_dense'),
                    'max_R_adv_tau': max([s.get('R_adv_tau') or 0 for s in shp] or [0]),
                    'shape_verdicts': {s['shape']: s['verdict'] for s in shp},
                    'below_mldsa44_ref': C < ML_REF})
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

    qp = rep.get('qruov_profile') or {}
    q31 = []
    for p in qp.get('probes', []):
        need = int(p.get('charge_ref_needed_wu') or 0)
        q31.append({'profile': p.get('profile'), 'covered_by_q127_price': p.get('covers'),
                    'charge_ref_needed_wu': need, 'charge_first_needed_wu': p.get('charge_first_needed_wu'),
                    'dominated_by_mldsa44_ref': need > ML_REF})
    if not q31:
        q31_verdict = 'Q31_NOT_PROBED_STAYS_UNPRICED'
    elif all(x['dominated_by_mldsa44_ref'] for x in q31):
        q31_verdict = 'Q31_DOMINATED_BY_MLDSA44_STAYS_UNPRICED'
    else:
        q31_verdict = 'Q31_STAYS_UNPRICED_REVIEW_IN_V1_5'

    verdict = 'SIT0002_E6_E4_TABLE_FROZEN_RTQ3D4_RRMAX_HOLDS' if not FAILS else 'E6_RTQ3D4_OPEN'
    report.update({
        'verdict': verdict, 'e_series_status': 'CLOSED_FROZEN (6-turn timebox: E1..E6)' if not FAILS else 'OPEN',
        'frozen_table_wu': {a: {'ref': frozen[a], 'first': entries[a]['Cf']} for a in sorted(entries, key=frozen.get)} if entries else None,
        'rtq3d4_adjudication': rep.get('adjudication'), 'rtq3d4_breaks': breaks,
        'rtq3d4_marginal': rep.get('marginal'), 'rtq3d4_worst': rep.get('worst'), 'rtq3d4_fixes': rep.get('fixes'),
        'control_noise': noise, 'fix_tolerance': tol, 'R_cap': round(float(R_CAP), 6),
        'worst_need_over_charge': [worst[0], worst[1], round(float(wr), 4)], 'per_alg': per,
        'q31': {'probes': q31, 'rtq3d4_verdict': qp.get('verdict'), 'decision': q31_verdict},
        'z3': {'joint_mix': zm, 'control': [worst[0], worst[1], ctrl_charge, zc], 'version': get_version_string()},
        'scope': 'One host, one pinned core (RT-Q3D.3 pinning via RT-Q3D.4), native OQS_SIG_verify. RT-Q3D.4 and RT-Q3D.3 imported unchanged; only run_e2 output is replaced by E4 FROZEN_REF (first = max(E2 live first, frozen)). Disclosed keys in rr blocks are byte copies of 8 real keys in distinct memory (RT-Q3D.4 design). Price-only; enables nothing; 0 consensus bytes; v1.2 frozen. Cross-CPU cache cost via T-Q3D3-RR-CACHE-XCPU.'})
    report['line'] = 'rtq3d4 %s | breaks %d %s | fix over tol %s | rr_m_max missing %d | worst need/C %s/%s %.4f (cap %.5f) | q31 %s | z3 %s control %s' % (
        rep.get('adjudication'), len(breaks), breaks[:6], over, len(missing_rrmax), worst[0], worst[1], float(wr),
        float(R_CAP), q31_verdict, zm, zc)
    finish(report, T0)


if __name__ == '__main__':
    main()
