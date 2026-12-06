#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-F5: the frozen reference-price table, set to the elementwise maximum of F4's
measured covering table and Red-Team's RT-Q3D.7 covering table.

Why F5 exists. F4 (T2334) printed F4_RAISE_REQUIRED, with covering_ref OV-Is = 1,146 WU taken from
its stress run (covering_sha256 0dfcbe97...). Red-Team's RT-Q3D.7 (T2327, cover sha 3addefa4...) had
already required OV-Ip 1,123, OV-Ip-pkc 2,386 and OV-Is 1,148 WU. F4's cover therefore still sits
2 WU below RT-Q3D.7 for OV-Is. F5 takes the maximum of the two.

Normative rule (proposed for v1.5). It is unchanged from F3; only the constants change:
  key reference (pk omitted): |sig| exact            -> charge FROZEN_REF[a]
  first spend (pk disclosed): |sig| and |pk| exact   -> charge FROZEN_FIRST[a] = max(cs+sig+cs+pk, FROZEN_REF[a])
  any other length, or an unpriced algorithm (incl. both QRUOV q31 sets)  -> the script fails
FROZEN_REF and FROZEN_FIRST below supersede E4/F3. Harnesses that AST-read FROZEN_REF (RT-Q3D.5 and
the RT-Q3D.8 shim) should point at this file.

Why no timing run. A reference check's headroom is proportional to its charge, so raising a charge
cannot close an algorithm's margin. If F5 >= every price that F4's runs and RT-Q3D.7 required, each
algorithm in those measured blocks is covered. Red-Team's RT-Q3D.8 is the independent forward test.

Checks:
  A  the F4 transcription reproduces F4's printed covering_sha256 exactly;
  B  F5_REF == pair_up(max(F4_COVER_REF, Q7_COVER_REF)); F5 >= F3 and F5 >= F4 elementwise;
     the pkc/pkc-skc pairs are equal; FROZEN_FIRST matches the formula from liboqs sizes, for all 10;
  C  F3's rule is reused with F5 constants; a g++ C++17 coding gives the same answer as Python on all vectors;
  Z1 Z3: no mix of the 20 checks within 4,000,000 charged WU has worst work above 4,000,000 (unsat).
     Worst work per check = max(F4 cover/1.05, RT-Q3D.7 cover), an upper bound on min-safe from both
     harnesses;
  Z2 controls are sat: OV-Ip at F3's 782 against F4's worst, and OV-Is at F4's 1,146 against RT-Q3D.7's 1,148;
  Z3 charged WU <= 4,000,000 implies witness bytes <= 4,000,000 (unsat), with a 1-byte-under control (sat);
  S  standardness: exactly one first spend is nonstandard (OV-Is), and OV-Is-pkc is standard.
Token F5_TABLE_FROZEN iff every check passes. Price-only; 0 consensus bytes; enables nothing; q31 stays
unpriced; E4/F3 on disk are left as history.
'''
import ast, hashlib, importlib.util, json, os, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / 'specs' / 'drafts'
E4 = D / 'sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
F3P = D / 'sit_bip_0002_r6_5_f3_literal_charge_table.py'
F4P = D / 'sit_bip_0002_r6_5_f4_outlier_covering_freeze.py'
Q7P = ROOT / 'implementation' / 'redteam' / 'rt_q3d7_memory_pressure_covering_table_gate.py'
B = 4_000_000
MARGIN = Fr(105, 100)

F3_REF = {'OV-Ip': 782, 'OV-Is': 1027, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2370,
          'OV-Ip-pkc-skc': 2430, 'OV-Is-pkc': 2756, 'OV-Is-pkc-skc': 2799,
          'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
F4_REF = {'OV-Ip': 1146, 'OV-Is': 1027, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436,
          'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799,
          'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
# T2334 F4 printed covering table (transcribed; check A re-hashes it)
F4_COVER_REF = {'OV-Ip': 1146, 'OV-Is': 1146, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436,
                'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799,
                'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
F4_COVER_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
                  'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678,
                  'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629}
F4_COVER_SHA = '0dfcbe97f69bce618f811cb3ac40a5b1f9fdc786f96c69ecbddd8b1297961c42'
# T2327 RT-Q3D.7 covering table (changed algs OV-Ip, OV-Ip-pkc, OV-Is; others = F3), sha 3addefa461fd0b79
Q7_COVER_REF = dict(F3_REF, **{'OV-Ip': 1123, 'OV-Ip-pkc': 2386, 'OV-Is': 1148})
Q7_COVER_SHA16 = '3addefa461fd0b79'
PAIRS = (('OV-Ip-pkc', 'OV-Ip-pkc-skc'), ('OV-Is-pkc', 'OV-Is-pkc-skc'))

# ---- normative constants (WU), proposed for v1.5 ----
FROZEN_REF = {'OV-Ip': 1146, 'OV-Is': 1148, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436,
              'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799,
              'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
FROZEN_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
                'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678,
                'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629}

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def sha(p):
    try:
        return hashlib.sha256(Path(p).read_bytes()).hexdigest()[:16]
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
            try:
                return ast.literal_eval(node.value)
            except Exception:
                return None
    return None


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def pair_up(tab):
    out = dict(tab)
    for a, b in PAIRS:
        v = max(out[a], out[b])
        out[a] = out[b] = v
    return out


def main():
    T0 = time.time()
    report = {'gate': 'SIT-BIP-0002 R6.5-F5 (merged F4 + RT-Q3D.7 covering literals, frozen for v1.5)',
              'rule': 'FROZEN_REF = pair_up(max(F4 covering_ref, RT-Q3D.7 covering_table)); FROZEN_FIRST = max(cs+sig+cs+pk, FROZEN_REF)',
              'source_sha256_16': {k: sha(v) for k, v in {'E4': E4, 'F3': F3P, 'F4': F4P, 'RTQ3D7': Q7P}.items()}}
    ck('sources_present', all(report['source_sha256_16'].values()), report['source_sha256_16'])

    # ---- A: F4 transcription integrity ----
    got = hashlib.sha256(json.dumps({'ref': F4_COVER_REF, 'first': F4_COVER_FIRST}, sort_keys=True,
                                    separators=(',', ':')).encode()).hexdigest()
    ck('a_f4_cover_sha_reproduced', got == F4_COVER_SHA, got)
    ck('a_f4_ref_literal_on_disk', literal(F4P, 'F4_REF') == F4_REF, literal(F4P, 'F4_REF'))
    ck('a_f3_ref_literal_on_disk', literal(F3P, 'FROZEN_REF') == F3_REF)

    # ---- B: derivation ----
    merged = pair_up({a: max(F4_COVER_REF[a], Q7_COVER_REF[a]) for a in F3_REF})
    ck('b_ref_equals_merged_cover', merged == FROZEN_REF,
       {a: (merged[a], FROZEN_REF[a]) for a in merged if merged[a] != FROZEN_REF[a]})
    ck('b_ge_f3_f4_q7_elementwise', all(FROZEN_REF[a] >= max(F3_REF[a], F4_REF[a], F4_COVER_REF[a], Q7_COVER_REF[a])
                                        for a in F3_REF))
    ck('b_first_ge_f4_cover_first', all(FROZEN_FIRST[a] >= F4_COVER_FIRST[a] for a in F3_REF))
    ck('b_pairs_equal', all(FROZEN_REF[a] == FROZEN_REF[b] for a, b in PAIRS))
    ck('b_q31_unpriced', not any('q31' in a for a in FROZEN_REF))
    raised_vs_f4 = sorted(a for a in F3_REF if FROZEN_REF[a] != F4_REF[a])
    raised_vs_f3 = sorted(a for a in F3_REF if FROZEN_REF[a] != F3_REF[a])

    import oqs
    sizes = {}
    for a in FROZEN_REF:
        with oqs.Signature(a) as s:
            d = s.details
        sizes[a] = (int(d['length_signature']), int(d['length_public_key']))
    fmis = [(a, FROZEN_FIRST[a], max(cs(s) + s + cs(p) + p, FROZEN_REF[a])) for a, (s, p) in sizes.items()
            if max(cs(s) + s + cs(p) + p, FROZEN_REF[a]) != FROZEN_FIRST[a]]
    ck('b_first_formula_10_of_10', not fmis, fmis)
    ck('b_ref_covers_sig_witness', all(FROZEN_REF[a] >= cs(s) + s for a, (s, _) in sizes.items()))

    # ---- C: F3 rule with F5 constants + C++17 second coding ----
    spec = importlib.util.spec_from_file_location('f3_for_f5', str(F3P))
    f3 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(f3)
    f3.FROZEN_REF = dict(FROZEN_REF)
    f3.FROZEN_FIRST = dict(FROZEN_FIRST)
    en = set(oqs.get_enabled_sig_mechanisms())
    ext = {}
    for u in f3.UNPRICED:
        if u in en:
            with oqs.Signature(u) as s:
                ext[u] = (int(s.details['length_signature']), int(s.details['length_public_key']))
    vec = []
    for a, (s, p) in sorted(sizes.items()):
        vec += [(a, 'F', s, p), (a, 'R', s, 0), (a, 'F', s + 1, p), (a, 'F', s - 1, p), (a, 'F', s, p - 1),
                (a, 'F', s, p + 1), (a, 'R', s - 1, 0), (a, 'R', s + 1, 0), (a, 'R', s, p), (a, 'F', s, 0)]
    for u in f3.UNPRICED:
        s, p = ext.get(u, (100, 100))
        vec += [(u, 'F', s, p), (u, 'R', s, 0)]
    py = [f3.charge(sizes, *v) for v in vec]
    exp_hits = all(py[i] == (FROZEN_FIRST[v[0]] if v[1] == 'F' else FROZEN_REF[v[0]])
                   for i, v in enumerate(vec) if v[0] in sizes and v[2] == sizes[v[0]][0]
                   and ((v[1] == 'F' and v[3] == sizes[v[0]][1]) or (v[1] == 'R' and v[3] == 0)))
    n_acc = sum(1 for o in py if o > 0)
    ck('c_python_exact_hits_f5', exp_hits)
    ck('c_python_counts', n_acc == 20 and sum(1 for o in py if o == -1) == len(vec) - 20, (n_acc, len(vec)))
    rows = ',\n'.join('  {%s, %dL, %dL, %dL}' % (json.dumps(a), sizes[a][0], sizes[a][1], FROZEN_REF[a])
                      for a in sorted(sizes))
    cpp, err = None, None
    with tempfile.TemporaryDirectory() as td:
        src, binp = os.path.join(td, 'f5.cpp'), os.path.join(td, 'f5')
        Path(src).write_text(f3.CPP_TEMPLATE.replace('@ROWS@', rows))
        c = subprocess.run(['g++', '-std=c++17', '-O2', '-Wall', '-o', binp, src], capture_output=True, text=True)
        if c.returncode == 0:
            r = subprocess.run([binp], input='\n'.join('%s %s %d %d' % v for v in vec) + '\n',
                               capture_output=True, text=True, timeout=60)
            try:
                cpp = [int(x) for x in r.stdout.split()]
            except Exception as e:
                err = str(e)
        else:
            err = c.stderr[-300:]
    ck('c_cpp_compiled', cpp is not None, err)
    mis = [] if cpp is None else [(vec[i], py[i], cpp[i] if i < len(cpp) else None)
                                  for i in range(len(vec)) if i >= len(cpp) or cpp[i] != py[i]]
    ck('c_cpp_equals_python', cpp is not None and len(cpp) == len(vec) and not mis, mis[:5])
    canon = json.dumps([list(v) + [o] for v, o in zip(vec, py)], separators=(',', ':'))

    # ---- Z: worst-work mix, controls, byte bound ----
    import z3

    def mix(its):
        sv = z3.Solver()
        ns = [z3.Int('n%d' % k) for k in range(len(its))]
        for n in ns:
            sv.add(n >= 0)
        sv.add(z3.Sum([n * c for n, (c, _) in zip(ns, its)]) <= B)
        sv.add(z3.Sum([z3.ToReal(n) * z3.RealVal('%d/%d' % (Fr(w).numerator, Fr(w).denominator))
                       for n, (_, w) in zip(ns, its)]) > B)
        return str(sv.check())
    w_ref = {a: max(Fr(F4_COVER_REF[a]) / MARGIN, Fr(Q7_COVER_REF[a])) for a in FROZEN_REF}
    w_first = {a: max(Fr(F4_COVER_FIRST[a]) / MARGIN, w_ref[a]) for a in FROZEN_REF}
    z_main = mix([(FROZEN_REF[a], w_ref[a]) for a in FROZEN_REF] + [(FROZEN_FIRST[a], w_first[a]) for a in FROZEN_REF])
    z_c1 = mix([(F3_REF['OV-Ip'], Fr(F4_COVER_REF['OV-Ip']) / MARGIN)])
    z_c2 = mix([(F4_COVER_REF['OV-Is'], Fr(Q7_COVER_REF['OV-Is']))])
    ck('z1_all20_worst_work_unsat', z_main == 'unsat', z_main)
    ck('z2_f3_ovip_782_control_sat', z_c1 == 'sat', z_c1)
    ck('z2_f4_ovis_1146_vs_q7_control_sat', z_c2 == 'sat', z_c2)
    wit = [(FROZEN_REF[a], cs(s) + s) for a, (s, p) in sizes.items()] + \
          [(FROZEN_FIRST[a], cs(s) + s + cs(p) + p) for a, (s, p) in sizes.items()]
    z_b = mix(wit)
    ci = min(range(len(wit)), key=lambda i: wit[i][1])
    ctl = list(wit)
    ctl[ci] = (wit[ci][1] - 1, wit[ci][1])
    z_bc = mix(ctl)
    ck('z3_charge_implies_bytes_unsat', z_b == 'unsat', z_b)
    ck('z3_bytes_control_sat', z_bc == 'sat', z_bc)

    # ---- S: standardness ----
    over = MIN = 94 * 4 + 2 + 1
    nonstd = sorted(a for a, (s, p) in sizes.items() if cs(s) + s + cs(p) + p + MIN > 400000)
    ck('s_nonstandard_first_only_OV-Is', nonstd == ['OV-Is'], nonstd)

    e4_disk = literal(E4, 'FROZEN_REF')
    token = 'F5_TABLE_FROZEN' if not FAILS else 'F5_NOT_FROZEN'
    tab_sha = hashlib.sha256(json.dumps({'ref': FROZEN_REF, 'first': FROZEN_FIRST}, sort_keys=True,
                                        separators=(',', ':')).encode()).hexdigest()
    report.update({
        'F3_REF': F3_REF, 'F4_REF': F4_REF, 'F4_COVER_REF': F4_COVER_REF, 'Q7_COVER_REF': Q7_COVER_REF,
        'Q7_cover_sha16_cited': Q7_COVER_SHA16, 'F4_cover_sha_recomputed': got,
        'FROZEN_REF': FROZEN_REF, 'FROZEN_FIRST': FROZEN_FIRST, 'table_sha256': tab_sha,
        'raised_vs_F4': raised_vs_f4, 'raised_vs_F3': raised_vs_f3,
        'worst_work_ref_wu': {a: round(float(w), 2) for a, w in w_ref.items()},
        'vectors': {'count': len(vec), 'accepted': n_acc, 'sha256': hashlib.sha256(canon.encode()).hexdigest()},
        'z3': {'all20_worst_work': z_main, 'ctrl_f3_ovip_782': z_c1, 'ctrl_f4_ovis_1146_vs_q7': z_c2,
               'charge_implies_bytes': z_b, 'bytes_ctrl': z_bc, 'version': z3.get_version_string()},
        'nonstandard_first_spends': nonstd,
        'e4_on_disk_is_superseded_f3_table': e4_disk == F3_REF,
        'token': token,
        'red_team_handoff': 'RT-Q3D.8: point the RT-Q3D.5 shim at this file FROZEN_REF (table_sha256) for the forward test; E4/F3 literals are history.',
        'scope': 'Deterministic. No timing run: F5 >= every price that F4 (T2334, 2 runs) and RT-Q3D.7 (T2327, 3 runs + archived) required, and reference headroom scales with the charge. One host basis; cross-CPU via T-Q3D7-LLC-XCPU. Price-only; 0 consensus bytes; q31 unpriced.',
        'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS), 'failures': FAILS,
        'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-F5 | %s | %d/%d checks | OV-Ip %d OV-Is %d OV-Ip-pkc %d OV-Is-pkc %d | raised vs F4 %s | cpp==py %d vectors | z3 %s ctrl %s/%s | table %s' % (
        'PASS' if not FAILS else 'FAIL', token, len(CHECKS) - len(FAILS), len(CHECKS), FROZEN_REF['OV-Ip'],
        FROZEN_REF['OV-Is'], FROZEN_REF['OV-Ip-pkc'], FROZEN_REF['OV-Is-pkc'], raised_vs_f4, len(vec),
        z_main, z_c1, z_c2, tab_sha[:16]))
    sys.exit(0 if not FAILS else 1)


if __name__ == '__main__':
    main()
