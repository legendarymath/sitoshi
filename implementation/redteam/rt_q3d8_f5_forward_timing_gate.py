#!/usr/bin/env python3
'''RT-Q3D.8 (Red-Team): forward-time Architect's F5 frozen R6.5 reference table under RT-Q3D.5.

Why. F5 (T2337) set FROZEN_REF = pair_up(max(F4 measured cover, RT-Q3D.7 cover)) with no timing
run, arguing headroom scales with the charge. That covers only the blocks already measured. A fresh
sample, quiet or under shared-L3 pressure, can still need more. T2332 and T2341 never ran (pod
timeout; missing file), so F5 has had no independent timing.

Gate (no transcription: F5's literals are AST-read from the F5 file):
  D1 F5 file present; FROZEN_REF/FROZEN_FIRST/F4_COVER_REF/Q7_COVER_REF parse; the table sha starts 74cce98b2572762f;
     F5 >= archived T2323 derivation (F3/(h-ulp)*1.05), >= F4 measured cover, >= RT-Q3D.7 cover;
     pkc/pkc-skc pairs equal; FROZEN_FIRST = max(cs+sig+cs+pk, ref) from liboqs sizes.
  T1 shadow repo: every file symlinked except E4 (FROZEN_REF := F5) and byte-identical copies of
     RT-Q3D.5/RT-Q3D.3. RT-Q3D.5 runs UNCHANGED: run 0 quiet, run 1 under RT-Q3D.7's 2x256 MiB
     copy loops on L3-sharing cores (stressors alive for the whole run).
  T2 each run charged exactly F5 (ref and first) and read the shadow E4.
  Z  Z3: no integer mix of all 20 charged checks within 4,000,000 WU exceeds 4,000,000 at the worst
     observed min-safe cost (unsat); control: OV-Ip at F3's 782 vs archived outlier is sat.
Token RTQ3D8_F5_SEALED iff every run prints RTQ3D5_E4_CLOSED, all headrooms >= 1, and
ceil(1.05*min_safe) <= F5 for every check in every run; else RTQ3D8_F5_RAISE_REQUIRED + next table.
Exit 0 iff harness valid and D1/T2/Z hold (the token carries the timing verdict).
Price-only; 0 consensus bytes; q31 unpriced; E4/F3 on disk are history, untouched.
'''
import ast, hashlib, importlib.util, json, os, shutil, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / 'specs' / 'drafts'
RT = ROOT / 'implementation' / 'redteam'
E4 = D / 'sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
F3P = D / 'sit_bip_0002_r6_5_f3_literal_charge_table.py'
F5P = D / 'sit_bip_0002_r6_5_f5_merged_covering_literals.py'
Q5 = RT / 'rt_q3d5_e4_floor_first_closure_gate.py'
Q3 = RT / 'rt_q3d3_e2_adjudication_gate.py'
Q6 = RT / 'rt_q3d6_floor_first_table_seal_gate.py'
Q7 = RT / 'rt_q3d7_memory_pressure_covering_table_gate.py'
B = 4_000_000
MARGIN = Fr(105, 100)
TOKEN_IN = 'RTQ3D5_E4_CLOSED'
F5_SHA16 = '74cce98b2572762f'
PAIRS = (('OV-Ip-pkc', 'OV-Ip-pkc-skc'), ('OV-Is-pkc', 'OV-Is-pkc-skc'))
ARCHIVED_H = {'OV-Ip': Fr(7166, 10000), 'OV-Ip-pkc': Fr(10219, 10000)}  # T2323 run at F3 prices
HALF_ULP_H = Fr(5, 100000)
HALF_ULP_MS = Fr(5, 100)
RUN_TIMEOUT = int(os.environ.get('RTQ3D8_RUN_TIMEOUT', '150'))

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def die(msg, extra=None):
    print(json.dumps({'harness_failure': msg, 'extra': extra, 'checks_failed': FAILS}, default=str))
    print('FAIL: RT-Q3D.8 harness | ' + msg)
    sys.exit(1)


def sha16(p):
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


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def pair_up(tab):
    out = dict(tab)
    for a, b in PAIRS:
        v = max(out[a], out[b])
        out[a] = out[b] = v
    return out


def load(path, name):
    if not path.exists():
        die('missing source', str(path))
    spec = importlib.util.spec_from_file_location(name, str(path))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def build_shadow(tmp, ref):
    tmp = Path(tmp)
    for top in ROOT.iterdir():
        if top.name in ('implementation', 'specs'):
            continue
        (tmp / top.name).symlink_to(top)
    for sub in ('implementation', 'specs'):
        (tmp / sub).mkdir()
        for d in (ROOT / sub).iterdir():
            if (sub, d.name) in (('implementation', 'redteam'), ('specs', 'drafts')):
                continue
            (tmp / sub / d.name).symlink_to(d)
    rt = tmp / 'implementation' / 'redteam'
    rt.mkdir()
    for f in RT.iterdir():
        if f.name in (Q5.name, Q3.name):
            shutil.copy2(f, rt / f.name)
        else:
            (rt / f.name).symlink_to(f)
    dr = tmp / 'specs' / 'drafts'
    dr.mkdir()
    for f in D.iterdir():
        if f.name != E4.name:
            (dr / f.name).symlink_to(f)
    (dr / E4.name).write_text('# RT-Q3D.8 shadow: FROZEN_REF = F5 (AST-read from %s)\nFROZEN_REF = %r\n'
                              % (F5P.name, dict(ref)))
    return rt / Q5.name, dr / E4.name


def run_q5(q6, q5s, root, tag):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, str(q5s)], cwd=str(root), capture_output=True, text=True,
                           timeout=RUN_TIMEOUT)
    except Exception as e:
        die('RT-Q3D.5 %s run error %s' % (tag, str(e)[:80]))
    if p.returncode != 0:
        die('RT-Q3D.5 %s rc=%d' % (tag, p.returncode), p.stdout[-300:] + p.stderr[-200:])
    try:
        rep, line = q6.parse(p.stdout)
    except Exception as e:
        die('RT-Q3D.5 %s unparseable %s' % (tag, str(e)[:80]))
    rep['_mode'], rep['_line'], rep['_s'] = tag, line, round(time.time() - t, 1)
    return rep


def main():
    T0 = time.time()
    report = {'gate': 'RT-Q3D.8 (forward timing of SIT-BIP-0002 R6.5-F5 frozen table)',
              'source_sha256_16': {k: sha16(v) for k, v in {'E4': E4, 'F3': F3P, 'F5': F5P, 'RTQ3D5': Q5,
                                                             'RTQ3D3': Q3, 'RTQ3D6': Q6, 'RTQ3D7': Q7}.items()}}
    if not all(report['source_sha256_16'].values()):
        die('sources missing', report['source_sha256_16'])

    # ---- D1: F5 literals, read from the file ----
    REF = literal(F5P, 'FROZEN_REF')
    FIRST = literal(F5P, 'FROZEN_FIRST')
    F4C = literal(F5P, 'F4_COVER_REF')
    F3_REF = literal(F3P, 'FROZEN_REF')
    if not (isinstance(REF, dict) and isinstance(FIRST, dict) and isinstance(F4C, dict) and isinstance(F3_REF, dict)):
        die('F5/F3 literals unreadable')
    Q7C = dict(F3_REF, **{'OV-Ip': 1123, 'OV-Ip-pkc': 2386, 'OV-Is': 1148})  # T2327 cover, sha 3addefa4...
    tsha = hashlib.sha256(json.dumps({'ref': REF, 'first': FIRST}, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()
    ck('d1_f5_table_sha', tsha.startswith(F5_SHA16), tsha)
    ck('d1_same_alg_set', sorted(REF) == sorted(FIRST) == sorted(F3_REF) == sorted(F4C))
    arch_ms = {a: Fr(F3_REF[a]) / (h - HALF_ULP_H) for a, h in ARCHIVED_H.items()}
    arch_need = {a: ceil_fr(MARGIN * ms) for a, ms in arch_ms.items()}
    ck('d1_f5_ge_archived', all(REF[a] >= v for a, v in arch_need.items()), arch_need)
    ck('d1_f5_ge_f4_cover', all(REF[a] >= F4C[a] for a in REF))
    ck('d1_f5_ge_q7_cover', all(REF[a] >= Q7C[a] for a in REF))
    ck('d1_pairs_equal', all(REF[a] == REF[b] for a, b in PAIRS))
    ck('d1_q31_unpriced', not any('q31' in a for a in REF))
    import oqs
    sizes = {}
    for a in REF:
        with oqs.Signature(a) as s:
            sizes[a] = (int(s.details['length_signature']), int(s.details['length_public_key']))
    fm = [a for a, (s, p) in sizes.items() if FIRST[a] != max(cs(s) + s + cs(p) + p, REF[a])]
    ck('d1_first_formula', not fm, fm)
    if FAILS:
        report.update(token='RTQ3D8_INPUT_INVALID', failures=FAILS)
        print(json.dumps(report, indent=1, default=str))
        print('FAIL: RT-Q3D.8 | RTQ3D8_INPUT_INVALID | %s' % FAILS[:3])
        sys.exit(1)

    # ---- T1: shadow tree, quiet + stress ----
    q6 = load(Q6, 'q6_for_q8')
    q7 = load(Q7, 'q7_for_q8')
    root = Path(tempfile.mkdtemp(prefix='rtq3d8_shadow_'))
    try:
        q5s, e4s = build_shadow(root, REF)
        ck('t1_q5_copy_identical', sha16(q5s) == sha16(Q5))
        ck('t1_q3_copy_identical', sha16(q5s.parent / Q3.name) == sha16(Q3))
        core, s_cores, _sib, _l3n, src = q7.choose_cores()
        runs = [run_q5(q6, q5s, root, 'quiet')]
        stmp = tempfile.mkdtemp(prefix='rtq3d8_stress_')
        procs = q7.start_stress(s_cores, stmp)
        try:
            runs.append(run_q5(q6, q5s, root, 'stress'))
        finally:
            bw = q7.stop_stress(procs)
            shutil.rmtree(stmp, ignore_errors=True)
        ck('t1_stressors_alive_whole_run', all(b.get('gb_per_s') is not None and b.get('alive_at_end') for b in bw), bw)

        # ---- T2 + need ----
        # Seed each archived alg with its own T2323 min-safe (F3 price / archived headroom).
        ms_ref = {a: ([(arch_ms[a], 'archived')] if a in arch_ms else []) for a in REF}
        ms_first = {a: [] for a in REF}
        bad, per_run, low_h = [], [], []
        for i, r in enumerate(runs):
            tab = {t['alg']: t for t in r['table']}
            if sorted(tab) != sorted(REF):
                bad.append({'run': i, 'algs': sorted(tab)})
                continue
            row = {'run': i, 'mode': r['_mode'], 's': r['_s'], 'token': r.get('token'),
                   'noise': r.get('control_noise'), 'e4_sha': (r.get('source_sha256_16') or {}).get('E4'),
                   'headroom': {}}
            for a, t in tab.items():
                if int(t['frozen_ref_wu']) != REF[a] or int(t['floor_first_wu']) != FIRST[a]:
                    bad.append({'run': i, 'alg': a, 'got': [t['frozen_ref_wu'], t['floor_first_wu']]})
                if t.get('min_safe_ref_wu') is not None:
                    ms_ref[a].append((Fr(str(t['min_safe_ref_wu'])) + HALF_ULP_MS, i))
                if t.get('min_safe_first_wu') is not None:
                    ms_first[a].append((Fr(str(t['min_safe_first_wu'])) + HALF_ULP_MS, i))
                hr, hf = t.get('ref_headroom'), t.get('first_headroom')
                row['headroom'][a] = [hr, hf]
                for h in (hr, hf):
                    if h is not None and float(h) < 1.0:
                        low_h.append((i, a, h))
            per_run.append(row)
        ck('t2_runs_charged_f5', not bad, bad[:4])
        ck('t2_runs_read_shadow_e4', all(p['e4_sha'] == sha16(e4s) for p in per_run), [p['e4_sha'] for p in per_run])
    finally:
        shutil.rmtree(root, ignore_errors=True)

    need_ref = {a: max([ceil_fr(MARGIN * v) for v, _ in ms_ref[a]] or [0]) for a in REF}
    need_first = {a: max([ceil_fr(MARGIN * v) for v, _ in ms_first[a]] or [0]) for a in REF}
    next_ref = pair_up({a: max(REF[a], need_ref[a]) for a in REF})
    next_first = {a: max(FIRST[a], need_first[a], next_ref[a]) for a in REF}
    raised = sorted(a for a in REF if next_ref[a] != REF[a] or next_first[a] != FIRST[a])
    closed = sum(1 for r in runs if r.get('token') == TOKEN_IN)
    min_ratio = {a: round(REF[a] / float(need_ref[a]), 4) for a in REF if need_ref[a]}

    # ---- Z ----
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
    w_ref = {a: max([v for v, _ in ms_ref[a]] + [Fr(F4C[a]) / MARGIN, Fr(Q7C[a]) / MARGIN]) for a in REF}
    w_first = {a: max([v for v, _ in ms_first[a]] + [w_ref[a]]) for a in REF}
    z_main = mix([(next_ref[a], w_ref[a]) for a in REF] + [(next_first[a], w_first[a]) for a in REF])
    z_ctrl = mix([(F3_REF['OV-Ip'], arch_ms['OV-Ip'])])
    ck('z_all20_unsat', z_main == 'unsat', z_main)
    ck('z_f3_ovip_782_ctrl_sat', z_ctrl == 'sat', z_ctrl)

    sealed = closed == len(runs) and not raised and not low_h and not FAILS
    token = 'RTQ3D8_F5_SEALED' if sealed else 'RTQ3D8_F5_RAISE_REQUIRED'
    nsha = hashlib.sha256(json.dumps({'ref': next_ref, 'first': next_first}, sort_keys=True,
                                     separators=(',', ':')).encode()).hexdigest()
    report.update({
        'f5_table_sha256': tsha, 'F5_REF': REF, 'F5_FIRST': FIRST,
        'timed_core': core, 'stress_cores': s_cores, 'stress_core_source': src, 'stress_bandwidth': bw,
        'runs': len(runs), 'runs_closed': closed, 'per_run': per_run, 'headroom_below_1': low_h,
        'need_ref_wu': need_ref, 'need_first_wu': need_first, 'f5_over_need_ref': min_ratio,
        'next_ref': next_ref, 'next_first': next_first, 'next_sha256': nsha, 'raised_algs': raised,
        'z3': {'all20_at_worst': z_main, 'f3_ovip_782_ctrl': z_ctrl, 'version': z3.get_version_string()},
        'token': token,
        'veto_effect': ('Red-Team lifts the R6.5 price-table blocker once Architect/Release cite F5 (sha %s) as the only live table; E4/F3 literals are history.' % F5_SHA16)
                       if sealed else 'Veto stands: Architect writes next_ref/next_first as F6 literals; Red-Team retimes that table only.',
        'scope': 'One host; RT-Q3D.5 unchanged in a shadow repo where only E4 FROZEN_REF = F5 (AST-read). 1 quiet + 1 shared-L3 stress run. Single-candidate timed blocks; Z3 mixes all 20 checks. q31 unpriced. Cross-CPU remains T-Q3D7-LLC-XCPU. 0 consensus bytes.',
        'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS), 'failures': FAILS,
        'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    if FAILS:
        print('FAIL: RT-Q3D.8 | %s | %d/%d checks | %s' % (token, len(CHECKS) - len(FAILS), len(CHECKS), FAILS[:3]))
        sys.exit(1)
    print('PASS: RT-Q3D.8 | %s | runs_closed=%d/%d | raised=%s | next_sha16=%s | %d/%d checks'
          % (token, closed, len(runs), raised, nsha[:16], len(CHECKS) - len(FAILS), len(CHECKS)))


if __name__ == '__main__':
    main()
