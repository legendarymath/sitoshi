#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-F4: price the OV-Ip outlier from RT-Q3D.6 and freeze the table for v1.5.

Why: in T2323, one RT-Q3D.5 run at F3 prices came out OPEN. OV-Ip's 782 WU reference charge had
headroom 0.7166 (dense R_adv 1.2883 > cap 1.01764), and OV-Ip-pkc had 1.0219 where it needed 1.0222.
RT-Q3D.7 (T2327) kept that run as data and printed a covering price of OV-Ip 782 -> 1,123 WU.
An OV-Ip check reads a 321,300-byte key, so its cost depends on the cache. A node with a smaller cache
can hit the outlier on every block, so F4 charges for it.

Rule, fixed before any new run:
  F4_REF[a] = max(F3_REF[a], ceil(1.05 * worst minimum-safe charge observed))
  key formats that verify the same way (pkc / pkc-skc) take the higher price of the pair
  FROZEN_FIRST[a] = max(cs(sig)+sig+cs(pk)+pk, F4_REF[a])   (no timing input; unchanged from F3)

Gate (T2330's 4-run version timed out; this version uses 2 runs):
  D1 the archived derivation reproduces F4_REF; the pairs are equal; OV-Ip >= RT-Q3D.7's 1,123 WU;
     FROZEN_FIRST follows the formula from liboqs sizes;
  D2 a temporary copy of the repo reuses every file except E4, whose FROZEN_REF is set to F4_REF;
     RT-Q3D.5 and RT-Q3D.3 are copied byte for byte (sha checked) and RT-Q3D.5 runs unchanged;
  T1 run 0 on a quiet core; run 1 under RT-Q3D.7's two 256 MiB copy loops on cores sharing L3;
  T2 each run must report charges equal to F4 (shows the copied E4 was used);
  Z  Z3: no integer mix of all 20 charged checks within 4,000,000 WU has total worst-case
     minimum-safe cost > 4,000,000 (unsat). Control: OV-Ip at the old 782 WU with the archived
     outlier is sat.
Token: F4_TABLE_FROZEN iff both runs print RTQ3D5_E4_CLOSED and ceil(1.05*min_safe) <= table
for every check in every run; otherwise F4_RAISE_REQUIRED with the raised table printed.
Exit 0 iff the harness is valid and D1/D2/T2/Z hold; the token carries the timing verdict.
Price-only; 0 consensus bytes; enables nothing; q31 unpriced; E4/F3 on disk unchanged.
'''
import hashlib, importlib.util, json, math, shutil, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = ROOT / 'specs' / 'drafts'
RT = ROOT / 'implementation' / 'redteam'
E4 = D / 'sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
Q5 = RT / 'rt_q3d5_e4_floor_first_closure_gate.py'
Q3 = RT / 'rt_q3d3_e2_adjudication_gate.py'
Q6 = RT / 'rt_q3d6_floor_first_table_seal_gate.py'
Q7 = RT / 'rt_q3d7_memory_pressure_covering_table_gate.py'
B = 4_000_000
MARGIN = Fr(105, 100)
TOKEN_IN = 'RTQ3D5_E4_CLOSED'
RTQ3D7_OVIP_COVER = 1123

F3_REF = {'OV-Ip': 782, 'OV-Is': 1027, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2370,
          'OV-Ip-pkc-skc': 2430, 'OV-Is-pkc': 2756, 'OV-Is-pkc-skc': 2799,
          'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
# ---- normative constants (WU), proposed for v1.5 ----
F4_REF = {'OV-Ip': 1146, 'OV-Is': 1027, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436,
          'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799,
          'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629}
FROZEN_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730,
                'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678,
                'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629}
PAIRS = (('OV-Ip-pkc', 'OV-Ip-pkc-skc'), ('OV-Is-pkc', 'OV-Is-pkc-skc'))
# T2323 archived RT-Q3D.5 run 1 (ref headroom at F3 prices, 4 dp as printed)
ARCHIVED_H = {'OV-Ip': Fr(7166, 10000), 'OV-Ip-pkc': Fr(10219, 10000)}
HALF_ULP_H = Fr(5, 100000)   # printed headroom rounding -> take the conservative side
HALF_ULP_MS = Fr(5, 100)     # min_safe printed to 1 dp

CHECKS, FAILS = [], []


def ck(name, ok, detail=None):
    CHECKS.append(name)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def die(msg, extra=None):
    print(json.dumps({'harness_failure': msg, 'extra': extra}, default=str))
    print('FAIL: SIT-BIP-0002 R6.5-F4 harness | ' + msg)
    sys.exit(1)


def sha(p):
    try:
        return hashlib.sha256(Path(p).read_bytes()).hexdigest()[:16]
    except Exception:
        return None


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def load(path, name):
    if not path.exists():
        die('missing source', str(path))
    spec = importlib.util.spec_from_file_location(name, str(path))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def pair_up(tab):
    out = dict(tab)
    for a, b in PAIRS:
        v = max(out[a], out[b])
        out[a] = out[b] = v
    return out


def build_shadow(tmp):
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
    (dr / E4.name).write_text('# F4 shadow: RT-Q3D.5 AST-reads FROZEN_REF only\nFROZEN_REF = %r\n' % (F4_REF,))
    return rt / Q5.name, dr / E4.name


def run_q5(q6, q5_shadow, shadow_root, tag):
    try:
        p = subprocess.run([sys.executable, str(q5_shadow)], cwd=str(shadow_root), capture_output=True,
                           text=True, timeout=300)
    except Exception as e:
        die('RT-Q3D.5 %s run error %s' % (tag, str(e)[:80]))
    if p.returncode != 0:
        die('RT-Q3D.5 %s rc=%d' % (tag, p.returncode), p.stdout[-300:] + p.stderr[-200:])
    try:
        rep, line = q6.parse(p.stdout)
    except Exception as e:
        die('RT-Q3D.5 %s unparseable %s' % (tag, str(e)[:80]))
    rep['_mode'], rep['_line'] = tag, line
    return rep


def main():
    T0 = time.time()
    report = {'gate': 'SIT-BIP-0002 R6.5-F4 (outlier-covering reference prices, frozen for v1.5)',
              'rule': "F4_REF = max(F3_REF, ceil(1.05*worst min-safe)); pkc/pkc-skc pairs equal; FROZEN_FIRST = max(cs+sig+cs+pk, F4_REF)",
              'source_sha256_16': {k: sha(v) for k, v in
                                   {'E4': E4, 'RTQ3D5': Q5, 'RTQ3D3': Q3, 'RTQ3D6': Q6, 'RTQ3D7': Q7}.items()}}
    ck('sources_present', all(report['source_sha256_16'].values()), report['source_sha256_16'])

    # ---- D1: deterministic derivation ----
    arch_ms = {a: Fr(F3_REF[a]) / (h - HALF_ULP_H) for a, h in ARCHIVED_H.items()}
    derived = dict(F3_REF)
    for a, ms in arch_ms.items():
        derived[a] = max(F3_REF[a], ceil_fr(MARGIN * ms))
    derived = pair_up(derived)
    ck('d1_archived_derivation_equals_F4', derived == F4_REF, {a: (derived[a], F4_REF[a]) for a in F4_REF if derived[a] != F4_REF[a]})
    ck('d1_pairs_equal', all(F4_REF[a] == F4_REF[b] for a, b in PAIRS))
    ck('d1_ovip_ge_rtq3d7_cover', F4_REF['OV-Ip'] >= RTQ3D7_OVIP_COVER, F4_REF['OV-Ip'])
    ck('d1_no_price_lowered', all(F4_REF[a] >= F3_REF[a] for a in F3_REF))
    e4_disk = load(Q3, 'q3_for_f4').ast_consts(E4, {'FROZEN_REF'}).get('FROZEN_REF')
    ck('d1_e4_on_disk_still_F3', e4_disk == F3_REF, e4_disk)

    import oqs
    sizes = {}
    for a in F4_REF:
        with oqs.Signature(a) as s:
            d = s.details
        sizes[a] = (int(d['length_signature']), int(d['length_public_key']))
    fmis = [(a, FROZEN_FIRST[a], max(cs(s) + s + cs(p) + p, F4_REF[a])) for a, (s, p) in sizes.items()
            if max(cs(s) + s + cs(p) + p, F4_REF[a]) != FROZEN_FIRST[a]]
    ck('d1_first_formula_10_of_10', not fmis, fmis)
    ck('d1_ref_covers_sig_witness', all(F4_REF[a] >= cs(s) + s for a, (s, _) in sizes.items()))
    if FAILS:
        report.update(verdict='F4_INPUT_INVALID', failures=FAILS)
        print(json.dumps(report, indent=1, default=str))
        print('FAIL: SIT-BIP-0002 R6.5-F4 | F4_INPUT_INVALID | %s' % FAILS[:3])
        sys.exit(1)

    # ---- D2/T1: shadow tree + 2 timed runs ----
    q6 = load(Q6, 'q6_for_f4')
    q7 = load(Q7, 'q7_for_f4')
    shadow_root = Path(tempfile.mkdtemp(prefix='f4_shadow_'))
    q5s, e4s = build_shadow(shadow_root)
    ck('d2_q5_copy_identical', sha(q5s) == sha(Q5))
    ck('d2_q3_copy_identical', sha(q5s.parent / Q3.name) == sha(Q3))
    core, s_cores, _sib, _l3n, src = q7.choose_cores()
    runs = [run_q5(q6, q5s, shadow_root, 'quiet')]
    tmp = tempfile.mkdtemp(prefix='f4_stress_')
    procs = q7.start_stress(s_cores, tmp)
    try:
        r = run_q5(q6, q5s, shadow_root, 'stress')
    finally:
        bw = q7.stop_stress(procs)
    runs.append(r)
    ck('t1_stressors_ran_whole_run', all(b['gb_per_s'] is not None and b['alive_at_end'] for b in bw), bw)

    # ---- T2 + covering ----
    ms_ref = {a: [] for a in F4_REF}
    ms_first = {a: [] for a in F4_REF}
    for a, ms in arch_ms.items():
        ms_ref[a].append((ms, 'archived'))
    per_run, tab_bad = [], []
    for i, r in enumerate(runs):
        tab = {t['alg']: t for t in r['table']}
        if sorted(tab) != sorted(F4_REF):
            tab_bad.append({'run': i, 'algs': sorted(tab)})
            continue
        row = {'run': i, 'mode': r['_mode'], 'token': r.get('token'), 'noise': r.get('control_noise'),
               'worst': r.get('worst'), 'e4_sha': (r.get('source_sha256_16') or {}).get('E4'), 'headroom': {}}
        for a, t in tab.items():
            if int(t['frozen_ref_wu']) != F4_REF[a] or int(t['floor_first_wu']) != FROZEN_FIRST[a]:
                tab_bad.append({'run': i, 'alg': a, 'got': [t['frozen_ref_wu'], t['floor_first_wu']]})
            if t.get('min_safe_ref_wu') is not None:
                ms_ref[a].append((Fr(str(t['min_safe_ref_wu'])) + HALF_ULP_MS, i))
            if t.get('min_safe_first_wu') is not None:
                ms_first[a].append((Fr(str(t['min_safe_first_wu'])) + HALF_ULP_MS, i))
            row['headroom'][a] = [t.get('ref_headroom'), t.get('first_headroom')]
        per_run.append(row)
    ck('t2_runs_used_F4_prices', not tab_bad, tab_bad[:4])
    ck('t2_runs_read_shadow_e4', all(p['e4_sha'] == sha(e4s) for p in per_run), [p['e4_sha'] for p in per_run])

    need_ref = {a: max([ceil_fr(MARGIN * m) for m, _ in ms_ref[a]] or [0]) for a in F4_REF}
    need_first = {a: max([ceil_fr(MARGIN * m) for m, _ in ms_first[a]] or [0]) for a in F4_REF}
    cover_ref = pair_up({a: max(F4_REF[a], need_ref[a]) for a in F4_REF})
    cover_first = {a: max(FROZEN_FIRST[a], need_first[a], cover_ref[a]) for a in F4_REF}
    raised = sorted(a for a in F4_REF if cover_ref[a] != F4_REF[a] or cover_first[a] != FROZEN_FIRST[a])
    closed = sum(1 for r in runs if r.get('token') == TOKEN_IN)

    # ---- Z: all-20 mix at worst observed min-safe cost ----
    import z3
    items = []
    for a in F4_REF:
        wr = max([m for m, _ in ms_ref[a]] or [Fr(0)])
        wf = max([m for m, _ in ms_first[a]] or [Fr(0)])
        items.append((a, 'R', cover_ref[a], wr))
        items.append((a, 'F', cover_first[a], wf))

    def mix(its):
        sv = z3.Solver()
        ns = [z3.Int('n%d' % k) for k in range(len(its))]
        for n in ns:
            sv.add(n >= 0)
        sv.add(z3.Sum([n * c for n, (_, _, c, _) in zip(ns, its)]) <= B)
        sv.add(z3.Sum([z3.ToReal(n) * z3.RealVal('%d/%d' % (w.numerator, w.denominator))
                       for n, (_, _, _, w) in zip(ns, its)]) > B)
        return str(sv.check())
    z_main = mix(items)
    z_ctrl = mix([('OV-Ip', 'R', F3_REF['OV-Ip'], arch_ms['OV-Ip'])])
    ck('z3_cover_table_unsat', z_main == 'unsat', z_main)
    ck('z3_f3_ovip_archived_control_sat', z_ctrl == 'sat', z_ctrl)

    frozen = closed == len(runs) and not raised
    token = 'F4_TABLE_FROZEN' if frozen else 'F4_RAISE_REQUIRED'
    cover_sha = hashlib.sha256(json.dumps({'ref': cover_ref, 'first': cover_first}, sort_keys=True,
                                          separators=(',', ':')).encode()).hexdigest()
    report.update({
        'timed_core': core, 'stress_cores': s_cores, 'stress_core_source': src, 'stress_bandwidth': bw,
        'runs': len(runs), 'runs_closed': closed, 'per_run': per_run,
        'archived_min_safe_ref': {a: round(float(m), 1) for a, m in arch_ms.items()},
        'need_ref_wu': need_ref, 'need_first_wu': need_first,
        'F3_REF': F3_REF, 'F4_REF': F4_REF, 'FROZEN_FIRST': FROZEN_FIRST,
        'covering_ref': cover_ref, 'covering_first': cover_first, 'covering_sha256': cover_sha,
        'raised_algs': raised,
        'z3': {'all20_mix_at_cover': z_main, 'ovip_782_archived_control': z_ctrl, 'version': z3.get_version_string()},
        'token': token,
        'next_step': ('freeze F4_REF/FROZEN_FIRST for v1.5; Release Editor carries them into SIT-BIP-0001.typ'
                      if frozen else 'write covering_ref/covering_first as F5 literals; no rerun of the same table'),
        'scope': 'One host. RT-Q3D.5/RT-Q3D.3 run unchanged from byte-identical copies in a temporary repo copy where only E4 FROZEN_REF = F4_REF. 1 quiet + 1 run under RT-Q3D.7 shared-L3 copy load. Single-candidate timed blocks; Z3 mixes all 20 checks. q31 unpriced. Price-only; 0 consensus bytes; E4/F3 on disk unchanged. Cross-CPU via T-Q3D7-LLC-XCPU.',
        'checks_passed': len(CHECKS) - len(FAILS), 'checks_total': len(CHECKS), 'failures': FAILS,
        'runtime_s': round(time.time() - T0, 2)})
    shutil.rmtree(shadow_root, ignore_errors=True)
    print(json.dumps(report, indent=1, default=str))
    print('%s: SIT-BIP-0002 R6.5-F4 | %s | %d/%d checks | runs closed %d/%d | OV-Ip ref %d need %d | raised %s | z3 %s ctrl %s | cover %s | %.1fs' % (
        'PASS' if not FAILS else 'FAIL', token, len(CHECKS) - len(FAILS), len(CHECKS), closed, len(runs),
        F4_REF['OV-Ip'], need_ref['OV-Ip'], raised, z_main, z_ctrl, cover_sha[:16], time.time() - T0))
    sys.exit(0 if not FAILS else 1)


if __name__ == '__main__':
    main()
