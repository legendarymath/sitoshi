#!/usr/bin/env python3
"""Red-Team FN-DSA-T2: self-load SMT audit of Falcon-512 grinding headroom (follow-up to FE1-T1).

FE1-T1 (T2064) showed H3's binding grinding delta moves 1.323% -> 1.639% when the SMT sibling of every
timed core runs a pure SHA3-256 loop. A pure SHA3 sibling load is not adversary-controlled. The load an
attacker DOES control is Bitcoin Core's own -par script-check threads, which run Falcon verifications of the
same block on the sibling hyperthreads. T2 reruns H3 unchanged under three sibling conditions:
  A  siblings idle (by us)
  V  siblings run stock liboqs Falcon-padded-512 verify loops (the -par self-load analogue)
  S  siblings run FE1-T1's SHA3-256 loop (control, reproduces T1 arm B)
Thresholds:
  G_MIX     = 1468*alpha - 1 = 1.55624%   (FE-1 tapleaf 0xc4 @1,636 WU condition, as in FE1-T1)
  slack1468 = H3 model.slack_1468          (Falcon-only 1,468 WU slack, ~1.5859%)
Verdicts (exit 0 iff harness well posed):
  FNDSA_T2_SELF_LOAD_BOUNDED_T1F1_NONBLOCKING   max V binding <= G_MIX
  FNDSA_T2_SELF_LOAD_BREAKS_FE1_GMIX_ONLY       G_MIX < max V <= slack1468
  FNDSA_T2_SELF_LOAD_BREAKS_FALCON_1468         max V > slack1468 (reprice per own exact formula)
Also audits R6.5.F4 (T2067): its grinding allowance delta_F = (1468/1446-1)/1.5 = 22/2169 is derived, while
H3 measures the live binding delta; F4's s_max must use max(derived, measured).
0 consensus bytes. No rule changes.
"""
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
T1P = 'implementation/redteam/fe1_t1_smt_sibling_gate_isolation_audit.py'
H3P = 'implementation/redteam/fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py'
F4P = 'specs/drafts/sit_bip_0002_fn_dsa_f4_verifier_schedule_envelope.py'
ALPHA = F(3459, 5000000)
C_F, C_F_PRE, C_FE = 1468, 1446, 1636
BLOCK = 4_000_000
LIM = F(13836, 5)
G_MIX = C_F * ALPHA - 1
assert G_MIX == F(77812, 5000000)
N_MAX = BLOCK // C_F
DELTA_F4 = (F(C_F, C_F_PRE) - 1) / F(3, 2)
assert DELTA_F4 == F(22, 2169)
T2057 = {1: F(1), 8: F('0.9970790279350639'), 9: F('1.0091603432916643'), 10: F('1.038887113880584')}
T1_B = [F('0.016393411312951457'), F('0.016382624662071136')]
K_CORES = 8
PLAN = ['A', 'V', 'S', 'A', 'V']
FAILS = []


def log(*a):
    print('[rt-fndsa-t2 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def need(ok, msg):
    if not ok:
        FAILS.append(msg)
    return ok


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def load_t1():
    spec = importlib.util.spec_from_file_location('fe1_t1', str(ROOT / T1P))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


VLOAD = (
    'import os,sys,warnings\n'
    'os.sched_setaffinity(0,{int(sys.argv[1])})\n'
    'warnings.filterwarnings("ignore")\n'
    'import oqs\n'
    'alg,path=sys.argv[2],sys.argv[3]\n'
    's=oqs.Signature(alg); pk=s.generate_keypair()\n'
    'ms=[os.urandom(32) for _ in range(8)]; sg=[s.sign(m) for m in ms]\n'
    'v=oqs.Signature(alg); n=0; bad=0\n'
    'open(path,"w").write("0 0")\n'
    'while True:\n'
    '    for m,g in zip(ms,sg):\n'
    '        if not v.verify(m,g,pk): bad+=1\n'
    '        n+=1\n'
    '    if n%400==0:\n'
    '        open(path+".t","w").write("%d %d"%(n,bad)); os.replace(path+".t",path)\n')


def pick_alg():
    try:
        import warnings
        warnings.filterwarnings('ignore')
        import oqs
        mech = set(oqs.get_enabled_sig_mechanisms())
    except Exception:
        return None
    for a in ('Falcon-padded-512', 'Falcon-512'):
        if a in mech:
            return a
    return None


def reprice(d):
    c = C_F_PRE
    while (BLOCK // c) * (1 + d) > LIM:
        c += 1
    return c


def z3_breach(c, d):
    try:
        import z3
    except Exception:
        return 'z3-missing'
    n = z3.Int('n')
    s = z3.Solver()
    dq = z3.Q(d.numerator, d.denominator)
    s.add(n >= 0, n * c <= BLOCK, z3.ToReal(n) * (1 + dq) > z3.Q(LIM.numerator, LIM.denominator))
    return str(s.check())


def main():
    out = {'audit': 'Red-Team FN-DSA-T2: Falcon grinding headroom under SMT self-load (Core -par analogue)',
           'file_sha256': {'T1': sha(T1P), 'H3': sha(H3P), 'F4': sha(F4P)},
           'g_mix': str(G_MIX), 'n_max_1468': N_MAX, 'lim': str(LIM)}
    if not need((ROOT / T1P).exists() and (ROOT / H3P).exists(), 'T1 or H3 source missing'):
        print(json.dumps(dict(out, fails=FAILS), indent=1))
        print('FAIL: FN-DSA-T2 | sources missing')
        return 1
    t1 = load_t1()
    f4src = (ROOT / F4P).read_text(errors='replace') if (ROOT / F4P).exists() else ''
    pins = {'f4_present': bool(f4src),
            'f4_c_f_1468': 'C_F = 1468' in f4src,
            'f4_delta_rule': '(F(C_F, C_F_PRE) - 1) / F(3, 2)' in f4src,
            'f4_lim': 'F(13836, 5)' in f4src}
    for b, r in T2057.items():
        if b != 1:
            pins['f4_t2057_%d' % b] = repr(float(r)) in f4src or str(r) in f4src or ('"%s"' % format(float(r), '.16g')) in f4src
    out['pins'] = pins
    need(all(pins.values()), 'F4 pins %s' % [k for k, v in pins.items() if not v])

    alg = pick_alg()
    out['load_alg'] = alg
    if not need(alg is not None, 'no Falcon mechanism in liboqs'):
        print(json.dumps(dict(out, fails=FAILS), indent=1))
        print('FAIL: FN-DSA-T2 | no falcon')
        return 1

    avail = sorted(os.sched_getaffinity(0))
    tp = {c: t1.topo(c) for c in avail}
    pairs = {}
    for c in avail:
        s = tp[c]['siblings'] or {c}
        if len(s) >= 2 and s <= set(avail):
            pairs.setdefault(min(s), sorted(s))
    log('avail %d logical | full SMT pairs %d | load alg %s' % (len(avail), len(pairs), alg))
    if not need(len(pairs) >= K_CORES, 'fewer than %d SMT pairs' % K_CORES):
        print(json.dumps(dict(out, fails=FAILS), indent=1))
        print('FAIL: FN-DSA-T2 | harness | %s' % FAILS)
        return 1
    chosen = sorted(pairs.values(), key=lambda s: s[0])[-K_CORES:]
    prim = {s[0] for s in chosen}
    sibs = [x for s in chosen for x in s[1:]]
    out['cores'] = {'primary': sorted(prim), 'siblings': sibs}

    tmp = Path(tempfile.mkdtemp(prefix='fndsa_t2_'))
    runs = []
    h3_last = {}
    for i, arm in enumerate(PLAN):
        procs, cnt = [], []
        t_start = time.time()
        if arm == 'S':
            for s in sibs:
                procs.append(subprocess.Popen([sys.executable, '-c', t1.BUSY, str(s)],
                                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL))
            time.sleep(0.5)
        elif arm == 'V':
            for s in sibs:
                p = tmp / ('v_%d_%d' % (i, s))
                cnt.append(p)
                procs.append(subprocess.Popen([sys.executable, '-c', VLOAD, str(s), alg, str(p)],
                                              stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL))
            time.sleep(1.5)
            t_start = time.time()
        try:
            rc, hj, dt = t1.run_h3(prim)
        finally:
            el = time.time() - t_start
            vstat = []
            for p in cnt:
                try:
                    n, bad = map(int, p.read_text().split())
                except Exception:
                    n, bad = -1, -1
                vstat.append((n, bad))
            for p in procs:
                p.kill()
            for p in procs:
                try:
                    p.wait(timeout=5)
                except Exception:
                    pass
        M = hj.get('model') or {}
        b = M.get('binding_delta')
        if M:
            h3_last = M
        ok = rc == 0 and not hj.get('fails') and b is not None
        need(ok, 'run %d arm %s rc %d verdict %s' % (i, arm, rc, hj.get('verdict')))
        row = {'arm': arm, 'rc': rc, 'verdict': hj.get('verdict'), 'runtime_s': dt,
               'binding_delta': float(b) if b is not None else None,
               'slack_1468': M.get('slack_1468')}
        if arm == 'V':
            tot = sum(n for n, _ in vstat if n > 0)
            row['load_verifies_total'] = tot
            row['load_verifies_per_s_per_sibling'] = round(tot / max(el, 1e-9) / max(len(vstat), 1), 1)
            row['load_bad'] = sum(bd for _, bd in vstat if bd > 0)
            need(all(n > 0 for n, _ in vstat), 'run %d V load workers produced no verifies %s' % (i, vstat))
            need(row['load_bad'] == 0, 'run %d V load verify failures' % i)
        runs.append(row)
        log('run %d arm %s rc %d %.1fs | binding %s%% | %s%s' % (
            i, arm, rc, dt, ('%.5f' % (100 * float(b))) if b is not None else '-', hj.get('verdict'),
            (' | load %s v/s/sib' % row.get('load_verifies_per_s_per_sibling')) if arm == 'V' else ''))
    out['h3_runs'] = runs

    def arm_vals(a):
        return [F(repr(r['binding_delta'])) for r in runs if r['arm'] == a and r['binding_delta'] is not None]
    A, V, S = arm_vals('A'), arm_vals('V'), arm_vals('S')
    sl = h3_last.get('slack_1468')
    slack = F(repr(sl)) if sl is not None else LIM / N_MAX - 1
    out['slack_1468'] = float(slack)
    out['slack_1468_matches_lim_over_nmax'] = abs(float(slack - (LIM / N_MAX - 1))) < 1e-9

    stats, verdict, findings = {}, 'FNDSA_T2_UNMEASURED', []
    if A and V:
        mA, mV, xV = sum(A) / len(A), sum(V) / len(V), max(V)
        stats = {'idle_mean_pct': float(100 * mA), 'idle_max_pct': float(100 * max(A)),
                 'selfload_mean_pct': float(100 * mV), 'selfload_max_pct': float(100 * xV),
                 'selfload_shift_pp': float(100 * (mV - mA)),
                 'sha3_control_pct': [float(100 * x) for x in S],
                 't1_armB_pct': [float(100 * x) for x in T1_B],
                 'g_mix_pct': float(100 * G_MIX), 'slack_1468_pct': float(100 * slack),
                 'selfload_margin_to_g_mix_pp': float(100 * (G_MIX - xV)),
                 'selfload_margin_to_slack_pp': float(100 * (slack - xV))}
        if S:
            stats['sha3_control_reproduces_t1'] = max(S) > G_MIX
        z = {'Z_selfload_max_at_1468': z3_breach(C_F, xV),
             'Z_idle_max_at_1468': z3_breach(C_F, max(A))}
        out['z3'] = z
        out['reprice_for_selfload_max'] = reprice(xV)
        if xV <= G_MIX:
            verdict = 'FNDSA_T2_SELF_LOAD_BOUNDED_T1F1_NONBLOCKING'
            findings.append({'id': 'FE1-T1-F1', 'blocking': False,
                             'text': 'Downgraded: sibling self-load (Falcon verify, the -par analogue) keeps H3 binding '
                                     '<= G_MIX. The pure-SHA3 sibling load is out of the consensus threat model. R6.8.1 L0 '
                                     'must still split by physical core (hygiene).'})
        elif xV <= slack:
            verdict = 'FNDSA_T2_SELF_LOAD_BREAKS_FE1_GMIX_ONLY'
            findings.append({'id': 'FE1-T1-F1', 'blocking': True,
                             'text': 'Sibling Falcon self-load pushes H3 binding over G_MIX; FE-1 @1,636 WU 1.5x headroom '
                                     'must be recomputed with the contended delta; Falcon @1,468 holds.'})
        else:
            verdict = 'FNDSA_T2_SELF_LOAD_BREAKS_FALCON_1468'
            findings.append({'id': 'FNDSA-T2-F1', 'blocking': True,
                             'text': 'Sibling Falcon self-load pushes H3 binding over the 1,468 WU slack; Falcon needs '
                                     '%d WU on this host.' % out['reprice_for_selfload_max']})
        need((z['Z_selfload_max_at_1468'] == 'sat') == (xV > slack), 'z3 disagrees with exact slack test')

    # R6.5.F4 audit: derived vs measured grinding allowance
    f4 = {'delta_f_derived': str(DELTA_F4), 'delta_f_derived_pct': float(100 * DELTA_F4)}
    s_max_f4 = LIM / (N_MAX * (1 + DELTA_F4)) - 1
    f4['s_max_f4_pct'] = float(100 * s_max_f4)
    rows = {}
    for tag, d in (('idle_max', max(A) if A else None), ('selfload_max', max(V) if V else None)):
        if d is None:
            continue
        dd = max(d, DELTA_F4)
        sm = LIM / (N_MAX * (1 + dd)) - 1
        rows[tag] = {'delta_pct': float(100 * dd), 's_max_pct': float(100 * sm),
                     'pass': {str(b): N_MAX * r * (1 + dd) <= LIM for b, r in T2057.items()}}
    f4['recheck'] = rows
    if A and max(A) > DELTA_F4:
        f4['overstated_latitude_pp'] = float(100 * (s_max_f4 - (LIM / (N_MAX * (1 + max(A))) - 1)))
        findings.append({'id': 'FNDSA-T2-F2', 'blocking': False,
                         'text': 'R6.5.F4 derives delta_F = 22/2169 (1.0143%%) but H3 measures %.4f%% idle; F4 s_max '
                                 'must use max(derived, measured H3 binding). 8-block verdict %s at measured delta.' % (
                                     100 * float(max(A)), 'PASS' if rows.get('idle_max', {}).get('pass', {}).get('8') else 'FAIL')})
    out['f4_audit'] = f4
    out['stats'] = stats
    out['findings'] = findings
    out['verdict'] = verdict
    out['fails'] = FAILS
    out['scope'] = ['x86-64 RunPod host; other agents uncontrolled in every arm',
                    'V load = honest stock Falcon-padded-512 verifies via liboqs-python (Python loop overhead included); '
                    'ground (B=10) signatures on siblings not tested',
                    'H3 run unchanged; FE-1 port timing (R6.5.8) not re-measured', '0 consensus bytes']
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    print('%s: FN-DSA-T2 | %s | idle %s%% selfload %s%% (max %s%%) sha3 %s | G_MIX %.4f%% slack %.4f%% | F4 delta %.4f%% s_max %.4f%% | findings %s | %.1f s' % (
        'PASS' if not FAILS else 'FAIL', verdict,
        ('%.4f' % stats['idle_mean_pct']) if stats else '-',
        ('%.4f' % stats['selfload_mean_pct']) if stats else '-',
        ('%.4f' % stats['selfload_max_pct']) if stats else '-',
        (['%.4f' % x for x in stats.get('sha3_control_pct', [])]) if stats else '-',
        100 * float(G_MIX), 100 * float(slack), 100 * float(DELTA_F4), 100 * float(s_max_f4),
        [f['id'] for f in findings], out['runtime_s']))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())
