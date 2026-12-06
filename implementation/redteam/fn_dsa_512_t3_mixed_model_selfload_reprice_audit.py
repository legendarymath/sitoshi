#!/usr/bin/env python3
'''Red-Team FN-DSA-T3: price Falcon-512 and FE-1 on the SMT self-load grinding delta under the mixed-block model.

FN-DSA-T2 (T2069) found H3's binding grinding delta rises from 1.326% (idle siblings) to 1.619% when the
SMT siblings run stock Falcon verifies, and proposed 1,469 WU. Three gaps remain:
  1. T2 priced against the Falcon-only floor slack (1.5859%). The binding margin when priced filler fills the
     rest of the block is G_MIX = 1468*alpha - 1 = 1.55624% (Release Editor T2070). T3 prices both models.
  2. T2's load re-verified 8 signatures under one key. A real attack block carries distinct keys. Arm D runs
     siblings over 96 distinct Falcon keys and messages (key decode + cache pressure on every check).
  3. T2 priced the single worst run with no spread allowance. T3 applies the SR1-R105 convention
     d_rob = 1.05 * d_max before solving for the price.
Falcon: c_req = max(min c with floor(4e6/c)*(1+d_rob) <= LIM, ceil(4e6*(1+d_rob)/LIM)).
FE-1 (tapleaf 0xc4): R6.7.1 prices C_FE = 1602 + ceil(1.5*G/alpha) with G = G_MIX as proxy for the grinding
delta. T3 reports (a) whether 1,636 WU's room 34*alpha covers d_rob, (b) the rule evaluated on measured d_rob,
(c) the rule's coupled value if G_MIX moves with the Falcon reprice.
Exit 0 iff the harness is well posed (all H3 runs rc 0, load workers verified with 0 failures, Z3 agrees with
exact arithmetic). 0 consensus bytes. No rule changes.
'''
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from math import ceil
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
T2P = 'implementation/redteam/fn_dsa_512_t2_self_load_smt_grinding_audit.py'
T1P = 'implementation/redteam/fe1_t1_smt_sibling_gate_isolation_audit.py'
H3P = 'implementation/redteam/fn_dsa_512_h3_consistent_keccak_vartime_model_audit.py'
R69P = 'specs/drafts/sit_bip_0304_r6_9_fe1_charge_of_record_freeze.py'
BLOCK = 4_000_000
LIM = F(13836, 5)
ALPHA = LIM / BLOCK
assert ALPHA == F(3459, 5000000)
W0 = 1 / ALPHA
C_F, C_F_PRE = 1468, 1446
C_FE, C_FE_ANCHOR = 1636, 1602
G_MIX = C_F * ALPHA - 1
assert G_MIX == F(77812, 5000000)
assert C_FE_ANCHOR + ceil(F(3, 2) * G_MIX / ALPHA) == C_FE
assert ceil(W0) == C_F_PRE
SPREAD = F(21, 20)
T2_V_MAX = F('0.016187862641596427')
T2057 = {8: F('0.9970790279350639'), 9: F('1.0091603432916643'), 10: F('1.038887113880584')}
PLAN = ['A', 'D', 'V', 'D', 'A']
NKEYS = 96
K_CORES = 8
FAILS = []

DLOAD = '''import os, sys, warnings
os.sched_setaffinity(0, {int(sys.argv[1])})
warnings.filterwarnings('ignore')
import oqs
alg, path, k = sys.argv[2], sys.argv[3], int(sys.argv[4])
items = []
for _ in range(k):
    s = oqs.Signature(alg)
    pk = s.generate_keypair()
    m = os.urandom(32)
    items.append((m, s.sign(m), pk))
v = oqs.Signature(alg)
n = 0
bad = 0
open(path + '.t', 'w').write('0 0')
os.replace(path + '.t', path)
passes = 0
while True:
    for m, g, pk in items:
        if not v.verify(m, g, pk):
            bad += 1
        n += 1
    passes += 1
    if passes % 4 == 0:
        open(path + '.t', 'w').write('%d %d' % (n, bad))
        os.replace(path + '.t', path)
'''


def log(*a):
    print('[rt-fndsa-t3 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


def need(ok, msg):
    if not ok:
        FAILS.append(msg)
    return ok


def sha(p):
    f = ROOT / p
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def load(p, name):
    spec = importlib.util.spec_from_file_location(name, str(ROOT / p))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def c_floor(d):
    c = C_F_PRE
    while (BLOCK // c) * (1 + d) > LIM:
        c += 1
    return c


def c_mixed(d):
    return ceil(W0 * (1 + d))


def rv(x):
    import z3
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def z3_mixed(c, d):
    try:
        import z3
    except Exception:
        return 'z3-missing'
    n, f = z3.Ints('n f')
    s = z3.Solver()
    s.add(n >= 1, f >= 0, n * c + f <= BLOCK)
    s.add(z3.ToReal(n) * rv(F(6, 5) * W0 * (1 + d)) + rv(F(6, 5)) * z3.ToReal(f) > rv(F(6, 5) * BLOCK))
    return str(s.check())


def z3_floor(c, d):
    try:
        import z3
    except Exception:
        return 'z3-missing'
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 0, n * c <= BLOCK, z3.ToReal(n) * rv(1 + d) > rv(LIM))
    return str(s.check())


def run_arm(i, arm, t1, t2, alg, sibs, prim, tmp):
    procs, cnt = [], []
    for s in (sibs if arm in ('V', 'D') else []):
        p = tmp / ('%s_%d_%d' % (arm, i, s))
        cnt.append(p)
        if arm == 'V':
            argv = [sys.executable, '-c', t2.VLOAD, str(s), alg, str(p)]
        else:
            argv = [sys.executable, '-c', DLOAD, str(s), alg, str(p), str(NKEYS)]
        procs.append(subprocess.Popen(argv, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL))
    ready = True
    if cnt:
        dl = time.time() + 45
        while time.time() < dl and not all(p.exists() for p in cnt):
            time.sleep(0.1)
        ready = all(p.exists() for p in cnt)
        time.sleep(0.5)
    t_start = time.time()
    vstat = []
    try:
        rc, hj, dt = t1.run_h3(prim)
    finally:
        el = time.time() - t_start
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
    row = {'arm': arm, 'rc': rc, 'verdict': hj.get('verdict'), 'runtime_s': dt,
           'binding_delta': float(b) if b is not None else None}
    need(rc == 0 and not hj.get('fails') and b is not None,
         'run %d arm %s rc %s verdict %s' % (i, arm, rc, hj.get('verdict')))
    if cnt:
        tot = sum(n for n, _ in vstat if n > 0)
        row['load_ready'] = ready
        row['load_verifies_total'] = tot
        row['load_verifies_per_s_per_sibling'] = round(tot / max(el, 1e-9) / len(vstat), 1)
        row['load_bad'] = sum(bd for _, bd in vstat if bd > 0)
        need(ready, 'run %d arm %s load not ready in 45 s' % (i, arm))
        need(all(n > 0 for n, _ in vstat), 'run %d arm %s idle load worker %s' % (i, arm, vstat))
        need(row['load_bad'] == 0, 'run %d arm %s load verify failures' % (i, arm))
    return row, b


def bail(out, why):
    out['fails'] = FAILS
    print(json.dumps(out, indent=1, default=str))
    print('FAIL: FN-DSA-T3 | %s | %s' % (why, FAILS))
    return 1


def main():
    out = {'audit': 'Red-Team FN-DSA-T3: Falcon + FE-1 pricing on SMT self-load grinding delta (mixed-block model)',
           'file_sha256': {k: sha(p) for k, p in (('T2', T2P), ('T1', T1P), ('H3', H3P), ('R69', R69P))},
           'g_mix_1468': str(G_MIX), 'w0': str(W0), 'spread': str(SPREAD)}
    if not need(all((ROOT / p).exists() for p in (T2P, T1P, H3P)), 'T1/T2/H3 source missing'):
        return bail(out, 'sources missing')
    t2src = (ROOT / T2P).read_text(errors='replace')
    r69src = (ROOT / R69P).read_text(errors='replace') if (ROOT / R69P).exists() else ''
    pins = {'t2_constants': 'C_F, C_F_PRE, C_FE = 1468, 1446, 1636' in t2src,
            't2_lim': 'LIM = F(13836, 5)' in t2src,
            't2_alpha': 'ALPHA = F(3459, 5000000)' in t2src,
            'r69_charge_1636': '1636' in r69src,
            'r69_anchor_1602': '1602' in r69src}
    out['pins'] = pins
    need(all(pins.values()), 'pins %s' % [k for k, v in pins.items() if not v])
    t2 = load(T2P, 'fndsa_t2')
    t1 = t2.load_t1()
    alg = t2.pick_alg()
    out['load_alg'] = alg
    if not need(alg is not None, 'no Falcon mechanism in liboqs'):
        return bail(out, 'no falcon')
    avail = sorted(os.sched_getaffinity(0))
    pairs = {}
    for c in avail:
        s = t1.topo(c)['siblings'] or {c}
        if len(s) >= 2 and s <= set(avail):
            pairs.setdefault(min(s), sorted(s))
    log('avail %d logical | full SMT pairs %d | alg %s | distinct keys/sibling %d' % (len(avail), len(pairs), alg, NKEYS))
    if not need(len(pairs) >= K_CORES, 'fewer than %d SMT pairs' % K_CORES):
        return bail(out, 'harness')
    chosen = sorted(pairs.values(), key=lambda s: s[0])[-K_CORES:]
    prim = {s[0] for s in chosen}
    sibs = [x for s in chosen for x in s[1:]]
    out['cores'] = {'primary': sorted(prim), 'siblings': sibs}

    tmp = Path(tempfile.mkdtemp(prefix='fndsa_t3_'))
    runs, vals = [], {'A': [], 'V': [], 'D': []}
    for i, arm in enumerate(PLAN):
        row, b = run_arm(i, arm, t1, t2, alg, sibs, prim, tmp)
        runs.append(row)
        if b is not None:
            vals[arm].append(F(repr(float(b))))
        log('run %d arm %s rc %s %.1fs | binding %s%% | %s%s' % (
            i, arm, row['rc'], row['runtime_s'] or 0, ('%.5f' % (100 * float(b))) if b is not None else '-',
            row['verdict'], (' | load %s v/s/sib' % row.get('load_verifies_per_s_per_sibling')) if arm != 'A' else ''))
    out['h3_runs'] = runs
    A, V, D = vals['A'], vals['V'], vals['D']
    if not need(bool(A and V and D), 'missing arm measurements'):
        return bail(out, 'unmeasured')

    loaded = V + D + [T2_V_MAX]
    d_max = max(loaded + A)
    d_rob = SPREAD * d_max
    cf_raw, cm_raw = c_floor(d_max), c_mixed(d_max)
    cf_rob, cm_rob = c_floor(d_rob), c_mixed(d_rob)
    c_new = max(cf_rob, cm_rob)
    g_new = c_new * ALPHA - 1
    room = (C_FE - C_FE_ANCHOR) * ALPHA
    fe_meas = C_FE_ANCHOR + ceil(F(3, 2) * d_rob / ALPHA)
    fe_coupled = C_FE_ANCHOR + ceil(F(3, 2) * g_new / ALPHA)
    fe_covers = room >= d_rob
    stats = {'idle_max_pct': float(100 * max(A)), 'V_max_pct': float(100 * max(V)), 'D_max_pct': float(100 * max(D)),
             'idle_mean_pct': float(100 * sum(A) / len(A)), 'V_mean_pct': float(100 * sum(V) / len(V)),
             'D_mean_pct': float(100 * sum(D) / len(D)),
             'D_minus_V_mean_pp': float(100 * (sum(D) / len(D) - sum(V) / len(V))),
             't2_archived_V_max_pct': float(100 * T2_V_MAX),
             'd_max_pct': float(100 * d_max), 'd_rob_pct': float(100 * d_rob),
             'g_mix_1468_pct': float(100 * G_MIX), 'floor_slack_1468_pct': float(100 * (LIM / (BLOCK // C_F) - 1))}
    pricing = {'falcon_floor_raw': cf_raw, 'falcon_mixed_raw': cm_raw,
               'falcon_floor_rob': cf_rob, 'falcon_mixed_rob': cm_rob, 'falcon_c_req': c_new,
               'g_mix_at_c_req_pct': float(100 * g_new),
               'fe1_room_1636_pct': float(100 * room), 'fe1_room_over_d_rob': float(room / d_rob),
               'fe1_covers_d_rob': fe_covers, 'fe1_rule_on_measured_d_rob': fe_meas,
               'fe1_rule_coupled_to_g_mix_at_c_req': fe_coupled}
    z = {'Z1_mixed_1468_dmax': z3_mixed(C_F, d_max),
         'Z2_mixed_creq_drob': z3_mixed(c_new, d_rob),
         'Z3_mixed_creq_minus1_drob': z3_mixed(c_new - 1, d_rob),
         'Z4_floor_creq_drob': z3_floor(c_new, d_rob),
         'Z5_mixed_1468_idle_max': z3_mixed(C_F, max(A))}
    need(z['Z1_mixed_1468_dmax'] == ('sat' if cm_raw > C_F else 'unsat'), 'Z1 disagrees with exact mixed test')
    need(z['Z2_mixed_creq_drob'] == 'unsat', 'Z2 c_req breaches mixed model')
    need(z['Z3_mixed_creq_minus1_drob'] == ('sat' if c_new - 1 < W0 * (1 + d_rob) else 'unsat'), 'Z3 minimality disagrees')
    need(z['Z4_floor_creq_drob'] == 'unsat', 'Z4 c_req breaches floor model')
    need(z['Z5_mixed_1468_idle_max'] == ('sat' if c_mixed(max(A)) > C_F else 'unsat'), 'Z5 disagrees')

    n_new = BLOCK // c_new
    s_floor = LIM / (n_new * (1 + d_rob)) - 1
    s_mix = F(c_new) / (W0 * (1 + d_rob)) - 1
    s_max = min(s_floor, s_mix)
    f4 = {'s_max_at_c_req_pct': float(100 * s_max),
          'schedule_pass': {str(b): r <= 1 + s_max for b, r in T2057.items()}}

    findings = []
    if c_new > C_F:
        verdict = 'FNDSA_T3_REPRICE_FALCON_TO_%d_WU' % c_new
        findings.append({'id': 'FNDSA-T3-F1', 'blocking': True,
                         'text': 'Falcon-512 at 1,468 WU does not cover SMT self-load grinding. d_max %.4f%% (arms V, D and T2 archive), d_rob %.4f%%: mixed model needs %d WU, floor model %d WU; charge of record must become %d WU. T2 1,469 WU used the floor model and no spread.' % (100 * float(d_max), 100 * float(d_rob), cm_rob, cf_rob, c_new)})
    else:
        verdict = 'FNDSA_T3_FALCON_1468_HOLDS_UNDER_SELF_LOAD'
    if fe_meas > C_FE:
        findings.append({'id': 'FNDSA-T3-F2', 'blocking': True,
                         'text': 'FE-1 at 1,636 WU: room 34*alpha %.5f%% %s d_rob %.4f%% (ratio %.3f), but R6.7.1 1.5x rule on measured d_rob needs %d WU (coupled G_MIX rule at Falcon %d WU gives %d WU). Reprice FE-1 in the same record as Falcon, then freeze both; reopen only on T-061 consumer-SMT data.' % (100 * float(room), '>=' if fe_covers else '<', 100 * float(d_rob), float(room / d_rob), fe_meas, c_new, fe_coupled)})
    else:
        findings.append({'id': 'FNDSA-T3-F2', 'blocking': False,
                         'text': 'FE-1 at 1,636 WU satisfies R6.7.1 on measured d_rob (needs %d WU).' % fe_meas})
    findings.append({'id': 'FNDSA-T3-F3', 'blocking': False,
                     'text': 'T2 tested against the Falcon-only slack 1.5859%; the binding margin with priced filler is G_MIX 1.55624% (T2070). T3 prices use max(floor, mixed).'})
    findings.append({'id': 'FE1-T1-F1', 'blocking': False,
                     'text': 'Carried hygiene: R6.8.1 L0 must split gate CPU sets by physical core (thread_siblings_list) before any further gate run.'})

    out.update({'stats': stats, 'pricing': pricing, 'z3': z, 'f4_recheck': f4, 'findings': findings,
                'verdict': verdict, 'fails': FAILS,
                'scope': ['x86-64 RunPod host; other agents uncontrolled in every arm',
                          'H3 run unchanged; load via liboqs-python (Python loop overhead included)',
                          'FE-1 port timing (R6.5.8) not re-measured', '0 consensus bytes'],
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(out, indent=1, default=str))
    print('%s: FN-DSA-T3 | %s | idle %.4f%% V %.4f%% D %.4f%% | d_max %.4f%% d_rob %.4f%% | Falcon floor %d mixed %d -> %d WU | FE-1 room %.5f%% rule %d coupled %d | s_max %.4f%% | z3 %s | findings %s | %.1f s' % (
        'PASS' if not FAILS else 'FAIL', verdict, stats['idle_max_pct'], stats['V_max_pct'], stats['D_max_pct'],
        stats['d_max_pct'], stats['d_rob_pct'], cf_rob, cm_rob, c_new, 100 * float(room), fe_meas, fe_coupled,
        100 * float(s_max), z, [f['id'] for f in findings if f['blocking']], out['runtime_s']))
    return 0 if not FAILS else 1


if __name__ == '__main__':
    sys.exit(main())
