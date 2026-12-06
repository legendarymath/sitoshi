#!/usr/bin/env python3
'''Red-Team SR1-R105: sign-off receipt for SIT-BIP-0501 R10.5 (D' = 2,560,000 WU), plus the T-005 shard 443
disposition. 0 consensus bytes, no new rule.

A. Own arithmetic: cap 0.768; R10.5-1 price from the 8 archived r_h = 2,560,000; one grid step lower misses the
   1.5x headroom; 1 carrier per block for n = 1..255; Z3: cap is safe and cap + 1e-6 is not.
B. Runs specs/drafts/sit_bip_0501_r10_5_spread_robust_reprice.py UNCHANGED, RUNS times (8 panel runs each).
   Pre-registered release rule over archived + every live r_h worst:
     R0  every run rc 0, status PASS, verdict R105_D2560000_READY_FOR_REDTEAM_SIGNOFF, 8/8 panel runs usable,
         and R10.5's archived_r_h equals the 8 values here (the 0.680595 spike is not dropped)
     R1  every r_h < 0.768
     R2  r_max * 1.05 <= 0.768 (Z3 agrees)
     R3  strict drift: (0.768 - r_max) > (r_max - r_min)
     R4  R10.5 source sha unchanged across runs
C. Finding SR1-R105-P1 (informational, not gating). The r925 panel calls os.sched_setaffinity(0, {min(cpus)}),
   which is normally CPU 0, so concurrent council verifies share one core. This part runs the panel pinned to a
   high core, alone and then with a busy loop on that same core, and reports the r_h difference.
D. T-005 shard 443 (block_wu 2,560,000, claim 82.83): exact integer optimum and Z3 relaxation, with no charges
   (1 WU per signature byte) and under the live charges (ML 3,256 / Falcon 1,468 / SLH 7,859). An SR-1 carrier
   cannot fit in 2,560,000 WU.
Exit 0 only on SR1_R105_RELEASED with no integrity failures. Otherwise exit 1.
'''
import hashlib
import json
import math
import os
import resource
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
R105 = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r10_5_spread_robust_reprice.py'
PANEL = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_r925_f56_ggm_commit_conversion_receiver_audit.py'

B, GRID = 4_000_000, 40_000
SIX5, MU, K = Fr(6, 5), Fr(1, 20), Fr(3, 2)
D = 2_560_000
CAP = SIX5 * D / B
SKEL, U_CHAIN, N_MAX = 533, 1_664, 255
HALF5 = Fr(5, 10 ** 6)
DELTA = {'median': Fr('0.61061') - Fr('0.36295'), 'stress': Fr('0.62130') - Fr('0.37184')}
ARCHIVED = {
    'T2003_closure_run': Fr('0.623885'), 'T2023_held_gate_run': Fr('0.637035'),
    'T2023_pass_gate_run': Fr('0.640315'), 'T2025_receipt_run0': Fr('0.632325'),
    'T2025_receipt_run1': Fr('0.639515'), 'T2025_receipt_run2': Fr('0.630765'),
    'T2028_r104_own_run': Fr('0.637135'), 'T2028_receipt_spike': Fr('0.680595'),
}
READY = 'R105_D2560000_READY_FOR_REDTEAM_SIGNOFF'
RUNS = int(os.environ.get('SR1_R105_RECEIPT_RUNS', '3'))
PIN_RUNS = int(os.environ.get('SR1_R105_PIN_RUNS', '3'))

# T-005 shard 443, verbatim from the V2 digest
S443 = {'shard': 443, 'exploit_found': True, 'block_wu': 2560000, 'ratio': '82.83063649898558',
        'sha_prefix': '518317f6207f', 'uuid': 'fe187951-5a22-4acc-8238-53f441869ce4'}
S493 = {'shard': 493, 'exploit_found': False, 'block_wu': 2560000, 'ratio': '1.2'}
ML, FAL, SLH = 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s'
KEYS = (SLH, ML, FAL)
HONEST = {ML: 1024, FAL: 2306, SLH: 496}
SIG_B = {ML: 2420, FAL: 666, SLH: 7856}
LIVE = {ML: 3256, FAL: 1468, SLH: 7859}

fails = []


def need(c, m):
    if not c:
        fails.append(m)
    return bool(c)


def log(m):
    print('[rt-sr1-r105 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def grid_ceil(x):
    return int(-((-Fr(x)) // GRID)) * GRID


def cap(d):
    return SIX5 * Fr(d, B)


def price(r_max, r_min):
    return grid_ceil(max(B * r_max * (1 + MU) / SIX5, B * (r_max + K * (r_max - r_min)) / SIX5))


def charge(n):
    return D + SKEL + U_CHAIN * (n + 1)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def over(r, d):
    s = z3.Solver()
    e, leg = z3.Ints('e leg')
    s.add(e >= 0, leg >= 0, d * e + leg <= B)
    s.add(q(r) * z3.ToReal(e) + q(SIX5 / B) * z3.ToReal(leg) > q(SIX5))
    return str(s.check())


def first_json(stdout, key):
    dec, i = json.JSONDecoder(), 0
    while True:
        j = stdout.find('{', i)
        if j < 0:
            return None
        if j == 0 or stdout[j - 1] == '\n':
            try:
                obj, _ = dec.raw_decode(stdout[j:])
                if isinstance(obj, dict) and key in obj:
                    return obj
            except ValueError:
                pass
        i = j + 1


def child_usage():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime, r.ru_nivcsw


# ---------------------------------------------------------------- A. own arithmetic
arch_max, arch_min = max(ARCHIVED.values()), min(ARCHIVED.values())
own = {
    'cap_is_0.768': CAP == Fr(96, 125),
    'price_from_archive_2560000': price(arch_max, arch_min) == D,
    'one_step_lower_misses_1.5x': (cap(D - GRID) - arch_max) < K * (arch_max - arch_min),
    'one_carrier_n1_to_255': all(B // charge(n) == 1 for n in range(1, N_MAX + 1)),
    'charge_n1_2563861': charge(1) == 2_563_861,
}
sanity_z3 = {'S1_cap_over': over(CAP, D), 'S2_cap_plus_1e-6_over': over(CAP + Fr(1, 10 ** 6), D)}
own['z3_cap_tight'] = sanity_z3 == {'S1_cap_over': 'unsat', 'S2_cap_plus_1e-6_over': 'sat'}
for k, v in own.items():
    need(v, 'own: ' + k)
log('own %s | archive max %s min %s' % (own, float(arch_max), float(arch_min)))

# ---------------------------------------------------------------- B. unchanged R10.5, RUNS times
sha0 = sha(R105)
runs, live = [], []
for i in range(RUNS):
    rec = {'run': i}
    u0, c0 = child_usage()
    t = time.time()
    try:
        p = subprocess.run([sys.executable, str(R105)], cwd=str(ROOT), capture_output=True, text=True, timeout=2400)
    except subprocess.TimeoutExpired:
        rec['error'] = 'timeout'
        runs.append(rec)
        continue
    u1, c1 = child_usage()
    rec.update({'rc': p.returncode, 'secs': round(time.time() - t, 1), 'child_cpu_s': round(u1 - u0, 1),
                'child_invol_ctx_switches': c1 - c0})
    j = first_json(p.stdout, 'D_R105_wu')
    if j is None:
        rec['tail'] = (p.stdout[-300:] + ' | ' + p.stderr[-300:]).strip()
        runs.append(rec)
        log('run %d unparsable rc %s' % (i, p.returncode))
        continue
    an = j.get('analysis') or {}
    vals = [Fr(repr(float(x))) for x in an.get('live_r_h_worst', [])]
    arch_ok = {k: round(float(v), 6) for k, v in ARCHIVED.items()} == {k: round(float(v), 6) for k, v in (j.get('archived_r_h') or {}).items()}
    n_req = len(j.get('runs') or [])
    rec.update({'status': j.get('status'), 'verdict': j.get('verdict'), 'r105_fails': j.get('fails'),
                'archived_matches': arch_ok, 'panel_runs_usable': '%d/%d' % (len(vals), n_req),
                'live_r_h_worst': [float(x) for x in vals],
                'busy_vs_r_h_pearson': an.get('busy_vs_r_h_pearson'), 'D_R105_wu': j.get('D_R105_wu')})
    rec['ok'] = (p.returncode == 0 and j.get('status') == 'PASS' and j.get('verdict') == READY and arch_ok
                 and j.get('D_R105_wu') == D and n_req > 0 and len(vals) == n_req)
    live.extend(vals)
    runs.append(rec)
    log('run %d rc %s %.1fs | %s | r_h %s..%s | invcsw %s' % (
        i, p.returncode, rec['secs'], rec['verdict'], min(vals) if vals else None and 0,
        float(max(vals)) if vals else None, rec['child_invol_ctx_switches']))
sha1 = sha(R105)

# ---------------------------------------------------------------- C. SR1-R105-P1 pinning experiment (informational)
pin = {'panel_pins_min_cpu': 'os.sched_setaffinity(0, {cpu})' in PANEL.read_text(errors='ignore')
       and 'cpu = min(os.sched_getaffinity(0))' in PANEL.read_text(errors='ignore')}


def panel_once(core, contended):
    env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    hog = None
    if contended:
        hog = subprocess.Popen([sys.executable, '-c', 'while True: pass'],
                               preexec_fn=lambda: os.sched_setaffinity(0, {core}))
        time.sleep(0.2)
    try:
        p = subprocess.run([sys.executable, str(PANEL)], cwd=str(ROOT), capture_output=True, text=True,
                           timeout=900, env=env, preexec_fn=lambda: os.sched_setaffinity(0, {core}))
    finally:
        if hog is not None:
            hog.kill()
            hog.wait()
    j = first_json(p.stdout, 'panels')
    if p.returncode != 0 or not j or j.get('status') != 'PASS':
        return None
    try:
        return max(Fr(str(j['panels'][lab]['ks_plus_np'])) + HALF5 + DELTA[lab] for lab in DELTA)
    except (KeyError, ValueError, TypeError):
        return None


try:
    cpus = sorted(os.sched_getaffinity(0))
    core = cpus[-1] if len(cpus) > 1 else cpus[0]
    alone = [x for x in (panel_once(core, False) for _ in range(PIN_RUNS)) if x is not None]
    shared = [x for x in (panel_once(core, True) for _ in range(PIN_RUNS)) if x is not None]
    pin.update({'core': core, 'n_cpus': len(cpus),
                'alone_r_h': [round(float(x), 6) for x in alone], 'shared_core_r_h': [round(float(x), 6) for x in shared]})
    if alone and shared:
        ma, ms = sum(alone) / len(alone), sum(shared) / len(shared)
        pin.update({'mean_alone': round(float(ma), 6), 'mean_shared': round(float(ms), 6),
                    'shared_minus_alone': round(float(ms - ma), 6),
                    'shared_max_under_cap': max(shared) < CAP,
                    'shared_reaches_spike': max(shared) >= ARCHIVED['T2028_receipt_spike']})
except Exception as e:  # informational section never gates
    pin['error'] = str(e)[:200]
log('pin %s' % pin)

# ---------------------------------------------------------------- D. T-005 shard 443
def int_max(budget, cost):
    lcm = math.lcm(*HONEST.values())
    ws, wm, wf = lcm // HONEST[SLH], lcm // HONEST[ML], lcm // HONEST[FAL]
    best, arg = -1, None
    for s in range(budget // cost[SLH] + 1):
        rem = budget - s * cost[SLH]
        for m in range(rem // cost[ML] + 1):
            f = (rem - m * cost[ML]) // cost[FAL]
            v = s * ws + m * wm + f * wf
            if v > best:
                best, arg = v, (s, m, f)
    return Fr(best, lcm), {'slh': arg[0], 'ml': arg[1], 'falcon': arg[2]}


def cont_max(budget, cost):
    return Fr(budget, min(cost[k] * HONEST[k] for k in KEYS))


def reach(budget, cost, target):
    n = {k: z3.Real('x_' + k[:3]) for k in KEYS}
    s = z3.Solver()
    s.add(*[n[k] >= 0 for k in KEYS])
    s.add(z3.Sum([n[k] * cost[k] for k in KEYS]) <= budget)
    s.add(z3.Sum([n[k] * z3.Q(1, HONEST[k]) for k in KEYS]) >= q(target))
    return str(s.check())


wu, claim = S443['block_wu'], Fr(S443['ratio'])
u_int, u_mix = int_max(wu, SIG_B)
l_int, l_mix = int_max(wu, LIVE)
u_c, l_c = cont_max(wu, SIG_B), cont_max(wu, LIVE)
z443 = {'uncharged_reach_claim': reach(wu, SIG_B, claim), 'live_reach_claim': reach(wu, LIVE, claim),
        'live_reach_1.2': reach(wu, LIVE, SIX5), 'live_reach_bound': reach(wu, LIVE, l_c),
        'live_reach_bound_plus_1e-6': reach(wu, LIVE, l_c + Fr(1, 10 ** 6))}
want443 = {'uncharged_reach_claim': 'unsat', 'live_reach_claim': 'unsat', 'live_reach_1.2': 'unsat',
           'live_reach_bound': 'sat', 'live_reach_bound_plus_1e-6': 'unsat'}
ok443 = all([need(z443[k] == v, '443 %s expected %s got %s' % (k, v, z443[k])) for k, v in want443.items()]
            + [need(u_int <= u_c and l_int <= l_c < SIX5, '443 integer optimum within continuous bound'),
               need(charge(1) > wu, '443: SR-1 carrier fits in 2,560,000 WU'),
               need(l_c == CAP * Fr(B, min(LIVE[k] * HONEST[k] for k in KEYS)) * Fr(wu, B) / CAP * 1, '443 bound arithmetic')])
t005 = {'row': S443, 'uncharged_integer_max': {'work': round(float(u_int), 6), **u_mix},
        'uncharged_ceiling': round(float(u_c), 6), 'live_integer_max': {'work': round(float(l_int), 6), **l_mix},
        'live_ceiling': round(float(l_c), 6), 'sr1_carrier_min_charge_wu': charge(1),
        'overclaim_vs_uncharged_ceiling': round(float(claim / u_c), 2), 'z3': z443,
        'disposition': 'UNREACHABLE' if ok443 else 'OPEN',
        'label_audit_493': {'row': S493, 'ratio_above_own_live_ceiling': Fr(S493['ratio']) > l_c,
                            'note': 'PROVEN_SAFE ratio 1.2 exceeds the 0.7678 live ceiling of its own 2,560,000 WU block; T-005 ratio is not a work measurement.'}}
log('443 uncharged %.6f live %.6f claim %s | %s' % (float(u_c), float(l_c), S443['ratio'], t005['disposition']))

# ---------------------------------------------------------------- decision
analysis, z, verdict = {}, {}, 'SR1_R105_NO_DATA'
r0 = len(runs) == RUNS and all(r.get('ok') for r in runs)
r4 = sha0 is not None and sha0 == sha1
if live:
    allr = list(ARCHIVED.values()) + live
    r_max, r_min = max(allr), min(allr)
    r1 = all(x < CAP for x in allr)
    r2 = r_max * (1 + MU) <= CAP
    r3 = (CAP - r_max) > (r_max - r_min)
    z['Z_mu_over'] = over(r_max * (1 + MU), D)
    need(z['Z_mu_over'] == ('unsat' if r2 else 'sat'), 'Z3 disagrees with R2 arithmetic')
    analysis = {'n_live': len(live), 'live_max': float(max(live)), 'live_min': float(min(live)),
                'r_max': float(r_max), 'r_min': float(r_min), 'spread': round(float(r_max - r_min), 6),
                'headroom': round(float(CAP - r_max), 6), 'drift_threshold': round(float((CAP + r_min) / 2), 6),
                'margin_bp_at_r_max': int((CAP / r_max - 1) * 10000),
                'design_1p5x_holds': (CAP - r_max) >= K * (r_max - r_min),
                'R0': r0, 'R1': r1, 'R2': r2, 'R3': r3, 'R4_sha_stable': r4}
    if r0 and r1 and r2 and r3 and r4:
        verdict = 'SR1_R105_RELEASED_REDTEAM_SIGNS_OFF_AT_2560000'
    else:
        verdict = 'SR1_R105_HELD_R0_%s_R1_%s_R2_%s_R3_%s_R4_%s_REPRICE_%d' % (r0, r1, r2, r3, r4, price(r_max, r_min))
need(len(live) > 0, 'no live r_h parsed')

findings = [{'id': 'SR1-R105-P1', 'blocking': False,
             'text': ('r925 panel pins to min(sched_getaffinity) = CPU 0 by default; concurrent council verifies '
                      'share that core. Remedy (measurement hygiene, 0 consensus bytes): pin to an idle core chosen '
                      'at run time and record it.'),
             'evidence': pin}]
status = 'PASS' if (not fails and verdict.startswith('SR1_R105_RELEASED')) else 'FAIL'
out = {'receipt': 'SR1-R105 Red-Team sign-off: R10.5 x%d + T-005 shard 443' % RUNS, 'consensus_bytes': 0,
       'sources_sha256': {'R105': sha0, 'R105_after': sha1, 'panel': sha(PANEL)},
       'own_arithmetic': own, 'sanity_z3': sanity_z3, 'runs': runs, 'analysis': analysis, 'z3': z,
       't005_s443': t005, 'findings': findings, 'z3_version': z3.get_version_string(),
       'scope': ['server cores; archived baseline-ISA REST delta not re-timed', 'T-0501-RH consumer host stays an external reopen gate',
                 'D is block space paid to miners, not a burn', 'pinning experiment is informational'],
       'verdict': verdict, 'fails': fails, 'status': status, 'runtime_s': round(time.time() - T0, 2)}
print(json.dumps(out, indent=1, sort_keys=True, default=str))
print('%s: SR1-R105 | %s | live %d r_h max %s min %s thr %s margin %s bp | pin alone %s shared %s | 443 %s (live ceil %s, uncharged %s) | %.1f s' % (
    status, verdict, len(live), analysis.get('r_max'), analysis.get('r_min'), analysis.get('drift_threshold'),
    analysis.get('margin_bp_at_r_max'), pin.get('mean_alone'), pin.get('mean_shared'), t005['disposition'],
    t005['live_ceiling'], t005['uncharged_ceiling'], time.time() - T0))
for m in fails:
    print('FAIL: ' + m)
sys.exit(0 if status == 'PASS' else 1)
