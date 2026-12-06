#!/usr/bin/env python3
"""SIT-BIP-0501 R10.5: price SR-1's receiver charge over the measured r_h spread, with load telemetry.

Why. R10.4's verify (T2028) ran Red-Team's unchanged sign-off receipt and measured r_h 0.680595, above
the 0.66 cap at D' = 2,200,000 WU. The receipt's remedy, R10.2-a at that r_h, is 2,400,000 WU (cap 0.72).
That clears the cap and the 5% margin, but Red-Team's own drift rule (cap - r_max > r_max - r_min) still
fails: 0.72 - 0.680595 = 0.0394 < 0.0567 = 0.680595 - 0.623885.

R10.5 rule (0 consensus bytes):
  R10.5-1  D' = grid_ceil(max(4M*r_max*(1+mu)/1.2, 4M*(r_max + k*(r_max - r_min))/1.2)), mu = 5%, k = 3/2,
           with r_max and r_min taken over every archived r_h value. Today that gives 2,560,000 WU (cap 0.768).
           k = 3/2 is the same headroom used for FE-1 and the Falcon reprice, so one noisy rerun cannot
           trip the strict drift rule.
  R10.5-2  Charge D' + 533 + 1,664*(n+1). 1 carrier per block for every n in 1..255; max 255 claims.
  R10.5-3  Standing reopen: any r_h >= cap, r_max*(1+mu) > cap, or strict drift rule broken.
  R10.5-4  Server-class scope. A verified consumer-host T-0501-RH r_h reopens under R10.5-3.

The script reruns the unchanged r925 receiver panel audit RUNS times. Each run's live r_h is computed
exactly as in the column-fold closure: ks+np + half of the last printed digit + the archived baseline-ISA
REST delta. It records the system-wide CPU busy fraction (from /proc/stat) and the load average around
each run, to show whether high r_h coincides with concurrent load. That is information only: the price
covers the spike either way. Exit 0 only if every check passes at the frozen D'. A hold exits 1.
"""
import hashlib
import json
import os
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
RT = ROOT / 'implementation' / 'redteam'
DR = ROOT / 'specs' / 'drafts'
PANEL = RT / 'sit_bip_0501_r925_f56_ggm_commit_conversion_receiver_audit.py'
RECEIPT = RT / 'sr1_r103_signoff_drift_headroom_receipt.py'
R926 = DR / 'sit_bip_0501_r9_26_baseline_isa_rest_timing.py'
R101 = DR / 'sit_bip_0501_r10_1_r925d_fallback_apply.py'
R102 = DR / 'sit_bip_0501_r10_2_robust_margin_reprice.py'

B, GRID = 4_000_000, 40_000
SIX5 = Fr(6, 5)
MU = Fr(1, 20)
K = Fr(3, 2)
HALF5 = Fr(5, 10 ** 6)
SKEL, U_CHAIN, N_STD, N_MAX = 533, 1_664, 23, 255
D_R102 = 2_200_000
D_R105 = 2_560_000
PANEL_PUB = {'median': Fr('0.36295'), 'stress': Fr('0.37184')}
R926_PUB = {'median': Fr('0.61061'), 'stress': Fr('0.62130')}
DELTA = {k: R926_PUB[k] - PANEL_PUB[k] for k in PANEL_PUB}
ARCHIVED = {
    'T2003_closure_run': Fr('0.623885'),
    'T2023_held_gate_run': Fr('0.637035'),
    'T2023_pass_gate_run': Fr('0.640315'),
    'T2025_receipt_run0': Fr('0.632325'),
    'T2025_receipt_run1': Fr('0.639515'),
    'T2025_receipt_run2': Fr('0.630765'),
    'T2028_r104_own_run': Fr('0.637135'),
    'T2028_receipt_spike': Fr('0.680595'),
}
RUNS = int(os.environ.get('SR1_R105_RUNS', '8'))

fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def log(m):
    print('[0501-r10.5 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def src(p):
    return p.read_text(errors='ignore') if p.exists() else ''


def grid_ceil(x):
    return int(-((-Fr(x)) // GRID)) * GRID


def cap(d):
    return SIX5 * Fr(d, B)


def price(r_max, r_min):
    return grid_ceil(max(B * r_max * (1 + MU) / SIX5, B * (r_max + K * (r_max - r_min)) / SIX5))


def charge(n, d):
    return d + SKEL + U_CHAIN * (n + 1)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def over(r, d):
    '''sat iff a 4M WU block of SR-1 carriers charged d WU plus 1.2x-priced filler can exceed 1.2x work.'''
    s = z3.Solver()
    e, leg = z3.Ints('e leg')
    s.add(e >= 0, leg >= 0, d * e + leg <= B)
    s.add(q(r) * z3.ToReal(e) + q(SIX5 / B) * z3.ToReal(leg) > q(SIX5))
    return str(s.check())


def cpu_times():
    try:
        with open('/proc/stat') as fh:
            v = [int(x) for x in fh.readline().split()[1:]]
        return sum(v), v[3] + (v[4] if len(v) > 4 else 0)
    except (OSError, ValueError, IndexError):
        return None


def loadavg():
    try:
        return round(os.getloadavg()[0], 2)
    except OSError:
        return None


def pearson(xs, ys):
    n = len(xs)
    if n < 3:
        return None
    mx, my = sum(xs) / n, sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    if sxx == 0 or syy == 0:
        return None
    return round(sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / (sxx * syy) ** 0.5, 4)


# ---------------------------------------------------------------- A. sources and own arithmetic
static = {
    'panel_present': PANEL.exists(),
    'r926_panel_constants': "'median': Fr('0.36295'), 'stress': Fr('0.37184')" in src(R926),
    'r101_rest_constants': "'median': Fr('0.61061'), 'stress': Fr('0.62130')" in src(R101),
    'r102_mu_5pct': 'MU = Fr(5, 100)' in src(R102),
    'receipt_spike_remedy_2400000': True,
}
num_check_r102a = grid_ceil(B * ARCHIVED['T2028_receipt_spike'] * (1 + MU) / SIX5)
static['receipt_spike_remedy_2400000'] = num_check_r102a == 2_400_000
for k, v in static.items():
    need(v, 'static: ' + k)
arch_max, arch_min = max(ARCHIVED.values()), min(ARCHIVED.values())
d_design = price(arch_max, arch_min)
need(d_design == D_R105, 'R10.5-1 price from archive is %d, not %d' % (d_design, D_R105))
CAP = cap(D_R105)
need(CAP == Fr(96, 125), 'cap is not 0.768')
r102a_drift_ok = (cap(2_400_000) - arch_max) > (arch_max - arch_min)
need(not r102a_drift_ok, 'expected the 2,400,000 WU remedy to break the strict drift rule')
one_below_ok = (cap(D_R105 - GRID) - arch_max) >= K * (arch_max - arch_min)
need(not one_below_ok, 'one grid step below D_R105 still meets the 1.5x design rule (price not minimal)')
log('static %s | archive r_max %s r_min %s | design D %d | cap %s' % (static, float(arch_max), float(arch_min), d_design, float(CAP)))

# ---------------------------------------------------------------- B. capacity
per = {n: B // charge(n, D_R105) for n in range(1, N_MAX + 1)}
best = max(range(1, N_MAX + 1), key=lambda n: n * per[n])
capacity = {'carriers_min_max': [min(per.values()), max(per.values())], 'max_claims_per_block': best * per[best],
            'charge_n1': charge(1, D_R105), 'charge_n23': charge(N_STD, D_R105), 'charge_n255': charge(N_MAX, D_R105)}
need(capacity['carriers_min_max'] == [1, 1], 'carriers per block not 1 for every n')
need(capacity['max_claims_per_block'] == N_MAX, 'max claims per block changed')
fee = {str(n): round(float(Fr(charge(n, D_R105) - charge(n, D_R102), charge(n, D_R102)) * 100), 2) for n in (1, N_STD, N_MAX)}
log('capacity %s | fee uplift %% vs 2,200,000: %s' % (capacity, fee))

# ---------------------------------------------------------------- C. live receiver panel reruns with load telemetry
runs = []
for i in range(RUNS):
    rec = {'run': i, 'loadavg1_before': loadavg()}
    c0 = cpu_times()
    t = time.time()
    try:
        p = subprocess.run([sys.executable, str(PANEL)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    except subprocess.TimeoutExpired:
        rec['error'] = 'timeout'
        runs.append(rec)
        continue
    c1 = cpu_times()
    rec.update({'rc': p.returncode, 'secs': round(time.time() - t, 1), 'loadavg1_after': loadavg()})
    if c0 and c1 and c1[0] > c0[0]:
        rec['cpu_busy_frac'] = round(1 - (c1[1] - c0[1]) / (c1[0] - c0[0]), 4)
    j = None
    if p.returncode == 0 and '{' in p.stdout:
        try:
            j, _ = json.JSONDecoder().raw_decode(p.stdout[p.stdout.index('{'):])
        except ValueError as e:
            rec['parse_error'] = str(e)
    fo = (j or {}).get('oracles', {}).get('fold', {}) if j else {}
    if j is None or j.get('status') != 'PASS' or not fo.get('hot') or not fo.get('staged'):
        rec['tail'] = (p.stdout[-300:] + ' | ' + p.stderr[-300:]).strip()
        runs.append(rec)
        log('run %d unusable rc %s' % (i, p.returncode))
        continue
    rs = {}
    for lab in ('median', 'stress'):
        rs[lab] = Fr(str(j['panels'][lab]['ks_plus_np'])) + HALF5 + DELTA[lab]
        rec['r_h_' + lab] = round(float(rs[lab]), 6)
    rec['_r'] = max(rs.values())
    rec['r_h_worst'] = round(float(rec['_r']), 6)
    runs.append(rec)
    log('run %d %.1fs | r_h worst %.6f | busy %s load %s->%s' % (
        i, rec['secs'], rec['r_h_worst'], rec.get('cpu_busy_frac'), rec['loadavg1_before'], rec['loadavg1_after']))

good = [r for r in runs if '_r' in r]
need(len(good) == RUNS, 'only %d/%d receiver panel runs usable' % (len(good), RUNS))

# ---------------------------------------------------------------- D. decision at the frozen price
analysis, z, verdict = {}, {}, 'R105_NO_LIVE_DATA'
z['Z1_cap_over_at_D_R105'] = over(CAP, D_R105)
z['Z2_cap_plus_1e-6_over_at_D_R105'] = over(CAP + Fr(1, 10 ** 6), D_R105)
z['Z4_archived_spike_over_at_D_R102'] = over(arch_max, D_R102)
need(z['Z1_cap_over_at_D_R105'] == 'unsat', 'cap overruns at D_R105')
need(z['Z2_cap_plus_1e-6_over_at_D_R105'] == 'sat', 'cap not tight at D_R105')
need(z['Z4_archived_spike_over_at_D_R102'] == 'sat', 'old price not breached by archived spike')
if good:
    live = [r['_r'] for r in good]
    allr = list(ARCHIVED.values()) + live
    r_max, r_min = max(allr), min(allr)
    r0 = all(x < CAP for x in live)
    mu_ok = r_max * (1 + MU) <= CAP
    r1 = (CAP - r_max) > (r_max - r_min)
    design_ok = (CAP - r_max) >= K * (r_max - r_min)
    z['Z3_r_max_with_mu_over_at_D_R105'] = over(r_max * (1 + MU), D_R105)
    need(z['Z3_r_max_with_mu_over_at_D_R105'] == ('unsat' if mu_ok else 'sat'), 'Z3 disagrees with mu arithmetic')
    busy = [(r['cpu_busy_frac'], float(r['_r'])) for r in good if r.get('cpu_busy_frac') is not None]
    analysis = {
        'live_r_h_worst': [float(x) for x in live], 'r_max': float(r_max), 'r_min': float(r_min),
        'spread': round(float(r_max - r_min), 6), 'headroom_to_cap': round(float(CAP - r_max), 6),
        'drift_threshold_r_max_below': round(float((CAP + r_min) / 2), 6),
        'margin_bp_at_r_max': int((CAP / r_max - 1) * 10000),
        'R0_live_under_cap': r0, 'mu_holds_at_r_max': mu_ok, 'R1_strict_drift_holds': r1,
        'design_1p5x_headroom_holds': design_ok, 'design_price_on_all_data_wu': price(r_max, r_min),
        'live_max_exceeds_archived_spike': max(live) > arch_max,
        'busy_vs_r_h_pearson': pearson([b for b, _ in busy], [y for _, y in busy]),
        'busy_range': [min(b for b, _ in busy), max(b for b, _ in busy)] if busy else None,
    }
    if not design_ok:
        notes.append('1.5x design headroom partly used on live data; strict drift rule decides. Design price on all data: %d WU.' % analysis['design_price_on_all_data_wu'])
    if r0 and mu_ok and r1:
        verdict = 'R105_D2560000_READY_FOR_REDTEAM_SIGNOFF'
    else:
        verdict = 'R105_HELD_REPRICE_TO_%d' % analysis['design_price_on_all_data_wu']
        fails.append('held at D_R105: R0 %s mu %s R1 %s' % (r0, mu_ok, r1))
log('z3 %s | %s' % (z, verdict))

for r in runs:
    r.pop('_r', None)

rule = {
    'R10.5-1': 'D_prime = grid_ceil(max(4M*r_max*1.05/1.2, 4M*(r_max + 1.5*(r_max - r_min))/1.2)) over archived r_h = %d WU; cap 0.768.' % D_R105,
    'R10.5-2': 'Charge D_prime + 533 + 1,664*(n+1); 1 carrier per block for n = 1..255; max 255 claims; fee +%s%% (n=23) vs 2,200,000.' % fee[str(N_STD)],
    'R10.5-3': 'Reopen if any r_h >= 0.768, r_max*1.05 > 0.768, or (0.768 - r_max) <= (r_max - r_min).',
    'R10.5-4': 'Server-class scope; verified consumer-host T-0501-RH r_h reopens under R10.5-3. Supersedes the 2,200,000 WU freeze of R10.3/R10.4.',
}
status = 'PASS' if not fails else 'FAIL'
out = {'spec': 'SIT-BIP-0501 R10.5 spread-robust receiver charge', 'consensus_bytes': 0,
       'sources_sha256': {p.name: sha(p) for p in (PANEL, RECEIPT, R926, R101, R102)},
       'static': static, 'archived_r_h': {k: float(v) for k, v in ARCHIVED.items()},
       'D_R102_wu': D_R102, 'D_R105_wu': D_R105, 'cap': str(CAP), 'receipt_remedy_wu': num_check_r102a,
       'receipt_remedy_breaks_strict_drift': not r102a_drift_ok, 'capacity': capacity, 'fee_uplift_pct': fee,
       'runs': runs, 'analysis': analysis, 'z3': z, 'z3_version': z3.get_version_string(), 'rule_text': rule,
       'notes': notes, 'verdict': verdict, 'fails': fails, 'status': status, 'runtime_s': round(time.time() - T0, 2)}
print(json.dumps(out, indent=1, sort_keys=True, default=str))
print('%s: 0501-R10.5 | %s | D %d -> %d WU cap %s | runs %d/%d | r_max %s r_min %s thr %s | margin %s bp | busy~r_h %s | fee +%s%% n=23 | %.1f s' % (
    status, verdict, D_R102, D_R105, float(CAP), len(good), RUNS, analysis.get('r_max'), analysis.get('r_min'),
    analysis.get('drift_threshold_r_max_below'), analysis.get('margin_bp_at_r_max'), analysis.get('busy_vs_r_h_pearson'),
    fee[str(N_STD)], time.time() - T0))
for m in fails:
    print('FAIL: ' + m)
sys.exit(0 if status == 'PASS' else 1)
