#!/usr/bin/env python3
'''Red-Team SR1-R103: sign-off receipt for SIT-BIP-0501 R10.3 (0 consensus bytes, no new rule).

Why this exists
  R10.3 (T2023) freezes SR-1 at D' = 2,200,000 WU, r_h cap 0.66 and a 5% design margin mu (500 bp),
  and asks Red-Team to sign off. Its own passing run printed live r_h worst 0.640315: a 307 bp margin to
  the cap, with mu_holds False. Live r_h worst has climbed across reruns: 0.623885 (T2003), then
  0.637035 and 0.640315 (both T2023). The cap holds, but the 500 bp in the freeze text is a design
  target, not a measured margin.

What it does
  1. Reproduces R10.2's price from 0.62130 and checks that the 0.66 cap is tight at D' (Z3 sanity lemmas).
  2. Runs the R10.3 gate UNCHANGED, RUNS times. The gate runs the citation ledger, and the ledger reruns
     the column-fold closure audit live, so each run gives a fresh live r_h worst.
  3. Pre-registered sign-off rule over archived + live r_h worst values:
       R0  every gate run is READY_FOR_REDTEAM_SIGNOFF and every live r_h < 0.66
       R1  the headroom to the cap is larger than the spread seen so far:
           (0.66 - r_max) > (r_max - r_min), i.e. r_max < (0.66 + r_min)/2
     R1 means one more drift step as large as all the drift seen so far would still fit under the cap.
  4. Always reports whether the 5% margin holds at r_max (Z3), and the R10.2-a reprice
     grid_ceil(4M * r_max * 1.05 / 1.2) with its carrier-count effect, as the remedy if R1 fails.

Filed outside the sit_bip_0501_* prefix so the citation ledger does not count this receipt as a finding.
Exit 1 only if this script's own arithmetic or Z3 sanity lemmas break, or no gate run could be parsed.
A hold is reported as a verdict and still exits 0.
'''
import hashlib
import json
import os
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

RECEIPT_KIND = 'GATE_RECEIPT_NO_RULE'
T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
GATE = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r10_3_adoption_freeze_gate.py'

B, GRID = 4_000_000, 40_000
SIX5 = Fr(6, 5)
MU = Fr(1, 20)
D_FROZEN = 2_200_000
CAP = SIX5 * D_FROZEN / B
R102_PRINTED = Fr('0.62130')
ARCHIVED = {
    'T2003_closure_run': Fr('0.623885'),
    'T2023_held_gate_run': Fr('0.637035'),
    'T2023_pass_gate_run': Fr('0.640315'),
}
RUNS = int(os.environ.get('SR1_RECEIPT_RUNS', '3'))

fails = []


def need(c, m):
    if not c:
        fails.append(m)


def log(m):
    print('[rt-sr1-r103 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def grid_ceil(x):
    return int(-((-Fr(x)) // GRID)) * GRID


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def over(r, d):
    '''sat iff a 4M WU block of SR-1 envelopes charged d WU plus 1.2x-priced filler can exceed 1.2x work.'''
    s = z3.Solver()
    e, leg = z3.Ints('e leg')
    s.add(e >= 0, leg >= 0, d * e + leg <= B)
    s.add(q(r) * z3.ToReal(e) + q(SIX5 / B) * z3.ToReal(leg) > q(SIX5))
    return str(s.check())


def bp(r):
    return int((CAP / r - 1) * 10000)


def parse(stdout):
    dec = json.JSONDecoder()
    best, i = None, 0
    while True:
        j = stdout.find('{', i)
        if j < 0:
            break
        if j == 0 or stdout[j - 1] == '\n':
            try:
                obj, end = dec.raw_decode(stdout[j:])
                if isinstance(obj, dict) and 'column_fold_closure' in obj:
                    best = obj
                    i = j + end
                    continue
            except ValueError:
                pass
        i = j + 1
    return best


# ------------------------------------------------------------ A. sanity (own arithmetic)
need(CAP == Fr(33, 50), 'cap is not 0.66')
need(grid_ceil(B * R102_PRINTED * (1 + MU) / SIX5) == D_FROZEN, 'R10.2 price not reproduced from 0.62130')
sanity_z3 = {'S1_cap_over_at_frozen': over(CAP, D_FROZEN),
             'S2_cap_plus_1e-6_over_at_frozen': over(CAP + Fr(1, 10 ** 6), D_FROZEN)}
need(sanity_z3['S1_cap_over_at_frozen'] == 'unsat', 'cap overruns at frozen D')
need(sanity_z3['S2_cap_plus_1e-6_over_at_frozen'] == 'sat', 'cap not tight at frozen D')
log('sanity %s fails %s | gate sha %s' % (sanity_z3, fails, (sha(GATE) or 'MISSING')[:16]))

# ------------------------------------------------------------ B. unchanged R10.3 gate, RUNS times
runs = []
for i in range(RUNS):
    t = time.time()
    rec = {'run': i}
    try:
        p = subprocess.run([sys.executable, str(GATE)], cwd=str(ROOT), capture_output=True, text=True, timeout=3000)
    except subprocess.TimeoutExpired:
        rec['error'] = 'timeout'
        runs.append(rec)
        continue
    rec['rc'] = p.returncode
    rec['secs'] = round(time.time() - t, 2)
    j = parse(p.stdout)
    if j is None:
        rec['tail'] = (p.stdout[-400:] + ' | ' + p.stderr[-400:]).strip()
        runs.append(rec)
        log('run %d unparsable rc %s' % (i, p.returncode))
        continue
    cf = j.get('column_fold_closure', {}) or {}
    r = cf.get('r_h_worst')
    rec.update({'verdict': j.get('verdict'), 'gate_fails': j.get('fails'),
                'r_h_worst': r, 'mu_holds': cf.get('mu_holds'),
                'margin_bp_to_cap': cf.get('margin_bp_to_cap'), 'closure_verdict': cf.get('verdict')})
    if r is not None:
        rec['_r'] = Fr(str(r))
    runs.append(rec)
    log('run %d rc %s %.1fs | %s | r_h %s margin %s bp mu_holds %s' % (
        i, p.returncode, rec['secs'], rec['verdict'], r, rec['margin_bp_to_cap'], rec['mu_holds']))

parsed = [r for r in runs if '_r' in r]
need(len(parsed) > 0, 'no gate run produced a parsable live r_h')

# ------------------------------------------------------------ C. pre-registered decision
analysis, z, verdict = {}, {}, 'SR1_RECEIPT_NO_DATA'
if parsed:
    live_r = [r['_r'] for r in parsed]
    all_r = list(ARCHIVED.values()) + live_r
    r_max, r_min = max(all_r), min(all_r)
    r0 = (len(parsed) == RUNS and all(r.get('verdict') == 'READY_FOR_REDTEAM_SIGNOFF' for r in runs)
          and all(x < CAP for x in live_r))
    r1 = (CAP - r_max) > (r_max - r_min)
    d_mu = grid_ceil(B * r_max * (1 + MU) / SIX5)
    z = {'Z1_r_max_over_at_frozen': over(r_max, D_FROZEN),
         'Z2_r_max_with_mu_over_at_frozen': over(r_max * (1 + MU), D_FROZEN),
         'Z3_r_max_with_mu_over_at_reprice': over(r_max * (1 + MU), d_mu)}
    need(z['Z3_r_max_with_mu_over_at_reprice'] == 'unsat', 'R10.2-a reprice does not cover r_max with mu')
    if r0:
        need(z['Z1_r_max_over_at_frozen'] == 'unsat', 'Z3 disagrees with R0 on r_max under the cap')
    analysis = {
        'archived_r_h': {k: float(v) for k, v in ARCHIVED.items()},
        'live_r_h': [float(x) for x in live_r],
        'r_max': float(r_max), 'r_min': float(r_min),
        'spread': round(float(r_max - r_min), 6), 'headroom_to_cap': round(float(CAP - r_max), 6),
        'r1_threshold_r_max_below': round(float((CAP + r_min) / 2), 6),
        'margin_bp_at_r_max': bp(r_max), 'mu_bp_claimed_in_freeze_text': 500,
        'mu_claim_supported_at_r_max': z['Z2_r_max_with_mu_over_at_frozen'] == 'unsat',
        'slowdown_factor_cap_covers_at_r_max': round(float(CAP / r_max), 5),
        'R0_gate_ready_and_under_cap': r0, 'R1_headroom_exceeds_spread': r1,
        'r102a_reprice_wu': d_mu,
        'carriers_per_block_frozen': B // D_FROZEN, 'carriers_per_block_reprice': B // d_mu,
        'filler_wu_lost_per_carrier_block': d_mu - D_FROZEN,
    }
    if not r0:
        verdict = 'SR1_HELD_GATE_OR_CAP'
    elif not r1:
        verdict = 'SR1_HELD_DRIFT_HEADROOM'
    else:
        verdict = 'SR1_RELEASED_REDTEAM_SIGNS_OFF'
    log('z3 %s | R0 %s R1 %s | r_max %.6f r_min %.6f thr %.6f | reprice %d | %s' % (
        z, r0, r1, float(r_max), float(r_min), float((CAP + r_min) / 2), d_mu, verdict))

for r in runs:
    r.pop('_r', None)

remedy = None
if verdict == 'SR1_HELD_DRIFT_HEADROOM':
    remedy = ('Architect applies R10.2-a to r_max: D = %d WU. Carriers per block stay %d -> %d; '
              'the cost is %d WU of filler room in a block carrying an SR-1 envelope.' % (
                  analysis['r102a_reprice_wu'], analysis['carriers_per_block_frozen'],
                  analysis['carriers_per_block_reprice'], analysis['filler_wu_lost_per_carrier_block']))
label_fix = None
if analysis and not analysis['mu_claim_supported_at_r_max']:
    label_fix = ('Freeze text and catalog must say: 5%% design margin; live margin %d bp at r_h %.6f (mu partly used).' % (
        analysis['margin_bp_at_r_max'], analysis['r_max']))

status = 'PASS' if not fails else 'FAIL'
out = {
    'receipt': 'SR1-R103 Red-Team sign-off: R10.3 gate x%d + drift-headroom rule' % RUNS,
    'receipt_kind': RECEIPT_KIND,
    'gate_sha256': sha(GATE), 'frozen': {'D_wu': D_FROZEN, 'cap': str(CAP), 'mu': str(MU)},
    'sanity_z3': sanity_z3, 'runs': runs, 'analysis': analysis, 'z3': z,
    'z3_version': z3.get_version_string(),
    'verdict': verdict, 'remedy_if_held': remedy, 'label_fix': label_fix,
    'scope': ('Server cores only; the archived baseline-ISA REST delta is not re-timed. T-0501-RH consumer-host '
              'timing stays an external gate. D is block space paid to miners, not a burn. 0 consensus bytes. No new rule.'),
    'fails': fails, 'status': status, 'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, sort_keys=True, default=str))
print('%s: SR1-R103 | %s | runs %d/%d | r_h max %s min %s (thr %s) | margin %s bp, mu claim %s | reprice %s WU | %.1f s' % (
    status, verdict, len(parsed), RUNS, analysis.get('r_max'), analysis.get('r_min'),
    analysis.get('r1_threshold_r_max_below'), analysis.get('margin_bp_at_r_max'),
    analysis.get('mu_claim_supported_at_r_max'), analysis.get('r102a_reprice_wu'), time.time() - T0))
for m in fails:
    print('FAIL: ' + m)
sys.exit(0 if status == 'PASS' else 1)
