#!/usr/bin/env python3
'''Red-Team SR1-F55b: close or reopen F55 (column fold) against R10.2's D' = 2,200,000 WU.

F55 (Turn 1849) timed the Gray-walk column fold against the old envelope debit D = 1,280,000 WU and
asked that the fold be charged. Ledger v3 (Turn 2001) keeps F55 as SR-1's only open Red-Team finding
until the fold is re-timed in the same run as H* against R10.2.

Chain checked from source text (a missing link keeps F55 open):
  F56 panel: t = x_c12 + fold + ggm + cor + conv + rest and np_h = (t - x_c12)/H*, so the fold is
  inside F56's published ks+np. Its stress panel takes the slower of the hot and staged folds and uses
  the same fold kernel line as F55.
  R9.26 cites F56 ks+np (0.36295 / 0.37184) and adds the baseline-ISA REST correction, giving
  r_h = 0.61061 / 0.62130 (cited by R10.1 as T1968). R10.2 prices D' = grid_ceil(4M * r_h * 1.05 / 1.2).

Live: runs the unchanged F56 audit RUNS times. Keystream, fold, GGM/commit, correction and conversion
are timed in interleaved rounds with H* on one pinned core. Each run's ks+np (+ half of the last printed
digit) plus the archived R9.26 REST delta (r_h - F56 published) gives a live r_h. F56 already contains at
least REST/209.77 (s = max(1, H*/209.77)), so adding the delta never understates r_h. The delta comes
from the archived T1968 host and is not re-timed here.

Gate: Z3 over a 4,000,000 WU block with SR-1 envelopes charged D' and filler at 1.2/4M per WU.
F55 closes if every live r_h <= 1.2 D'/4M = 0.66. The audit reports how much of R10.2's 5% margin the live
runs use and the largest fold slowdown factor the cap still covers.
Exit 1 only if this script's own arithmetic or Z3 sanity lemmas break. A broken chain or a failed F56 run
is reported as a finding (F55 stays open). D' is block space paid to miners, not a burn. 0 consensus bytes.
'''
import hashlib
import json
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
F55 = RT / 'sit_bip_0501_r924_f55_column_fold_floor_audit.py'
F56 = RT / 'sit_bip_0501_r925_f56_ggm_commit_conversion_receiver_audit.py'
R926 = DR / 'sit_bip_0501_r9_26_baseline_isa_rest_timing.py'
R101 = DR / 'sit_bip_0501_r10_1_r925d_fallback_apply.py'
R102 = DR / 'sit_bip_0501_r10_2_robust_margin_reprice.py'
LEDGER = DR / 'sit_bip_0501_redteam_citation_ledger.py'

B, GRID = 4_000_000, 40_000
SIX5 = Fr(6, 5)
D_F55 = 1_280_000
MU = Fr(5, 100)
HALF5 = Fr(5, 10 ** 6)
F56_PUB = {'median': Fr('0.36295'), 'stress': Fr('0.37184')}
R926_PUB = {'median': Fr('0.61061'), 'stress': Fr('0.62130')}
RUNS = 2
FOLD_LINE = 'for (unsigned j = 0; j < WORDS; ++j) { suffix[j] ^= row[j]; column[j] ^= suffix[j]; }'

fails, findings, notes = [], [], []


def need(c, m):
    if not c:
        fails.append(m)


def finding(c, m):
    if not c:
        findings.append(m)


def log(m):
    print('[rt-f55b %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr)


def src(p):
    return p.read_text(errors='ignore') if p.exists() else ''


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def grid_ceil(x):
    return int(-((-Fr(x)) // GRID)) * GRID


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def fr(x):
    return Fr(str(x))


def f(x, nd=5):
    return round(float(x), nd)


# ---------------------------------------------------------------- A. source chain
s55, s56, s926, s101, s102, sled = (src(p) for p in (F55, F56, R926, R101, R102, LEDGER))
static = {
    'f56_t_includes_fold': 't = x_c12 + fold + ggm + cor + conv + rest' in s56,
    'f56_np_is_t_minus_ks': 'ks_h, np_h = x_c12 / hstar, (t - x_c12) / hstar' in s56,
    'f56_stress_takes_slower_fold': "max(max(x['fold_hot'], x['fold_staged']) for x in rounds)" in s56,
    'fold_kernel_identical_f55_f56': (FOLD_LINE in s55) and (FOLD_LINE in s56),
    'r926_cites_f56': "F56 = {'median': Fr('0.36295'), 'stress': Fr('0.37184')}" in s926,
    'r101_cites_r926': "T1968 = {'median': Fr('0.61061'), 'stress': Fr('0.62130')}" in s101,
    'r102_rule': ('MU = Fr(5, 100)' in s102) and ('D_OLD = 2_080_000' in s102) and ("R_PRINTED = Fr('0.62130')" in s102),
}
for k, v in static.items():
    finding(v, 'chain link missing: ' + k)
chain_ok = all(static.values())
static['ledger_lists_f55_open'] = "EXPECTED_OPEN = ['F55']" in sled
sources = {p.name: sha(p) for p in (F55, F56, R926, R101, R102, LEDGER)}
log('static chain ok=%s %s' % (chain_ok, static))

# ---------------------------------------------------------------- B. R10.2 price (own arithmetic)
r_lo, r_hi = R926_PUB['stress'] - HALF5, R926_PUB['stress'] + HALF5
d_lo, d_hi = grid_ceil(B * r_lo * (1 + MU) / SIX5), grid_ceil(B * r_hi * (1 + MU) / SIX5)
need(d_lo == d_hi == 2_200_000, 'R10.2 D_prime not reproduced (%d/%d)' % (d_lo, d_hi))
D_NEW = d_hi
CAP = SIX5 * D_NEW / B
need(CAP == Fr(33, 50), 'cap is not 0.66')
delta = {k: R926_PUB[k] - F56_PUB[k] for k in F56_PUB}
need(all(v > 0 for v in delta.values()), 'REST delta not positive')
log('D_prime %d cap %s | REST delta median %s stress %s' % (D_NEW, float(CAP), float(delta['median']), float(delta['stress'])))

# ---------------------------------------------------------------- C. live F56 reruns
runs = []
for i in range(RUNS):
    t = time.time()
    rec = {'run': i}
    try:
        p = subprocess.run([sys.executable, str(F56)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    except subprocess.TimeoutExpired:
        rec.update({'rc': None, 'error': 'timeout'})
        finding(False, 'F56 run %d timed out' % i)
        runs.append(rec)
        continue
    rec.update({'rc': p.returncode, 'secs': round(time.time() - t, 1)})
    j = None
    if p.returncode == 0 and '{' in p.stdout:
        try:
            j, _ = json.JSONDecoder().raw_decode(p.stdout[p.stdout.index('{'):])
        except ValueError as e:
            rec['parse_error'] = str(e)
    if j is None:
        rec['tail'] = (p.stdout[-300:] + ' | ' + p.stderr[-300:]).strip()
        finding(False, 'F56 run %d failed or unparsable (rc %s)' % (i, p.returncode))
        runs.append(rec)
        log('run %d FAILED %s' % (i, rec))
        continue
    fo = j.get('oracles', {}).get('fold', {})
    rec['fold_oracle'] = fo
    ok_run = j.get('status') == 'PASS' and bool(fo.get('hot')) and bool(fo.get('staged'))
    finding(ok_run, 'F56 run %d status %s fold oracle %s' % (i, j.get('status'), fo))
    if not ok_run:
        runs.append(rec)
        continue
    for lab in ('median', 'stress'):
        pn = j['panels'][lab]
        ks_np, hstar, fold = fr(pn['ks_plus_np']), fr(pn['hstar_ms']), fr(pn['fold_ms'])
        r_live = ks_np + HALF5 + delta[lab]
        rec[lab] = {'hstar_ms': float(hstar), 'fold_ms': float(fold), 'ks_plus_np_f56': float(ks_np),
                    'fold_share_of_hstar': f(fold / hstar, 6), 'r_h_live': f(r_live, 6), '_r': r_live, '_fs': fold / hstar}
    rec['fold_hot_ms'] = [x.get('fold_hot_ms') for x in j.get('rounds', [])]
    rec['fold_staged_ms'] = [x.get('fold_staged_ms') for x in j.get('rounds', [])]
    runs.append(rec)
    log('run %d %.1fs | median r_h %.5f | stress r_h %.5f | stress fold %.3f ms of H* %.2f ms' % (
        i, rec['secs'], rec['median']['r_h_live'], rec['stress']['r_h_live'], rec['stress']['fold_ms'], rec['stress']['hstar_ms']))

good = [r for r in runs if 'stress' in r]


# ---------------------------------------------------------------- D. Z3
def over(r, d):
    s = z3.Solver()
    e, leg = z3.Ints('e leg')
    s.add(e >= 0, leg >= 0, d * e + leg <= B)
    s.add(q(r) * z3.ToReal(e) + q(SIX5 / B) * z3.ToReal(leg) > q(SIX5))
    return str(s.check())


z = {'Z2_archive_r_h_over_at_D_new': over(r_hi, D_NEW),
     'Z3_cap_over_at_D_new': over(CAP, D_NEW),
     'Z4_cap_plus_1e-6_over_at_D_new': over(CAP + Fr(1, 10 ** 6), D_NEW)}
need(z['Z2_archive_r_h_over_at_D_new'] == 'unsat', 'archived r_h overruns at D_prime')
need(z['Z3_cap_over_at_D_new'] == 'unsat', 'cap itself overruns at D_prime')
need(z['Z4_cap_plus_1e-6_over_at_D_new'] == 'sat', 'cap is not tight at D_prime')

live = {}
if good:
    pairs = [(r[lab]['_r'], 'run %d %s' % (r['run'], lab)) for r in good for lab in ('median', 'stress')]
    r_worst, worst_src = max(pairs, key=lambda x: x[0])
    fs_worst = max(r['stress']['_fs'] for r in good)
    z['Z1_live_worst_over_at_D_new'] = over(r_worst, D_NEW)
    z['Z5_live_worst_over_at_D_f55'] = over(r_worst, D_F55)
    z['Z6_live_worst_with_mu_over_at_D_new'] = over(r_worst * (1 + MU), D_NEW)
    holds = z['Z1_live_worst_over_at_D_new'] == 'unsat'
    mu_holds = z['Z6_live_worst_with_mu_over_at_D_new'] == 'unsat'
    live = {'r_h_worst': f(r_worst, 6), 'worst_source': worst_src, 'drift_vs_archive_0.62130': f(r_worst - R926_PUB['stress'], 6),
            'margin_bp_to_cap': int((CAP / r_worst - 1) * 10000), 'mu_bp': 500, 'mu_holds': mu_holds,
            'fold_share_worst': f(fs_worst, 6), 'fold_slowdown_factor_cap_covers': f(1 + (CAP - r_worst) / fs_worst, 3),
            'r102a_formula_on_live_r_wu': grid_ceil(B * r_worst * (1 + MU) / SIX5)}
    if holds and mu_holds:
        verdict = 'F55_CLOSED_AT_R10_2'
    elif holds:
        verdict = 'F55_CLOSED_MU_PARTLY_USED'
        notes.append('Live r_h fits the 0.66 cap but uses part of the 5%% margin; R10.2-a on this run alone would give %d WU. R10.2-d freezes D_prime unless ks+np > 0.66.' % live['r102a_formula_on_live_r_wu'])
    else:
        verdict = 'F55_REOPENS_R10_2D_TRIGGER'
        findings.append('live r_h %.5f > cap 0.66: R10.2-d trigger fires; R10.2-a gives %d WU' % (float(r_worst), live['r102a_formula_on_live_r_wu']))
    if not chain_ok:
        verdict = 'F55_STAYS_OPEN_CHAIN_BROKEN'
else:
    verdict = 'F55_STAYS_OPEN_F56_HARNESS_FAILED'
log('z3 %s | verdict %s' % (z, verdict))

for r in runs:
    for lab in ('median', 'stress'):
        if lab in r:
            r[lab].pop('_r', None)
            r[lab].pop('_fs', None)

status = 'PASS' if not fails else 'FAIL'
out = {
    'audit': 'SR1-F55b: column fold vs R10.2 D_prime = 2,200,000 WU via live F56 reruns',
    'sources_sha256': sources, 'static_chain': static, 'chain_ok': chain_ok,
    'D_prime_wu': D_NEW, 'cap': str(CAP), 'rest_delta': {k: str(v) for k, v in delta.items()},
    'runs': runs, 'live': live, 'z3': z, 'z3_version': z3.get_version_string(),
    'verdict': verdict, 'findings': findings, 'notes': notes,
    'ledger_action': ('Close F55 citing this file' if verdict.startswith('F55_CLOSED') else 'Keep F55 open'),
    'scope': ('One pinned server core per F56 run. REST delta (baseline-ISA correction) is archived from T1968 and not re-timed. '
              'H* via liboqs Python (call overhead inflates H*, favouring a pass). No consumer CPUs; T-0501-RH remains the consumer-host gate. '
              'D_prime is block space paid to miners, not a burn. 0 consensus bytes.'),
    'fails': fails, 'status': status, 'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, sort_keys=True, default=str))
print('%s: 0501-F55b | chain %s | runs %d/%d | live r_h worst %s vs cap 0.66 | margin %s bp | fold x%s covered | %s | %.1f s' % (
    status, chain_ok, len(good), RUNS, live.get('r_h_worst'), live.get('margin_bp_to_cap'),
    live.get('fold_slowdown_factor_cap_covers'), verdict, time.time() - T0))
for m in fails:
    print('FAIL: ' + m)
sys.exit(0 if status == 'PASS' else 1)
