#!/usr/bin/env python3
# SIT-BIP-0002 R6.5.F1: matched-load disposition of Turn 2129's block-cap exceedances.
#
# Turn 2129 timed fresh Falcon-512, ML-DSA-44 and SLH-DSA-128s signatures while the SMT sibling
# verified nothing, Falcon, ML-DSA or SLH-DSA. It reported 0 density exceedances but 24 block-cap
# exceedances (max 1.909x). Its block ratio divides work measured under sibling load by 2,306 Falcon
# checks measured with the sibling idle, so an honest all-Falcon block verified under Falcon sibling
# load is scored exactly like an attack. The 1.2x cap compares an attack block with an honest block
# on the same machine in the same condition.
#
# This gate reruns the Turn 2129 panel unchanged, parses its per-round raw thread-CPU samples, and:
#   A. recomputes T2129's idle-denominator ratio, including for honest Falcon blocks (artifact test);
#   B. scores the matched ratio: foreground scheme S with sibling activity m against honest Falcon in
#      the matching condition (idle sibling -> idle Falcon; busy sibling -> Falcon|Falcon). Cross pairs
#      (S under an ML or SLH sibling) are compared with Falcon|Falcon, so a scheme that slows its
#      sibling is counted against it;
#   C. proves in Z3 that if every per-core median density for scheme S is <= D_S, any block mixing
#      schemes and sibling conditions does at most max D_S * 4,000,000/(1471*2306) honest work, so the
#      cap holds iff max D_S <= 1.2*1471*2306/4,000,000; the limit itself must be unsat, limit+1e-6 sat;
#   D. checks Turn 2131's SLH/Falcon ratios (native 11.414) against the frozen r bound 16.259428.
# No charge changes. A failing C is printed as a v1.3 trigger candidate for Red-Team, not applied,
# consistent with the R6.5.F freeze. Medians over 7 rounds per core describe this host only.
import hashlib
import json
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path
from statistics import median

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
PANEL = ROOT / 'implementation' / 'crypto' / 'pq_cross_scheme_sibling_price_panel.py'
FREEZE = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_f_v12_charge_freeze.py'
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
PRICES = {'FA': 1471, 'ML': 3907, 'SLH': 28105}
PASSES = {'FA': 8, 'ML': 16, 'SLH': 1}
KEYS = 16
ROUNDS = 7
BLOCK = 4_000_000
HONEST = 2306
CAP = Fr(6, 5)
BUSY = ('FA', 'ML', 'SLH')
MODES = ('no_helper',) + BUSY
R_BOUND = Fr('16.259428')
T2131_SLH_OVER_FA = {'native': Fr('11.414293342608389'), 'ctypes': Fr('11.230603891976848'),
                     'binding': Fr('10.859533896007049')}
D_LIMIT = CAP * PRICES['FA'] * HONEST / BLOCK
HONEST_FALCON_FACTOR = Fr(BLOCK // PRICES['FA'], HONEST)


def log(msg):
    print(f'[0002-f1 {time.time() - T0:7.2f}s] {msg}', file=sys.stderr, flush=True)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_panel():
    t = time.time()
    proc = subprocess.run([sys.executable, str(PANEL)], cwd=str(ROOT), capture_output=True, text=True, timeout=220)
    rounds = {}
    execution = None
    for line in proc.stdout.splitlines():
        line = line.strip()
        if not line.startswith('{'):
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        if 'raw' in obj and 'core' in obj:
            rounds.setdefault(obj['core'], []).append(obj['raw'])
        elif obj.get('execution') == 'PASS':
            execution = obj
    return proc.returncode, rounds, execution, round(time.time() - t, 2), proc.stderr[-1500:]


def per_check(sample, mode, scheme):
    return Fr(sample[mode]['times'][scheme]['cpu_ns'], KEYS * PASSES[scheme])


def honest_mode(mode):
    return 'no_helper' if mode == 'no_helper' else 'FA'


def score(rounds):
    cells = []
    smt = {}
    for core, rs in sorted(rounds.items()):
        smt[core] = median([per_check(r, 'FA', 'FA') / per_check(r, 'no_helper', 'FA') for r in rs])
        for m in MODES:
            for s, p in PRICES.items():
                idle = [Fr(BLOCK // p) * per_check(r, m, s) / (HONEST * per_check(r, 'no_helper', 'FA')) for r in rs]
                dens = [per_check(r, m, s) * PRICES['FA'] / (p * per_check(r, honest_mode(m), 'FA')) for r in rs]
                matched = [Fr(BLOCK // p) * per_check(r, m, s) / (HONEST * per_check(r, honest_mode(m), 'FA')) for r in rs]
                cells.append({'core': core, 'sibling': m, 'scheme': s,
                              'idle_ratio_med': median(idle), 'density_med': median(dens),
                              'density_max_round': max(dens), 'matched_ratio_med': median(matched),
                              'rounds_matched_above_cap': sum(x > CAP for x in matched),
                              'rounds_density_above_limit': sum(x > D_LIMIT for x in dens)})
    return cells, smt


def z3_mixture(dmax):
    solver = z3.Solver()
    n = {k: z3.Real(f'n_{k}') for k in dmax}
    for k in dmax:
        solver.add(n[k] >= 0)
    solver.add(z3.Sum([n[k] * PRICES[k] for k in dmax]) <= BLOCK)
    work = z3.Sum([n[k] * z3.RealVal(str(dmax[k] * PRICES[k] / PRICES['FA'])) for k in dmax])
    solver.add(work > z3.RealVal(str(CAP * HONEST)))
    return str(solver.check())


def f(x, nd=6):
    return round(float(x), nd)


def main():
    checks = {}
    fails = []

    def need(name, ok):
        checks[name] = bool(ok)
        if not ok:
            fails.append(name)

    need('P0_sources_present', PANEL.exists() and FREEZE.exists())
    if fails:
        print(json.dumps({'fails': fails}))
        sys.exit(1)
    rc, rounds, execution, panel_s, err_tail = run_panel()
    log(f'panel rc {rc} in {panel_s}s | cores {sorted(rounds)} | rounds {[len(v) for v in rounds.values()]}')
    need('P1_panel_rc0_and_PASS', rc == 0 and execution is not None)
    need('P1_four_cores_seven_rounds', len(rounds) == 4 and all(len(v) == ROUNDS for v in rounds.values()))
    need('P1_all_modes_present', all(set(MODES) <= set(r) for v in rounds.values() for r in v))
    if fails:
        print(json.dumps({'fails': fails, 'panel_stderr_tail': err_tail}, indent=1))
        sys.exit(1)

    cells, smt = score(rounds)
    fa_self = [c for c in cells if c['scheme'] == 'FA' and c['sibling'] in ('no_helper', 'FA')]
    need('P2_falcon_matched_density_exactly_1', all(c['density_med'] == 1 for c in fa_self))

    # A: artifact test on T2129's own definition
    idle_flags = [c for c in cells if c['idle_ratio_med'] > CAP]
    honest_flags = [c for c in cells if c['scheme'] == 'FA' and c['sibling'] == 'FA' and c['idle_ratio_med'] > CAP]
    identity_ok = all(abs(c['idle_ratio_med'] - HONEST_FALCON_FACTOR * smt[c['core']]) <= Fr(1, 10**9)
                      for c in cells if c['scheme'] == 'FA' and c['sibling'] == 'FA')
    need('A1_honest_falcon_idle_ratio_equals_factor_times_smt', identity_ok)

    # B: matched-load scores
    matched_flags = [c for c in cells if c['matched_ratio_med'] > CAP]
    dmax = {s: max(c['density_med'] for c in cells if c['scheme'] == s) for s in PRICES}
    argmax = {s: max((c for c in cells if c['scheme'] == s), key=lambda c: c['density_med']) for s in PRICES}
    worst_round = {s: max(c['density_max_round'] for c in cells if c['scheme'] == s) for s in PRICES}
    mixed_bound = max(dmax.values()) * Fr(BLOCK, PRICES['FA'] * HONEST)

    # C: Z3 mixture lemma and its tightness
    z_lim = z3_mixture({s: D_LIMIT for s in PRICES})
    z_eps = z3_mixture({'FA': D_LIMIT + Fr(1, 10**6), 'ML': D_LIMIT, 'SLH': D_LIMIT})
    z_meas = z3_mixture(dmax)
    need('C1_z3_limit_unsat', z_lim == 'unsat')
    need('C2_z3_limit_plus_eps_sat', z_eps == 'sat')
    need('C3_z3_measured_decided', z_meas in ('sat', 'unsat'))
    need('C4_z3_agrees_with_arithmetic', (z_meas == 'unsat') == (mixed_bound <= CAP))

    # D: Turn 2131 against the frozen anchor bound
    need('D1_t2131_ratios_below_r_bound', all(v < R_BOUND for v in T2131_SLH_OVER_FA.values()))

    holds = z_meas == 'unsat'
    over = sorted(s for s in PRICES if dmax[s] > D_LIMIT)
    verdict = 'R65F1_MATCHED_LOAD_HOLDS_FROZEN_V12' if holds else 'R65F1_MATCHED_LOAD_TRIGGER_CANDIDATE_' + '_'.join(over)
    out = {
        'verdict': verdict,
        'frozen_v12': FROZEN,
        'panel': {'source_sha256': sha(PANEL), 'runtime_s': panel_s,
                  'liboqs_sha256': execution.get('liboqs_sha256'), 'fixture_sha256': execution.get('fixture_sha256'),
                  'physical_pairs': execution.get('physical_pairs'),
                  'reported_block_cap_exceedances': execution.get('median_block_cap_exceedances'),
                  'reported_density_exceedances': execution.get('median_density_exceedances'),
                  'reported_max_block_ratio': execution.get('max_core_median_block_ratio')},
        'artifact': {'honest_falcon_factor': f(HONEST_FALCON_FACTOR, 8),
                     'smt_slowdown_falcon_med': {str(k): f(v) for k, v in smt.items()},
                     'smt_slowdown_that_trips_cap': f(CAP / HONEST_FALCON_FACTOR, 8),
                     'idle_denominator_cells_above_cap': len(idle_flags),
                     'honest_falcon_cells_flagged_by_idle_metric': len(honest_flags),
                     'max_idle_ratio_med': f(max(c['idle_ratio_med'] for c in cells))},
        'matched': {'density_limit': f(D_LIMIT, 8),
                    'max_density_med': {s: f(v) for s, v in dmax.items()},
                    'argmax_cell': {s: {'core': c['core'], 'sibling': c['sibling']} for s, c in argmax.items()},
                    'worst_single_round_density': {s: f(v) for s, v in worst_round.items()},
                    'matched_cells_above_cap': len(matched_flags),
                    'max_matched_ratio_med': f(max(c['matched_ratio_med'] for c in cells)),
                    'mixture_block_bound_x_honest': f(mixed_bound),
                    'schemes_over_limit': over},
        'z3': {'limit': z_lim, 'limit_plus_1e-6': z_eps, 'measured': z_meas},
        't2131_vs_r_bound': {k: f(v) for k, v in T2131_SLH_OVER_FA.items()} | {'r_bound': f(R_BOUND)},
        'cells': [{'core': c['core'], 'sibling': c['sibling'], 'scheme': c['scheme'],
                   'idle_med': f(c['idle_ratio_med']), 'density_med': f(c['density_med']),
                   'matched_med': f(c['matched_ratio_med']),
                   'rounds_density_above_limit': c['rounds_density_above_limit']} for c in cells],
        'disposition': ('Frozen v1.2 table stands under matched SMT load; T2129 cap exceedances are an idle-denominator artifact.'
                        if holds else
                        'Matched-load density exceeds the cap limit for ' + ','.join(over) +
                        '; filed as a v1.3 trigger candidate for Red-Team. R6.5.F freeze unchanged in v1.2.'),
        'scope': 'One host, per-core medians of 7 rounds, stock native liboqs verifier via the unmodified T2129 panel. Not a hardware-wide prediction bound; cross-CPU coverage remains T-A1-ANCHOR-01.',
        'checks': checks,
        'fails': fails,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    log(f'dmax {out["matched"]["max_density_med"]} limit {f(D_LIMIT, 6)} | mixture bound {f(mixed_bound)} | idle flags {len(idle_flags)} honest-FA flags {len(honest_flags)} | z3 {out["z3"]}')
    status = 'PASS' if not fails else 'FAIL'
    print(f'{status}: R6.5.F1 | {verdict} | fails {fails}')
    sys.exit(0 if not fails else 1)


if __name__ == '__main__':
    main()
