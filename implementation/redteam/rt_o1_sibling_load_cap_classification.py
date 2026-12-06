#!/usr/bin/env python3
"""Red-Team RT-O1: classify Turn 2129's 24 block-cap exceedances.

Turn 2129 (implementation/crypto/pq_cross_scheme_sibling_price_panel.py,
line 176) computes
    block = floor(4M/p) * cost(mode, X) / (2306 * cost(no_helper, FA))
i.e. a sibling-LOADED numerator over an IDLE Falcon denominator. Its density
metric uses the same-mode Falcon. This gate decides whether the exceedances
are a denominator artefact or a pricing breach.

Checks
  B0  panel runs unchanged (ROUNDS 7 -> 9), constants match the frozen table
  B1  Turn 2129's idle-denominator medians are reproduced exactly (1e-8)
  Z1  lemma: density <= 1  =>  same-load block ratio <= 1.2 (unsat per price)
  Z2  tightness: density at D_p*(1+1e-6) breaches (sat)
  Z3  mixed-block lemma: all densities <= D* => any block <= 1.2 (unsat)
  Z4  the same lemma at the measured worst cross-load density
  B3  measured same-load block ratio <= 1.2 for every core median
  B4  homogeneous block: all-X on both SMT threads vs all-FA on both threads
      (and single-thread no-helper) <= 1.2 for every core median
  B5  cross-load density cost(X|Y)*1471/(p_X*cost(FA|FA)) <= D* for every
      core median: sufficient for every mixed block on a 2-thread core

Exit 0 means the classification executed (B0, B1, Z1-Z3 as expected).
The verdict string carries the classification.
"""
import contextlib
import hashlib
import importlib.util
import io
import json
import statistics
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
PANEL = ROOT / 'implementation' / 'crypto' / 'pq_cross_scheme_sibling_price_panel.py'
BLOCK_WU = 4_000_000
FROZEN = {'FA': 1471, 'ML': 3907, 'SLH': 28105}
SCHEMES = list(FROZEN)
MODES = ['no_helper', 'FA', 'ML', 'SLH']
HONEST = 2306
CAP = Fraction(6, 5)
D_STAR = CAP * 1471 * HONEST / BLOCK_WU
ROUNDS = 9
ARCHIVED_T2129 = {'median_block_cap_exceedances': 24, 'median_density_exceedances': 0,
                  'max_core_median_block_ratio': 1.90903175}
T0 = time.time()


def log(*args):
    print(f'[rt-o1 {time.time() - T0:7.2f}s]', *args, flush=True)


def q(f):
    f = Fraction(f)
    return z3.Q(f.numerator, f.denominator)


def solve(assertions):
    s = z3.Solver()
    s.set('timeout', 30000)
    s.add(*assertions)
    return str(s.check())


def load_panel():
    spec = importlib.util.spec_from_file_location('rt_o1_panel', PANEL)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def z3_lemmas(n):
    out = {}
    for s, p in FROZEN.items():
        d = z3.Real('d')
        ratio = q(Fraction(n[s] * p, 1471 * HONEST)) * d
        out[f'Z1_{s}_density_le_1_breach'] = solve([d >= 0, d <= 1, ratio > q(CAP)])
        d_p = CAP * 1471 * HONEST / (n[s] * p)
        out[f'Z2_{s}_density_above_tolerance_breach'] = solve(
            [d == q(d_p * (1 + Fraction(1, 10**6))), ratio > q(CAP)])
    nv = {s: z3.Real(f'n_{s}') for s in SCHEMES}
    base = [nv[s] >= 0 for s in SCHEMES] + [z3.Sum([nv[s] * FROZEN[s] for s in SCHEMES]) <= BLOCK_WU]
    work = lambda dens: z3.Sum([nv[s] * q(Fraction(FROZEN[s]) * dens[s] / (1471 * HONEST)) for s in SCHEMES])
    out['Z3_mixed_at_Dstar_breach'] = solve(base + [work({s: D_STAR for s in SCHEMES}) > q(CAP)])
    out['Z3b_mixed_above_Dstar_breach'] = solve(
        base + [work({s: D_STAR * (1 + Fraction(1, 10**6)) for s in SCHEMES}) > q(CAP)])
    return out


def main():
    fails = []
    src = PANEL.read_bytes()
    mod = load_panel()
    b0 = (mod.PRICES == FROZEN and mod.HONEST_FALCON_CHECKS == HONEST and mod.BLOCK_WU == BLOCK_WU
          and mod.CAP == CAP)
    log('panel sha256', hashlib.sha256(src).hexdigest()[:16], '| constants match', b0)
    if not b0:
        fails.append('B0_constants')
    n = {s: BLOCK_WU // FROZEN[s] for s in SCHEMES}
    zl = z3_lemmas(n)
    log('z3 lemmas', zl)
    for s in SCHEMES:
        if zl[f'Z1_{s}_density_le_1_breach'] != 'unsat':
            fails.append(f'Z1_{s}')
        if zl[f'Z2_{s}_density_above_tolerance_breach'] != 'sat':
            fails.append(f'Z2_{s}')
    if zl['Z3_mixed_at_Dstar_breach'] != 'unsat' or zl['Z3b_mixed_above_Dstar_breach'] != 'sat':
        fails.append('Z3_mixed')

    mod.ROUNDS = ROUNDS
    buf = io.StringIO()
    with tempfile.TemporaryDirectory() as td, contextlib.redirect_stdout(buf):
        mod.run(Path(td))
    lines = [json.loads(l) for l in buf.getvalue().splitlines() if l.strip().startswith('{')]
    final = next((l for l in lines if l.get('execution') == 'PASS'), None)
    per_core = next((l['per_core'] for l in lines if 'per_core' in l), None)
    raws = [l for l in lines if 'raw' in l]
    if final is None or per_core is None or not raws:
        fails.append('B0_panel_run')
        print(json.dumps({'verdict': 'RTO1_EXECUTION_FAILED', 'fails': fails}))
        sys.exit(1)
    log('panel PASS | pairs', final['physical_pairs'], '| idle-denominator exceedances',
        final['median_block_cap_exceedances'], '| max', final['max_core_median_block_ratio'],
        '| density exceedances', final['median_density_exceedances'])

    records = {}
    for l in sorted(raws, key=lambda r: (r['core'], r['round'])):
        records.setdefault(l['core'], []).append(l['raw'])

    def c(r, mode, s):
        return Fraction(r[mode]['times'][s]['cpu_ns'], mod.KEYS * mod.PASSES[s])

    med = statistics.median
    cells = []
    b1_mismatch = 0
    for core, rounds in records.items():
        if len(rounds) != ROUNDS:
            fails.append(f'B0_rounds_core{core}')
        for mode in MODES:
            ref = 'no_helper' if mode == 'no_helper' else 'FA'
            for s in SCHEMES:
                idle = med([n[s] * c(r, mode, s) / (HONEST * c(r, 'no_helper', 'FA')) for r in rounds])
                same = med([n[s] * c(r, mode, s) / (HONEST * c(r, mode, 'FA')) for r in rounds])
                cross = med([c(r, mode, s) * 1471 / (FROZEN[s] * c(r, ref, 'FA')) for r in rounds])
                fa_slow = med([c(r, mode, 'FA') / c(r, 'no_helper', 'FA') for r in rounds])
                row = next(x for x in per_core[mode][s] if x['core'] == core)
                if abs(round(float(idle), 8) - row['median_charge_only_block_ratio']) > 1e-8:
                    b1_mismatch += 1
                cells.append({'core': core, 'mode': mode, 'scheme': s, 'idle': idle, 'same': same,
                              'cross': cross, 'fa_slow': fa_slow})
    if b1_mismatch:
        fails.append('B1_reproduce_t2129')
    log('B1 reproduce T2129 idle medians | mismatches', b1_mismatch, 'of', len(cells))

    homo = []
    for core, rounds in records.items():
        for s in SCHEMES:
            homo.append({'core': core, 'scheme': s, 'threads': 2,
                         'ratio': med([n[s] * c(r, s, s) / (HONEST * c(r, 'FA', 'FA')) for r in rounds])})
            homo.append({'core': core, 'scheme': s, 'threads': 1,
                         'ratio': med([n[s] * c(r, 'no_helper', s) / (HONEST * c(r, 'no_helper', 'FA')) for r in rounds])})

    idle_exc = [x for x in cells if x['idle'] > CAP]
    artefact = [x for x in idle_exc if x['same'] <= CAP]
    max_same = max(cells, key=lambda x: x['same'])
    max_cross = max(cells, key=lambda x: x['cross'])
    max_homo = max(homo, key=lambda x: x['ratio'])
    worst_cross = {s: max(x['cross'] for x in cells if x['scheme'] == s) for s in SCHEMES}

    nv = {s: z3.Real(f'n_{s}') for s in SCHEMES}
    base = [nv[s] >= 0 for s in SCHEMES] + [z3.Sum([nv[s] * FROZEN[s] for s in SCHEMES]) <= BLOCK_WU]
    zl['Z4_mixed_at_measured_worst_cross_breach'] = solve(base + [z3.Sum(
        [nv[s] * q(Fraction(FROZEN[s]) * worst_cross[s] / (1471 * HONEST)) for s in SCHEMES]) > q(CAP)])

    b3 = max_same['same'] <= CAP
    b4 = max_homo['ratio'] <= CAP
    b5 = max_cross['cross'] <= D_STAR
    if b5 != (zl['Z4_mixed_at_measured_worst_cross_breach'] == 'unsat'):
        fails.append('Z4_B5_disagree')
    log('B3 max same-load', round(float(max_same['same']), 6), max_same['mode'], max_same['scheme'], 'core', max_same['core'], '| ok', b3)
    log('B4 max homogeneous', round(float(max_homo['ratio']), 6), max_homo['scheme'], 'threads', max_homo['threads'], '| ok', b4)
    log('B5 max cross-load density', round(float(max_cross['cross']), 6), max_cross['scheme'], '|', max_cross['mode'],
        'vs D*', round(float(D_STAR), 6), '| ok', b5, '| Z4', zl['Z4_mixed_at_measured_worst_cross_breach'])
    log('idle exceedances', len(idle_exc), '| same-load <= 1.2 among them', len(artefact))

    if not (b3 and b4):
        verdict = 'RTO1_PRICING_BREACH'
    elif not b5:
        verdict = 'RTO1_HOMOGENEOUS_OK_MIXED_CROSS_LOAD_OPEN'
    else:
        verdict = 'RTO1_CLASSIFIED_DENOMINATOR_ARTEFACT'
    fl = lambda v: round(float(v), 6)
    findings = []
    if idle_exc:
        findings.append(f'{len(artefact)}/{len(idle_exc)} idle-denominator exceedances fall to <= 1.2 under same-load Falcon; '
                        f'max Falcon sibling slowdown {fl(max(x["fa_slow"] for x in cells))}x.')
    findings.append('Scope: one host, synthetic digests, thread CPU time; cross-CPU confirmation still rides on T-A1-ANCHOR-01.')
    report = {
        'verdict': verdict,
        'fails': fails,
        'archived_t2129': ARCHIVED_T2129,
        'rerun': {'rounds_per_core': ROUNDS, 'pairs': final['physical_pairs'],
                  'idle_exceedances': final['median_block_cap_exceedances'],
                  'idle_max': final['max_core_median_block_ratio'],
                  'density_exceedances': final['median_density_exceedances'],
                  'liboqs_sha256': final['liboqs_sha256'], 'fixture_sha256': final['fixture_sha256']},
        'panel_source_sha256': hashlib.sha256(src).hexdigest(),
        'D_star': fl(D_STAR),
        'same_load_tolerance_density': {s: fl(CAP * 1471 * HONEST / (n[s] * FROZEN[s])) for s in SCHEMES},
        'max_same_load_block': {'value': fl(max_same['same']), 'mode': max_same['mode'], 'scheme': max_same['scheme']},
        'max_homogeneous_block': {'value': fl(max_homo['ratio']), 'scheme': max_homo['scheme'], 'threads': max_homo['threads']},
        'worst_cross_density': {s: fl(v) for s, v in worst_cross.items()},
        'max_falcon_sibling_slowdown': fl(max(x['fa_slow'] for x in cells)),
        'idle_exceedances_classified': [{'core': x['core'], 'mode': x['mode'], 'scheme': x['scheme'], 'idle': fl(x['idle']),
                                         'same': fl(x['same']), 'fa_slow': fl(x['fa_slow'])} for x in idle_exc],
        'checks': {'B0': b0, 'B1_mismatches': b1_mismatch, 'B3_same_load': b3, 'B4_homogeneous': b4, 'B5_cross_load': b5},
        'z3': zl,
        'findings': findings,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1))
    print(f'{"PASS" if not fails else "FAIL"}: {verdict} | failed {fails}')
    sys.exit(0 if not fails else 1)


if __name__ == '__main__':
    main()
