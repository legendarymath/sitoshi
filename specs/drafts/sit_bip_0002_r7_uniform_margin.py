#!/usr/bin/env python3
'''SIT-BIP-0002 R7: one BIP342-anchored margin for every per-check PQ charge.

Revision of sit-bip-0002-committed-key-pq-tapleaf (R6.8 -> R7).

Problem
  R6.8 derived its per-check charges, C = ceil(5*4,000,000/(6*H)), from check
  budgets chosen before any classical baseline existed. Turn 102 measured that
  baseline and Turn 106 priced the worst consensus-valid BIP342 block: a 67 WU
  <sig> OP_OVER OP_CHECKSIGVERIFY flood of 59,636 checks. Against that block the
  R6.8 charges leave unequal margins: about 8.5x for SLH-DSA, about 22x for
  Falcon and about 100x for ML-DSA. Honest ML-DSA and Falcon inputs pay the
  surplus as charged weight on every spend.

Rule text
  R7.1  Counting is unchanged from R6.8: each PQ check opcode in the tapleaf is
        charged statically, and an input is charged max(natural weight, sum of
        its charges).
  R7.2  C_A = max(67, ceil(m * 67 * rho_A)). rho_A is the cost of one check of
        algorithm A (native verify plus key-commitment hash) in units of one
        fresh-key BIP340 verification. m = C_SLH / (67 * rho_SLH) with C_SLH held
        at its R6.8 value of 6,721 WU, so every algorithm keeps the margin
        Red-Team accepted for SLH-DSA in Turn 106.
  R7.3  The activation constants are the integers printed by this script. The
        derivation is documentation; nodes do not measure anything.
  R7.4  Lowering a charge after activation loosens consensus and needs a new
        leaf version, so the table must be settled before activation.

Checks
  * Turn 106 reproduction under R6.8 charges (594 / 1,227 / 2,763 checks; 59,636).
  * Z3: no mix of PQ and BIP342 Schnorr checks exceeds the flood; a PQ-only
    block costs at most 1/m of the flood; no block holds more PQ checks than the
    flood holds Schnorr checks, so per-check sighash work stays within today's.
  * Charged weight of honest single-check reference inputs under R6.8 and R7.

Scope: verifier ratios from the Turn 102 native receipt (falls back to its
transcribed values); commitment hash timed with host hashlib. Falcon and
SLH-DSA reference inputs reuse ML-DSA's 238 WU non-signature framing from
Turn 58. No bitcoind patch.
'''
import hashlib
import json
import math
import os
import statistics
import time
from fractions import Fraction
from pathlib import Path

import z3

ALGS = ('ml44', 'falcon_padded', 'sha2_128s')
FLOOD_WU = 67
USABLE_WU = 3_995_672
TURN106_FLOOD_CHECKS = 59_636
TURN106_MAX_CHECKS = {'ml44': 1227, 'falcon_padded': 2763, 'sha2_128s': 594}
R68_CHARGE = {'ml44': 3256, 'falcon_padded': 1446, 'sha2_128s': 6721}
SIG_B = {'ml44': 2420, 'falcon_padded': 666, 'sha2_128s': 7856}
KEY_B = {'ml44': 1312, 'falcon_padded': 897, 'sha2_128s': 32}
ML_REF_INPUT_WU = 2658
FRAMING_WU = ML_REF_INPUT_WU - SIG_B['ml44']
TURN102 = {
    'ml44': (0.43894022563138757, 15906.90625),
    'falcon_padded': (0.9470495328966145, 34325.625),
    'sha2_128s': (11.815325536750338, 428178.7552083333),
}
RECEIPT = 'r68_secp_oqs_native_rounds.json'
EXPECTED_Z3 = {
    'any_mix_slower_than_flood': 'unsat',
    'pq_only_above_flood_over_m': 'unsat',
    'pq_checks_above_flood_checks': 'unsat',
    'pq_only_reaches_vertex_max': 'sat',
}


def find_ratios(obj):
    if isinstance(obj, dict):
        if all(a in obj for a in ALGS):
            try:
                return {a: (float(obj[a]['valid']['median_paired_ratio_to_fresh_schnorr']),
                            float(obj[a]['valid']['median_ns_per_check'])) for a in ALGS}
            except (KeyError, TypeError, ValueError):
                pass
        children = list(obj.values())
    elif isinstance(obj, list):
        children = obj
    else:
        return None
    for child in children:
        found = find_ratios(child)
        if found:
            return found
    return None


def load_ratios():
    root = Path(__file__).resolve().parents[2]
    for path in (root / 'benchmarks' / RECEIPT, Path('/workspace/sitoshi/repo/benchmarks') / RECEIPT):
        if path.is_file():
            try:
                found = find_ratios(json.loads(path.read_text()))
            except (OSError, ValueError):
                found = None
            if found:
                return found, str(path)
    return dict(TURN102), 'transcribed Turn 102 values'


def time_commit_hash_ns(key_bytes, calls=100_000, rounds=5):
    tag = hashlib.sha256(b'SitoshiPQKeyCommit').digest()
    data = tag + tag + os.urandom(key_bytes)
    samples = []
    for _ in range(rounds):
        t0 = time.perf_counter_ns()
        for _ in range(calls):
            hashlib.sha256(data).digest()
        samples.append((time.perf_counter_ns() - t0) / calls)
    return statistics.median(samples)


def zq(fr):
    return z3.RealVal(f'{fr.numerator}/{fr.denominator}')


def z3_queries(charges, rho, m):
    n = {a: z3.Int(f'n_{a}') for a in ALGS}
    s = z3.Int('n_schnorr')
    base = [s >= 0] + [n[a] >= 0 for a in ALGS]
    weight = FLOOD_WU * s + z3.Sum([charges[a] * n[a] for a in ALGS])
    cost = z3.ToReal(s) + z3.Sum([zq(rho[a]) * z3.ToReal(n[a]) for a in ALGS])
    pq_checks = z3.Sum([n[a] for a in ALGS])
    vertex = max(Fraction(USABLE_WU // charges[a]) * rho[a] for a in ALGS)

    def check(*extra):
        solver = z3.Solver()
        solver.set('timeout', 120000)
        solver.add(*base)
        solver.add(weight <= USABLE_WU)
        for e in extra:
            solver.add(e)
        return str(solver.check())

    return {
        'any_mix_slower_than_flood': check(cost > TURN106_FLOOD_CHECKS),
        'pq_only_above_flood_over_m': check(s == 0, cost > zq(Fraction(USABLE_WU) / (FLOOD_WU * m))),
        'pq_checks_above_flood_checks': check(pq_checks > TURN106_FLOOD_CHECKS),
        'pq_only_reaches_vertex_max': check(s == 0, cost >= zq(vertex)),
    }


def block_profile(charges, rho, schnorr_ns):
    out = {}
    for a in ALGS:
        checks = USABLE_WU // charges[a]
        units = checks * rho[a]
        out[a] = {
            'charge_WU': charges[a],
            'max_checks': checks,
            'block_ms': round(float(units) * schnorr_ns / 1e6, 2),
            'share_of_flood': round(float(units / TURN106_FLOOD_CHECKS), 4),
            'margin_vs_flood': round(float(Fraction(charges[a]) / (FLOOD_WU * rho[a])), 2),
        }
    return out


def honest_inputs(r7):
    out = {}
    for a in ALGS:
        natural = FRAMING_WU + SIG_B[a]
        c68 = max(natural, R68_CHARGE[a])
        c7 = max(natural, r7[a])
        out[a] = {
            'natural_WU': natural,
            'r68_charged_WU': c68,
            'r7_charged_WU': c7,
            'saving_WU': c68 - c7,
            'saving_pct': round(100 * (c68 - c7) / c68, 1),
            'inputs_per_block_r68': USABLE_WU // c68,
            'inputs_per_block_r7': USABLE_WU // c7,
            'r7_floor_binds_for_single_check_input': r7[a] > natural,
        }
    return out


def main():
    assert USABLE_WU // FLOOD_WU == TURN106_FLOOD_CHECKS
    for a in ALGS:
        assert USABLE_WU // R68_CHARGE[a] == TURN106_MAX_CHECKS[a], a

    ratios, source = load_ratios()
    implied = [ns / r for r, ns in ratios.values()]
    schnorr_ns = statistics.median(implied)
    hash_ns = {a: time_commit_hash_ns(KEY_B[a]) for a in ALGS}
    rho = {a: Fraction(ratios[a][0] + hash_ns[a] / schnorr_ns).limit_denominator(10**9) for a in ALGS}

    m = Fraction(R68_CHARGE['sha2_128s']) / (FLOOD_WU * rho['sha2_128s'])
    assert m > 1
    r7 = {a: max(FLOOD_WU, math.ceil(m * FLOOD_WU * rho[a])) for a in ALGS}
    assert r7['sha2_128s'] == R68_CHARGE['sha2_128s']
    for a in ALGS:
        assert r7[a] >= FLOOD_WU, a
        assert Fraction(r7[a]) >= m * FLOOD_WU * rho[a], a
        assert r7[a] <= R68_CHARGE[a], a

    z68 = z3_queries(R68_CHARGE, rho, m)
    z7 = z3_queries(r7, rho, m)
    assert z68 == EXPECTED_Z3, z68
    assert z7 == EXPECTED_Z3, z7

    honest = honest_inputs(r7)
    assert honest['ml44']['natural_WU'] == ML_REF_INPUT_WU
    assert all(h['r7_charged_WU'] <= h['r68_charged_WU'] for h in honest.values())

    report = {
        'proposal': 'sit-bip-0002-committed-key-pq-tapleaf',
        'revision': 'R7',
        'ratio_source': source,
        'schnorr_ns_implied': round(schnorr_ns, 1),
        'schnorr_implied_spread_pct': round(100 * (max(implied) - min(implied)) / schnorr_ns, 4),
        'commit_hash_ns_host_hashlib': {a: round(hash_ns[a], 1) for a in ALGS},
        'rho_schnorr_units': {a: round(float(rho[a]), 4) for a in ALGS},
        'uniform_margin_m': round(float(m), 3),
        'charges_WU': {'r68': R68_CHARGE, 'r7': r7},
        'blocks_r68': block_profile(R68_CHARGE, rho, schnorr_ns),
        'blocks_r7': block_profile(r7, rho, schnorr_ns),
        'flood': {'wu_per_check': FLOOD_WU, 'checks': TURN106_FLOOD_CHECKS,
                  'block_ms': round(TURN106_FLOOD_CHECKS * schnorr_ns / 1e6, 1)},
        'honest_single_check_inputs': honest,
        'z3': {'r68': z68, 'r7': z7, 'z3_version': z3.get_version_string()},
        'turn106_reproduced': True,
        'tradeoff': 'R7 raises worst-case ML-DSA-only and Falcon-only block CPU to ~1/m of the BIP342 flood (the SLH level) in exchange for removing the floor from honest single-check inputs.',
        'scope': 'Verifier ratios from Turn 102 native receipt; commit hash timed with host hashlib (Python overhead included). Falcon/SLH framing reuses Turn 58 ML-DSA 238 WU. No bitcoind patch.',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0002 R7: Turn 106 reproduced, uniform margin m=%.3f, R7 charges %s, Z3 bounds hold for R6.8 and R7' % (float(m), r7))


if __name__ == '__main__':
    main()
