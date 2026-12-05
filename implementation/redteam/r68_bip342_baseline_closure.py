#!/usr/bin/env python3
'''Red-Team audit (Turn 105): price SIT-BIP-0002 R6.8 PQ checks against the
worst BIP342 Schnorr block, using the Turn 102 native timing receipt.

Classical attacker: one tapscript keeps the x-only key on the stack and, per
check, runs <64-byte sig> OP_OVER OP_CHECKSIGVERIFY = 67 script bytes. Every
signature is distinct and valid for the input sighash (Schnorr nonces vary).
BIP342's 50-unit per-check budget is not binding at 67 bytes per check.
PQ attacker: fills the block with R6.8 charged checks (3,256 / 1,446 / 6,721 WU).
Times are expressed in units of one fresh-key Schnorr verification, so the
bound depends on measured ratios, not on host clock speed.
Scope: signature verification plus the SHA-256 commitment of key+sig bytes.
No bitcoind patch. Sighash computation is excluded for both sides.
'''
import hashlib
import json
import os
import time
from fractions import Fraction

import z3

BLOCK_WU = 4_000_000
RESERVED_WU = 4_000          # Core block assembly reserve: header + coinbase
TX_OVERHEAD_WU = 328         # one giant tx: version, locktime, counts, 1 in, 1 out
USABLE_WU = BLOCK_WU - RESERVED_WU - TX_OVERHEAD_WU
UNIQUE_SIG_WU = 67
BUDGET_WU = 50
CHARGE = {'ml44': 3256, 'falcon_padded': 1446, 'sha2_128s': 6721}
HASHED_BYTES = {'ml44': 1312 + 2420, 'falcon_padded': 897 + 666, 'sha2_128s': 32 + 7856}
# Turn 102 receipt: (median ns per check, median paired ratio to fresh Schnorr)
TURN102 = {
    'ml44': {'valid': (15906.90625, 0.43894022563138757),
             'changed': (15746.723958333334, 0.43556674734032264)},
    'falcon_padded': {'valid': (34325.625, 0.9470495328966145),
                      'changed': (34210.661458333336, 0.9469337007553732)},
    'sha2_128s': {'valid': (428178.7552083333, 11.815325536750338),
                  'changed': (424491.0885416667, 11.747565377565902)},
}
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def find_receipt_ratios():
    path = os.path.join(ROOT, 'benchmarks', 'r68_secp_oqs_native_rounds.json')
    if not os.path.exists(path):
        return path, None
    try:
        with open(path) as fh:
            data = json.load(fh)
    except (OSError, ValueError):
        return path, None
    found = {}
    stack = [data]
    while stack:
        node = stack.pop()
        if isinstance(node, dict):
            for k, v in node.items():
                if k in CHARGE and isinstance(v, dict):
                    for case in ('valid', 'changed'):
                        c = v.get(case)
                        if isinstance(c, dict) and 'median_paired_ratio_to_fresh_schnorr' in c:
                            found.setdefault(k, []).append(float(c['median_paired_ratio_to_fresh_schnorr']))
                stack.append(v)
        elif isinstance(node, list):
            stack.extend(node)
    return path, (found or None)


def hash_overhead_ns(n_bytes):
    buf = os.urandom(n_bytes)
    best = None
    for _ in range(5):
        t0 = time.perf_counter_ns()
        for _ in range(2000):
            hashlib.sha256(buf).digest()
        dt = (time.perf_counter_ns() - t0) / 2000
        best = dt if best is None else min(best, dt)
    return best


def q(x):
    fr = Fraction(x)
    return z3.Q(fr.numerator, fr.denominator)


def main():
    implied = sorted(TURN102[a]['valid'][0] / TURN102[a]['valid'][1] for a in CHARGE)
    spread = (implied[-1] - implied[0]) / implied[1]
    assert spread < 0.01, ('implied Schnorr timings disagree', implied)
    schnorr_ns = implied[1]

    receipt_path, receipt = find_receipt_ratios()
    ratio, hash_ratio = {}, {}
    for a in CHARGE:
        cands = [TURN102[a]['valid'][1], TURN102[a]['changed'][1]]
        if receipt and a in receipt:
            cands += receipt[a]
        hash_ratio[a] = hash_overhead_ns(HASHED_BYTES[a]) / schnorr_ns
        ratio[a] = max(cands) + hash_ratio[a]

    n_unique = USABLE_WU // UNIQUE_SIG_WU
    n_budget = (USABLE_WU + BUDGET_WU) // BUDGET_WU
    per_alg = {}
    for a, c in CHARGE.items():
        n = USABLE_WU // c
        per_alg[a] = {
            'charge_WU': c,
            'max_checks': n,
            'sig_ratio_to_schnorr': round(max(TURN102[a]['valid'][1], TURN102[a]['changed'][1]), 4),
            'commit_hash_ratio': round(hash_ratio[a], 4),
            'block_ms': round(n * ratio[a] * schnorr_ns / 1e6, 2),
            'share_of_unique_sig_flood': round(n * ratio[a] / n_unique, 4),
            'parity_ratio_needed': round(c / UNIQUE_SIG_WU, 2),
        }

    rm, rf, rh = ratio['ml44'], ratio['falcon_padded'], ratio['sha2_128s']
    best, arg = 0.0, None
    for h in range(USABLE_WU // CHARGE['sha2_128s'] + 1):
        rem_h = USABLE_WU - h * CHARGE['sha2_128s']
        for f in range(rem_h // CHARGE['falcon_padded'] + 1):
            rem = rem_h - f * CHARGE['falcon_padded']
            m = rem // CHARGE['ml44']
            t = h * rh + f * rf + m * rm
            if t > best:
                best, arg = t, (m, f, h)

    s, m, f, h = z3.Ints('s m f h')
    t = s + q(rm) * m + q(rf) * f + q(rh) * h
    base = [s >= 0, m >= 0, f >= 0, h >= 0,
            UNIQUE_SIG_WU * s + CHARGE['ml44'] * m + CHARGE['falcon_padded'] * f
            + CHARGE['sha2_128s'] * h <= USABLE_WU]

    def check(*extra):
        sol = z3.Solver()
        sol.add(*base)
        sol.add(*extra)
        return str(sol.check())

    queries = {
        'any_mix_slower_than_unique_sig_flood': check(t > n_unique),
        'pq_only_above_13pct_of_flood': check(s == 0, t > q(0.13) * n_unique),
        'pq_only_above_bruteforce_max': check(s == 0, t > q(best + 1e-3)),
        'pq_only_reaches_bruteforce_max': check(s == 0, t >= q(best - 1e-3)),
    }
    expect = {
        'any_mix_slower_than_unique_sig_flood': 'unsat',
        'pq_only_above_13pct_of_flood': 'unsat',
        'pq_only_above_bruteforce_max': 'unsat',
        'pq_only_reaches_bruteforce_max': 'sat',
    }
    assert queries == expect, queries
    assert best / n_unique < 0.13, best / n_unique
    assert per_alg['sha2_128s']['parity_ratio_needed'] > 5 * ratio['sha2_128s']

    out = {
        'proposal': 'sit-bip-0002-committed-key-pq-tapleaf',
        'fresh_schnorr_ns_implied': round(schnorr_ns, 1),
        'implied_spread': round(spread, 6),
        'receipt_json': receipt_path if receipt else 'absent; Turn 102 constants used',
        'usable_WU': USABLE_WU,
        'classical': {
            'unique_sig_checks': n_unique,
            'unique_sig_block_s': round(n_unique * schnorr_ns / 1e9, 3),
            'budget_bound_checks_reference': n_budget,
            'budget_bound_block_s_reference': round(n_budget * schnorr_ns / 1e9, 3),
        },
        'pq_per_algorithm': per_alg,
        'pq_only_worst_mix': {
            'ml44_falcon_slh': arg,
            'schnorr_units': round(best, 2),
            'block_ms': round(best * schnorr_ns / 1e6, 2),
            'share_of_unique_sig_flood': round(best / n_unique, 4),
            'share_of_budget_bound_flood': round(best / n_budget, 4),
        },
        'z3': {'queries': queries, 'z3_version': z3.get_version_string()},
        'scope': 'Ratios from Turn 102 native libsecp256k1/liboqs loop; commit hash timed with host hashlib (conservative). Sighash excluded on both sides. No bitcoind patch.',
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS R6.8 vs BIP342: no charged-weight mix exceeds the 67-WU Schnorr flood; PQ-only worst block < 13% of it (brute force + Z3)')


if __name__ == '__main__':
    main()
