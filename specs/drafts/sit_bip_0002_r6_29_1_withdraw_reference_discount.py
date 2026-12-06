#!/usr/bin/env python3
'''SIT-BIP-0002 R6.29.1: withdraw the R6.29 ML-DSA-44 key-reference discount.

R6.29 (Turn 1567) proposed charging an ML-DSA-44 key-reference check 2,658 WU
instead of the R6.5 floor of 3,256 WU. Red-Team (Turn 1575) showed that a node
verifying through liboqs's public OQS_SIG_verify would then do 1.224x the block
cap, because that call expands the public key on every check. No measured
implementation has since produced a reference check cheap enough to justify
the discount, so R6.29.1 withdraws it. It also states the pricing rule that
prevents a repeat: consensus charges are set against the public verify API.

Consensus delta versus the frozen R6.28.4 rows: 0 bytes, 0 WU.
This file replays published numbers only; it runs no new timing.
'''
import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
R629_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_29_mldsa_reference_expansion_charge.py'
R629_SHA_PINNED = '139c27f01c2b5e0efb4089f6c4341a35beb0ccbf08b9e0d8fd71ab575bad83b9'

BLOCK_WU = 4_000_000
C_STOCK = 3256         # R6.5 ML-DSA-44 floor (unchanged)
C_R629 = 2658          # withdrawn R6.29 reference charge
REF_WEIGHT_WU = 2658   # Turn 58 serialized reference input weight (unchanged)

# Published evidence. Units: cost of one reference check, in stock liboqs verifies.
EVIDENCE = {
    'stock_public_api': {'turn': 1575, 'r_lo': Fraction(1), 'admissible': True,
                         'note': 'OQS_SIG_verify re-expands the key on every call'},
    'independent_full_reuse': {'turn': 1582, 'r_lo': Fraction('2.10662447'), 'admissible': True,
                               'note': 'full_ref_over_stock_liboqs range [2.10662447, 2.11198862]'},
}
T1582_INTERNAL = {
    'matrix_ref_over_scalar_fresh': [0.617832464, 0.621385654],
    'full_ref_over_scalar_fresh': [0.456670269, 0.457662057],
    'full_transaction_over_stock_liboqs': [2.40711921, 2.4113961],
}
T1583 = {'turn': 1583, 'share_conservative': 1.7917, 'share_median': 1.7982,
         'keccak_provider_shake128': 'openssl', 'keccak_provider_shake256': 'openssl', 'x4': False}
T1575_NEED_SKIP = 0.18318

RULE_TEXT = (
    'R6.29.1. (a) An ML-DSA-44 key-reference check is charged the R6.5 floor, 3,256 WU, '
    'the same as a check that discloses its key. R6.29 is withdrawn; its reference input still '
    'weighs 2,658 WU as in R6.8. '
    '(b) Pricing rule: a per-check charge C for algorithm A is admissible only if floor(4,000,000 / C) '
    'checks, each verified through the public verify API of a reference library (liboqs OQS_SIG_verify '
    'for ML-DSA-44) with no state carried between checks, stay within the R6.5 cap. Caching inside one '
    'implementation may lower that node\'s CPU time but never the consensus charge. '
    '(c) Any future discount needs a new row id and must show, on x86-64 and ARM64, a reference path '
    'timed with the same Keccak provider as the stock verify it is compared against.'
)


def log(msg):
    print(f'[r6.29.1 {time.time() - T0:5.2f}s] {msg}', file=sys.stderr)


def require(cond, msg):
    if not cond:
        raise SystemExit(f'FAIL: {msg}')


def within_cap(n_checks, r=Fraction(1)):
    # n checks each costing r stock verifies stay within the R6.5 cap of BLOCK_WU / C_STOCK stock verifies
    return n_checks * r * C_STOCK <= BLOCK_WU


def z3_floor_violation(charge):
    # Stock-API model (r = 1). Is the largest block of checks at `charge` over the cap?
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 0, n * charge <= BLOCK_WU, (n + 1) * charge > BLOCK_WU)
    s.add(n * C_STOCK > BLOCK_WU)
    return str(s.check())


def z3_discount_violation(charge, r_lo):
    # Each reference costs r >= r_lo stock verifies. Can a full block at `charge` exceed the cap?
    n_max = BLOCK_WU // charge
    r = z3.Real('r')
    s = z3.Solver()
    s.add(r >= z3.RealVal(str(r_lo)))
    s.add(z3.RealVal(n_max) * r * C_STOCK > BLOCK_WU)
    return str(s.check())


def main():
    report = {'rule': 'SIT-BIP-0002 R6.29.1', 'rule_text': RULE_TEXT}

    # 0. Pin the withdrawn text to the hash Red-Team audited (Turns 1575 and 1583).
    if R629_PATH.exists():
        sha = hashlib.sha256(R629_PATH.read_bytes()).hexdigest()
        report['r629_draft_sha256'] = sha
        report['r629_sha_matches_redteam_pin'] = sha == R629_SHA_PINNED
    else:
        report['r629_draft_sha256'] = None
        report['r629_sha_matches_redteam_pin'] = False
    log(f"R6.29 draft pin match: {report['r629_sha_matches_redteam_pin']}")

    # 1. Exact excess of R6.29 for a stock-API node.
    n_r629 = BLOCK_WU // C_R629
    excess = Fraction(n_r629 * C_STOCK, BLOCK_WU)
    r_break_even = Fraction(BLOCK_WU, n_r629 * C_STOCK)
    need_skip = 1 - r_break_even
    require(n_r629 == 1504, 'R6.29 block holds 1,504 reference checks')
    require(abs(float(excess) - 1.224256) < 1e-6, 'R6.29 excess matches Red-Team 1.224256x')
    require(abs(float(need_skip) - T1575_NEED_SKIP) < 1e-4, 'needed skip share matches Turn 1575')
    report['r629'] = {'refs_per_block': n_r629, 'excess_over_cap': round(float(excess), 6),
                      'break_even_cost_in_stock_verifies': round(float(r_break_even), 6),
                      'needed_skip_share': round(float(need_skip), 6)}
    log(f'R6.29: {n_r629} refs, {float(excess):.6f}x cap, break-even r {float(r_break_even):.6f}')

    # 2. Smallest charge that stays within the cap through the stock API (exact integer scan).
    min_safe = next(c for c in range(1, C_STOCK + 1) if within_cap(BLOCK_WU // c))
    require(min_safe == 3255, 'smallest charge within the stock-API cap is 3,255 WU')
    require(within_cap(BLOCK_WU // C_STOCK), 'R6.5 floor 3,256 WU stays within cap')
    report['stock_api_min_safe_charge_WU'] = min_safe
    report['retained_charge_WU'] = C_STOCK
    report['retained_margin_WU'] = C_STOCK - min_safe

    z_floor = {str(c): z3_floor_violation(c) for c in (C_R629, 3254, 3255, C_STOCK)}
    require(z_floor == {'2658': 'sat', '3254': 'sat', '3255': 'unsat', '3256': 'unsat'},
            f'z3 floor lemmas unexpected: {z_floor}')
    report['z3_stock_api_over_cap'] = z_floor
    log(f'z3 floor lemmas: {z_floor}')

    # 3. Is the discount realized by any admissible measured implementation?
    realized = {}
    for name, ev in EVIDENCE.items():
        verdict = z3_discount_violation(C_R629, ev['r_lo'])
        realized[name] = {'turn': ev['turn'], 'r_lower_bound': float(ev['r_lo']),
                          'over_cap_at_2658': verdict, 'note': ev['note']}
        require(verdict == 'sat', f'{name} unexpectedly supports the 2,658 WU discount')
    report['discount_realization'] = realized

    # Turn 1583 timed the skippable step with OpenSSL Keccak and the whole verify with liboqs Keccak.
    # A skippable share above 1 cannot happen when both are timed with the same provider.
    t1583_admissible = (T1583['share_conservative'] <= 1.0
                        and T1583['keccak_provider_shake128'] == 'liboqs'
                        and T1583['keccak_provider_shake256'] == 'liboqs')
    require(not t1583_admissible, 'Turn 1583 share treated as inadmissible (mixed Keccak providers)')
    report['turn_1583_share'] = {'value': T1583['share_conservative'], 'admissible': False,
                                 'reason': 'share > 1 and Keccak from OpenSSL EVP, not liboqs; R629-F2 scope blocker'}
    report['turn_1582_internal_ratios'] = T1582_INTERNAL
    implied_scalar_over_stock = 2.10662447 / 0.457662057
    report['turn_1582_scalar_fresh_over_stock_lower'] = round(implied_scalar_over_stock, 3)
    log(f'Turn 1582 scalar verifier is about {implied_scalar_over_stock:.2f}x slower than stock; reuse never beats stock')

    # 4. Wire and weight: unchanged from R6.8 / frozen R6.28.4 rows.
    report['wire'] = {'consensus_bytes_changed': 0, 'charged_WU_changed_vs_frozen_rows': 0,
                      'reference_input_weight_WU': REF_WEIGHT_WU, 'reference_charge_WU': C_STOCK,
                      'reference_overcharge_WU': C_STOCK - REF_WEIGHT_WU}
    report['closes'] = ['R6.29 veto (Turn 1575): discount withdrawn, R-H1..R-H5 no longer apply',
                        'R629-F2 timing (Turn 1583): no longer gates any consensus row']
    report['still_open'] = ['Annex P relay elision veto: R-P6 witness re-check and R-P7 reference-cycle rejection',
                            'AP-F1/AP-F2 mempool key-cache probing']
    report['z3'] = z3.get_version_string()
    report['status'] = 'PASS'
    report['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(report, indent=1))
    print(f'PASS: R6.29 {float(excess):.6f}x cap at 2658 WU; min stock-safe {min_safe} WU; '
          f'retain {C_STOCK} WU; best measured reuse {float(EVIDENCE["independent_full_reuse"]["r_lo"]):.3f}x stock')


if __name__ == '__main__':
    main()
