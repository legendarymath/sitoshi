#!/usr/bin/env python3
'''Red-Team SR1-F39: SIT-BIP-0501 R9.4 mixed-field (GF(2) HMAC + F_p curve) width floor.

SR1-F38 (Turn 1718) showed that the private secp256k1 step cannot fit a binary VOLE
witness, and asked for the curve step to be proved in F_p (where it is native), joined to
the GF(2) HMAC section by a bit-decomposition bridge. This audit prices that route under
the same wire and CPU model and reuses the F38 code unchanged.

Model (generous to the design):
  * One F_p witness element costs ceil(log2 p) = 256 bits in every VOLE correction, the same
    as 256 GF(2) witness bits. F_p has no subfield, so a committed bit is a full element.
  * Bridge: the 256 secret scalar bits produced by the GF(2) HMAC section must be present
    in F_p as booleans, which costs 256 elements. Cross-field consistency proof: 0 bytes (generous).
  * Curve step: fixed-base windowed scalar multiplication. Window lookups are checked as
    degree-w QuickSilver constraints, so no monomials are committed; each addition commits
    lambda, x3 and y3 (3 elements). Doubling and range checks are free (generous).
  * F_p column CPU priced like GF(2) bits (generous); the wire cap is the binding limit anyway.
'''
import json
import os
import sys
import time

import z3

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sit_bip_0501_r91_f38_private_parent_binary_vole_ec_width_audit as f38  # noqa: E402

T0 = time.time()
LOGP = 256          # bits per secp256k1 F_p element on the wire
NBITS = 256         # scalar bits to bridge
TERM_BUDGET = 1 << 20  # verifier multilinear terms allowed for window lookups (sanity cap)


def windows(w):
    return -(-NBITS // w)


def fp_elements(w):
    # bridge bits + 3 committed elements per addition (first window is a free table read)
    return NBITS + 3 * (windows(w) - 1)


def lookup_terms(w):
    # x and y selectors: 2 multilinear polynomials of 2^w terms per window
    return 2 * (1 << w) * windows(w)


def main():
    best, rows = f38.frontier(f38.P_T1710)
    lmax = rows[best][2]
    assert (best, lmax) == (14, 228093), 'must reproduce F38 frontier'
    hmac = f38.R9_WITNESS

    bridge_bits = NBITS * LOGP
    floor_bits = hmac + bridge_bits
    assert bridge_bits == 65536 and floor_bits == 269686

    table = {w: fp_elements(w) * LOGP for w in range(1, 33)}
    feasible_w = [w for w in table if lookup_terms(w) <= TERM_BUDGET]
    w_star = min(feasible_w, key=lambda w: table[w])
    w8_total = hmac + table[8]
    wstar_total = hmac + table[w_star]
    assert all(hmac + table[w] >= floor_bits for w in table)

    # Z3: no tree count admits even the bridge-only floor
    unsat = [t for t in range(1, f38.K + 1)
             if f38.z3_check(t, floor_bits, f38.P_T1710) == z3.unsat]
    assert len(unsat) == f38.K, 'some tau admits the mixed-field floor'
    assert f38.z3_check(14, hmac, f38.P_T1710) == z3.sat, 'control must be satisfiable'

    # robustness: re-timed honest block (T1712) and K=128 challenge bits shrink l_max further
    b12, r12 = f38.frontier(f38.P_T1712)
    b128, r128 = f38.frontier(f38.P_T1710, 128)
    assert floor_bits > max(r12[b12][2], r128[b128][2])

    # symbolic Z3 lemma: for any HMAC width h and bridge b in elements, fitting needs
    # h + 256*b <= lmax; with b >= 256 this forces h <= lmax - 65536.
    h, b = z3.Ints('h b')
    s = z3.Solver()
    s.add(b >= NBITS, h + LOGP * b <= lmax, h > lmax - bridge_bits)
    lemma = s.check()
    assert lemma == z3.unsat

    hmac_cap_floor = lmax - bridge_bits
    hmac_cap_w8 = lmax - table[8]
    shrink_floor = round(100 * (1 - hmac_cap_floor / hmac), 1)
    shrink_w8 = round(100 * (1 - hmac_cap_w8 / hmac), 1)
    bridge_cap_elems = (lmax - hmac) // LOGP

    out = {
        'audit': 'SIT-BIP-0501 R9.4 mixed-field bridge width floor (SR1-F39)',
        'inputs': {'l_max_bits': lmax, 'tau': best, 'hmac_section_bits_r9': hmac,
                   'bits_per_fp_element': LOGP, 'scalar_bits': NBITS},
        'bridge_bits': bridge_bits,
        'private_parent_floor_bits': floor_bits,
        'ratio_floor_over_lmax': round(floor_bits / lmax, 3),
        'w8': {'fp_elements': fp_elements(8), 'total_bits': w8_total,
               'ratio': round(w8_total / lmax, 3), 'lookup_terms': lookup_terms(8)},
        'best_w_under_term_budget': {'w': w_star, 'fp_elements': fp_elements(w_star),
                                     'total_bits': wstar_total,
                                     'ratio': round(wstar_total / lmax, 3),
                                     'lookup_terms': lookup_terms(w_star)},
        'z3_unsat_taus': len(unsat),
        'z3_control_tau14_r9_public': 'sat',
        'z3_bridge_lemma': str(lemma),
        'robustness': {'P_T1712_lmax': r12[b12][2], 'K128_lmax': r128[b128][2]},
        'fix_targets': {'hmac_cap_bits_floor': hmac_cap_floor, 'hmac_shrink_pct_floor': shrink_floor,
                        'hmac_cap_bits_w8': hmac_cap_w8, 'hmac_shrink_pct_w8': shrink_w8,
                        'bridge_cap_fp_elements_at_r9_hmac': bridge_cap_elems},
        'findings': [
            f'SR1-F39 CONFIRMED: a bit-wise GF(2)->F_p bridge costs {NBITS} F_p elements = {bridge_bits} witness bits per private scalar, independent of window size.',
            f'Even with free point additions, the private-parent statement needs >= {floor_bits} bits = {round(floor_bits / lmax, 3)}x l_max {lmax} (tau={best}); Z3 {len(unsat)}/{f38.K} tree counts unsat.',
            f'A realistic w=8 high-degree window ladder ({fp_elements(8)} elements) reaches {w8_total} bits ({round(w8_total / lmax, 3)}x); the best window under a 2^20-term verifier cap (w={w_star}) reaches {wstar_total} bits.',
            f'With R9\'s HMAC section unchanged, the whole bridge plus curve step must fit in {bridge_cap_elems} F_p elements (< {NBITS} needed for the bits alone).',
            f'Fix R9.5 demand (either suffices for the width gate): (a) shrink the GF(2) HMAC section to <= {hmac_cap_floor} bits ({shrink_floor}% cut; <= {hmac_cap_w8} bits with a w=8 ladder), or (b) a packed conversion whose F_p cost is < {bridge_cap_elems} elements per scalar, with a stated soundness reduction; then price the joint verifier under the F36 full upper-bound debit. Keep F31-F38.'
        ],
        'remaining_v09_blockers': [],
        'vote': 'WORKING',
        'scope': 'Width model only (VOLEitH wire formula from F38, imported unchanged). Generous: zero-cost cross-field consistency, free doubling/range checks, F_p columns priced like GF(2) bits. Packed (sub-256-element) conversions and non-VOLE proof systems are not covered and are the demanded routes. v0.9 unaffected.',
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print(f'PASS: F39 floor {floor_bits} bits ({round(floor_bits / lmax, 3)}x l_max {lmax}); w8 {w8_total}; z3 {len(unsat)}/{f38.K} unsat; HMAC must shrink {shrink_floor}%')


if __name__ == '__main__':
    main()
