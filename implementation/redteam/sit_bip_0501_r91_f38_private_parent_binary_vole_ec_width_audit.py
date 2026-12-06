#!/usr/bin/env python3
'''Red-Team SR1-F38: SIT-BIP-0501 R9.1 private-parent witness vs. binary VOLE width limit.

R9.1 (Turn 1710) admits SR-1H only for a private-parent statement whose witness fits
l_max(tau) bits. VOLE-in-the-head over GF(2) commits one witness bit per AND gate, so the
secp256k1 fixed-base scalar multiplication that links private HMAC output bits to an
on-chain key must be paid in AND gates. This audit computes the widest admissible witness
from published measurements (Turns 1700/1707/1710/1712) and compares it with a generous
AND-gate count for one fixed-base multiplication.
'''
import json
import time
from fractions import Fraction as Fr

import z3

T0 = time.time()
K = 120
TWO_LAMBDA = 256
CAP = 399580
P_T1710 = Fr(23288, 100)
P_T1712 = Fr(20977, 100)
T16_EXPANDED = 77986064
T16_MS = Fr(13258, 1000)
R9_WITNESS = 204150
ARCH_LMAX_T14 = 227210


def depths(tau, k):
    q, r = divmod(k, tau)
    return [q + 1] * r + [q] * (tau - r)


def expanded_leaves(tau, k=K):
    return sum(1 << d for d in depths(tau, k)) - tau


def floor(x):
    return x.numerator // x.denominator


# Measured native leaf-expansion throughput (bytes per ms), Turn 1700 kernel, Turn 1712 row.
THR = Fr(T16_EXPANDED) / T16_MS


def allowance_ms(p_ms, weight=CAP):
    return Fr(12, 10) * p_ms * weight / 4000000


def l_limits(tau, p_ms, k=K):
    budget = floor(allowance_ms(p_ms) * THR)
    l_cpu = 8 * (budget // expanded_leaves(tau, k))
    l_wire = max((8 * CAP - (tau - 1) * TWO_LAMBDA) // tau, 0)
    return l_cpu, l_wire, min(l_cpu, l_wire), budget


def frontier(p_ms, k=K):
    rows = {t: l_limits(t, p_ms, k) for t in range(1, k + 1)}
    best = max(rows, key=lambda t: rows[t][2])
    return best, rows


def ec_ands(w, mult_ands=3 ** 8, mults_per_add=3, nbits=256):
    # Fixed-base windowed scalar mult; first window is a table read, constant-table
    # lookup via a w-to-2^w decoder (2^w - w - 1 ANDs, outputs by free XOR).
    windows = -(-nbits // w)
    lookup = max((1 << w) - w - 1, 0)
    return (windows - 1) * mults_per_add * mult_ands + windows * lookup


def z3_check(tau, lower, p_ms, k=K):
    budget = l_limits(tau, p_ms, k)[3]
    l, r = z3.Int('l'), z3.Int('r')
    s = z3.Solver()
    s.add(l >= lower, 8 * r >= l, r >= 0,
          tau * l + (tau - 1) * TWO_LAMBDA <= 8 * CAP,
          expanded_leaves(tau, k) * r <= budget)
    return s.check()


def main():
    assert expanded_leaves(16) == 3056, 'Turn 1700 leaf count'
    assert expanded_leaves(13) == 8179 and expanded_leaves(11) == 21493, 'Turn 1703 leaf counts'
    assert 3056 * ((R9_WITNESS + 7) // 8) == T16_EXPANDED, 'Turn 1700 expanded bytes'
    best, rows = frontier(P_T1710)
    lmax = rows[best][2]
    assert rows[14][2] >= ARCH_LMAX_T14, 'model must be at least as generous as R9.1'
    ec = {w: ec_ands(w) for w in range(1, 257)}
    w_best = min(ec, key=ec.get)
    ec_min = ec[w_best]
    private_min = R9_WITNESS + ec_min
    unsat = [t for t in range(1, K + 1) if z3_check(t, ec_min, P_T1710) == z3.unsat]
    assert len(unsat) == K, 'some tau admits the EC step'
    assert z3_check(14, R9_WITNESS, P_T1710) == z3.sat, 'control must be satisfiable'
    best12, rows12 = frontier(P_T1712)
    best128, rows128 = frontier(P_T1710, 128)
    assert ec_min > max(rows12[best12][2], rows128[best128][2])
    hash_room = lmax - R9_WITNESS
    ratio = round(private_min / lmax, 3)
    ratio_ec = round(ec_min / lmax, 3)
    shrink = round(ec_min / hash_room, 1)
    bip86 = R9_WITNESS + 3 * ec_min
    out = {
        'audit': 'SIT-BIP-0501 R9.1 private-parent width vs binary VOLE (SR1-F38)',
        'inputs': {'K': K, 'cap_bytes': CAP, 'P_ms': float(P_T1710),
                   'leaf_expansion_bytes_per_ms': round(float(THR)),
                   'r9_public_witness_bits': R9_WITNESS},
        'widest_admissible': {'tau': best, 'l_cpu_bits': rows[best][0],
                              'l_wire_bits': rows[best][1], 'l_max_bits': lmax,
                              'r91_printed_l_max_tau14': ARCH_LMAX_T14},
        'ec_fixed_base': {'window_bits': w_best, 'and_gates': ec_min,
                          'mult_ands_assumed': 3 ** 8, 'window4_and_gates': ec[4]},
        'private_parent_min_bits': private_min,
        'ratio_private_over_lmax': ratio,
        'ratio_ec_only_over_lmax': ratio_ec,
        'ec_room_after_hash_bits': hash_room,
        'ec_shrink_needed': shrink,
        'bip86_three_mult_bits': bip86,
        'z3_unsat_taus': len(unsat),
        'z3_control_tau14_r9_public': 'sat',
        'robustness': {'P_T1712_lmax': rows12[best12][2], 'P_T1712_tau': best12,
                       'K128_lmax': rows128[best128][2], 'K128_tau': best128},
        'findings': [
            f'SR1-F38 CONFIRMED: across all {K} tree counts the widest witness meeting both the {CAP}-byte cap and the R9.1 debit cap is {lmax} bits (tau={best}), counting leaf expansion only.',
            f'One private fixed-base secp256k1 multiplication costs >= {ec_min} AND gates (committed witness bits) at window w={w_best}, granting only 6561 ANDs per 256-bit modular product (carry-free Karatsuba undercount) and 3 products per affine addition.',
            f'Private-parent statement >= {private_min} bits = {ratio}x l_max (EC step alone {ratio_ec}x). After the R9 hash part only {hash_room} bits remain, so the curve step must shrink {shrink}x. Z3: {len(unsat)}/{K} tree counts unsat; control l={R9_WITNESS} sat at tau=14.',
            f'BIP-86 coins also need P_i and Q = P_i + t*G in circuit: >= {bip86} bits including the account point.',
            'Fix R9.4 demand: (1) prove the curve step in a field where it is native (F_p VOLE or prime-field FRI section) joined to the GF(2) HMAC section by a committed bit-decomposition bridge with measured wire bytes and verify ms; (2) price the joint verifier with the F36 full upper-bound debit; (3) keep F31-F37 rules.'
        ],
        'remaining_v09_blockers': [],
        'vote': 'WORKING',
        'scope': 'Binary VOLEitH (FAEST-style) width model from published measurements; QuickSilver, GGM rebuild and parsing excluded (favours R9.1). AND counts are best-known-construction undercounts, not proven circuit lower bounds. Mixed-field designs are not covered and are the demanded route. v0.9 unaffected.',
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print(f'PASS: F38 l_max {lmax} bits (tau={best}); EC >= {ec_min}; private >= {private_min} ({ratio}x); z3 {len(unsat)}/{K} unsat')


if __name__ == '__main__':
    main()
