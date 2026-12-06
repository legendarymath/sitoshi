#!/usr/bin/env python3
# SIT-BIP-0501 R9.8: degree-4 carry-column constraints and a complete per-proof CPU budget for SR-1H.
# This freezes the R9 width/degree line (Directive 9).
#
# R9.7 (Turn 1743) fused each multi-operand SHA-512 addition into one column check per bit position,
# committing ceil(log2 k) carry bits. Its Lucas column polynomials reach degree 8.
# R9.8 keeps the R9.7 witness, statement, wire format and R9.6 forgery bound. It changes only the polynomial:
#   R9.8-1  For a column with k weight-1 inputs x, carry-in bits c_in and committed output bits b_0..b_m
#           (b_0 = sum bit, b_1..b_m = carry-out), the verifier checks b_j + g_j(x, c_in, b_0..b_{j-1}) = 0,
#           where g_j is a fixed GF(2) polynomial with deg g_j <= 4 that equals bit j of the column sum
#           on every reachable input. The constraints are sound by induction on j.
#   R9.8-2  QuickSilver masks: (d_max - 1) * 256 bits with d_max = 4. This is never more than R9.7.
#   R9.8-3  Admission: GGM expansion + AND gate checks + carry-column checks + seed-opening verification
#           <= 1.2 * P * tx_wu / 4,000,000 per proof (R9.1 debit). Opening verification is the only
#           unmeasured term (F36, bounty T-SR1-OPEN15).
#
# This script (1) finds the minimum-degree g_j for every arity k = 2..8 by exact GF(2) linear algebra
# over all reachable column inputs; (2) proves exhaustively that each arity's full constraint set
# accepts exactly the true sum and carry bits; (3) charges the complete per-proof CPU at tau = 15
# against Turn 1742's allowance and proves the bound with Z3.
import json
import time
from fractions import Fraction as Q
from itertools import combinations

import z3

T0 = time.time()

# Cited measurements; none are re-measured here.
P_MS = Q('209.77')                        # Turn 1742: P used for the F38/F42 frontier
TX_WU, BLOCK_WU = 399580, 4000000         # R9.1 recovery transaction weight
ALLOW_MS = Q(6, 5) * P_MS * Q(TX_WU, BLOCK_WU)
F42_LEFT_MS = Q('0.9665')                 # Turn 1742: opening budget left for publish-H_in at tau 15
F42_BITS, F42_ANDS = 209340, 208828       # Turn 1742: publish-H_in width and AND count
GATE_NS = Q('7.75') * 10**6 / 226242      # Turn 1734: 7.75 ms for 226,242 AND checks
EXP_NS = ((ALLOW_MS - F42_LEFT_MS) * 10**6 - F42_ANDS * GATE_NS) / F42_BITS  # tau-15 expansion, ns per bit
R97_WIDTH, R97_MASK, R97_CARRY = 195590, 1792, 152838   # Turn 1743, H_in private
BORROW_NS = Q('80.3377685546875')        # Turn 1746: degree-4 column, arity 8, median ns per column
LUCAS_NS = Q('134.5377197265625')        # Turn 1746: degree-8 Lucas column, arity 8
FOLD_NS = Q('1.719239') * 10**6 / 225926  # Turn 1744: resident four-way fold, ns per AND (sensitivity only)


def clog2(k):
    return (k - 1).bit_length()


# Fused-adder structure of one SHA-512 compression (R9.7-1); HMAC-SHA512 uses 4 compressions.
ADDERS = {'round_e': (6, 80), 'round_a': (7, 80), 'schedule': (4, 64), 'feedforward': (2, 8)}
CARRY_STRUCT = 4 * sum(clog2(k) * 63 * n for k, n in ADDERS.values())
COLS_MAX = 4 * sum(63 * n for k, n in ADDERS.values())
assert 63 * (clog2(6) + clog2(7)) == 378 and 63 * clog2(4) == 126   # Turn 1743 per-round and schedule counts
assert CARRY_STRUCT >= R97_CARRY        # privacy folding only removes carry bits, never adds columns
AND_ROWS = R97_WIDTH - R97_MASK - R97_CARRY
assert AND_ROWS == 4 * 80 * 128         # Ch + Maj: 128 committed ANDs per round, 4 compressions
assert R97_MASK == 7 * 256              # (d - 1) * 256 with d = 8
WIDTH_D4 = R97_WIDTH - R97_MASK + 3 * 256


def cmax(k):
    c = 0
    while True:
        n = (k + c) // 2
        if n == c:
            return c
        c = n


def monomials(nv, d):
    out = []
    for size in range(d + 1):
        for combo in combinations(range(nv), size):
            mm = 0
            for i in combo:
                mm |= 1 << i
            out.append(mm)
    return out


def solve(enc, nv, d):
    monos = monomials(nv, d)
    basis = {}
    for v, t in enc:
        r = t
        for i, mm in enumerate(monos):
            if (v & mm) == mm:
                r |= 1 << (i + 1)
        while True:
            h = r.bit_length() - 1
            if h < 1:
                break
            b = basis.get(h)
            if b is None:
                basis[h] = r
                break
            r ^= b
        if r == 1:
            return None
    sol = 0
    for h in sorted(basis):
        r = basis[h]
        rest = r & ~((1 << h) | 1)
        if (r & 1) ^ (bin(rest & sol).count('1') & 1):
            sol |= 1 << h
    return [monos[i] for i in range(len(monos)) if (sol >> (i + 1)) & 1]


def truth_table(coefs, nv):
    t = bytearray(1 << nv)
    for mm in coefs:
        t[mm] ^= 1
    for i in range(nv):
        bit = 1 << i
        for v in range(1 << nv):
            if v & bit:
                t[v] ^= t[v ^ bit]
    return t


def column(k):
    C, m = cmax(k), clog2(k)
    assert C.bit_length() == m
    nb = m + 1
    pts = [(x, cin, bin(x).count('1') + cin) for x in range(1 << k) for cin in range(C + 1)]
    degs, nonlin, terms, tabs = [], 0, 0, []
    for j in range(nb):
        nv = k + m + j
        enc = [(x | (cin << k) | ((S & ((1 << j) - 1)) << (k + m)), (S >> j) & 1) for x, cin, S in pts]
        coefs, dfound = None, None
        for d in range(1, 9):
            coefs = solve(enc, nv, d)
            if coefs is not None:
                dfound = d
                break
        assert coefs is not None
        t = truth_table(coefs, nv)
        assert all(t[v] == b for v, b in enc)
        degs.append(dfound)
        terms += len(coefs)
        nonlin += sum(1 for mm in coefs if bin(mm).count('1') >= 2)
        tabs.append(t)
    accepted = wrong_acc = honest_rej = 0
    for x, cin, S in pts:
        for claim in range(1 << nb):
            ok = True
            for j in range(nb):
                v = x | (cin << k) | ((claim & ((1 << j) - 1)) << (k + m))
                if ((claim >> j) & 1) ^ tabs[j][v]:
                    ok = False
                    break
            if ok:
                accepted += 1
                if claim != S:
                    wrong_acc += 1
            elif claim == S:
                honest_rej += 1
    assert wrong_acc == 0 and honest_rej == 0 and accepted == len(pts)
    return {'arity': k, 'carry_bits': m, 'cin_max': C, 'domain': len(pts),
            'min_degree_by_bit': degs, 'terms': terms, 'nonlinear_terms': nonlin,
            'claims_checked': len(pts) * (1 << nb), 'wrong_claims_rejected': len(pts) * ((1 << nb) - 1)}


def cpu_ms(width, ands, cols, col_ns, gate_ns=GATE_NS):
    return (width * EXP_NS + ands * gate_ns + cols * col_ns) / 10**6


def zq(q):
    q = Q(q)
    return z3.Q(q.numerator, q.denominator)


def z3_bound(width, ands, cols, col_ns):
    w, a, c, n = z3.Reals('w a c n')
    s = z3.Solver()
    s.add(w >= 0, w <= width, a >= 0, a <= ands, c >= 0, c <= cols, n >= 0, n <= zq(col_ns))
    s.add(w * zq(EXP_NS) + a * zq(GATE_NS) + c * n > zq(ALLOW_MS * 10**6))
    return str(s.check())


cols = [column(k) for k in range(2, 9)]
max_deg = max(max(c['min_degree_by_bit']) for c in cols)
assert max_deg <= 4

d4 = cpu_ms(R97_WIDTH, AND_ROWS, COLS_MAX, BORROW_NS)
d4_masks = cpu_ms(WIDTH_D4, AND_ROWS, COLS_MAX, BORROW_NS)
d8 = cpu_ms(R97_WIDTH, AND_ROWS, COLS_MAX, LUCAS_NS)
d4_fold = cpu_ms(R97_WIDTH, AND_ROWS, COLS_MAX, BORROW_NS, FOLD_NS)
z_d4 = z3_bound(R97_WIDTH, AND_ROWS, COLS_MAX, BORROW_NS)
z_d8 = z3_bound(R97_WIDTH, AND_ROWS, COLS_MAX, LUCAS_NS)
assert z_d4 == 'unsat' and d4 <= ALLOW_MS


def f(q, nd=4):
    return round(float(q), nd)


out = {
    'rule': 'SIT-BIP-0501 R9.8 (degree-4 carry columns; R9 width line frozen)',
    'allowance_ms': f(ALLOW_MS),
    'derived_rates_ns': {'gate_per_and': f(GATE_NS), 'expansion_per_bit_tau15': f(EXP_NS),
                         'carry_col_deg4': f(BORROW_NS), 'carry_col_deg8': f(LUCAS_NS)},
    'structure': {'carry_bits_structural_max': CARRY_STRUCT, 'carry_bits_r97': R97_CARRY,
                  'columns_max': COLS_MAX, 'and_rows': AND_ROWS,
                  'width_r97_bits': R97_WIDTH, 'width_deg4_masks_bits': WIDTH_D4},
    'columns': cols,
    'max_min_degree': max_deg,
    'cpu_ms': {
        'deg4_conservative_width': {'total': f(d4), 'opening_left': f(ALLOW_MS - d4), 'z3_exceeds': z_d4},
        'deg4_reduced_masks': {'total': f(d4_masks), 'opening_left': f(ALLOW_MS - d4_masks)},
        'deg8_lucas': {'total': f(d8), 'opening_left': f(ALLOW_MS - d8), 'z3_exceeds': z_d8},
        'deg4_with_T1744_fold_rate': {'total': f(d4_fold), 'opening_left': f(ALLOW_MS - d4_fold)},
        'f42_publish_hin_opening_left': f(F42_LEFT_MS),
    },
    'freeze': 'R9 width/degree line frozen at R9.8 (Directive 9). Remaining F36 items: native seed-opening verification within the opening_left budget (T-SR1-OPEN15), transcript/homogenization cost, serialized payment-bound proof.',
    'scope': 'Expansion is linear in width at tau 15 (F42 model, calibrated from Turn 1742). The column count is a structural upper bound; every column is charged at the arity-8 per-column time (Turn 1746, resident inputs, no transcript). Proof bytes at tau 15 are not recomputed. Synthetic analysis only; no bitcoind.',
    'status': 'PASS',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1))
print('PASS: R9.8 max column degree %d (k=2..8 exhaustive); deg-4 CPU %.4f of %.4f ms, opening left %.4f ms (F42 %.4f); deg-8 %.4f ms (z3 %s)' % (
    max_deg, float(d4), float(ALLOW_MS), float(ALLOW_MS - d4), float(F42_LEFT_MS), float(d8), z_d8))
