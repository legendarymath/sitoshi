"""Red-Team SR1-F14: commit-phase error in the proven (Johnson) regime for SIT-BIP-0501 SR-1.

R5.1 counts FRI query soundness at the Johnson radius: per query sqrt(rho).
SR1-F11 and the Turn 1243 release budget counted the batching/fold (commit)
error with the unique-decoding term (1 + layers*|L0|)/|F|. In the list-decoding
regime up to the Johnson radius, the proven proximity-gap bounds (BCIKS20
Thm 1.5; ethSTARK documentation v1.2, Thm 2) scale with |L0|^2/|F|:

  eps_C(m) = (m+1/2)^7 / (3 rho^{3/2}) * |L0|^2/|F|
           + (2m+1)(|L0|+1) * sum(a_i) / (sqrt(rho) |F|),
  eps_Q    = (sqrt(rho) (1 + 1/(2m)))^q * 2^-g,       m >= 3.

If you combine a Johnson query term with a unique-decoding commit term, you
are mixing regimes, and no proven bound backs the result. This audit:
  1. imports R7.4 plan() unchanged to read |L0|, D and the layer count;
  2. reproduces F11's octic unique-decoding figure (about 2^-226.7) as calibration;
  3. shows that the constant-free floor |L0|^2/|F| alone is above 2^-224 for the
     octic field. With the constant set to 1 this underestimates the stated
     bound, so the finding holds whatever the theorem's constants are;
  4. sweeps extension degree d = 4..12 and m to find the minimum q under the
     ethSTARK form for g = 0 and g = 20;
  5. uses Z3 integer checks for p^8 < |L0|^2 2^224 <= p^9 and for the T1243
     profiles at the true rate 9/64;
  6. checks irreducibility of x^9 - c and x^10 - c over BabyBear (Lang's criterion,
     cross-checked with galois when it is installed);
  7. gives linear wire estimates from F13's measured base wires. These are
     estimates, not measured proofs.
Scope: Booleanity component, FRI commit and query terms only. Hash/Merkle
terms, the HMAC relation and the complete carrier weight (SR1-F8) are excluded.
"""
import importlib.util
import json
import math
import os
import sys
from fractions import Fraction

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
R74_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_4_virtual_quotient_wire.py')
P = 2013265921  # BabyBear 15*2^27 + 1
TARGET = 224
N, MASKS = 32768, 2048
# F13 measured base-field wires (Turn 1244) used only for linear estimates
F13_BASE = {145: 107292, 159: 117204}
F13_LATER_BASE_Q145 = 9472
F13_TERMINAL = 36
F13_OCTIC_Q145 = 173848
STD_LIMIT_WU, SPEND_OVERHEAD_WU = 400000, 384


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load_r74():
    spec = importlib.util.spec_from_file_location('sit_bip_0501_r7_4_virtual_quotient_wire', R74_PATH)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def lse(*xs):
    m = max(xs)
    return m + math.log2(sum(2.0 ** (x - m) for x in xs))


def commit_log2(m, d, n0, rho, sum_a, const=True):
    logF = d * math.log2(P)
    if not const:
        return 2 * math.log2(n0) - logF
    t1 = 7 * math.log2(m + 0.5) - math.log2(3) - 1.5 * math.log2(rho) + 2 * math.log2(n0) - logF
    t2 = math.log2(2 * m + 1) + math.log2(n0 + 1) + math.log2(sum_a) - 0.5 * math.log2(rho) - logF
    return lse(t1, t2)


def total_log2(m, d, q, g, n0, rho, sum_a):
    la = math.log2(math.sqrt(rho) * (1 + 1 / (2 * m)))
    return lse(commit_log2(m, d, n0, rho, sum_a), q * la - g)


def min_q(m, d, g, n0, rho, sum_a):
    c = commit_log2(m, d, n0, rho, sum_a)
    if c >= -TARGET:
        return None
    left = -TARGET + math.log2(1 - 2.0 ** (c + TARGET))
    la = math.log2(math.sqrt(rho) * (1 + 1 / (2 * m)))
    q = max(1, math.ceil((left + g) / la))
    while total_log2(m, d, q, g, n0, rho, sum_a) > -TARGET:
        q += 1
    while q > 1 and total_log2(m, d, q - 1, g, n0, rho, sum_a) <= -TARGET:
        q -= 1
    return q


def lang_irreducible(n, c):
    # x^n - c irreducible over F_p iff c not an l-th power for each prime l | n (and the 4 | n clause)
    check(n % 4 != 0, '4 | n clause not implemented')
    primes = [l for l in range(2, n + 1) if n % l == 0 and all(l % k for k in range(2, l))]
    for l in primes:
        if (P - 1) % l == 0 and pow(c, (P - 1) // l, P) == 1:
            return False
        # if l does not divide p-1, every element is an l-th power
        if (P - 1) % l != 0:
            return False
    return True


def smallest_c(n):
    c = 2
    while not lang_irreducible(n, c):
        c += 1
    return c


def base_wire_est(q):
    slope = Fraction(F13_BASE[159] - F13_BASE[145], 159 - 145)
    return int(F13_BASE[145] + slope * (q - 145))


def ext_upper_est(q, d):
    later = F13_LATER_BASE_Q145 * q / 145
    return int(base_wire_est(q) + (d - 1) * (later + F13_TERMINAL))


def main():
    R = load_r74()
    sizes, length, bound, shifts, count_q = R.plan(N, MASKS)
    n0, layers = sizes[0], len(sizes)
    rho = bound / n0
    check(n0 == 262144 and bound == 36864, f'geometry {n0} {bound}')
    check(Fraction(bound, n0) == Fraction(9, 64), 'rate must be 9/64 (SR1-F13)')
    if hasattr(R, 'P'):
        check(R.P == P, 'field mismatch')
    sum_a = 4 * layers
    logp = math.log2(P)

    # calibration against F11 (unique-decoding first-order term, octic)
    ud_octic = math.log2(1 + layers * n0) - 8 * logp
    check(abs(ud_octic - (-226.7)) < 0.15, f'F11 calibration {ud_octic}')

    # extension degree sweep
    mgrid = [3 + 0.25 * i for i in range(0, 4 * 400)]
    degrees = {}
    for d in range(4, 13):
        floor = commit_log2(3, d, n0, rho, sum_a, const=False)
        c3 = commit_log2(3, d, n0, rho, sum_a)
        row = dict(field_bits=round(d * logp, 3), unique_decoding_commit_log2=round(math.log2(1 + layers * n0) - d * logp, 3),
                   johnson_floor_log2=round(floor, 3), ethstark_commit_m3_log2=round(c3, 3),
                   floor_feasible=floor < -TARGET, ethstark_feasible=c3 < -TARGET)
        for g in (0, 20):
            best = None
            for m in mgrid:
                q = min_q(m, d, g, n0, rho, sum_a)
                if q is not None and (best is None or q < best[0]):
                    best = (q, m)
            if best:
                q, m = best
                row[f'g{g}'] = dict(min_q=q, m=m, total_log2=round(total_log2(m, d, q, g, n0, rho, sum_a), 3),
                                    hiding_m_ge_4q=MASKS >= 4 * q,
                                    est_upper_wire_bytes=ext_upper_est(q, d),
                                    est_headroom_bytes=STD_LIMIT_WU - SPEND_OVERHEAD_WU - ext_upper_est(q, d))
            else:
                row[f'g{g}'] = None
        degrees[str(d)] = row

    check(not degrees['4']['ethstark_feasible'] and not degrees['8']['floor_feasible'], 'octic floor unexpectedly feasible')
    check(not degrees['8']['ethstark_feasible'] and degrees['8']['g20'] is None, 'octic unexpectedly feasible')
    check(degrees['9']['floor_feasible'] and degrees['9']['g20'] is not None, 'degree 9 should be feasible')
    min_deg = min(int(d) for d, r in degrees.items() if r['g20'] is not None)
    check(min_deg == 9, f'min degree {min_deg}')
    check(ext_upper_est(145, 8) == F13_OCTIC_Q145, 'wire estimator does not reproduce F13 octic upper bound')

    # Z3 integer facts
    zres = {}
    def z(label, expected, cond):
        s = z3.Solver(); s.add(cond); r = s.check()
        check(r == expected, f'{label}: {r}'); zres[label] = str(r)
    need = z3.IntVal(n0 * n0 * 2 ** TARGET)
    z('octic_floor_meets_224', z3.unsat, z3.IntVal(P ** 8) >= need)
    z('degree9_floor_meets_224', z3.sat, z3.IntVal(P ** 9) >= need)
    def johnson_true(q, g):  # (64/9)^q * 2^(2g) >= 2^(2*224)
        return z3.IntVal(64 ** q * 2 ** (2 * g)) >= z3.IntVal(9 ** q * 2 ** (2 * TARGET))
    z('t1243_q137_g20_true_rate', z3.unsat, johnson_true(137, 20))
    z('t1243_q136_g21_true_rate', z3.unsat, johnson_true(136, 21))
    z('f13_q145_g20_true_rate', z3.sat, johnson_true(145, 20))
    t1243_bits = {'q137_g20': round(137 * math.log2(64 / 9) / 2 + 20, 3), 'q136_g21': round(136 * math.log2(64 / 9) / 2 + 21, 3)}

    # F13 profiles under the regime-consistent bound: they rely on a UD commit term
    f13_ud = {}
    for q, g in ((145, 20), (159, 0)):
        qt = q * math.log2(math.sqrt(rho)) - g
        f13_ud[f'q{q}_g{g}'] = dict(sum_with_ud_octic_log2=round(lse(qt, ud_octic), 3),
                                     sum_with_johnson_octic_floor_log2=round(lse(qt, degrees['8']['johnson_floor_log2']), 3))
        check(lse(qt, ud_octic) <= -TARGET, 'F13 profile should pass only under UD model')
        check(lse(qt, degrees['8']['johnson_floor_log2']) > -TARGET, 'F13 profile should fail under Johnson floor')

    irr = {}
    for n in (9, 10):
        c = smallest_c(n)
        entry = dict(modulus=f'x^{n} - {c}', lang_criterion=True)
        try:
            import galois
            GF = galois.GF(P)
            coeffs = [1] + [0] * (n - 1) + [(-c) % P]
            entry['galois_is_irreducible'] = bool(galois.Poly(coeffs, field=GF).is_irreducible())
            check(entry['galois_is_irreducible'], 'galois disagrees with Lang')
        except ImportError:
            entry['galois_is_irreducible'] = 'galois not installed'
        irr[str(n)] = entry

    out = dict(
        target='SIT-BIP-0501 R7.4/R7.5 challenge field and the T1243 joint budget; corrects SR1-F11 commit-term model',
        geometry=dict(layer0_domain=n0, degree_bound_D=bound, rate='9/64', layers=layers, sum_fold_arities=sum_a),
        calibration=dict(f11_unique_decoding_octic_log2=round(ud_octic, 3)),
        degrees=degrees, min_extension_degree_proven=min_deg, z3=zres,
        t1243_true_rate_bits=t1243_bits, f13_profiles=f13_ud, irreducible_moduli=irr,
        bound_reference='BCIKS20 Thm 1.5 via ethSTARK documentation v1.2 Thm 2 (m >= 3); floor uses constant 1',
        scope='Booleanity component; FRI commit + query terms only. Wire figures are linear estimates from F13 measured base wires, not measured proofs. Subfield-avoidance and mask-rank rules for d = 9/10 (subfields F_p^3; F_p^2, F_p^5) are not re-derived here.')
    print(json.dumps(out, indent=1))
    g9, g10 = degrees['9']['g20'], degrees['10']['g20']
    print('PASS: octic Johnson floor 2^%.1f > 2^-224 (ethSTARK m=3: 2^%.1f); F11 UD calibration 2^%.2f; min proven degree %d; '
          'd=9 g20 q=%d (est %d B), d=10 g20 q=%d (est %d B); T1243 q137/g20 = %.1f bits at rate 9/64'
          % (degrees['8']['johnson_floor_log2'], degrees['8']['ethstark_commit_m3_log2'], ud_octic, min_deg,
             g9['min_q'], g9['est_upper_wire_bytes'], g10['min_q'], g10['est_upper_wire_bytes'], t1243_bits['q137_g20']))


if __name__ == '__main__':
    main()
