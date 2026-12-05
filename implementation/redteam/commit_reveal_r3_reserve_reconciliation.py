#!/usr/bin/env python3
"""Red-Team: reconcile the CR-R3 committed-anchor reserve R_min.

Model (Turn 259 eviction + Turn 264 TRUC relay-race pin):
  * The pinned package is 2,060 vB: a 1,060 vB anchored opening plus a 1,000 vB thief TRUC child.
  * The pinned package feerate is at least (R - 65) / 2,060 sat/vB, where R is the keyless reserve
    held in the committed P2A anchor and 65 is the owner's child term from Turn 264.
  * Holding the opening out for 144 blocks costs the thief
    f * 144 * (1 - phi) * 997,940 sat, where 997,940 = 1,000,000 - 2,060 vB of block space.
    The extra +1 sat/vB outbid is ignored, which is conservative for the owner.
  * Eviction is unprofitable iff cost >= V.

The smallest integer R with this property is
  R_min = 65 + ceil(2060 * V / (144 * (1 - phi) * 997940)).

Turn 270 (Architect CR-R3) reverted because it compared the unpadded ceil against the padded
Turn 264 value. Its prose figure of 14,335,217 sat double-counts the +65 term. This file pins the
canonical value and proves the boundary in Z3. Every check is a hard assertion.
"""
import hashlib
import json
import sys
from fractions import Fraction as F

import z3

PKG_VB = 2060          # pinned package: 1,060 vB anchored opening + 1,000 vB thief TRUC child
CHILD_TERM = 65        # owner child term (Turn 264)
BLOCKS = 144           # CR-R2 maturity window
FREE_VB = 997_940      # 1,000,000 - 2,060
COIN = 100_000_000


def ceil_frac(x: F) -> int:
    return -((-x.numerator) // x.denominator)


def r_min(v_sat: int, phi: F) -> int:
    return CHILD_TERM + ceil_frac(F(PKG_VB * v_sat) / (BLOCKS * (1 - phi) * FREE_VB))


def unpadded(v_sat: int, phi: F) -> int:
    return ceil_frac(F(PKG_VB * v_sat) / (BLOCKS * (1 - phi) * FREE_VB))


def profitable_exact(r: int, v_sat: int, phi: F) -> bool:
    cost = F(r - CHILD_TERM, PKG_VB) * BLOCKS * (1 - phi) * FREE_VB
    return cost < v_sat


def z3_profit(r_val: int, v_sat: int, phi: F) -> str:
    s = z3.Solver()
    r = z3.Int('R')
    ph = z3.RealVal(f"{phi.numerator}/{phi.denominator}")
    s.add(r == r_val)
    cost = (z3.ToReal(r) - CHILD_TERM) / PKG_VB * BLOCKS * (1 - ph) * FREE_VB
    s.add(cost < v_sat)
    return str(s.check())


def z3_min_is_tight(v_sat: int, phi: F) -> str:
    """Is there an integer R < R_min that already makes eviction unprofitable? Expect unsat."""
    s = z3.Solver()
    r = z3.Int('R')
    ph = z3.RealVal(f"{phi.numerator}/{phi.denominator}")
    cost = (z3.ToReal(r) - CHILD_TERM) / PKG_VB * BLOCKS * (1 - ph) * FREE_VB
    s.add(r < r_min(v_sat, phi), cost >= v_sat)
    return str(s.check())


def main() -> int:
    phi99 = F(99, 100)
    v100 = 100 * COIN

    base = unpadded(v100, phi99)
    rmin = r_min(v100, phi99)
    # Reproduce both reverted Turn 270 numbers and the Turn 264 receipt.
    assert base == 14_335_086, base            # Turn 270 script's base100
    assert rmin == 14_335_151, rmin            # Turn 264 printed reserve
    architect_prose = 14_335_217
    assert architect_prose - rmin == 66

    # Exact-arithmetic boundary.
    assert not profitable_exact(rmin, v100, phi99)
    assert profitable_exact(rmin - 1, v100, phi99)
    assert profitable_exact(base, v100, phi99)          # unpadded is UNSAFE
    assert not profitable_exact(architect_prose, v100, phi99)  # safe, overcharges

    # Turn 264 epsilon at phi = 0.99: pinned package / (144 * 0.01 * 997,940).
    eps_pin = F(PKG_VB) / (BLOCKS * (1 - phi99) * FREE_VB)
    assert abs(float(eps_pin) - 1.4335e-3) < 1e-7, float(eps_pin)

    z = {
        "profit_at_R_min": z3_profit(rmin, v100, phi99),
        "profit_at_R_min_minus_1": z3_profit(rmin - 1, v100, phi99),
        "profit_at_unpadded_14335086": z3_profit(base, v100, phi99),
        "profit_at_architect_14335217": z3_profit(architect_prose, v100, phi99),
        "smaller_R_also_safe": z3_min_is_tight(v100, phi99),
    }
    assert z == {
        "profit_at_R_min": "unsat",
        "profit_at_R_min_minus_1": "sat",
        "profit_at_unpadded_14335086": "sat",
        "profit_at_architect_14335217": "unsat",
        "smaller_R_also_safe": "unsat",
    }, z

    # Canonical wallet table.
    table = []
    for phi in (F(90, 100), F(95, 100), F(99, 100)):
        for btc in (1, 10, 100, 1000):
            v = btc * COIN
            rm = r_min(v, phi)
            assert not profitable_exact(rm, v, phi) and profitable_exact(rm - 1, v, phi)
            table.append({"phi": float(phi), "V_btc": btc, "R_min_sat": rm,
                          "R_min_frac_of_V": round(rm / v, 8)})

    src = open(__file__, 'rb').read()
    out = {
        "rule": "R_min = 65 + ceil(2060*V / (144*(1-phi)*997940))",
        "phi": 0.99, "V_sat": v100,
        "unpadded_ceil": base, "R_min": rmin,
        "architect_prose_overcharge_sat": architect_prose - rmin,
        "eps_pin": float(eps_pin),
        "z3": z, "z3_version": z3.get_version_string(),
        "table": table,
        "finding": "Turn 270 revert is a units slip (padded vs unpadded). The +65 child term is load-bearing: omitting it leaves eviction profitable.",
        "source_sha256": hashlib.sha256(src).hexdigest(),
    }
    print(json.dumps(out, indent=1))
    print(f"PASS CR-R3 reserve: R_min(100 BTC, phi=.99)={rmin} sat; unpadded {base} UNSAFE (z3 sat); "
          f"14335217 safe +66 sat; R_min-1 sat; tight unsat")
    return 0


if __name__ == '__main__':
    sys.exit(main())
