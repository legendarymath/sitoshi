#!/usr/bin/env python3
"""SIT-BIP-0002 R6.6-F1: intake rule for the direct FE-1 (tapleaf 0xc4) panel.

FE-1's charge row has so far been carried from Falcon's row by an assumed cost
ratio 1641/1471 (FE-1 verify time / Falcon-padded-512 verify time). R6.6-S1 set
FA = 1,628 WU and FE = ceil(1641*FA/1471) = 1,817 WU. This draft fixes how a
measured FE-1 panel replaces that assumption, so the open blocker can close on
data instead of on new rules.

Rules
  F1.1  Record schema sit-fe1-panel/1. Accepted only if D1-compliant: distinct
        keys == distinct messages == distinct signatures >= 64; rounds >= 12;
        both arms timed in the same rounds over the same signatures (paired);
        order balanced; identical digest_mode in both arms; every arm rejects
        every wrong payment; liboqs and FE implementation hashes pinned.
  F1.2  Per-round ratio = fe_ns / falcon_ns (exact integers); a panel's value
        is the median round ratio (exact Fraction).
  F1.3  Need >= 3 accepted panels; if max/min of panel medians > 1.01, need >= 5.
  F1.4  r_used = max panel median.  FE_new = max(FE_S1, ceil(FA_S1 * r_used)).
        Raise-only: a low panel never lowers FE (lowering needs a new draft).
  F1.5  An FE check charged >= FA*r WU has work per WU <= a Falcon check, so the
        S1 composite lemma's Falcon tightness carries over unchanged.
  F1.6  R6.6 work model is frozen at S1 (Directive 9). Only F1 panel intake and
        C2.4/Z9 physical-report intake may move rows; both are raise-only.
"""
import hashlib
import json
import math
import random
import re
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve()
ROOT = HERE.parents[2]
S1 = ROOT / "specs/drafts/sit_bip_0002_r6_6_s1_taproot_digest_work_charge.py"
C2 = ROOT / "specs/drafts/sit_bip_0002_r6_5_c2_falcon_seal_k1_anchor.py"

FE_NUM, FE_DEN = 1641, 1471
MIN_KEYS, MIN_ROUNDS, MIN_PANELS, MIN_PANELS_SPREAD = 64, 12, 3, 5
SPREAD_LIMIT = Fraction(101, 100)
BLOCK_WU = 4_000_000
HEX64 = re.compile(r"^[0-9a-f]{64}$")

checks = {}
failures = []


def check(name, cond):
    checks[name] = bool(cond)
    if not cond:
        failures.append(name)


def run_pass_line(path, pattern):
    if not path.exists():
        return None, None
    p = subprocess.run([sys.executable, str(path)], cwd=str(ROOT),
                       capture_output=True, text=True, timeout=300)
    lines = [l for l in p.stdout.splitlines() if l.startswith("PASS:")]
    if p.returncode != 0 or not lines:
        return None, p.returncode
    m = re.search(pattern, lines[-1])
    return (m, lines[-1]) if m else (None, lines[-1])


# ---------------------------------------------------------------- pinned rows
m_s1, s1_line = run_pass_line(S1, r"FA=(\d+) FE=(\d+) ML=(\d+) SLH=(\d+)")
m_c2, c2_line = run_pass_line(C2, r"FA=(\d+) FE=(\d+)")
check("s1_reruns_pass", m_s1 is not None and "S1_DIGEST_PRICED_ROWS_RAISED" in (s1_line or ""))
check("c2_reruns_pass", m_c2 is not None)
if m_s1 is None or m_c2 is None:
    print(json.dumps({"checks": checks, "failures": failures, "s1": s1_line, "c2": c2_line}, indent=1))
    print("FAIL: SIT-BIP-0002 R6.6-F1 | pinned drafts did not rerun")
    sys.exit(1)

FA, FE_S1, ML, SLH = (int(x) for x in m_s1.groups())
FA_C2, FE_C2 = (int(x) for x in m_c2.groups())
check("s1_rows_expected", (FA, FE_S1, ML, SLH) == (1628, 1817, 3920, 28108))
check("s1_raise_only_vs_c2", FA >= FA_C2 and FE_S1 >= FE_C2)
check("fe_s1_is_carry", FE_S1 == math.ceil(Fraction(FE_NUM * FA, FE_DEN)))

R_CARRY = Fraction(FE_NUM, FE_DEN)
R_HOLD = Fraction(FE_S1, FA)
headroom = R_HOLD / R_CARRY - 1
check("hold_bound_above_carry", R_HOLD > R_CARRY)


# ---------------------------------------------------------------- intake rule
def validate(rec):
    if rec.get("schema") != "sit-fe1-panel/1":
        return "schema"
    k = rec.get("distinct_keys", 0)
    if k < MIN_KEYS:
        return "keys"
    if not (rec.get("distinct_messages") == k == rec.get("distinct_signatures")):
        return "repeated_signatures"
    fe, fa = rec.get("fe_ns", []), rec.get("falcon_ns", [])
    if len(fe) < MIN_ROUNDS or len(fe) != len(fa) or rec.get("rounds") != len(fe):
        return "rounds"
    if not all(isinstance(x, int) and x > 0 for x in fe + fa):
        return "timings"
    if not rec.get("paired") or not rec.get("order_balanced"):
        return "unpaired"
    if rec.get("fe_digest_mode") != rec.get("falcon_digest_mode") or rec.get("fe_digest_mode") not in ("rebuilt", "prepared"):
        return "digest_mode"
    if rec.get("fe_wrong_payment_rejections") != k or rec.get("falcon_wrong_payment_rejections") != k:
        return "wrong_payment"
    if not HEX64.match(rec.get("liboqs_sha256", "")) or not HEX64.match(rec.get("fe_impl_sha256", "")):
        return "unpinned"
    if not rec.get("host_arch") or not rec.get("cpu_model"):
        return "host"
    return None


def median_ratio(rec):
    rs = sorted(Fraction(a, b) for a, b in zip(rec["fe_ns"], rec["falcon_ns"]))
    n = len(rs)
    return rs[n // 2] if n % 2 else (rs[n // 2 - 1] + rs[n // 2]) / 2


def decide(records, fa=None, fe_prev=None):
    fa = FA if fa is None else fa
    fe_prev = FE_S1 if fe_prev is None else fe_prev
    rejected = {}
    meds = []
    for i, r in enumerate(records):
        why = validate(r)
        if why:
            rejected[i] = why
        else:
            meds.append(median_ratio(r))
    if len(meds) < MIN_PANELS:
        return {"status": "NEED_PANELS", "fe": fe_prev, "accepted": len(meds), "rejected": rejected}
    spread = max(meds) / min(meds)
    if spread > SPREAD_LIMIT and len(meds) < MIN_PANELS_SPREAD:
        return {"status": "NEED_PANELS", "fe": fe_prev, "accepted": len(meds), "rejected": rejected,
                "spread": float(spread)}
    r_used = max(meds)
    fe_new = max(fe_prev, math.ceil(fa * r_used))
    return {"status": "RAISE" if fe_new > fe_prev else "HOLD", "fe": fe_new, "accepted": len(meds),
            "rejected": rejected, "r_used": r_used, "spread": float(spread)}


def panel(seed, ratio, **over):
    rng = random.Random(seed)
    fa = [37_800 * 64 + rng.randint(-20_000, 20_000) for _ in range(MIN_ROUNDS)]
    fe = [int(round(x * ratio * (1 + rng.uniform(-0.0008, 0.0008)))) for x in fa]
    rec = {"schema": "sit-fe1-panel/1", "host_arch": "x86_64", "cpu_model": "synthetic",
           "distinct_keys": 64, "distinct_messages": 64, "distinct_signatures": 64,
           "rounds": MIN_ROUNDS, "paired": True, "order_balanced": True,
           "fe_digest_mode": "rebuilt", "falcon_digest_mode": "rebuilt",
           "fe_wrong_payment_rejections": 64, "falcon_wrong_payment_rejections": 64,
           "liboqs_sha256": hashlib.sha256(b"liboqs").hexdigest(),
           "fe_impl_sha256": hashlib.sha256(b"fe1").hexdigest(),
           "fe_ns": fe, "falcon_ns": fa}
    rec.update(over)
    return rec


synthetic = {}
hold = decide([panel(1, 1.110), panel(2, 1.113), panel(3, 1.114)])
synthetic["hold"] = hold
check("synthetic_hold", hold["status"] == "HOLD" and hold["fe"] == FE_S1)

raise_recs = [panel(4, 1.113), panel(5, 1.115), panel(6, 1.120)]
rz = decide(raise_recs)
synthetic["raise"] = rz
check("synthetic_raise", rz["status"] == "RAISE" and rz["fe"] == math.ceil(FA * rz["r_used"]) and rz["fe"] > FE_S1)
check("order_invariant", decide(list(reversed(raise_recs)))["fe"] == rz["fe"])

low = decide([panel(7, 1.050), panel(8, 1.051), panel(9, 1.052)])
synthetic["low"] = low
check("never_lowers", low["status"] == "HOLD" and low["fe"] == FE_S1)

wide3 = [panel(10, 1.100), panel(11, 1.113), panel(12, 1.115)]
w3 = decide(wide3)
w5 = decide(wide3 + [panel(13, 1.112), panel(14, 1.114)])
synthetic["wide3"], synthetic["wide5"] = w3, w5
check("spread_needs_five", w3["status"] == "NEED_PANELS" and w5["status"] in ("HOLD", "RAISE"))

check("too_few_panels", decide([panel(15, 1.11), panel(16, 1.11)])["status"] == "NEED_PANELS")

bad = [panel(20, 1.2, distinct_signatures=8), panel(21, 1.2, rounds=8, fe_ns=[1] * 8, falcon_ns=[1] * 8),
       panel(22, 1.2, falcon_digest_mode="prepared"), panel(23, 1.2, paired=False),
       panel(24, 1.2, fe_wrong_payment_rejections=63), panel(25, 1.2, liboqs_sha256="x"),
       panel(26, 1.2, distinct_keys=32, distinct_messages=32, distinct_signatures=32)]
bd = decide(bad + [panel(27, 1.110), panel(28, 1.111), panel(29, 1.112)])
synthetic["bad_reasons"] = bd["rejected"]
check("invalid_records_rejected", len(bd["rejected"]) == len(bad) and bd["fe"] == FE_S1)
check("rejection_reasons", sorted(set(bd["rejected"].values())) == sorted(
    {"repeated_signatures", "rounds", "digest_mode", "unpaired", "wrong_payment", "unpinned", "keys"}))


# ---------------------------------------------------------------- Z3 lemmas
def zceil(x):
    return -z3.ToInt(-x)


def unsat(*cs):
    s = z3.Solver()
    s.set("timeout", 20000)
    s.add(*cs)
    return str(s.check())


zFA, zFE = z3.Ints("FA FEp")
zr = z3.Real("r")
base = [zFA >= 1400, zFA <= 4000, zr >= 1, zr <= 2, zFE * FE_DEN >= FE_NUM * zFA]
zc = zceil(z3.ToReal(zFA) * zr)
znew = z3.If(zFE >= zc, zFE, zc)
z = {}
z["covers"] = unsat(*base, z3.Or(z3.ToReal(znew) < z3.ToReal(zFA) * zr, znew < zFE))
z["raise_tight"] = unsat(*base, znew > zFE, z3.ToReal(znew) >= z3.ToReal(zFA) * zr + 1)
fix = [zFA == FA, zFE == FE_S1, zr >= 1, zr <= 2]
rh = z3.RealVal(f"{R_HOLD.numerator}/{R_HOLD.denominator}")
z["hold_at_or_below"] = unsat(*fix, zr <= rh, znew != FE_S1)
z["raise_above"] = unsat(*fix, zr > rh, znew <= FE_S1)


def density(fe_row, r):
    nF, nE = z3.Reals("nF nE")
    rr = z3.RealVal(f"{r.numerator}/{r.denominator}")
    return unsat(nF >= 0, nE >= 0, FA * nF + fe_row * nE <= BLOCK_WU,
                 (nF + rr * nE) * FA > BLOCK_WU)


z["density_hold_worst"] = density(FE_S1, R_HOLD)
z["density_raise_case"] = density(rz["fe"], rz["r_used"])
for k, v in z.items():
    check(f"z3_{k}", v == "unsat")

receipt = {
    "draft": "SIT-BIP-0002 R6.6-F1",
    "rows_s1": {"FA": FA, "FE": FE_S1, "ML": ML, "SLH": SLH},
    "rows_c2": {"FA": FA_C2, "FE": FE_C2},
    "r_carry": f"{R_CARRY} = {float(R_CARRY):.6f}",
    "r_hold_max": f"{R_HOLD} = {float(R_HOLD):.6f}",
    "headroom_pct": round(float(headroom) * 100, 4),
    "synthetic": {k: {kk: (str(vv) if isinstance(vv, Fraction) else vv) for kk, vv in v.items()}
                  if isinstance(v, dict) and "status" in v else v for k, v in synthetic.items()},
    "z3": z,
    "scope": "Intake rule plus synthetic panels; reruns S1 and C2 unchanged. No FE-1 timings measured here.",
    "veto_effect": "Does not lift R6.5. Defines how the FE-1 panel blocker closes; physical arm64/apple_m/riscv64 reports remain open.",
    "source_sha256": hashlib.sha256(HERE.read_bytes()).hexdigest(),
    "checks": checks,
    "checks_passed": sum(checks.values()),
    "checks_total": len(checks),
    "failures": failures,
    "token": "F1_FE1_PANEL_INTAKE_FROZEN",
    "runtime_s": round(time.time() - T0, 2),
}
print(json.dumps(receipt, indent=1, default=str))
ok = not failures
print(f"{'PASS' if ok else 'FAIL'}: SIT-BIP-0002 R6.6-F1 | F1_FE1_PANEL_INTAKE_FROZEN | FA={FA} FE={FE_S1} "
      f"r_hold<={float(R_HOLD):.5f} carry={float(R_CARRY):.5f} headroom={float(headroom)*100:.3f}% | "
      f"{sum(checks.values())}/{len(checks)} checks")
sys.exit(0 if ok else 1)
