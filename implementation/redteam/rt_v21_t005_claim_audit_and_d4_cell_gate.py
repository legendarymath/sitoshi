#!/usr/bin/env python3
"""RT-V2.1 -- Red-Team audit of the V2 T-005 'EXPLOIT_FOUND' emergency brake,
plus a D4 raise-only reconciliation against every archived D1-compliant
Falcon-padded-512 cell.

Part A (T-005): the digest records are embedded verbatim. We test whether the
reported metric can even discriminate exploit from safe, whether the
normalization is consistent, and whether any record is peer-replicated.
Shard code is fetched from the project's public repo and inspected with
`ast` only -- it is NEVER executed. Network failure is reported, not fatal.

Part B (D4): D4 (T2508) set C_F = max(1608, rerun cells). Archived cells:
  D2 distinct64      d_rel 1.0935   (T2500)
  RT-D2.1 distinct64 d_rel 1.09654  (T2505)
  RT-D2.1 blockN     d_rel 1.08676  (T2505)
  RT-D2.2 blockN     d_rel 1.0857   (T2511)
  RT-D2.2 blockG     d_rel 1.0859   (T2511)
  T2510 512-key      d_rel 1084197/1000000
Price rule (F1-1): smallest C with floor(4e6/C)*m*d_rel <= 1.2*H, H = 2306.
m is reported as 1.01563; we evaluate both 101563/100000 and 65/64 and
require identical prices. 0 consensus bytes.
"""
import ast
import hashlib
import json
import sys
import time
import urllib.request
from fractions import Fraction as F

import z3

T0 = time.time()
H = 2306
BLOCK = 4_000_000
CAP = F(6, 5)
MULTS = {"m_1.01563": F(101563, 100000), "m_65/64": F(65, 64)}
D4_FROZEN = 1608
FROZEN_OLD = 1471
FE1_BASE = 1641

CELLS = {
    "D2_distinct64_T2500": (F(10935, 10000), 1606),
    "RTD21_distinct64_T2505": (F(109654, 100000), 1610),
    "RTD21_blockN_T2505": (F(108676, 100000), 1595),
    "RTD22_blockN_T2511": (F(10857, 10000), 1594),
    "RTD22_blockG_T2511": (F(10859, 10000), 1594),
    "T2510_512key": (F(1084197, 1000000), 1592),
}

T005 = [
    dict(shard=2, verdict="EXPLOIT_FOUND", sha="2e5c29ce7888", block_wu=4000000, ratio=F(125, 100), exploit=True, peer_ok=0, uid="23b14b5c-5f12-4f34-b4d9-41a735d7bc2f"),
    dict(shard=3, verdict="EXPLOIT_FOUND", sha="acaf62fa26d4", block_wu=4000000, ratio=F(125, 100), exploit=True, peer_ok=0, uid="81694302-8449-4401-b2ff-d838aaf6027a"),
    dict(shard=6, verdict="PROVEN_SAFE", sha="354a2cc12a6c", block_wu=4000000, ratio=F(125, 100), exploit=False, peer_ok=0, uid="0d758c65-b933-48c0-bcc5-269f29cb16c9"),
    dict(shard=515, verdict="PROVEN_SAFE", sha="56ab821a6b21", block_wu=4000000, ratio=F(125, 100), exploit=False, peer_ok=0, uid="a010b07c-5cda-4f76-becc-b4e3748f90c7"),
    dict(shard=1, verdict="PROVEN_SAFE", sha="c263acea9682", block_wu=320000, ratio=F(8, 100), exploit=False, peer_ok=0, uid="0629b12a-4011-484b-bb16-5a1dea79a2fb"),
    dict(shard=0, verdict="PROVEN_SAFE", sha="e07cde3fc299", block_wu=2064, ratio=F(2064, 10000), exploit=False, peer_ok=0, uid="67403c8f-53a2-4cf8-8901-7290a1afff4b"),
]
RAW = "https://raw.githubusercontent.com/legendarymath/sitoshi/community-verified/community/verified/T-005/{}.py"


def ratio(C, d, m):
    return F(BLOCK // C) * m * d / H


def min_price(d, m):
    for C in range(1, BLOCK):
        if ratio(C, d, m) <= CAP:
            return C
    return None


def z3_violation(C, d, m):
    s = z3.Solver()
    N = z3.Int("N")
    s.add(N * C <= BLOCK, (N + 1) * C > BLOCK)
    k = m * d
    s.add(N * k.numerator * 5 > 6 * H * k.denominator)
    return str(s.check())


def ceil_div(a, b):
    return -(-a // b)


def static_scan(src):
    out = {"bytes": len(src)}
    try:
        tree = ast.parse(src)
    except SyntaxError as e:
        out["parse_error"] = str(e)[:120]
        return out
    lits = [n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    imports = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            imports.update(a.name.split(".")[0] for a in n.names)
        elif isinstance(n, ast.ImportFrom) and n.module:
            imports.add(n.module.split(".")[0])
    out["hardcoded_1_25"] = any(abs(v - 1.25) < 1e-12 for v in lits)
    out["imports"] = sorted(imports)
    out["uses_oqs"] = "oqs" in imports
    out["uses_timer"] = any(t in src for t in ("perf_counter", "time.time", "process_time", "monotonic"))
    return out


def fetch(rec):
    try:
        with urllib.request.urlopen(RAW.format(rec["uid"]), timeout=8) as r:
            data = r.read(2_000_000)
    except Exception as e:  # network optional
        return {"fetched": False, "error": type(e).__name__}
    h = hashlib.sha256(data).hexdigest()
    res = {"fetched": True, "sha256": h, "sha_prefix_match": h.startswith(rec["sha"])}
    res.update(static_scan(data.decode("utf-8", "replace")))
    return res


def main():
    checks, rep = {}, {}

    # ---------------- Part A: T-005 ----------------
    tuples = {}
    for r in T005:
        tuples.setdefault((r["block_wu"], r["ratio"]), set()).add(r["exploit"])
    conflicting = [{"block_wu": k[0], "ratio": float(k[1])} for k, v in tuples.items() if len(v) > 1]
    checks["t005_same_metric_both_verdicts"] = len(conflicting) >= 1
    rule_violators = [r["shard"] for r in T005 if (r["ratio"] > CAP) != r["exploit"]]
    checks["t005_ratio_rule_violated_by_safe_shards"] = sorted(rule_violators) == [6, 515]
    denoms = sorted({float(F(r["block_wu"]) / r["ratio"]) for r in T005})
    checks["t005_three_incompatible_normalizations"] = denoms == [1e4, 3.2e6, 4e6]
    checks["t005_zero_peer_replication"] = all(r["peer_ok"] == 0 for r in T005)

    # what would a genuine 1.25 at the frozen Falcon price require?
    mF = MULTS["m_1.01563"]
    need = F(125, 100) * H / (F(BLOCK // D4_FROZEN) * mF)
    max_meas = max(d for d, _ in CELLS.values())
    checks["t005_1_25_needs_drel_above_all_cells"] = need > max_meas * F(104, 100)

    fetched = {str(r["shard"]): fetch(r) for r in T005}
    rep["t005"] = {
        "conflicting_tuples": conflicting,
        "ratio_gt_1_2_rule_violators": rule_violators,
        "implied_denominators": denoms,
        "drel_needed_for_1_25_at_1608": round(float(need), 5),
        "max_measured_drel": float(max_meas),
        "static_scan_no_exec": fetched,
        "credit": "NONINFORMATIVE: neither exploit nor safety evidence",
    }

    # ---------------- Part B: D4 cell reconciliation ----------------
    cells_out = {}
    prices_ok = True
    z3_ok = True
    for name, (d, claimed) in CELLS.items():
        row = {"d_rel": float(d), "claimed": claimed}
        ps = {}
        for mk, m in MULTS.items():
            C = min_price(d, m)
            ps[mk] = C
            v_at = z3_violation(C, d, m)
            v_below = z3_violation(C - 1, d, m)
            if not (v_at == "unsat" and v_below == "sat"):
                z3_ok = False
            row[f"z3_{mk}"] = [v_at, v_below]
            row[f"ratio_at_1608_{mk}"] = round(float(ratio(D4_FROZEN, d, m)), 5)
        row["price"] = ps
        if len(set(ps.values())) != 1 or ps["m_1.01563"] != claimed:
            prices_ok = False
        cells_out[name] = row
    checks["archived_prices_reproduce_both_multipliers"] = prices_ok
    checks["z3_minimality_every_cell"] = z3_ok

    d64 = CELLS["RTD21_distinct64_T2505"][0]
    breach = all(ratio(D4_FROZEN, d64, m) > CAP for m in MULTS.values())
    checks["rtd21_distinct64_breaches_at_1608"] = breach
    checks["z3_breach_at_1608_sat"] = all(z3_violation(D4_FROZEN, d64, m) == "sat" for m in MULTS.values())

    old_check = round(float(ratio(FROZEN_OLD, CELLS["RTD21_blockN_T2505"][0], mF)), 5)
    checks["reproduces_T2505_ratio_1_30142"] = abs(old_check - 1.30142) < 2e-5

    C_F = max([D4_FROZEN] + [c for _, c in CELLS.values()])
    checks["d4_max_rule_gives_1610"] = C_F == 1610
    fe1_old = ceil_div(FE1_BASE * D4_FROZEN, FROZEN_OLD)
    fe1_new = ceil_div(FE1_BASE * C_F, FROZEN_OLD)
    checks["fe1_carry_1794_to_1797"] = (fe1_old, fe1_new) == (1794, 1797)
    checks["fe1_ge_additive"] = fe1_new >= C_F + 170
    checks["checks_per_block_2487_to_2484"] = (BLOCK // D4_FROZEN, BLOCK // C_F) == (2487, 2484)

    rep["d4"] = {"cells": cells_out, "C_F_frozen": D4_FROZEN, "C_F_max_rule": C_F,
                 "fe1_carry": [fe1_old, fe1_new],
                 "checks_per_block": [BLOCK // D4_FROZEN, BLOCK // C_F]}

    rep["demands"] = {
        "RT-V2.1a": "T-005 results may not be cited as exploit or safety evidence until shards report raw per-scheme timings, the charge table used, and >=1 peer replication; the identical (4e6, 1.25) tuple under both verdicts proves the metric does not decide the verdict.",
        "RT-V2.1b": "Apply D4's own raise-only max() to the archived D1-compliant RT-D2.1 distinct64 cell: C_F = 1,610 WU (2,484 checks/block).",
        "RT-V2.1c": "FE-1 provisional carry becomes ceil(1641*1610/1471) = 1,797 WU pending its own distinct, ground block panel.",
    }
    rep["scope"] = "Arithmetic and Z3 over archived receipts; T-005 shard code fetched read-only and parsed with ast, never executed. H=2306 archived. 0 consensus bytes."
    rep["veto_effect"] = "R6.5 veto stands: physical arm64/apple_m/riscv64 sit-z9-report/1 panels open; Falcon row must read 1,610 WU."

    failures = [k for k, v in checks.items() if not v]
    rep["checks"] = checks
    rep["checks_passed"] = len(checks) - len(failures)
    rep["checks_total"] = len(checks)
    rep["failures"] = failures
    token = "RTV21_T005_NONINFORMATIVE_D4_RAISE_TO_1610" if not failures else "RTV21_FAIL"
    rep["token"] = token
    rep["runtime_s"] = round(time.time() - T0, 2)
    print(json.dumps(rep, indent=1, default=str))
    print(f"{'PASS' if not failures else 'FAIL'}: RT-V2.1 | {token} | T-005 conflicting tuples={len(conflicting)} denoms={len(denoms)} "
          f"need_drel={float(need):.4f} | C_F {D4_FROZEN}->{C_F} FE1 {fe1_old}->{fe1_new} | {rep['checks_passed']}/{rep['checks_total']} checks")
    sys.exit(0 if not failures else 1)


if __name__ == "__main__":
    main()
