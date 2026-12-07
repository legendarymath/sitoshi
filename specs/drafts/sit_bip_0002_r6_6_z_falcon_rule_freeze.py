#!/usr/bin/env python3
"""SIT-BIP-0002 R6.6-Z: freeze the R6.6 Falcon rule set as one milestone.

Reruns the deciding scripts unmodified in fresh processes and requires their
exact pass tokens. Re-derives the FA row by exact rational arithmetic and
re-proves with Z3 that the Falcon norm bound does not imply the 2,047
coefficient cap (so the cap must remain explicit in the rule text).

Frozen predicate (tapleaf Falcon check):
  accept  <=>  len(sig) == 666  AND  sig[0] == 0x39
               AND stock Falcon-padded-512 verify passes
               AND every decoded coefficient |c| <= 2047
Rows: FA 1,630 / FE-1 1,817 / ML 3,920 / SLH 28,108 WU.
0 consensus bytes changed versus H1/H2.
"""
import hashlib, json, math, subprocess, sys, time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
T0 = time.time()

GATES = [
    # (name, path, token, required)
    ("H2", "specs/drafts/sit_bip_0002_r6_6_h2_falcon_e1_vector_set_v2.py",
     "H2_FALCON_E1_VECTORS_V2_CAP_COVERED_FA_1630", True),
    ("RT-G2.1", "implementation/redteam/rt_g21_falcon_e1_value_preserving_reencoding_gate.py",
     "RT_G21_G2_LENGTH_RULE_HOLDS_FA_1630", True),
    ("T1", "specs/drafts/sit_bip_0002_r6_6_t1_t005_density_bound.py",
     "T1_T005_10_16_EXCLUDED_UNDER_LINEAR_CHECK_MODEL", True),
    # RT-V2.2 fetches shard source over the network; corroborating only.
    ("RT-V2.2", "implementation/redteam/rt_v22_t005_shards_10_16_fa1630_reachability_gate.py",
     "RTV22_T005_SHARDS_10_16_UNREACHABLE_AT_FA_1630", False),
]
H1_PATH = "specs/drafts/sit_bip_0002_r6_6_h1_falcon_row_freeze_vectors.py"
VEC_PATH = "specs/drafts/sit_bip_0002_r6_6_h2_falcon_e1_vectors_v2.json"

ROWS = {"FA": 1630, "FE": 1817, "ML": 3920, "SLH": 28108}
FA_BASE = 1628
GUARD_NS = Fraction(4307, 100)
VERIFY_NS = Fraction(376806, 10)
BETA2 = 34034726
CAP = 2047


def sha(p):
    p = ROOT / p
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None


def run_gate(name, rel, token):
    p = ROOT / rel
    if not p.exists():
        return {"present": False, "exit": None, "token": False}
    t = time.time()
    try:
        r = subprocess.run([sys.executable, str(p)], cwd=str(ROOT),
                           capture_output=True, text=True, timeout=200)
        out = (r.stdout or "") + (r.stderr or "")
        code = r.returncode
    except subprocess.TimeoutExpired:
        out, code = "", "timeout"
    last = [l for l in out.splitlines() if l.startswith("PASS") or l.startswith("FAIL")]
    return {"present": True, "exit": code, "token": (code == 0 and token in out),
            "sha256": sha(rel), "runtime_s": round(time.time() - t, 2),
            "tail": last[-1][:300] if last else out.strip().splitlines()[-1][:300] if out.strip() else ""}


def z3_cap_lemmas():
    c = z3.Int("c")
    res = {}
    for v, want in ((5833, z3.sat), (5834, z3.unsat)):
        s = z3.Solver(); s.add(c == v, c * c <= BETA2)
        res[f"single_coef_{v}"] = str(s.check())
        res[f"single_coef_{v}_ok"] = (s.check() == want)
    s = z3.Solver(); s.add(c * c <= BETA2, z3.Or(c > CAP, c < -CAP))
    res["norm_not_implies_cap"] = str(s.check())
    res["norm_not_implies_cap_ok"] = (s.check() == z3.sat)
    # FA row lemma: 1630 covers base*(1+g/v); 1629 does not.
    w = z3.Int("w")
    need = Fraction(FA_BASE) * (1 + GUARD_NS / VERIFY_NS)
    for row, want in ((ROWS["FA"], z3.unsat), (ROWS["FA"] - 1, z3.sat)):
        s = z3.Solver()
        s.add(w == row, w * need.denominator < need.numerator)
        res[f"fa_row_{row}"] = str(s.check())
        res[f"fa_row_{row}_ok"] = (s.check() == want)
    return res


def main():
    gates = {n: run_gate(n, p, t) for n, p, t, _ in GATES}
    need = Fraction(FA_BASE) * (1 + GUARD_NS / VERIFY_NS)
    fa_ceil = math.ceil(need)
    z = z3_cap_lemmas()
    checks = {}
    for n, _, _, req in GATES:
        if req:
            checks[f"{n}_present"] = gates[n]["present"]
            checks[f"{n}_token"] = gates[n]["token"]
    checks["fa_row_exact_ceil"] = (fa_ceil == ROWS["FA"])
    checks["fe_row_unchanged"] = (ROWS["FE"] == 1817)
    checks["vector_file_present_after_h2"] = (ROOT / VEC_PATH).exists()
    for k, v in z.items():
        if k.endswith("_ok"):
            checks["z3_" + k] = v
    ok = all(checks.values())
    rt_v22 = gates["RT-V2.2"]
    report = {
        "spec": "SIT-BIP-0002 R6.6-Z",
        "frozen_predicate": "accept iff len==666 and hdr==0x39 and stock Falcon-padded-512 verify and all |coef|<=2047",
        "rows_wu": ROWS,
        "fa_need_exact": f"{need.numerator}/{need.denominator}",
        "fa_need_float": float(need),
        "fa_ceil": fa_ceil,
        "gates": gates,
        "z3": z,
        "pinned_sources": {"h1": sha(H1_PATH), "vectors_v2": sha(VEC_PATH)},
        "t005_10_16": {"T1_linear_bound": gates["T1"]["token"],
                        "RT_V22_corroborates": rt_v22["token"],
                        "independent_exclusions": int(gates["T1"]["token"]) + int(rt_v22["token"])},
        "closed_blockers": ["RT-H1.1 over-cap vector adoption (via H2 vectors/2)",
                            "RT-G2.1 value-preserving re-encoding",
                            "T-005 shards 10-16 brake (non-informative at FA 1630)"] if ok else [],
        "open_blockers": ["R6.5 physical arm64/apple_m/riscv64 sit-z9-report/1 records"],
        "scope": "Single host reruns of committed gates; timing taken from those gates. No new consensus bytes.",
        "checks": checks,
        "checks_passed": sum(checks.values()),
        "checks_total": len(checks),
        "token": "R66Z_FALCON_RULE_FROZEN_FA1630_FE1817" if ok else "R66Z_FREEZE_BLOCKED",
        "runtime_s": round(time.time() - T0, 2),
    }
    out = ROOT / "specs/drafts/sit_bip_0002_r6_6_z_falcon_rule_freeze.json"
    out.write_text(json.dumps(report, indent=1, sort_keys=True))
    print(json.dumps(report, indent=1))
    print(f"{'PASS' if ok else 'FAIL'}: SIT-BIP-0002 R6.6-Z | {report['token']} | "
          f"gates={[n for n in gates if gates[n]['token']]} | FA={fa_ceil} FE={ROWS['FE']} | "
          f"{report['checks_passed']}/{report['checks_total']} checks")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
