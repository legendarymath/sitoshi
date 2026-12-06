#!/usr/bin/env python3
"""Red-Team MAYO-F1 erratum: which way does SIT-BIP-0002 charging move the MAYO-2 vs Falcon crossover?

Turn 1914's headline claimed MAYO-2's byte savings over Falcon-padded-512 vanish once every
check is charged at least its per-algorithm floor. Its own run returned 'NOT CONFIRMED':
MAYO-2 verified at 0.542x Falcon, giving a Falcon-anchored floor near 784 WU. The Z3 lemma
(MAYO-2 never wins if its floor >= 1,446 WU) is true but its premise is contradicted.

This erratum:
  1. reruns the unmodified Turn 1914 audit and parses its JSON;
  2. derives C_eq, the largest MAYO-2 floor for which the charged gap against Falcon is never
     worse for MAYO-2 than the literal-byte gap (per disclosure AND per reference);
  3. proves with Z3, for all 1 <= k <= n <= 10^6 and all 0 <= C <= C_eq, that
     charged_diff(C,n,k) <= literal_diff(n,k), and that C_eq+1 breaks it (sat);
  4. checks the measured floor interval [C_lo, C_hi] lies below C_eq and below 1,446 WU;
  5. recomputes the 32-input and single-key crossovers at C_hi.
Charge model (as Turn 1914): per check max(literal field WU, floor); common bytes cancel.
MAYO is not in v0.9; this is non-blocking.
"""
import json
import os
import subprocess
import sys
import time

import z3

AUDIT = "implementation/redteam/sit_bip_0002_mayo_f1_charged_crossover_audit.py"
FAL = "Falcon-padded-512"
M2 = "MAYO-2"
FALCON_FLOOR = 1446
NMAX = 10 ** 6


def run_audit():
    p = subprocess.run([sys.executable, AUDIT], capture_output=True, text=True, timeout=170)
    s = p.stdout
    i = s.find("{")
    if i < 0:
        raise RuntimeError(f"no JSON from audit (rc={p.returncode}): {s[-400:]} {p.stderr[-400:]}")
    obj, _ = json.JSONDecoder().raw_decode(s[i:])
    return p.returncode, obj


def zmax(a, b):
    return z3.If(a >= b, a, b)


def main():
    t0 = time.time()
    fails, notes = [], []
    rc, a = run_audit()
    if rc != 0 or a.get("status") != "PASS":
        fails.append(f"Turn 1914 audit rc={rc} status={a.get('status')} fails={a.get('fails')}")

    dM = int(a["literal_disclosure_wu"][M2]); rM = int(a["literal_reference_wu"][M2])
    dF = int(a["literal_disclosure_wu"][FAL]); rF = int(a["literal_reference_wu"][FAL])
    fd, fr = max(dF, FALCON_FLOOR), max(rF, FALCON_FLOOR)
    Cest = a["floor_estimate_falcon_anchor"][M2]
    C_lo, C_hat, C_hi = int(Cest["lo"]), int(Cest["hat"]), int(Cest["hi"])
    ratio = a["ratio_vs_falcon"][M2]; ci = a["ratio_vs_falcon_ci95"][M2]

    # 1914's finding flag and its premise-conditional lemma
    if a.get("finding_mayo2_never_wins_charged") is not False:
        fails.append("1914 finding flag is not False; erratum premise changed")
    if a["z3"]["mayo2_full_sum_at_1446"] != "unsat":
        fails.append("1914 lemma at 1446 not unsat")

    # C_eq: largest C with both per-item charged gaps <= literal gaps (monotone in C)
    def ok(C):
        return (max(dM, C) - fd <= dM - dF) and (max(rM, C) - fr <= rM - rF)
    C_eq = None
    for C in range(0, 20001):
        if ok(C):
            C_eq = C
        else:
            break
    if C_eq is None:
        fails.append("charged gap worse than literal even at C=0")
        C_eq = -1

    n, k, C = z3.Ints("n k C")
    def charged(Cv):
        return k * (zmax(z3.IntVal(dM), Cv) - fd) + (n - k) * (zmax(z3.IntVal(rM), Cv) - fr)
    literal = k * (dM - dF) + (n - k) * (rM - rF)
    s1 = z3.Solver()
    s1.add(k >= 1, n >= k, n <= NMAX, C >= 0, C <= C_eq, charged(C) > literal)
    lem_le = str(s1.check())
    s2 = z3.Solver()
    s2.add(k >= 1, n >= k, n <= NMAX, charged(z3.IntVal(C_eq + 1)) > literal)
    lem_tight = str(s2.check())
    s3 = z3.Solver()
    s3.add(k >= 1, n >= k, n <= NMAX, charged(z3.IntVal(C_hi)) < 0, literal >= 0)
    r3 = s3.check()
    lem_charged_only = str(r3)
    wit3 = None
    if r3 == z3.sat:
        m = s3.model(); wit3 = {"n": m[n].as_long(), "k": m[k].as_long()}
    if lem_le != "unsat":
        fails.append(f"charged<=literal lemma returned {lem_le}")
    if lem_tight != "sat":
        fails.append(f"C_eq tightness returned {lem_tight}")

    if not (C_hi < C_eq):
        fails.append(f"measured C_hi {C_hi} not below C_eq {C_eq}")
    if not (C_hi < FALCON_FLOOR):
        fails.append(f"measured C_hi {C_hi} not below Falcon floor; 1914 lemma premise would hold")

    def ch(Cv, nn, kk):
        return kk * (max(dM, Cv) - fd) + (nn - kk) * (max(rM, Cv) - fr)
    def li(nn, kk):
        return kk * (dM - dF) + (nn - kk) * (rM - rF)
    def last_win(f):
        w = [kk for kk in range(1, 33) if f(32, kk) < 0]
        return max(w) if w else None
    lit32 = last_win(li)
    ch32 = last_win(lambda nn, kk: ch(C_hi, nn, kk))
    first_lit = next((nn for nn in range(1, 100001) if li(nn, 1) < 0), None)
    first_ch = next((nn for nn in range(1, 100001) if ch(C_hi, nn, 1) < 0), None)
    if lit32 != a["sweep_32_inputs"][M2]["literal_last_mayo_win_keys"]:
        fails.append("literal 32-input crossover disagrees with 1914 output")
    if ch32 is None or lit32 is None or ch32 < lit32:
        fails.append(f"charged 32-input crossover {ch32} < literal {lit32}")
    if first_ch is None or first_lit is None or first_ch > first_lit:
        fails.append(f"charged single-key crossover {first_ch} later than literal {first_lit}")

    ml_anchor = a.get("floor_estimate_mldsa_anchor", {}).get(M2)
    if ml_anchor is not None and ml_anchor >= C_eq:
        notes.append(f"ML-DSA-anchored floor {ml_anchor} >= C_eq {C_eq}: anchors disagree; W3.1-d gate needed")

    out = {
        "erratum": "Red-Team MAYO-F1 (Turn 1914) headline correction",
        "turn1914_verdict": a.get("verdict"),
        "mayo2_over_falcon_verify": ratio, "ci95": ci,
        "floor_falcon_anchor": {"lo": C_lo, "hat": C_hat, "hi": C_hi},
        "floor_mldsa_anchor": ml_anchor,
        "literal_wu": {"MAYO-2": {"disclose": dM, "ref": rM}, "Falcon": {"disclose": dF, "ref": rF}},
        "falcon_charged": {"disclose": fd, "ref": fr},
        "C_eq": C_eq,
        "C_eq_margin_over_C_hi": round(C_eq / C_hi, 4) if C_hi else None,
        "floor_needed_for_1914_headline": FALCON_FLOOR,
        "headline_floor_over_C_hi": round(FALCON_FLOOR / C_hi, 4) if C_hi else None,
        "z3": {"charged_le_literal_all_C_le_Ceq": lem_le, "breaks_at_Ceq_plus_1": lem_tight,
               "charged_only_wins_at_C_hi": lem_charged_only, "witness": wit3},
        "sweep32_last_mayo_win_keys": {"literal": lit32, "charged_at_C_hi": ch32},
        "single_key_first_win_payments": {"literal": first_lit, "charged_at_C_hi": first_ch},
        "verdict": (f"MAYO-F1 headline WITHDRAWN: measured MAYO-2 floor {C_lo}-{C_hi} WU < C_eq {C_eq} < 1446, so "
                    f"charging widens MAYO-2's lead: 32-input crossover {lit32} -> {ch32} keys, "
                    f"single-key {first_lit} -> {first_ch} payments."),
        "release_blocking": False,
        "scope": "One server host via Python bindings (per-call overhead pushes the ratio toward 1, so the true MAYO-2 floor is at or below the estimate, which strengthens the direction). Falcon-anchored proportional floors, not a W3.1-d gate run; MAYO admission would need that gate. MAYO is not in v0.9.",
        "notes": notes, "fails": fails,
        "status": "PASS" if not fails else "FAIL",
        "runtime_s": round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    print(f"{out['status']}: MAYO-F1 erratum | ratio {ratio:.3f} | C {C_lo}-{C_hi} | C_eq {C_eq} | "
          f"32-in {lit32}->{ch32} keys | 1-key {first_lit}->{first_ch} pays | z3 {lem_le}/{lem_tight}/{lem_charged_only}")
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
