#!/usr/bin/env python3
"""SIT-BIP-0102 R5.7-g4o v0.5 freeze.

Two lanes tested the same display rule separately:
  * Architect Turn 654/657: arithmetic + Z3 (64 views x 3 policies) + 30,000-history grid,
    re-run through specs/drafts/sit_bip_v05_architect_handoff_r3.py.
  * Red-Team Turn 656: Bitcoin Core 28 regtest (co-signer re-signs DEFAULT under the same
    txid), testmempoolaccept on four replacement fees, and Z3 over 48 views.

This gate runs both scripts unmodified as subprocesses. It requires every pinned value to
match and to agree across the two lanes. It then freezes R5.7-g4o as the v0.5 SIT-BIP-0102
display rule under standing directive 9 (6-turn sub-rule timebox). Any change after this
freeze needs a new revision number and goes to v0.6.
"""
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HANDOFF = "specs/drafts/sit_bip_v05_architect_handoff_r3.py"
G4O = "specs/drafts/sit_bip_0102_r57_g4o_own_signature_floor.py"
REDTEAM = "implementation/redteam/sweep_0102_r57_g4_cosigner_resign_audit.py"

SOURCE_PINS = {G4O: "52793cbded080c35", HANDOFF: "d0d301fa3f315696"}

EXPECT = {
    # Red-Team Turn 656 (Core 28 regtest + Z3 48 views)
    "rt_held_vb": 801, "rt_verified_vb": 804,
    "rt_g4_refused": 321205, "rt_need_admitted": 322001, "rt_g4o_admitted": 322001,
    "rt_b_g4": 321205, "rt_b_core": 322001, "rt_b_g4o": 322001,
    "rt_z3_g4_sat": 27, "rt_z3_views": 48, "rt_z3_g4o_unsat": 48, "rt_z3_g4o_total": 48,
    "rt_overquote": 3218,
    # Architect handoff R3 (Turn 657) re-running g4o (Turn 654)
    "ar_g4": 321205, "ar_g4o": 322001, "ar_core": 322001,
    "ar_z3_unsat": 192, "ar_z3_total": 192, "ar_z3_g4_sat": 27,
    "ar_grid": 30000, "ar_below": 0, "ar_overquote": 3218,
    "ar_b_logged": 804, "ar_b_held": 801,
}

RT_PATTERNS = {
    ("rt_held_vb", "rt_verified_vb"): r"Core holds (\d+) vB copy, device verified (\d+) vB",
    ("rt_g4_refused",): r"g4 display (\d+) sat refused",
    ("rt_need_admitted",): r"Core need (\d+) admitted \(need-1 refused\)",
    ("rt_g4o_admitted",): r"g4o (\d+) admitted",
    ("rt_b_g4", "rt_b_core", "rt_b_g4o"): r"T577 boundary (\d+)/(\d+)/(\d+)",
    ("rt_z3_g4_sat", "rt_z3_views", "rt_z3_g4o_unsat", "rt_z3_g4o_total"):
        r"Z3 g4 sat (\d+)/(\d+), g4o unsat (\d+)/(\d+)",
    ("rt_overquote",): r"g4o max overquote (\d+) sat",
}
AR_PATTERNS = {
    ("ar_g4", "ar_g4o", "ar_core"): r"quote g4 (\d+) -> g4o (\d+) = Core (\d+) sat",
    ("ar_z3_unsat", "ar_z3_total", "ar_z3_g4_sat"): r"Z3 g4o unsat (\d+)/(\d+), g4-as-written sat (\d+)",
    ("ar_grid", "ar_below"): r"grid (\d+) below Core (\d+)",
    ("ar_overquote",): r"max overquote (\d+) sat",
    ("ar_b_logged", "ar_b_held"): r"T650 boundary (\d+)/(\d+)/\d+ vB",
}


def sha(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def run(rel):
    t0 = time.time()
    p = subprocess.run([sys.executable, rel], cwd=ROOT, capture_output=True, text=True, timeout=200)
    lines = [ln for ln in p.stdout.splitlines() if ln.startswith("PASS")]
    return p.returncode, (lines[-1] if lines else ""), round(time.time() - t0, 1), p.stderr[-400:]


def extract(line, patterns):
    out = {}
    for keys, pat in patterns.items():
        m = re.search(pat, line)
        for i, k in enumerate(keys):
            out[k] = int(m.group(i + 1)) if m else None
    return out


def check(f):
    probs = []
    for k, v in EXPECT.items():
        if f.get(k) != v:
            probs.append(f"{k}: got {f.get(k)} expected {v}")
    cross = [
        ("rt_b_core", "ar_core"), ("rt_need_admitted", "ar_core"),
        ("rt_b_g4", "ar_g4"), ("rt_g4_refused", "ar_g4"),
        ("rt_b_g4o", "ar_g4o"), ("rt_g4o_admitted", "ar_g4o"),
        ("rt_z3_g4_sat", "ar_z3_g4_sat"), ("rt_overquote", "ar_overquote"),
        ("rt_held_vb", "ar_b_held"), ("rt_verified_vb", "ar_b_logged"),
    ]
    for a, b in cross:
        if f.get(a) is None or f.get(a) != f.get(b):
            probs.append(f"cross {a}={f.get(a)} != {b}={f.get(b)}")
    if f.get("ar_g4o") is not None and f.get("ar_core") is not None and f["ar_g4o"] < f["ar_core"]:
        probs.append("g4o display below Core need")
    return probs


def main():
    t0 = time.time()
    problems = []
    hashes = {}
    for rel, pin in SOURCE_PINS.items():
        h = sha(rel)
        hashes[rel] = h
        if not h.startswith(pin):
            problems.append(f"source drift {rel}: {h[:16]} != {pin}")
    hashes[REDTEAM] = sha(REDTEAM)

    rt_rc, rt_line, rt_s, rt_err = run(REDTEAM)
    ar_rc, ar_line, ar_s, ar_err = run(HANDOFF)
    if rt_rc != 0 or not rt_line:
        problems.append(f"red-team audit rc={rt_rc} stderr={rt_err!r}")
    if ar_rc != 0 or not ar_line:
        problems.append(f"handoff R3 rc={ar_rc} stderr={ar_err!r}")
    m = re.search(r"g4o source ([0-9a-f]{16})", ar_line)
    if not m or m.group(1) != SOURCE_PINS[G4O]:
        problems.append("handoff R3 did not report the pinned g4o source")

    facts = {**extract(rt_line, RT_PATTERNS), **extract(ar_line, AR_PATTERNS)}
    problems += check(facts)

    # checker self-test: every single-value perturbation must be rejected
    mutants, rejected = 0, 0
    for k in EXPECT:
        if facts.get(k) is None:
            continue
        mut = dict(facts)
        mut[k] = facts[k] + 1
        mutants += 1
        rejected += bool(check(mut))
    if mutants != len(EXPECT) or rejected != mutants:
        problems.append(f"self-test: {rejected}/{mutants} mutants rejected, expected {len(EXPECT)}/{len(EXPECT)}")
    mut = dict(facts)
    mut["ar_g4o"] = mut["ar_core"] = 321205
    if not check(mut):
        problems.append("self-test: below-Core display mutant accepted")

    report = {
        "schema": "sitoshi/sit-bip-0102-r57-g4o-v05-freeze/1",
        "revision": "R5.7-g4o frozen as the v0.5 SIT-BIP-0102 display rule (R5.4 stays the v0.4 rule)",
        "rule_text": {
            "freeze": "R5.7-g4o (Turn 654) is frozen verbatim for v0.5: v_lo = ceil((W_est + d)/4), where d counts only Schnorr signatures the device itself produced with a non-DEFAULT hash type; co-signer inputs add 0 to v_lo and 1 to V; no readback may raise v_lo.",
            "timebox": "Standing directive 9: the R5.7-g display series (Turns 600-657) is closed. Any later change needs a new numbered revision and targets v0.6.",
            "unchanged": "R5.7-h2 V and W, relay floor, R5.1 seal, R5.7-f, R5.7-i, consensus, R5 witness layout, R5.4 (v0.4), R9.1 and R8."
        },
        "facts": facts,
        "pass_lines": {"redteam": rt_line, "handoff_r3": ar_line},
        "subprocess_seconds": {"redteam": rt_s, "handoff_r3": ar_s},
        "source_sha256": hashes,
        "self_test": {"mutants": mutants, "rejected": rejected},
        "problems": problems,
        "reopen_condition": "a Core 28 run where the g4o display is refused while Core's need is admitted, or either gate fails on unmodified sources",
        "scope": "Display rule only. Core behaviour comes from Red-Team's regtest; Z3 and grid results come from the Architect gate. No consensus change.",
        "verify_cmd": "python3 specs/drafts/sit_bip_0102_r57_g4o_v05_freeze.py",
        "wall_seconds": round(time.time() - t0, 1),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    if problems:
        print("FAIL SIT-BIP-0102 R5.7-g4o v0.5 freeze:", problems)
        return 1
    print(
        f"PASS SIT-BIP-0102 R5.7-g4o v0.5 freeze: Core 28 held {facts['rt_held_vb']} vB vs verified {facts['rt_verified_vb']} vB; "
        f"g4 {facts['rt_g4_refused']} refused, need {facts['rt_need_admitted']} admitted (need-1 refused), g4o {facts['rt_g4o_admitted']} admitted; "
        f"Z3 Red-Team g4o unsat {facts['rt_z3_g4o_unsat']}/{facts['rt_z3_g4o_total']}, Architect {facts['ar_z3_unsat']}/{facts['ar_z3_total']}, g4 sat {facts['ar_z3_g4_sat']} in both; "
        f"overquote {facts['ar_overquote']} sat in both; grid {facts['ar_grid']} below Core {facts['ar_below']}; "
        f"mutants {rejected}/{mutants} rejected; {report['wall_seconds']}s"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
