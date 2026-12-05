#!/usr/bin/env python3
"""SIT-BIP-0001 v0.5 rule text for SIT-BIP-0102 R5.7-g4o and SIT-BIP-0103 R9.1 (no rule change).

The frozen v0.5 rules are already gated:
  * specs/drafts/sit_bip_0102_r57_g4o_v05_freeze.py  (Turn 660; re-runs Red-Team's Core 28 audit
    from Turn 656 and the Architect handoff R3 from Turn 657)
  * specs/drafts/sit_bip_v05_architect_handoff_r2.py (Turn 652; re-runs the R9.1 gate from Turn 647)

This file runs both, one after the other so no gate runs twice at once. It reads 29 pinned values
from their PASS lines and copies the frozen g4o sentence from the freeze report. It then fills a
Typst template in which every number is a placeholder. Checks: both gates exit 0; every pin
matches; relational invariants hold; the template contains no digit except rule, clause, Turn,
version and tool-name identifiers (Core 28, Z3); the stray-digit check is itself self-tested on
templates with planted numbers; the rendered fragment uses Typst markup characters only inside raw
spans; every single-value mutant is rejected.

The Release Editor can check the v0.5 text against the .typ source without a PDF reader
(Turn 659 failed because the pod has neither fitz nor pypdf).

Usage: no arguments prints the JSON receipt and a PASS line. '--typ' prints only the verified Typst
fragment.
"""
import hashlib
import json
import re
import string
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FREEZE = "specs/drafts/sit_bip_0102_r57_g4o_v05_freeze.py"
HANDOFF_R2 = "specs/drafts/sit_bip_v05_architect_handoff_r2.py"

CLAIMS = [
    (FREEZE, r"Core 28 held (\d+) vB vs verified (\d+) vB", ("held", "verified")),
    (FREEZE, r"g4 (\d+) refused, need (\d+) admitted \(need-1 refused\), g4o (\d+) admitted",
     ("g4", "need", "g4o")),
    (FREEZE, r"Z3 Red-Team g4o unsat (\d+)/(\d+), Architect (\d+)/(\d+), g4 sat (\d+) in both",
     ("rt_unsat", "rt_total", "ar_unsat", "ar_total", "g4_sat")),
    (FREEZE, r"overquote (\d+) sat in both", ("overquote",)),
    (FREEZE, r"grid (\d+) below Core (\d+)", ("grid", "below")),
    (FREEZE, r"mutants (\d+)/(\d+) rejected", ("fz_k", "fz_n")),
    (HANDOFF_R2, r"corpus ([0-9a-f]{16}) \((\d+)\)", ("corpus_hash", "corpus_n")),
    (HANDOFF_R2, r"R9 max (\d+) \(refuses (\d+) B\), R9\.1 max (\d+) \((\d+) B\)",
     ("r9_max", "r9_refuse", "r91_max", "r91_bytes")),
    (HANDOFF_R2, r"fan-out (\d+) roots compared (\d+) vs (\d+) B", ("fan_roots", "fan_cmp", "fan_naive")),
    (HANDOFF_R2, r"identity mutants (\d+)/(\d+)", ("id_k", "id_n")),
    (HANDOFF_R2, r"diffs (\d+)\+(\d+) (\d+) mismatches", ("diff_a", "diff_b", "diff_mis")),
]

EXPECT = {
    # g4o freeze (Turn 660)
    "held": 801, "verified": 804, "g4": 321205, "need": 322001, "g4o": 322001,
    "rt_unsat": 48, "rt_total": 48, "ar_unsat": 192, "ar_total": 192, "g4_sat": 27,
    "overquote": 3218, "grid": 30000, "below": 0, "fz_k": 24, "fz_n": 24,
    # R9.1 via handoff R2 (Turn 652)
    "corpus_hash": "c2a932882132adaa", "corpus_n": 17,
    "r9_max": 30, "r9_refuse": 2033849, "r91_max": 60, "r91_bytes": 3936394,
    "fan_roots": 1024, "fan_cmp": 65605, "fan_naive": 67507545,
    "id_k": 3, "id_n": 3, "diff_a": 300, "diff_b": 300, "diff_mis": 0,
}

RELATIONS = [
    ("g4o display equals Core need", lambda v: v["g4o"] == v["need"]),
    ("g4 display below Core need", lambda v: v["g4"] < v["need"]),
    ("Core held a smaller copy than the device checked", lambda v: v["held"] < v["verified"]),
    ("g4o unsat in every view", lambda v: v["rt_unsat"] == v["rt_total"] and v["ar_unsat"] == v["ar_total"]),
    ("old g4 text breakable", lambda v: v["g4_sat"] > 0),
    ("no history quotes below Core", lambda v: v["below"] == 0 and v["grid"] > 0),
    ("freeze self-test complete", lambda v: v["fz_k"] == v["fz_n"] > 0),
    ("R9.1 enrolls more than R9", lambda v: v["r91_max"] > v["r9_max"] and v["r91_bytes"] > v["r9_refuse"]),
    ("identity cache compares fewer bytes", lambda v: v["fan_cmp"] < v["fan_naive"]),
    ("differential clean", lambda v: v["diff_mis"] == 0 and v["diff_a"] + v["diff_b"] > 0),
    ("identity mutants all caught", lambda v: v["id_k"] == v["id_n"] > 0),
]

TEMPLATE = """== SIT-BIP-0102 R5.7-g4o: replacement-fee display (v0.5)

Before a fee bump, the signing device shows the fee the replacement needs. R5.7-g4 let the device count a co-signer's signatures toward the size of the copy Bitcoin Core holds. A txid commits to no witness bytes, so a co-signer could re-sign with DEFAULT and Core could hold a smaller copy than the one the device checked. R5.7-g4o counts only the device's own signatures. Frozen rule text (Architect Turn 654, frozen in Turn 660):

`$g4o_rule`

Evidence. In a Bitcoin Core 28 regtest (Red-Team Turn 656), Core held a $held vB copy while the device had checked $verified vB. Core refused the R5.7-g4 display of $g4 sat and admitted $need sat, which is the R5.7-g4o display; one satoshi less was refused. Z3 found R5.7-g4o unsatisfiable in $rt_unsat of $rt_total Red-Team views and $ar_unsat of $ar_total Architect checks, while the old R5.7-g4 text was satisfiable in $g4_sat views. Across $grid signing histories R5.7-g4o never quoted below Core ($below cases). Its largest overquote was $overquote sat.

== SIT-BIP-0103 R9.1: enrollment meter for chained funding (v0.5)

R9.1 is frozen R9 plus clause S23-c (Architect Turn 647). A funding body that appears in more than one deposit's chain counts once, and byte identity is tested once per txid. Frozen R9 counted chained change twice and refused at $r9_refuse distinct bytes, after $r9_max bodies. R9.1 enrolls $r91_max bodies ($r91_bytes distinct bytes) and matched the R8 reference in $diff_total differential cases with $diff_mis mismatches. On a $fan_roots-root fan-out it compares $fan_cmp bytes instead of $fan_naive.

Scope. Both rules change wallet behaviour only. Consensus, the R5 witness layout and the v0.4 rules (R5.4, R8) are unchanged.
"""

# Identifiers that legitimately carry digits. Tool names (Core 28, Z3) are names, not measured values.
ALLOWED_TOKENS = [
    r"\$[a-z][a-z0-9_]*",
    r"Core 28",
    r"\bZ3\b",
    r"SIT-BIP-\d{4}",
    r"R\d+(?:\.\d+)*(?:-g\d+o?)?",
    r"S\d+-c",
    r"Turn \d+",
    r"v0\.\d",
]

# Planted literals the stray-digit check must catch (self-test of the checker itself).
STRAY_PLANTS = [" 322,001 sat", " (Z31)", " 3218 sat"]


def sha(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def run(rel):
    t0 = time.time()
    p = subprocess.run([sys.executable, rel], cwd=ROOT, capture_output=True, text=True, timeout=230)
    lines = [ln for ln in p.stdout.splitlines() if ln.startswith("PASS")]
    return p, (lines[-1] if lines else ""), round(time.time() - t0, 1)


def extract(lines):
    vals, missing = {}, []
    for src, pat, keys in CLAIMS:
        m = re.search(pat, lines.get(src, ""))
        if not m:
            missing.append(f"{src}: /{pat}/")
        for i, k in enumerate(keys):
            g = m.group(i + 1) if m else None
            vals[k] = int(g) if g is not None and g.isdigit() and k != "corpus_hash" else g
    return vals, missing


def check(v):
    probs = [f"pin {k}: got {v.get(k)!r} expected {e!r}" for k, e in EXPECT.items() if v.get(k) != e]
    for name, fn in RELATIONS:
        try:
            ok = fn(v)
        except (TypeError, KeyError):
            ok = False
        if not ok:
            probs.append(f"relation: {name}")
    return probs


def template_stray_digits(text):
    s = text
    for pat in ALLOWED_TOKENS:
        s = re.sub(pat, "", s)
    return re.findall(r"\d+", s)


def typst_markup_problems(text):
    outside = re.sub(r"`[^`\n]*`", "", text)
    return sorted({c for c in "$#@_*<" if c in outside})


def main():
    typ_only = "--typ" in sys.argv[1:]
    t0 = time.time()
    problems = []
    lines, seconds, freeze_report = {}, {}, {}
    for rel in (FREEZE, HANDOFF_R2):
        p, line, s = run(rel)
        lines[rel], seconds[rel] = line, s
        if p.returncode != 0 or not line:
            problems.append(f"{rel} rc={p.returncode} stderr={p.stderr[-300:]!r}")
        if rel == FREEZE and line:
            out = p.stdout
            try:
                freeze_report = json.loads(out[out.find("{"):out.rfind("\nPASS")])
            except ValueError as e:
                problems.append(f"freeze report not JSON: {e}")

    rule = (freeze_report.get("rule_text") or {}).get("freeze", "")
    for must in ("only Schnorr signatures the device itself produced", "no readback may raise v_lo"):
        if must not in rule:
            problems.append(f"frozen g4o sentence missing: {must!r}")
    if "`" in rule:
        problems.append("frozen g4o sentence contains a backtick")
    if freeze_report.get("problems"):
        problems.append(f"freeze report problems: {freeze_report.get('problems')}")

    vals, missing = extract(lines)
    problems += [f"pattern missing {m}" for m in missing]
    problems += check(vals)

    stray = template_stray_digits(TEMPLATE)
    if stray:
        problems.append(f"template stray digits: {stray}")

    # self-test of the stray-digit checker: every planted literal must be caught
    stray_plants_caught = 0
    for plant in STRAY_PLANTS:
        if template_stray_digits(TEMPLATE + plant):
            stray_plants_caught += 1
        else:
            problems.append(f"self-test: stray-digit check missed planted {plant!r}")

    fragment = ""
    if not missing:
        fmt = {k: (f"{v:,}" if isinstance(v, int) else v) for k, v in vals.items()}
        fmt["diff_total"] = f"{vals['diff_a'] + vals['diff_b']:,}"
        fmt["g4o_rule"] = rule
        try:
            fragment = string.Template(TEMPLATE).substitute(fmt)
        except (KeyError, ValueError) as e:
            problems.append(f"placeholder unresolved: {e}")
        bad = typst_markup_problems(fragment)
        if bad:
            problems.append(f"Typst markup outside raw spans: {bad}")
        for needle in ("322,001", "321,205", "3,936,394", "2,033,849"):
            if needle not in fragment:
                problems.append(f"rendered fragment lacks {needle}")

    # checker self-test: every single-value perturbation must be rejected
    mutants = rejected = 0
    if not missing:
        for k, v in EXPECT.items():
            mut = dict(vals)
            mut[k] = v + 1 if isinstance(v, int) else "x" + v[1:]
            mutants += 1
            rejected += bool(check(mut))
        mut = dict(vals)
        mut["g4o"] = vals["need"] - 1
        if not check(mut):
            problems.append("self-test: below-Core display mutant accepted")
        if mutants != len(EXPECT) or rejected != mutants:
            problems.append(f"self-test {rejected}/{mutants}")

    if typ_only:
        if problems:
            print("FAIL v0.5 rule text:", problems, file=sys.stderr)
            return 1
        print(fragment, end="")
        return 0

    report = {
        "schema": "sitoshi/sit-bip-v05-rule-text/1",
        "rules": {
            "SIT-BIP-0102": "R5.7-g4o display rule (frozen Turn 660; R5.4 stays v0.4)",
            "SIT-BIP-0103": "R9.1 = frozen R9 + S23-c (Turn 647; R8 stays v0.4)",
        },
        "values": vals,
        "pass_lines": lines,
        "subprocess_seconds": seconds,
        "source_sha256": {FREEZE: sha(FREEZE), HANDOFF_R2: sha(HANDOFF_R2), "self": sha("specs/drafts/sit_bip_v05_rule_text.py")},
        "fragment_sha256": hashlib.sha256(fragment.encode()).hexdigest() if fragment else None,
        "fragment_chars": len(fragment),
        "template_stray_digits": stray,
        "stray_digit_self_test": {"planted": len(STRAY_PLANTS), "caught": stray_plants_caught},
        "self_test": {"mutants": mutants, "rejected": rejected},
        "problems": problems,
        "not_adopted": "Turn 658 history-free fallback quote: g4o is frozen; any change needs a new revision and targets v0.6.",
        "scope": "Rule text only. No rule change, no consensus change. Values come from gate PASS lines.",
        "verify_cmd": "python3 specs/drafts/sit_bip_v05_rule_text.py",
        "wall_seconds": round(time.time() - t0, 1),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    if problems:
        print("FAIL v0.5 rule text:", problems)
        return 1
    print(
        f"PASS v0.5 rule text: g4o {vals['g4']} refused / {vals['need']} admitted = g4o {vals['g4o']} sat, "
        f"Z3 {vals['rt_unsat']}/{vals['rt_total']} + {vals['ar_unsat']}/{vals['ar_total']}; "
        f"R9.1 {vals['r91_max']} bodies ({vals['r91_bytes']} B) vs R9 {vals['r9_max']}, diffs {vals['diff_a'] + vals['diff_b']} "
        f"mismatches {vals['diff_mis']}; pins {len(EXPECT)}; stray digits 0 (plants {stray_plants_caught}/{len(STRAY_PLANTS)} caught); "
        f"mutants {rejected}/{mutants} rejected; "
        f"fragment {report['fragment_sha256'][:16]} ({len(fragment)} chars); {report['wall_seconds']}s"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
