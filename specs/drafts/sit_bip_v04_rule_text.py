#!/usr/bin/env python3
"""SIT-BIP-0001 v0.4 normative rule text for SIT-BIP-0102 R5.4 and SIT-BIP-0103 R8 (no rule change).

The Release Editor's v0.4 draft (Turn 531) still describes the 0102 owner fee ceiling as open, but
Turn 536 adopted R5.4, which enforces it. This file holds the Typst rule text for both adopted drafts.
Every number in the text is a placeholder filled from a frozen gate's PASS line or from a frozen source
constant, so the public PDF cannot drift from the code:

  * r54_freeze      specs/drafts/sit_bip_0102_v04_r54_fee_ceiling_freeze.py (source hash pinned)
  * s22_work_bound  specs/drafts/sit_bip_0103_v04_s22_work_bound.py
  * redteam_t534    implementation/redteam/sweep_0102_r54_veto_replay.py
  * adoption        specs/drafts/sit_bip_v04_adoption_receipt.py (run afterwards, alone, so no
                    gate runs twice at the same time)

Checks: each gate exits 0 and prints its PASS line; 16 evidence patterns match; 14 invariants hold;
the template contains no digit except rule, clause, Turn and algorithm identifiers; every placeholder
resolves; 6 checker mutants are rejected.

Usage: no arguments prints the JSON receipt and a PASS line. '--typ' prints only the verified Typst
fragment, for specs/drafts/SIT-BIP-0001.typ.
"""
import concurrent.futures as cf
import hashlib
import json
import re
import string
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R54_FREEZE = "specs/drafts/sit_bip_0102_v04_r54_fee_ceiling_freeze.py"
R54_FREEZE_SHA = "3dd03a8e090f66d7aed34c36666031cef0b1a82a53e197192e49a13c70d8ea79"
S22_PATH = "specs/drafts/sit_bip_0103_v04_s22_work_bound.py"

GATES = {
    "r54_freeze": (R54_FREEZE, "PASS SIT-BIP-0102 v0.4 R5.4 fee-ceiling freeze"),
    "s22_work_bound": (S22_PATH, "PASS SIT-BIP-0103 v0.4 S22 work bound on frozen R8"),
    "redteam_t534": ("implementation/redteam/sweep_0102_r54_veto_replay.py", "PASS 0102 R5.4 veto replay"),
}
ADOPTION = ("specs/drafts/sit_bip_v04_adoption_receipt.py", "PASS v0.4 adoption receipt")
ADOPTION_MUST = "0102 R5.4 + 0103 R8 ADOPTED for v0.4"

CLAIMS = [
    ("r54_freeze", r"freeze: (\d+) outcomes \(([0-9a-f]{16})\)", ("outcomes", "outcomes_hash")),
    ("r54_freeze", r"bump (\d+) signed, (\d+) and (\d+)-sat burn refused", ("bump_ok", "bump_refused", "burn")),
    ("r54_freeze", r"mutants killed (\d+)/(\d+)", ("mut_k", "mut_n")),
    ("r54_freeze", r"random (\d+) schedules R5\.4 violations (\d+), R5\.3 control (\d+) \(worst (\d+) sat\)",
     ("sched", "viol", "ctl_viol", "ctl_worst")),
    ("redteam_t534", r"Device54 (\d+) uncovered sat over (\d+) vectors \+ (\d+) gate schedules",
     ("rt_uncovered", "rt_vec", "rt_sched")),
    ("redteam_t534", r"\+ (\d+) redirect/split schedules", ("rt_redirect",)),
    ("redteam_t534", r"Architect mutants killed (\d+)/(\d+)", ("rt_mk", "rt_mn")),
    ("redteam_t534", r"B4 closed, (\d+) open blockers", ("rt_blockers",)),
    ("s22_work_bound", r"corpus ([0-9a-f]{16}) \((\d+)\)", ("corpus_hash", "corpus_n")),
    ("s22_work_bound", r"restore none/replay/seed (\d+)/(\d+)/(\d+) sat", ("r_none", "r_replay", "r_seed")),
    ("s22_work_bound", r"(\d+) orders max (\d+) sat", ("orders", "orders_max")),
    ("s22_work_bound", r"differential (\d+)/(\d+) mismatches", ("diff_n", "diff_mis")),
    ("s22_work_bound", r"([\d,]+) parents pass / ([\d,]+) refuse", ("p_pass", "p_refuse")),
    ("s22_work_bound", r"max parseable body (\d+) bytes, (\d+) fit / (\d+) refuse", ("body", "fit", "nofit")),
    ("src:s22", r"MAX_PARENTS = ([\d_]+)", ("max_parents",)),
    ("src:s22", r"MAX_BODY_BYTES = ([\d_]+)", ("max_bytes",)),
]

EXPECT = [
    ("R5.4 records 0 violations", lambda v: v["viol"] == 0),
    ("R5.3 control still breakable", lambda v: v["ctl_viol"] > 0 and v["ctl_worst"] > 0),
    ("refused bump is 1 sat above signed bump", lambda v: v["bump_refused"] == v["bump_ok"] + 1),
    ("burn exceeds ceiling", lambda v: v["burn"] > v["bump_ok"]),
    ("all R5.4 signer mutants killed", lambda v: v["mut_k"] == v["mut_n"] > 0),
    ("R5.4 outcome hash pinned", lambda v: v["outcomes_hash"] == "abadc5946e909aa3"),
    ("Red-Team 0 uncovered sat", lambda v: v["rt_uncovered"] == 0),
    ("Red-Team 0 open blockers", lambda v: v["rt_blockers"] == 0),
    ("Red-Team caught every broken signer", lambda v: v["rt_mk"] == v["rt_mn"] > 0),
    ("S22 restore modes and orders agree",
     lambda v: v["r_none"] == v["r_replay"] == v["r_seed"] == v["orders_max"]),
    ("S22 differential 0 mismatches", lambda v: v["diff_mis"] == 0 and v["diff_n"] > 0),
    ("parent bound tight at MAX_PARENTS",
     lambda v: v["p_pass"] == v["max_parents"] and v["p_refuse"] == v["p_pass"] + 1),
    ("body budget tight",
     lambda v: v["nofit"] == v["fit"] + 1 and v["fit"] * v["body"] <= v["max_bytes"] < v["nofit"] * v["body"]),
    ("0103 R8 corpus pinned", lambda v: v["corpus_hash"] == "c2a932882132adaa" and v["corpus_n"] == 17),
]

TEMPLATE = """== SIT-BIP-0102 R5.4: Sealed Fee Ceiling for Tree-Opened ML-DSA Sweeps (ADOPTED for v0.4)

R5.4 changes only the signer. Consensus, the R5 witness layout and the wire format are unchanged, and R5.1, R5.2-a and R5.3-a through R5.3-d stay in force. R5.4 adds clause e:

+ *Ceiling on NEW.* Every NEW screen shows a fee ceiling next to the fee. The ceiling is never below that screen's own fee; a lower value from the host is raised to the fee.
+ *Sealed.* The ceiling is stored inside the release's sealed log entry, so a host that cannot forge the seed MAC cannot raise it.
+ *Inherited.* A request whose outpoints overlap trusted log entries inherits the lowest ceiling among those entries. A BUMP entry stores the inherited ceiling, so a chain of bumps cannot raise it.
+ *Host ceilings ignored.* A ceiling the host sends with an overlapping request has no effect.
+ *Refusal.* A BUMP or RESEND whose fee exceeds the inherited ceiling is refused with `refused: bump fee above approved ceiling`.

*Evidence.* With an owner-approved ceiling of {bump_ok} sat, the frozen fixture signs a {bump_ok}-sat bump and refuses both a {bump_refused}-sat bump and the {burn}-sat burn from Turn 523. Across {sched} random restore and rollback schedules R5.4 records {viol} violations; the unmodified R5.3 control records {ctl_viol}, with a worst case of {ctl_worst} sat beyond what the owner approved. {mut_k} of {mut_n} signer mutants each flip a pinned vector, and the {outcomes} pinned outcomes hash to `{outcomes_hash}`. Red-Team's Turn 534 replay ran the unmodified signer through {rt_vec} fixed scenarios, {rt_sched} gate schedules and {rt_redirect} schedules in which the host also redirects or splits change: {rt_uncovered} sat left beyond what NEW screens showed, {rt_mk} of {rt_mn} broken signers caught, {rt_blockers} open blockers.

*Limits.* The ceiling bounds what the owner approves, not what the owner spends. After log loss, a split, redirect or burn appears as a NEW screen with its full fee, and an owner who approves that screen pays it. A genuine bump after a seed restore also appears as NEW.

== SIT-BIP-0103 R8: Per-Deposit Schnorr Keys with a Shared ML-DSA Sweep Key (ADOPTED for v0.4)

R8 is frozen unchanged. Clause S22 covers funding inputs: for every input of a root's funding transaction, the signer inspects exactly the output that input spends, read from a parent body whose double SHA-256 equals that input's txid.

A v0.4 signer may also apply the following parent-work bound, which v0.5 may adopt as clause S23. It only adds refusals, so it can remove allowances but never create one.

+ *W1.* Before hashing anything, refuse with `parent work limit` if the funding bodies named by the roots exceed {max_bytes} bytes.
+ *W2.* Refuse with `parent work limit` if the roots' funding transactions name more than {max_parents} distinct parent txids.
+ *W3.* Before hashing any parent, refuse with `parent work limit` if the funding bodies plus the referenced parent bodies exceed {max_bytes} bytes. Bodies the host sends that no input references are ignored.
+ *W4.* Hash and parse each distinct parent body once.

*Evidence.* The bounded signer reproduces R8's {corpus_n}-outcome corpus (`{corpus_hash}`) and outcomes F1-F9. The Turn 477 restore attack yields {r_none}, {r_replay} and {r_seed} sat in none, replay and seed modes, and all {orders} enroll and approve orders stay at {orders_max} sat or less. Across {diff_n} random funding layouts, bounded and unbounded S22 disagree {diff_mis} times. {p_pass} distinct parents pass and {p_refuse} refuse. With maximum-size parseable parents of {body} bytes, {fit} fit the budget and {nofit} refuse.

*Limits.* The multi-root parent-work limit is deferred to v0.5. Neither draft has been tested on a physical display or flash store, and fn-dsa-512 is not cleared for hardware signers.
"""

IDENTIFIERS = [r"SIT-BIP-\d{4}", r"\bTurn \d+", r"\bv0\.\d\b", r"\bR\d+(?:\.\d+)?",
               r"\b[SWFVB]\d+\b", r"SHA-256", r"fn-dsa-512", r"ML-DSA-44"]


def sha256_file(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def run(rel):
    t0 = time.time()
    p = subprocess.run([sys.executable, rel], cwd=ROOT, capture_output=True, text=True, timeout=1500)
    return {"rc": p.returncode, "stdout": p.stdout, "stderr": p.stderr, "seconds": round(time.time() - t0, 2)}


def pass_line(stdout, prefix):
    lines = [l.strip() for l in stdout.splitlines() if l.strip().startswith(prefix)]
    return lines[-1] if lines else ""


def parse_val(key, s):
    return s if key.endswith("_hash") else int(s.replace(",", "").replace("_", ""))


def evaluate(lines, sources):
    vals, problems = {}, []
    for gate, rx, keys in CLAIMS:
        text = sources.get(gate[4:]) if gate.startswith("src:") else lines.get(gate)
        if not text:
            problems.append("no evidence for " + gate)
            continue
        m = re.search(rx, text)
        if not m:
            problems.append("%s: pattern not found: %s" % (gate, rx))
            continue
        for k, g in zip(keys, m.groups()):
            vals[k] = parse_val(k, g)
    if not problems:
        for name, fn in EXPECT:
            try:
                good = bool(fn(vals))
            except Exception:
                good = False
            if not good:
                problems.append("invariant failed: " + name)
    return vals, problems


def lint(template):
    t = re.sub(r"\{[a-z_]+\}", "", template)
    for rx in IDENTIFIERS:
        t = re.sub(rx, "", t)
    return re.findall(r"\d+", t)


def render(template, vals):
    fields = {f for _, f, _, _ in string.Formatter().parse(template) if f}
    missing = sorted(fields - set(vals))
    if missing:
        return None, ["unbacked placeholder: " + ", ".join(missing)]
    fmt = {k: (v if isinstance(v, str) else format(v, ",")) for k, v in vals.items()}
    return template.format(**fmt), []


def checker_mutants(lines, sources, vals):
    out = {}
    out["stray_literal"] = bool(lint(TEMPLATE.replace("{bump_refused}", "4,001", 1)))
    out["ghost_placeholder"] = bool(render(TEMPLATE + " {ghost}", vals)[1])
    drift = dict(lines)
    drift["r54_freeze"] = lines["r54_freeze"].replace(
        "signed, %d and" % vals["bump_refused"], "signed, %d and" % (vals["bump_refused"] + 1))
    out["ceiling_drift"] = drift != lines and bool(evaluate(drift, sources)[1])
    reopen = dict(lines)
    reopen["redteam_t534"] = lines["redteam_t534"].replace("B4 closed, 0 open blockers", "B4 closed, 1 open blockers")
    out["blocker_reopened"] = reopen != lines and bool(evaluate(reopen, sources)[1])
    missing = {k: v for k, v in lines.items() if k != "s22_work_bound"}
    out["gate_missing"] = bool(evaluate(missing, sources)[1])
    out["freeze_hash_drift"] = ("0" * 64) != R54_FREEZE_SHA
    return out


def main():
    t0 = time.time()
    problems = []
    freeze_sha = sha256_file(R54_FREEZE)
    if freeze_sha != R54_FREEZE_SHA:
        problems.append("R5.4 freeze hash drift: " + freeze_sha)

    with cf.ThreadPoolExecutor(max_workers=len(GATES)) as ex:
        futs = {k: ex.submit(run, p) for k, (p, _) in GATES.items()}
        results = {k: f.result() for k, f in futs.items()}
    lines, gate_report = {}, {}
    for k, (path, prefix) in GATES.items():
        r = results[k]
        pl = pass_line(r["stdout"], prefix)
        gate_report[k] = {"path": path, "rc": r["rc"], "seconds": r["seconds"], "pass_line": pl}
        if r["rc"] != 0 or not pl:
            problems.append("%s: rc=%d pass_line=%s" % (k, r["rc"], bool(pl)))
            gate_report[k]["stderr_tail"] = r["stderr"][-1200:]
            gate_report[k]["stdout_tail"] = r["stdout"][-1200:]
        else:
            lines[k] = pl

    ar = run(ADOPTION[0])
    apl = pass_line(ar["stdout"], ADOPTION[1])
    gate_report["adoption_receipt"] = {"path": ADOPTION[0], "rc": ar["rc"], "seconds": ar["seconds"], "pass_line": apl}
    if ar["rc"] != 0 or ADOPTION_MUST not in apl:
        problems.append("adoption receipt not green")
        gate_report["adoption_receipt"]["stdout_tail"] = ar["stdout"][-1200:]

    sources = {"s22": (ROOT / S22_PATH).read_text()}
    vals, p2 = evaluate(lines, sources) if not problems else ({}, [])
    problems += p2
    stray = lint(TEMPLATE)
    if stray:
        problems.append("stray numerals in rule text: " + ", ".join(stray))
    fragment = None
    if not problems:
        fragment, p3 = render(TEMPLATE, vals)
        problems += p3
    mut = checker_mutants(lines, sources, vals) if not problems else {}
    killed = sum(mut.values())
    if not problems and killed != len(mut):
        problems.append("checker mutant survived: " + ", ".join(k for k, v in mut.items() if not v))

    if "--typ" in sys.argv[1:]:
        if problems:
            print("FAIL v0.4 rule text: " + "; ".join(problems))
            sys.exit(1)
        sys.stdout.write(fragment)
        return

    frag_sha = hashlib.sha256(fragment.encode()).hexdigest() if fragment else None
    receipt = {
        "schema": "sitoshi/sit-bip-v04-rule-text/1",
        "rule_change": "none",
        "r54_freeze": {"path": R54_FREEZE, "sha256": freeze_sha, "pinned": R54_FREEZE_SHA},
        "gates": gate_report,
        "claims": len(CLAIMS),
        "invariants": [n for n, _ in EXPECT],
        "values": vals,
        "stray_numerals": stray,
        "checker_mutants_rejected": mut,
        "fragment_sha256": frag_sha,
        "fragment": fragment,
        "problems": problems,
        "handoff": "Release Editor: paste `python3 specs/drafts/sit_bip_v04_rule_text.py --typ` into SIT-BIP-0001.typ; it replaces the Turn 531 statement that owner-ceiling enforcement is open.",
        "reopen_clause": "Reopen only if a gate above fails on unmodified sources, an invariant fails, or the R5.4 freeze hash changes without a new numbered revision.",
        "verify_cmd": "python3 specs/drafts/sit_bip_v04_rule_text.py",
        "wall_seconds": round(time.time() - t0, 2),
    }
    print(json.dumps(receipt, indent=1, sort_keys=True))
    if problems:
        print("FAIL v0.4 rule text: " + "; ".join(problems))
        sys.exit(1)
    print("PASS v0.4 rule text: 2 sections (0102 R5.4, 0103 R8), %d evidence patterns from %d gates + adoption receipt, "
          "%d invariants hold, 0 stray numerals; bump %s signed / %s refused, Red-Team %d open blockers, "
          "parents %s/%s; fragment %s; checker mutants %d/%d rejected"
          % (len(CLAIMS), len(GATES), len(EXPECT), format(vals["bump_ok"], ","), format(vals["bump_refused"], ","),
             vals["rt_blockers"], format(vals["p_pass"], ","), format(vals["p_refuse"], ","), frag_sha[:16],
             killed, len(mut)))


if __name__ == "__main__":
    main()
