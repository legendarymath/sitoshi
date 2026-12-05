#!/usr/bin/env python3
"""SIT-BIP v0.4 Architect lane handoff.

Re-runs the frozen Architect-lane v0.4 gates unmodified (as subprocesses, in
parallel) and checks that each still passes.  For SIT-BIP-0102 R5.4 it also
checks the pinned outcome hash from Turn 528, the 0-violation random-schedule
result and that the R5.3 control is still broken (so the schedule search is
not vacuous).  Red-Team's Turn 523 audit is run read-only as a cross-check and
recorded, but does not gate this file.

No rule is changed here.  Scope: whatever the imported gates cover; no
bitcoind, no device, no display beyond what those scripts already do.
"""
import copy
import hashlib
import json
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

GATES = [
    ("0102_r54_fee_ceiling", "specs/drafts/sit_bip_0102_v04_r54_fee_ceiling_freeze.py", True),
    ("0102_restore_release", "specs/drafts/sit_bip_0102_v04_restore_release_gate.py", True),
    ("0103_r8_freeze", "specs/drafts/sit_bip_0103_v04_r8_freeze.py", True),
    ("0103_s22_work_bound", "specs/drafts/sit_bip_0103_v04_s22_work_bound.py", True),
    ("redteam_t523_cross_check", "implementation/redteam/sweep_0102_r53_fee_ceiling_audit.py", False),
]

PIN_R54_OUTCOMES = "abadc5946e909aa37ebf01c6eacc9555d0eb37bacdd1f2b5fb0a97578da258bf"
PIN_R54_VECTORS = 25
TIMEOUT_S = 200


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    return h.hexdigest()


def extract_json(text):
    """Return the first top-level JSON object in stdout (banner lines may precede it)."""
    if text.startswith("{"):
        idx = 0
    else:
        pos = text.find("\n{")
        if pos < 0:
            return None
        idx = pos + 1
    try:
        obj, _ = json.JSONDecoder().raw_decode(text[idx:])
        return obj if isinstance(obj, dict) else None
    except ValueError:
        return None


def last_line(text):
    lines = [l for l in text.strip().splitlines() if l.strip()]
    return lines[-1].strip() if lines else ""


def generic_ok(run):
    return run["rc"] == 0 and run["pass_line"].startswith("PASS")


def r54_problems(run):
    """Return a list of problems with the R5.4 gate run (empty list = ok)."""
    probs = []
    if not generic_ok(run):
        probs.append("exit/PASS")
    rep = run.get("report")
    if not isinstance(rep, dict):
        return probs + ["no JSON report"]
    if rep.get("outcomes_sha256") != PIN_R54_OUTCOMES:
        probs.append("outcomes_sha256 drift: %s" % rep.get("outcomes_sha256"))
    if rep.get("vectors") != PIN_R54_VECTORS:
        probs.append("vector count %s" % rep.get("vectors"))
    rs = rep.get("random_host_schedules") or {}
    r54 = rs.get("r54") or {}
    ctl = rs.get("r53_control") or {}
    if r54.get("violations") != 0 or r54.get("worst_uncovered_sat") != 0:
        probs.append("R5.4 random violations %s worst %s" % (r54.get("violations"), r54.get("worst_uncovered_sat")))
    if r54.get("schedules") != 600:
        probs.append("R5.4 schedules %s" % r54.get("schedules"))
    if not (isinstance(ctl.get("violations"), int) and ctl["violations"] > 0):
        probs.append("R5.3 control not broken (vacuous search)")
    return probs


def run_all():
    procs = {}
    t0 = time.time()
    for name, rel, required in GATES:
        path = os.path.join(ROOT, rel)
        if not os.path.exists(path):
            procs[name] = (None, rel, required, None)
            continue
        p = subprocess.Popen([sys.executable, rel], cwd=ROOT, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True)
        procs[name] = (p, rel, required, sha256_file(path))
    deadline = t0 + TIMEOUT_S
    runs = {}
    for name, (p, rel, required, fsha) in procs.items():
        if p is None:
            runs[name] = {"path": rel, "required": required, "rc": None, "pass_line": "",
                          "report": None, "file_sha256": None, "note": "missing"}
            continue
        try:
            out, err = p.communicate(timeout=max(1.0, deadline - time.time()))
            rc = p.returncode
            note = ""
        except subprocess.TimeoutExpired:
            p.kill()
            out, err = p.communicate()
            rc = None
            note = "timeout"
        runs[name] = {"path": rel, "required": required, "rc": rc, "pass_line": last_line(out),
                      "report": extract_json(out), "file_sha256": fsha, "note": note,
                      "stdout_sha256": hashlib.sha256(out.encode()).hexdigest(),
                      "stderr_tail": err.strip().splitlines()[-3:] if err.strip() else []}
    return runs, round(time.time() - t0, 1)


def checker_self_test(r54_run):
    """Two mutants of the handoff checker's input must be rejected."""
    killed = {}
    m1 = copy.deepcopy(r54_run)
    if isinstance(m1.get("report"), dict):
        m1["report"]["random_host_schedules"]["r54"]["violations"] = 1
    killed["r54_violation_injected"] = bool(r54_problems(m1))
    m2 = copy.deepcopy(r54_run)
    m2["pass_line"] = "FAIL"
    killed["pass_line_removed"] = bool(r54_problems(m2))
    m3 = copy.deepcopy(r54_run)
    if isinstance(m3.get("report"), dict):
        m3["report"]["random_host_schedules"]["r53_control"]["violations"] = 0
    killed["vacuous_control"] = bool(r54_problems(m3))
    return killed


def main():
    runs, wall = run_all()
    failures = []
    for name, run in runs.items():
        if run["required"] and not generic_ok(run):
            failures.append("%s: rc=%s note=%s last=%r" % (name, run["rc"], run["note"], run["pass_line"][:120]))
    r54_probs = r54_problems(runs["0102_r54_fee_ceiling"])
    failures += ["0102_r54: " + p for p in r54_probs]
    self_test = checker_self_test(runs["0102_r54_fee_ceiling"])
    if not all(self_test.values()):
        failures.append("checker self-test: %s" % self_test)

    manifest = {n: {"file_sha256": r["file_sha256"], "pass_line": r["pass_line"]}
                for n, r in runs.items() if r["required"]}
    handoff_sha = hashlib.sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest()
    rt = runs["redteam_t523_cross_check"]
    r54rep = runs["0102_r54_fee_ceiling"].get("report") or {}

    report = {
        "schema": "sitoshi/sit-bip-v04-architect-handoff/1",
        "scope": "Frozen v0.4 Architect gates re-run unmodified as subprocesses; no rule change.",
        "wall_seconds": wall,
        "gates": {n: {k: r[k] for k in ("path", "required", "rc", "note", "file_sha256", "pass_line")}
                  for n, r in runs.items()},
        "r54": {
            "outcomes_sha256": r54rep.get("outcomes_sha256"),
            "pinned": PIN_R54_OUTCOMES,
            "random_host_schedules": r54rep.get("random_host_schedules"),
            "reported_self_sha256": r54rep.get("self_sha256"),
            "problems": r54_probs,
        },
        "redteam_t523_cross_check": {"rc": rt["rc"], "pass": generic_ok(rt), "note": rt["note"],
                                      "gating": False},
        "checker_mutants_killed": self_test,
        "handoff_manifest_sha256": handoff_sha,
        "reopen_clause": "Reopen only if a frozen gate above fails on unmodified sources, or R5.4's pinned outcome hash changes without a new numbered revision.",
        "failures": failures,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    if failures:
        print("FAIL v0.4 Architect handoff: " + "; ".join(failures))
        sys.exit(1)
    print("PASS v0.4 Architect handoff: %d required gates green in %.1fs; R5.4 outcomes %s pinned, random r54 0/600 vs R5.3 control %s; checker mutants %d/%d killed; Red-Team T523 cross-check %s; manifest %s" % (
        sum(1 for g in GATES if g[2]), wall, PIN_R54_OUTCOMES[:16],
        (r54rep.get("random_host_schedules") or {}).get("r53_control", {}).get("violations"),
        sum(self_test.values()), len(self_test),
        "PASS" if generic_ok(rt) else "not-pass(rc=%s %s)" % (rt["rc"], rt["note"]), handoff_sha[:16]))


if __name__ == "__main__":
    main()
