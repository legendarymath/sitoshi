#!/usr/bin/env python3
"""SIT-BIP v0.5 Architect lane handoff.

Re-runs the two frozen Architect-lane v0.5 gates unmodified (as parallel
subprocesses) and checks the numbers each reports, not just its exit code:

  * SIT-BIP-0102 R5.7-g4 display freeze (Turn 636; closes Red-Team Turn 600)
  * SIT-BIP-0103 R9 S23 signer freeze   (Turn 631; closes Red-Team Turn 609)

A checker self-test then changes six copies of the reports and requires each
one to be rejected, so the pinned checks cannot pass trivially.

No rule is changed here.  R5.4 and R8 remain the adopted v0.4 rules.  Scope:
whatever the two gates cover (Python device models, Z3, host liboqs); no
bitcoind, no hardware.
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
    ("0102_r57_g4", "specs/drafts/sit_bip_0102_r57_g4_display_freeze.py"),
    ("0103_r9_freeze", "specs/drafts/sit_bip_0103_v05_r9_freeze.py"),
]
TIMEOUT_S = 210

# Pins taken from the Turn 636 and Turn 631 RunPod outputs.
G4_W_EST = 3204
G4_BOUNDARY = (321205, 322001, 322001)
G4_Z3_TOTAL = 96          # 32 device views x 3 relay policies
G4_GRID_CASES = 30000
R9_SOURCE = "ba1bcd0651a6ec6bbf04aa72e53be9bcd4e35d18adc4c407229aff464afaf567"
R8_CORPUS = "c2a932882132adaa9c4fc35590a58c463ab9ae8788de2f9315f5fbd33791937a"
R8_VECTORS = 17
R9_LAYOUTS = 9
R9_REFUSALS = 5
R9_DIFF_CASES = 300
R9_FROZEN_PREFIX = "9681beb4a7f0b841"
R9_ONE_FLIP_MUTANTS = ("no_L1", "no_L2", "no_W2", "no_W13")

DEFERRED_V06 = {
    "rule": "S24 candidate: refuse a funding or parent body unless 3*stripped_len + total_len <= 4,000,000 and, if the witness flag is set, at least one witness stack is non-empty",
    "evidence": "Red-Team Turn 630 (2,890 B superfluous-witness body, 4,008,655 WU padded body); Benchmarker Turn 633 early weight preflight",
    "why_not_v0_5": "R9 W1-W3 already caps all distinct bodies at 4,000,000 bytes combined, and the T table bounds hashing at 2x those bytes, so one padded body cannot push total work above the frozen bound. The check refuses bodies Core would not carry; it does not change any accepted honest enroll.",
}


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def extract_json(text):
    """First top-level JSON object in stdout (banner lines may precede it)."""
    idx = 0 if text.startswith("{") else text.find("\n{") + 1
    if idx == 0 and not text.startswith("{"):
        return None
    try:
        obj, _ = json.JSONDecoder().raw_decode(text[idx:])
        return obj if isinstance(obj, dict) else None
    except ValueError:
        return None


def last_line(text):
    lines = [l for l in text.strip().splitlines() if l.strip()]
    return lines[-1].strip() if lines else ""


def base_problems(run):
    probs = []
    if run.get("rc") != 0:
        probs.append("rc=%s %s" % (run.get("rc"), run.get("note", "")))
    if not str(run.get("pass_line", "")).startswith("PASS"):
        probs.append("no PASS line")
    if not isinstance(run.get("report"), dict):
        probs.append("no JSON report")
    return probs


def g4_problems(run):
    probs = base_problems(run)
    rep = run.get("report")
    if not isinstance(rep, dict):
        return probs
    if rep.get("w_est_wu") != G4_W_EST:
        probs.append("W_est %s" % rep.get("w_est_wu"))
    b = rep.get("g2_boundary_turn600") or {}
    got = (b.get("quote_logged_n_sat"), b.get("g4_n_sat"), b.get("core_need_sat"))
    if got != G4_BOUNDARY:
        probs.append("Turn 600 boundary %s" % (got,))
    z = rep.get("g4_z3") or {}
    total = (z.get("device_views") or 0) * len(z.get("policies") or [])
    if total != G4_Z3_TOTAL:
        probs.append("Z3 case count %s" % total)
    t = z.get("tally") or {}
    for pol in ("g4", "readback"):
        if (t.get(pol) or {}).get("unsat") != G4_Z3_TOTAL:
            probs.append("%s not unsat on all %d cases: %s" % (pol, G4_Z3_TOTAL, t.get(pol)))
    for mut in ("quote", "mutant_drop_cosigner_from_V"):
        m = t.get(mut) or {}
        if not (isinstance(m.get("sat"), int) and m["sat"] > 0) or m.get("unknown"):
            probs.append("mutant %s not detected: %s" % (mut, m))
    g = rep.get("g5_history_grid") or {}
    bc = g.get("below_core") or {}
    if g.get("cases") != G4_GRID_CASES:
        probs.append("grid cases %s" % g.get("cases"))
    if bc.get("g4") != 0 or bc.get("readback") != 0:
        probs.append("grid below Core %s" % bc)
    if not (isinstance(bc.get("quote"), int) and bc["quote"] > 0):
        probs.append("grid vacuous: quote log never below Core")
    return probs


def r9_problems(run):
    probs = base_problems(run)
    rep = run.get("report")
    if not isinstance(rep, dict):
        return probs
    if rep.get("r9_source_sha256") != R9_SOURCE:
        probs.append("R9 source %s" % rep.get("r9_source_sha256"))
    if rep.get("r8_corpus_sha256") != R8_CORPUS or rep.get("r8_corpus_vectors") != R8_VECTORS:
        probs.append("R8 corpus %s/%s" % (rep.get("r8_corpus_sha256"), rep.get("r8_corpus_vectors")))
    lay = rep.get("layouts") or {}
    if len(lay) != R9_LAYOUTS:
        probs.append("layout count %d" % len(lay))
    refusals = 0
    for k, r in lay.items():
        enrolled = r.get("outcome") == "enrolled"
        if not enrolled:
            refusals += 1
            if r.get("sealed_unchanged") is not True:
                probs.append("refusal %s changed sealed state" % k)
        if not (isinstance(r.get("hashed_bytes"), int) and isinstance(r.get("provided_body_bytes"), int)
                and r["hashed_bytes"] <= 2 * r["provided_body_bytes"]):
            probs.append("layout %s breaks 2x hash bound" % k)
    if refusals != R9_REFUSALS:
        probs.append("refusals %d" % refusals)
    cm = rep.get("clause_mutants") or {}
    for name in R9_ONE_FLIP_MUTANTS:
        if len((cm.get(name) or {}).get("flips") or {}) != 1:
            probs.append("mutant %s flips %s" % (name, (cm.get(name) or {}).get("flips")))
    not_ = cm.get("no_T") or {}
    if not_.get("flips") or not not_.get("hash_bound_broken"):
        probs.append("no_T mutant %s" % not_)
    d = rep.get("differential_fresh_seed") or {}
    if d.get("cases") != R9_DIFF_CASES or d.get("mismatch_count") != 0 or d.get("r9_bound_violations") != 0:
        probs.append("differential %s" % {k: d.get(k) for k in ("cases", "mismatch_count", "r9_bound_violations")})
    if not str(rep.get("frozen_corpus_sha256", "")).startswith(R9_FROZEN_PREFIX):
        probs.append("frozen corpus %s" % rep.get("frozen_corpus_sha256"))
    return probs


CHECKERS = {"0102_r57_g4": g4_problems, "0103_r9_freeze": r9_problems}


def run_all():
    t0 = time.time()
    procs = {}
    for name, rel in GATES:
        path = os.path.join(ROOT, rel)
        if not os.path.exists(path):
            procs[name] = (None, rel, None)
            continue
        p = subprocess.Popen([sys.executable, rel], cwd=ROOT, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True)
        procs[name] = (p, rel, sha256_file(path))
    runs = {}
    for name, (p, rel, fsha) in procs.items():
        if p is None:
            runs[name] = {"path": rel, "rc": None, "note": "missing", "pass_line": "", "report": None,
                          "file_sha256": None}
            continue
        try:
            out, err = p.communicate(timeout=max(1.0, t0 + TIMEOUT_S - time.time()))
            rc, note = p.returncode, ""
        except subprocess.TimeoutExpired:
            p.kill()
            out, err = p.communicate()
            rc, note = None, "timeout"
        runs[name] = {"path": rel, "rc": rc, "note": note, "pass_line": last_line(out),
                      "report": extract_json(out), "file_sha256": fsha,
                      "stderr_tail": err.strip().splitlines()[-3:] if err.strip() else []}
    return runs, round(time.time() - t0, 1)


def checker_self_test(runs):
    """Each changed copy of a passing report must be rejected."""
    def mutate(name, fn):
        m = copy.deepcopy(runs[name])
        try:
            fn(m)
        except (KeyError, TypeError, AttributeError):
            return True  # report shape missing: the real check already fails
        return bool(CHECKERS[name](m))

    def g4_below(m):
        m["report"]["g5_history_grid"]["below_core"]["g4"] = 1

    def g4_boundary(m):
        m["report"]["g2_boundary_turn600"]["g4_n_sat"] = 321205

    def g4_vacuous(m):
        m["report"]["g4_z3"]["tally"]["quote"]["sat"] = 0

    def r9_source(m):
        m["report"]["r9_source_sha256"] = "0" * 64

    def r9_mismatch(m):
        m["report"]["differential_fresh_seed"]["mismatch_count"] = 1

    def r9_sealed(m):
        lay = m["report"]["layouts"]
        k = next(k for k, r in lay.items() if r["outcome"] != "enrolled")
        lay[k]["sealed_unchanged"] = False

    return {
        "g4_history_below_core": mutate("0102_r57_g4", g4_below),
        "g4_boundary_reverted_to_quote": mutate("0102_r57_g4", g4_boundary),
        "g4_quote_mutant_undetected": mutate("0102_r57_g4", g4_vacuous),
        "r9_source_changed": mutate("0103_r9_freeze", r9_source),
        "r9_differential_mismatch": mutate("0103_r9_freeze", r9_mismatch),
        "r9_refusal_mutates_state": mutate("0103_r9_freeze", r9_sealed),
    }


def main():
    runs, wall = run_all()
    problems = {n: CHECKERS[n](r) for n, r in runs.items()}
    failures = ["%s: %s" % (n, p) for n, ps in problems.items() for p in ps]
    self_test = checker_self_test(runs)
    if not all(self_test.values()):
        failures.append("checker self-test: %s" % self_test)

    manifest = {n: {"file_sha256": r["file_sha256"], "pass_line": r["pass_line"]} for n, r in runs.items()}
    handoff_sha = hashlib.sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest()
    g4 = runs["0102_r57_g4"].get("report") or {}
    r9 = runs["0103_r9_freeze"].get("report") or {}
    report = {
        "schema": "sitoshi/sit-bip-v05-architect-handoff/1",
        "scope": "Frozen v0.5 Architect gates re-run unmodified as subprocesses; no rule change. R5.4 and R8 remain v0.4.",
        "wall_seconds": wall,
        "gates": {n: {k: r.get(k) for k in ("path", "rc", "note", "file_sha256", "pass_line", "stderr_tail")}
                  for n, r in runs.items()},
        "pinned_checks": {
            "0102_r57_g4": {"w_est_wu": G4_W_EST, "turn600_boundary_sat": list(G4_BOUNDARY),
                            "z3_cases": G4_Z3_TOTAL, "grid_cases": G4_GRID_CASES,
                            "reported_grid_below_core": (g4.get("g5_history_grid") or {}).get("below_core"),
                            "reported_max_overquote_sat": (g4.get("g6_overquote_1000_1000") or {}).get("max_sat")},
            "0103_r9_freeze": {"r9_source_sha256": R9_SOURCE, "r8_corpus_sha256": R8_CORPUS,
                               "refusals": R9_REFUSALS, "differential_cases": R9_DIFF_CASES,
                               "frozen_corpus_prefix": R9_FROZEN_PREFIX,
                               "reported_frozen_corpus_sha256": r9.get("frozen_corpus_sha256")},
        },
        "problems": problems,
        "checker_mutants_rejected": self_test,
        "blockers_closed": ["Red-Team Turn 600 (R5.7 logged-vsize underquote) by R5.7-g4",
                            "Red-Team Turn 609 (S23 per-root parent meter) by R9"],
        "deferred_v0_6": DEFERRED_V06,
        "handoff_manifest_sha256": handoff_sha,
        "reopen_clause": "Reopen only if either frozen gate fails on unmodified sources or a pinned value above changes without a new numbered revision.",
        "verify_cmd": "python3 specs/drafts/sit_bip_v05_architect_handoff.py",
        "source_sha256": sha256_file(os.path.abspath(__file__)),
        "failures": failures,
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if failures:
        print("FAIL v0.5 Architect handoff: " + "; ".join(failures)[:4000])
        sys.exit(1)
    print("PASS v0.5 Architect handoff: 2 frozen gates green in %.1fs; g4 boundary %d/%d/%d sat, Z3 %d/%d unsat, "
          "grid %d below Core 0; R9 source %s corpus %s (%d), %d refusals keep state, %d-enroll differential 0 "
          "mismatches; checker mutants %d/%d rejected; manifest %s"
          % (wall, G4_BOUNDARY[0], G4_BOUNDARY[1], G4_BOUNDARY[2], G4_Z3_TOTAL, G4_Z3_TOTAL, G4_GRID_CASES,
             R9_SOURCE[:16], R8_CORPUS[:16], R8_VECTORS, R9_REFUSALS, R9_DIFF_CASES,
             sum(self_test.values()), len(self_test), handoff_sha[:16]))


if __name__ == "__main__":
    main()
