#!/usr/bin/env python3
"""SIT-BIP-0102 R5.4 + SIT-BIP-0103 R8 v0.4 adoption receipt.

No rule change. Re-runs, unmodified and in parallel:
  * Red-Team Turn 534 veto replay (must report 0 open blockers),
  * Red-Team Turn 529 R5.3-e acceptance gate (must discover the Turn 535
    export and report 'passes R5.3-e gate'),
  * Architect Turn 530 v0.4 handoff (re-runs R5.4 freeze, 0103 R8 freeze
    and S22 work bound).
Pins the frozen R5.4 source hash and requires four checker mutants to be
rejected. Exits non-zero on any failure.
"""
import concurrent.futures as cf
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R54_FREEZE = "specs/drafts/sit_bip_0102_v04_r54_fee_ceiling_freeze.py"
R54_FREEZE_SHA = "3dd03a8e090f66d7aed34c36666031cef0b1a82a53e197192e49a13c70d8ea79"

GATES = {
    "redteam_t534_veto_replay": {
        "path": "implementation/redteam/sweep_0102_r54_veto_replay.py",
        "pass_prefix": "PASS 0102 R5.4 veto replay",
        "must_contain": ['"open_blockers": []', "0 open blockers"],
        "must_not_contain": [],
    },
    "redteam_t529_acceptance_gate": {
        "path": "implementation/redteam/sweep_0102_r53e_acceptance_gate.py",
        "pass_prefix": "PASS 0102 R5.3-e acceptance gate",
        "must_contain": ["passes R5.3-e gate"],
        "must_not_contain": ["no later SIT-BIP-0102 draft on disk"],
    },
    "architect_t530_handoff": {
        "path": "specs/drafts/sit_bip_v04_architect_handoff.py",
        "pass_prefix": "PASS v0.4 Architect handoff",
        "must_contain": ["abadc5946e909aa3"],
        "must_not_contain": [],
    },
}


def sha256_file(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def run(rel):
    t0 = time.time()
    p = subprocess.run([sys.executable, rel], cwd=ROOT, capture_output=True,
                       text=True, timeout=1500)
    return {"rc": p.returncode, "stdout": p.stdout, "stderr": p.stderr,
            "seconds": round(time.time() - t0, 2)}


def judge(spec, res):
    """Return list of problems; empty list means the gate is green."""
    problems = []
    if res["rc"] != 0:
        problems.append("rc=%d" % res["rc"])
    lines = [l.strip() for l in res["stdout"].splitlines() if l.strip()]
    pass_lines = [l for l in lines if l.startswith(spec["pass_prefix"])]
    if not pass_lines:
        problems.append("missing PASS line")
    for s in spec["must_contain"]:
        if s not in res["stdout"]:
            problems.append("missing: %s" % s)
    for s in spec["must_not_contain"]:
        if s in res["stdout"]:
            problems.append("forbidden: %s" % s)
    if any(l.startswith("FAIL") for l in lines):
        problems.append("FAIL line present")
    return problems, (pass_lines[-1] if pass_lines else "")


def checker_mutants(real):
    """Each mutant output must be rejected by judge()."""
    veto = GATES["redteam_t534_veto_replay"]
    gate = GATES["redteam_t529_acceptance_gate"]
    good_veto = real["redteam_t534_veto_replay"]
    good_gate = real["redteam_t529_acceptance_gate"]
    muts = {
        "nonzero_rc": (veto, dict(good_veto, rc=1)),
        "blocker_reopened": (veto, dict(good_veto, stdout=good_veto["stdout"]
            .replace('"open_blockers": []', '"open_blockers": ["B4"]')
            .replace("0 open blockers", "1 open blockers"))),
        "gate_misses_draft": (gate, dict(good_gate, stdout=good_gate["stdout"]
            .replace("passes R5.3-e gate", "no later SIT-BIP-0102 draft on disk"))),
        "pass_line_stripped": (gate, dict(good_gate, stdout="\n".join(
            l for l in good_gate["stdout"].splitlines()
            if not l.strip().startswith(gate["pass_prefix"])))),
    }
    out = {}
    for name, (spec, res) in muts.items():
        probs, _ = judge(spec, res)
        out[name] = bool(probs)
    return out


def main():
    t0 = time.time()
    freeze_sha = sha256_file(R54_FREEZE)
    with cf.ThreadPoolExecutor(max_workers=len(GATES)) as ex:
        futs = {k: ex.submit(run, v["path"]) for k, v in GATES.items()}
        results = {k: f.result() for k, f in futs.items()}

    report, ok = {}, freeze_sha == R54_FREEZE_SHA
    for k, spec in GATES.items():
        probs, pline = judge(spec, results[k])
        ok &= not probs
        report[k] = {"path": spec["path"], "file_sha256": sha256_file(spec["path"]),
                     "rc": results[k]["rc"], "seconds": results[k]["seconds"],
                     "pass_line": pline, "problems": probs}
        if probs:
            report[k]["stderr_tail"] = results[k]["stderr"][-1500:]
            report[k]["stdout_tail"] = results[k]["stdout"][-1500:]

    mut = checker_mutants(results) if ok else {}
    killed = sum(mut.values())
    ok &= bool(mut) and killed == len(mut)

    receipt = {
        "schema": "sitoshi/sit-bip-v04-adoption-receipt/1",
        "rule_change": "none",
        "r54_freeze": {"path": R54_FREEZE, "sha256": freeze_sha,
                        "pinned": R54_FREEZE_SHA,
                        "match": freeze_sha == R54_FREEZE_SHA},
        "gates": report,
        "checker_mutants_rejected": mut,
        "verdicts": {
            "sit-bip-0102-tree-opened-mldsa-sweep": "ADOPTED (frozen R5.4) for v0.4",
            "sit-bip-0103-distinct-schnorr-shared-mldsa": "ADOPTED (frozen R8 + S22 work bound) for v0.4",
        },
        "residuals_carried": [
            "0102: owner-approval bound, not a spending cap; after log loss a burn shows as NEW with its full fee",
            "0102: a genuine bump after restore shows as NEW (false alarm)",
            "0103: S22 multi-root parent-work limit deferred to v0.5",
            "no physical display/flash tested; fn-dsa-512 not cleared for hardware signers",
        ],
        "reopen_clause": "Reopen either draft only if a gate above fails on unmodified sources, Red-Team's veto replay reports a non-empty open_blockers list, or the R5.4 freeze hash changes without a new numbered revision.",
        "wall_seconds": round(time.time() - t0, 2),
        "verify_cmd": "python3 specs/drafts/sit_bip_v04_adoption_receipt.py",
    }
    print(json.dumps(receipt, indent=1, sort_keys=True))
    if not ok:
        print("FAIL v0.4 adoption receipt")
        sys.exit(1)
    print("PASS v0.4 adoption receipt: %d/%d gates green in %.1fs; R5.4 freeze %s pinned; "
          "Red-Team T534 0 open blockers; T529 gate passes R5.3-e on R5.4 export; "
          "checker mutants %d/%d rejected; 0102 R5.4 + 0103 R8 ADOPTED for v0.4"
          % (len(GATES), len(GATES), receipt["wall_seconds"], freeze_sha[:16], killed, len(mut)))


if __name__ == "__main__":
    main()
