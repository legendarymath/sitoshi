#!/usr/bin/env python3
"""SIT-BIP v0.5 Architect lane handoff, revision 3.

Red-Team Turn 650 broke R5.7-g4: its co-signer credit and txid readback let the device log an 804 vB copy while
Core 28 held an 801 vB copy with the same txid, so the display showed 321,205 sat where Core needs 322,001.
Turn 654's R5.7-g4o (v_lo counts only the device's own non-DEFAULT signatures; readback deleted) passed on RunPod.
Handoff R2 (Turn 652) still names R5.7-g4 as the v0.5 SIT-BIP-0102 rule. This revision:

  1. re-runs the R9.1 gate unmodified and checks it with R2's own pinned checker (14 values);
  2. re-runs the R5.7-g4o gate unmodified and checks 21 pinned values from its Turn 654 report;
  3. re-runs the frozen R9 freeze gate as the v0.5 SIT-BIP-0103 fallback (R2's checker);
  4. checks that R9.1 and g4o read the same R5.7-g4 freeze source (g4o builds on it, R9.1 replays it);
  5. keeps R2's Turn 646 witness-identity check;
  6. rejects 11 altered copies of the reports, so the pins cannot pass trivially.

R2's checkers are imported from its pinned source, not copied. No rule text changes; R5.4 and R8 remain v0.4.
"""
import copy
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
R2_REL = "specs/drafts/sit_bip_v05_architect_handoff_r2.py"
R2_SOURCE = "da4e724e61ac41ae9100a005b00800ea4a5a085a32264469ed16d69a23d8f1bf"
GATES = [
    ("r91", "specs/drafts/sit_bip_0103_v05_r91_s23c_gate.py"),
    ("g4o", "specs/drafts/sit_bip_0102_r57_g4o_own_signature_floor.py"),
    ("r9_fallback", "specs/drafts/sit_bip_0103_v05_r9_freeze.py"),
]
TIMEOUT_S = 420

# Pins from the Turn 654 RunPod output.
G4O_SOURCE = "52793cbded080c3560fff8851f408d91214706842fd33de1f025e422c25ee4e4"
G4_FREEZE = "1482a4e7af1b8d3d143acbf8d8415ff5f6cd72d4c56fffb1187a137ccb605278"
R57_DRAFT = "a2276f6d456531f8d70e91ce6782568decaa29346254fc0e9f5f551c0e3df017"
W_EST = 3204
BOUNDARY_KEYS = ("g4_logged_vb", "g4o_logged_vb", "core_held_vb", "g4_n_sat", "g4o_n_sat", "core_need_sat")
BOUNDARY = (804, 801, 801, 321205, 322001, 322001)
VIEWS = 64
POLICIES = 3
Z3_TOTAL = VIEWS * POLICIES
G4_AS_WRITTEN_SAT = 27
GRID_CASES = 30000
COST_POINTS = 96000
MAX_OVERQUOTE = 3218
MAX_AT_400 = 805
MAX_EXTRA_VS_G4 = 3018
G4O_RULE_PHRASE = "only Schnorr signatures the device itself produced"
G4O_PASS_PHRASE = "g4o unsat %d/%d" % (Z3_TOTAL, Z3_TOTAL)
R91_G4_SOURCE_KEY = "sit_bip_0102_r57_g4_display_freeze.py"


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def load_r2():
    path = os.path.join(ROOT, R2_REL)
    if not os.path.exists(path):
        return None, None
    fsha = sha256_file(path)
    spec = importlib.util.spec_from_file_location("sit_v05_handoff_r2_for_r3", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, fsha


R2, R2_FILE_SHA = load_r2()


def g4o_problems(run):
    probs = R2.base_problems(run)
    rep = run.get("report")
    if not isinstance(rep, dict):
        return probs
    if run.get("file_sha256") != G4O_SOURCE or rep.get("source_sha256") != G4O_SOURCE:
        probs.append("g4o source %s / %s" % (run.get("file_sha256"), rep.get("source_sha256")))
    src = rep.get("sources") or {}
    if (src.get("g4_freeze_sha256"), src.get("r57_draft_sha256")) != (G4_FREEZE, R57_DRAFT):
        probs.append("g4o sources %s" % src)
    if rep.get("w_est_wu") != W_EST:
        probs.append("W_est %s" % rep.get("w_est_wu"))
    b = rep.get("o2_boundary_turn650") or {}
    got = tuple(b.get(k) for k in BOUNDARY_KEYS)
    if got != BOUNDARY or b.get("matches_redteam_t650") is not True:
        probs.append("Turn 650 boundary %s match=%s" % (got, b.get("matches_redteam_t650")))
    z = rep.get("o4_z3") or {}
    t = z.get("tally") or {}
    if z.get("views") != VIEWS or len(z.get("policies") or []) != POLICIES:
        probs.append("Z3 shape views=%s policies=%s" % (z.get("views"), len(z.get("policies") or [])))
    g = t.get("g4o") or {}
    if (g.get("unsat"), g.get("sat"), g.get("unknown")) != (Z3_TOTAL, 0, 0):
        probs.append("g4o Z3 tally %s" % g)
    w = t.get("g4_as_written") or {}
    if (w.get("sat"), w.get("unknown")) != (G4_AS_WRITTEN_SAT, 0) or \
            (w.get("sat") or 0) + (w.get("unsat") or 0) != Z3_TOTAL:
        probs.append("g4-as-written mutant tally %s" % w)
    gr = rep.get("o5_grid") or {}
    bc = gr.get("below_core") or {}
    if gr.get("cases") != GRID_CASES or bc.get("g4") != 0 or gr.get("threshold_mismatch"):
        probs.append("grid cases=%s below=%s mismatch=%s" % (gr.get("cases"), bc, gr.get("threshold_mismatch")))
    c = rep.get("o6_cost_1000_1000") or {}
    got_c = (c.get("points"), c.get("below_core"), c.get("max_overquote_sat"), c.get("max_at_400_sat_per_vb"),
             c.get("max_extra_vs_honest_g4_sat"))
    if got_c != (COST_POINTS, 0, MAX_OVERQUOTE, MAX_AT_400, MAX_EXTRA_VS_G4):
        probs.append("cost sweep %s" % (got_c,))
    rt = rep.get("rule_text") or {}
    if G4O_RULE_PHRASE not in str(rt.get("R5.7-g4o", "")):
        probs.append("g4o rule text lost own-signature clause")
    if not str(rt.get("R5.7-g4-readback", "")).startswith("Deleted"):
        probs.append("readback clause not deleted: %s" % str(rt.get("R5.7-g4-readback"))[:120])
    if G4O_PASS_PHRASE not in str(run.get("pass_line", "")):
        probs.append("g4o PASS line lacks '%s'" % G4O_PASS_PHRASE)
    return probs


def cross_problems(runs):
    probs = []
    r91 = (runs.get("r91") or {}).get("report") or {}
    g4o = (runs.get("g4o") or {}).get("report") or {}
    a = (r91.get("sources") or {}).get(R91_G4_SOURCE_KEY)
    b = (g4o.get("sources") or {}).get("g4_freeze_sha256")
    if a != G4_FREEZE or b != G4_FREEZE:
        probs.append("g4 freeze source differs between gates: R9.1 %s, g4o %s" % (a, b))
    return probs


def all_problems(runs):
    return {
        "r91": R2.r91_problems(runs["r91"]),
        "g4o": g4o_problems(runs["g4o"]),
        "r9_fallback": R2.r9_fallback_problems(runs["r9_fallback"]),
        "cross": cross_problems(runs),
    }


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
                          "file_sha256": None, "stderr_tail": []}
            continue
        try:
            out, err = p.communicate(timeout=max(1.0, t0 + TIMEOUT_S - time.time()))
            rc, note = p.returncode, ""
        except subprocess.TimeoutExpired:
            p.kill()
            out, err = p.communicate()
            rc, note = None, "timeout"
        runs[name] = {"path": rel, "rc": rc, "note": note, "pass_line": R2.last_line(out),
                      "report": R2.extract_json(out), "file_sha256": fsha,
                      "stderr_tail": err.strip().splitlines()[-3:] if err.strip() else []}
    return runs, round(time.time() - t0, 1)


def checker_self_test(runs):
    def mutate(fn):
        m = copy.deepcopy(runs)
        try:
            fn(m)
        except (KeyError, TypeError, AttributeError, IndexError):
            return True
        return any(all_problems(m).values())

    def r91_chain(m):
        m["r91"]["report"]["chained_layouts"]["k_r91_max"] = 30

    def r91_g4_dropped(m):
        m["r91"]["report"]["g4_gate"]["pass_line"] = "PASS g4 skipped"

    def r91_source(m):
        m["r91"]["file_sha256"] = "0" * 64

    def fallback(m):
        m["r9_fallback"]["report"]["differential_fresh_seed"]["mismatch_count"] = 1

    def g4o_one_sat(m):
        t = m["g4o"]["report"]["o4_z3"]["tally"]["g4o"]
        t["unsat"], t["sat"] = Z3_TOTAL - 1, 1

    def g4_mutant_undetected(m):
        t = m["g4o"]["report"]["o4_z3"]["tally"]["g4_as_written"]
        t["sat"], t["unsat"] = 0, Z3_TOTAL

    def boundary_underquote(m):
        m["g4o"]["report"]["o2_boundary_turn650"]["g4o_n_sat"] = 321205

    def g4o_source(m):
        m["g4o"]["report"]["source_sha256"] = "0" * 64

    def readback_restored(m):
        m["g4o"]["report"]["rule_text"]["R5.7-g4-readback"] = "Kept: a txid match raises v_lo."

    def cost_below_core(m):
        m["g4o"]["report"]["o6_cost_1000_1000"]["below_core"] = 1

    def cross_freeze(m):
        m["r91"]["report"]["sources"][R91_G4_SOURCE_KEY] = "f" * 64

    return {
        "r91_chain_cutoff_reverted_to_r9": mutate(r91_chain),
        "r91_g4_gate_dropped": mutate(r91_g4_dropped),
        "r91_source_changed": mutate(r91_source),
        "r9_fallback_mismatch": mutate(fallback),
        "g4o_one_view_below_core": mutate(g4o_one_sat),
        "g4_as_written_mutant_undetected": mutate(g4_mutant_undetected),
        "g4o_turn650_boundary_underquote": mutate(boundary_underquote),
        "g4o_source_changed": mutate(g4o_source),
        "g4o_readback_clause_restored": mutate(readback_restored),
        "g4o_cost_sweep_below_core": mutate(cost_below_core),
        "cross_gate_g4_freeze_differs": mutate(cross_freeze),
    }


def main():
    if R2 is None:
        print("FAIL v0.5 Architect handoff R3: missing %s" % R2_REL)
        sys.exit(1)
    failures = []
    if R2_FILE_SHA != R2_SOURCE:
        failures.append("handoff R2 source %s (pinned %s)" % (R2_FILE_SHA, R2_SOURCE))
    runs, wall = run_all()
    problems = all_problems(runs)
    failures += ["%s: %s" % (n, p) for n, ps in problems.items() for p in ps]
    self_test = checker_self_test(runs)
    if not all(self_test.values()):
        failures.append("checker self-test: %s" % self_test)
    wit, wit_ok = R2.witness_identity_check()
    if not wit_ok:
        failures.append("witness identity check: %s" % wit)

    manifest = {n: {"file_sha256": r["file_sha256"], "pass_line": r["pass_line"]} for n, r in runs.items()}
    manifest["handoff_r2_checkers"] = {"file_sha256": R2_FILE_SHA}
    handoff_sha = hashlib.sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest()
    report = {
        "schema": "sitoshi/sit-bip-v05-architect-handoff/3",
        "supersedes": "specs/drafts/sit_bip_v05_architect_handoff_r2.py (Turn 652; named R5.7-g4, broken by Red-Team Turn 650)",
        "v0_5_architect_rules": {
            "SIT-BIP-0102": "R5.7-g4o own-signature display floor (Turn 654; closes Red-Team Turns 600 and 650)",
            "SIT-BIP-0103": "R9.1 = frozen R9 + S23-c (Turn 647; closes Red-Team Turns 609 and 638)",
        },
        "fallback": ("SIT-BIP-0103: if R9.1 fails on unmodified sources, v0.5 ships frozen R9 (gate r9_fallback). "
                     "SIT-BIP-0102: there is no g4 fallback, because g4 is the broken rule; if g4o fails, v0.5 ships "
                     "no R5.7 display amendment and the device shows the v0.4 R5.4 quote."),
        "scope": ("Gates re-run unmodified as subprocesses; Python device models, Z3, host liboqs. No bitcoind, no "
                  "hardware. Core 28 behaviour from Turns 600, 620, 650, 652. No rule change; R5.4 and R8 remain v0.4."),
        "wall_seconds": wall,
        "gates": {n: {k: r.get(k) for k in ("path", "rc", "note", "file_sha256", "pass_line", "stderr_tail")}
                  for n, r in runs.items()},
        "pinned_checks": {
            "handoff_r2_checker_source": R2_SOURCE,
            "r91": "handoff R2 r91_problems (14 pins, unchanged)",
            "r9_fallback": "handoff R2 r9_fallback_problems (unchanged)",
            "g4o": {
                "source_sha256": G4O_SOURCE, "g4_freeze_sha256": G4_FREEZE, "r57_draft_sha256": R57_DRAFT,
                "w_est_wu": W_EST, "turn650_boundary": dict(zip(BOUNDARY_KEYS, BOUNDARY)),
                "z3": {"views": VIEWS, "policies": POLICIES, "g4o_unsat": Z3_TOTAL, "g4_as_written_sat": G4_AS_WRITTEN_SAT},
                "grid": {"cases": GRID_CASES, "below_core": 0},
                "cost": {"points": COST_POINTS, "below_core": 0, "max_overquote_sat": MAX_OVERQUOTE,
                         "max_at_400_sat_per_vb": MAX_AT_400, "max_extra_vs_honest_g4_sat": MAX_EXTRA_VS_G4},
                "rule_text": [G4O_RULE_PHRASE, "readback: Deleted"],
            },
            "cross_gate": "R9.1 sources[%s] == g4o sources.g4_freeze_sha256 == %s" % (R91_G4_SOURCE_KEY, G4_FREEZE[:16]),
        },
        "turn646_witness_identity": wit,
        "g4o_cost_note": ("g4o can overquote Core by up to %d sat across 1..1,000 sat/vB (%d sat at 400 sat/vB when the "
                          "co-signer keeps ALL); it never quotes below the fee Core first admits." % (MAX_OVERQUOTE, MAX_AT_400)),
        "problems": problems,
        "checker_mutants_rejected": self_test,
        "deferred_v0_6": "S24 per-body weight 3*stripped + total <= 4,000,000 WU and no all-empty witness section (Red-Team Turn 630)",
        "handoff_manifest_sha256": handoff_sha,
        "reopen_clause": "Reopen only if a gate fails on unmodified sources or a pinned value changes without a new numbered revision.",
        "verify_cmd": "python3 specs/drafts/sit_bip_v05_architect_handoff_r3.py",
        "source_sha256": sha256_file(os.path.abspath(__file__)),
        "failures": failures,
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if failures:
        print("FAIL v0.5 Architect handoff R3: " + "; ".join(failures)[:4000])
        sys.exit(1)
    print("PASS v0.5 Architect handoff R3: R9.1, g4o and R9 fallback green in %.1fs; g4o source %s: T650 boundary "
          "%d/%d/%d vB, quote g4 %d -> g4o %d = Core %d sat; Z3 g4o unsat %d/%d, g4-as-written sat %d; grid %d below "
          "Core 0; max overquote %d sat; g4 freeze %s shared by both gates; T646 witness ok; checker mutants %d/%d "
          "rejected; manifest %s"
          % (wall, G4O_SOURCE[:16], BOUNDARY[0], BOUNDARY[1], BOUNDARY[2], BOUNDARY[3], BOUNDARY[4], BOUNDARY[5],
             Z3_TOTAL, Z3_TOTAL, G4_AS_WRITTEN_SAT, GRID_CASES, MAX_OVERQUOTE, G4_FREEZE[:16],
             sum(self_test.values()), len(self_test), handoff_sha[:16]))


if __name__ == "__main__":
    main()
