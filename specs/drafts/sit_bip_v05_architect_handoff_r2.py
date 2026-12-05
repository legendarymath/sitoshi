#!/usr/bin/env python3
"""SIT-BIP v0.5 Architect lane handoff, revision 2.

Turn 640's handoff pointed the Release Editor at frozen SIT-BIP-0103 R9.
Red-Team Turn 638 showed R9 counts chained funding bodies twice; Turn 647's
R9.1 (= R9 + S23-c) closed that and passed on RunPod.  This handoff:

  1. re-runs the R9.1 gate unmodified (it pins its R9 / R9-freeze / R5.7-g4
     sources and runs the R5.7-g4 display gate itself) and checks 14 pinned
     values from its report, not just the exit code;
  2. re-runs the frozen R9 freeze gate unmodified as the fallback for v0.5
     (if R9.1 ever fails, v0.5 ships R9 per Turn 647's timebox);
  3. answers Surveyor Turn 646 with a self-contained serialization check:
     two valid witnesses for one funding transaction give different wtxids but
     byte-identical BIP-144 stripped bodies, so S23-c's identity test (which
     compares stripped bodies) still matches across receipts;
  4. rejects 7 altered copies of the reports, so the pins cannot pass trivially.

No rule text changes.  R5.4 and R8 remain the adopted v0.4 rules.
"""
import copy
import hashlib
import json
import os
import struct
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GATES = [
    ("r91", "specs/drafts/sit_bip_0103_v05_r91_s23c_gate.py"),
    ("r9_fallback", "specs/drafts/sit_bip_0103_v05_r9_freeze.py"),
]
TIMEOUT_S = 420

# Pins from the Turn 647 RunPod output.
R91_SOURCE = "67c447c3bb02410e804e5a2152ef25bcdbb8f1d47103d183491227005399678a"
R9_FREEZE_SOURCE = "a93701486113886febd7173c986c1e2d0eb8bb8e1773cf00d325a1dbaec49205"
R8_CORPUS = "c2a932882132adaa9c4fc35590a58c463ab9ae8788de2f9315f5fbd33791937a"
R8_VECTORS = 17
FROZEN_LAYOUTS = 9
CHAIN_BODY = 65605
K_R9_MAX = 30
R9_REFUSES_FROM = 2033849
K_R91_MAX = 60
R91_ACCEPTS_UP_TO = 3936394
FANOUT_ROOTS = 1024
FANOUT_COMPARED = 65605
FANOUT_NO_CACHE = 67507545
IDENTITY_MUTANTS = ("parent_missing", "parent_other", "parent_trailing")
DIFF_CASES = 300
G4_REQUIRED = ("W_est 3204 WU", "boundary quote 321205 / g4 322001 / Core 322001 sat",
               "g4 unsat 96 readback unsat 96", "g4 below Core 0")
R9_FROZEN_PREFIX = "9681beb4a7f0b841"


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def extract_json(text):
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


def r91_problems(run):
    probs = base_problems(run)
    rep = run.get("report")
    if not isinstance(rep, dict):
        return probs
    if run.get("file_sha256") != R91_SOURCE or rep.get("source_sha256") != R91_SOURCE:
        probs.append("R9.1 source %s / %s" % (run.get("file_sha256"), rep.get("source_sha256")))
    if rep.get("r8_corpus_sha256") != R8_CORPUS or rep.get("r8_corpus_vectors") != R8_VECTORS:
        probs.append("R8 corpus %s/%s" % (rep.get("r8_corpus_sha256"), rep.get("r8_corpus_vectors")))
    fl = rep.get("frozen_r9_layouts") or {}
    if len(fl) != FROZEN_LAYOUTS:
        probs.append("frozen layouts %d" % len(fl))
    ch = rep.get("chained_layouts") or {}
    got = (ch.get("funding_body_bytes"), ch.get("k_r9_max"), ch.get("r9_refuses_from_distinct_bytes"),
           ch.get("k_r91_max"), ch.get("r91_accepts_up_to_distinct_bytes"))
    if got != (CHAIN_BODY, K_R9_MAX, R9_REFUSES_FROM, K_R91_MAX, R91_ACCEPTS_UP_TO):
        probs.append("chain cutoffs %s" % (got,))
    if isinstance(ch.get("r91_accepts_up_to_distinct_bytes"), int) and ch["r91_accepts_up_to_distinct_bytes"] > 4_000_000:
        probs.append("R9.1 accepts above W3 limit")
    fo = rep.get("fanout_1024_roots") or {}
    cb = fo.get("compared_bytes") or {}
    if (fo.get("roots"), cb.get("r91"), cb.get("r91_no_cache")) != (FANOUT_ROOTS, FANOUT_COMPARED, FANOUT_NO_CACHE):
        probs.append("fan-out %s %s" % (fo.get("roots"), cb))
    im = rep.get("identity_mutants") or {}
    for name in IDENTITY_MUTANTS:
        o = im.get(name) or {}
        if not str(o.get("r8", "")).startswith("refused") or o.get("r91") != o.get("r8") \
                or str(o.get("txid_only", "")).startswith("refused") or not o.get("txid_only"):
            probs.append("identity mutant %s %s" % (name, o))
    cd = rep.get("chain_differential") or {}
    if (cd.get("cases"), cd.get("r91_vs_r8_mismatches"), cd.get("r91_bound_violations")) != (DIFF_CASES, 0, 0):
        probs.append("chain differential %s" % {k: cd.get(k) for k in ("cases", "r91_vs_r8_mismatches", "r91_bound_violations")})
    if not (isinstance(cd.get("r91_shared_lookups"), int) and cd["r91_shared_lookups"] > 0):
        probs.append("chain differential vacuous: no shared lookups")
    rd = rep.get("r9_differential_with_r91") or {}
    if (rd.get("cases"), rd.get("mismatch_count"), rd.get("r9_bound_violations")) != (DIFF_CASES, 0, 0):
        probs.append("R9 differential %s" % {k: rd.get(k) for k in ("cases", "mismatch_count", "r9_bound_violations")})
    g4 = rep.get("g4_gate") or {}
    pl = str(g4.get("pass_line", ""))
    if g4.get("rc") != 0 or not pl.startswith("PASS") or any(r not in pl for r in G4_REQUIRED):
        probs.append("g4 gate %s" % pl[:200])
    return probs


def r9_fallback_problems(run):
    probs = base_problems(run)
    rep = run.get("report")
    if not isinstance(rep, dict):
        return probs
    if run.get("file_sha256") != R9_FREEZE_SOURCE:
        probs.append("R9 freeze source %s" % run.get("file_sha256"))
    if rep.get("r8_corpus_sha256") != R8_CORPUS:
        probs.append("R8 corpus %s" % rep.get("r8_corpus_sha256"))
    if not str(rep.get("frozen_corpus_sha256", "")).startswith(R9_FROZEN_PREFIX):
        probs.append("frozen corpus %s" % rep.get("frozen_corpus_sha256"))
    d = rep.get("differential_fresh_seed") or {}
    if d.get("mismatch_count") != 0:
        probs.append("R9 differential mismatches %s" % d.get("mismatch_count"))
    return probs


CHECKERS = {"r91": r91_problems, "r9_fallback": r9_fallback_problems}


# ---- Surveyor Turn 646: witness choice vs stripped-body identity ----
def dsha(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def ser_tx(witness_item):
    """One-input, two-output key-path Taproot spend; returns (stripped, full)."""
    ver = struct.pack("<i", 2)
    prevout = hashlib.sha256(b"sitoshi t646 prevout").digest() + struct.pack("<I", 0)
    vin = b"\x01" + prevout + b"\x00" + struct.pack("<I", 0xfffffffd)
    spk_a = b"\x51\x20" + hashlib.sha256(b"deposit root").digest()
    spk_b = b"\x51\x20" + hashlib.sha256(b"change").digest()
    vout = b"\x02" + struct.pack("<q", 1_000) + bytes([len(spk_a)]) + spk_a \
        + struct.pack("<q", 50_000) + bytes([len(spk_b)]) + spk_b
    lock = struct.pack("<I", 0)
    wit = b"\x01" + bytes([len(witness_item)]) + witness_item
    stripped = ver + vin + vout + lock
    full = ver + b"\x00\x01" + vin + vout + wit + lock
    return stripped, full


def witness_identity_check():
    sig = hashlib.sha256(b"r").digest() + hashlib.sha256(b"s").digest()
    s_def, f_def = ser_tx(sig)              # SIGHASH_DEFAULT: 64-byte signature
    s_all, f_all = ser_tx(sig + b"\x01")    # SIGHASH_ALL: 65-byte signature
    out = {
        "stripped_bytes": len(s_def),
        "full_bytes": {"default": len(f_def), "all": len(f_all)},
        "txid": dsha(s_def)[::-1].hex(),
        "wtxid": {"default": dsha(f_def)[::-1].hex(), "all": dsha(f_all)[::-1].hex()},
        "stripped_identical": s_def == s_all,
        "txid_identical": dsha(s_def) == dsha(s_all),
        "wtxid_differs": dsha(f_def) != dsha(f_all),
        "full_byte_delta": len(f_all) - len(f_def),
    }
    ok = out["stripped_identical"] and out["txid_identical"] and out["wtxid_differs"] and out["full_byte_delta"] == 1
    # A full (witness) serialization would defeat byte identity: confirm it differs.
    out["full_serializations_identical"] = f_def == f_all
    ok = ok and not out["full_serializations_identical"]
    return out, ok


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
        runs[name] = {"path": rel, "rc": rc, "note": note, "pass_line": last_line(out),
                      "report": extract_json(out), "file_sha256": fsha,
                      "stderr_tail": err.strip().splitlines()[-3:] if err.strip() else []}
    return runs, round(time.time() - t0, 1)


def checker_self_test(runs):
    def mutate(name, fn):
        m = copy.deepcopy(runs[name])
        try:
            fn(m)
        except (KeyError, TypeError, AttributeError, StopIteration):
            return True
        return bool(CHECKERS[name](m))

    def chain_r9_cutoff(m):
        m["report"]["chained_layouts"]["k_r91_max"] = K_R9_MAX

    def fanout_no_cache(m):
        m["report"]["fanout_1024_roots"]["compared_bytes"]["r91"] = FANOUT_NO_CACHE

    def txid_only_refused(m):
        m["report"]["identity_mutants"]["parent_other"]["txid_only"] = "refused:mutant_caught_nothing"

    def chain_mismatch(m):
        m["report"]["chain_differential"]["r91_vs_r8_mismatches"] = 1

    def g4_dropped(m):
        m["report"]["g4_gate"]["pass_line"] = "PASS g4 skipped"

    def source_changed(m):
        m["file_sha256"] = "0" * 64

    def fallback_mismatch(m):
        m["report"]["differential_fresh_seed"]["mismatch_count"] = 1

    return {
        "r91_chain_cutoff_reverted_to_r9": mutate("r91", chain_r9_cutoff),
        "r91_identity_cache_removed": mutate("r91", fanout_no_cache),
        "r91_txid_only_mutant_undetected": mutate("r91", txid_only_refused),
        "r91_chain_differential_mismatch": mutate("r91", chain_mismatch),
        "r91_g4_gate_dropped": mutate("r91", g4_dropped),
        "r91_source_changed": mutate("r91", source_changed),
        "r9_fallback_mismatch": mutate("r9_fallback", fallback_mismatch),
    }


def main():
    runs, wall = run_all()
    problems = {n: CHECKERS[n](r) for n, r in runs.items()}
    failures = ["%s: %s" % (n, p) for n, ps in problems.items() for p in ps]
    self_test = checker_self_test(runs)
    if not all(self_test.values()):
        failures.append("checker self-test: %s" % self_test)
    wit, wit_ok = witness_identity_check()
    if not wit_ok:
        failures.append("witness identity check: %s" % wit)

    manifest = {n: {"file_sha256": r["file_sha256"], "pass_line": r["pass_line"]} for n, r in runs.items()}
    handoff_sha = hashlib.sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest()
    report = {
        "schema": "sitoshi/sit-bip-v05-architect-handoff/2",
        "supersedes": "specs/drafts/sit_bip_v05_architect_handoff.py (Turn 640; pointed at frozen R9)",
        "v0_5_architect_rules": {
            "SIT-BIP-0102": "R5.7-g4 display freeze (Turn 636; closes Red-Team Turn 600)",
            "SIT-BIP-0103": "R9.1 = frozen R9 + S23-c (Turn 647; closes Red-Team Turns 609 and 638)",
        },
        "fallback": "If the R9.1 gate fails on unmodified sources, v0.5 ships frozen R9 (gate r9_fallback) with its 2,000,000-byte chained guarantee; S23-c moves to v0.6.",
        "scope": "Gates re-run unmodified as subprocesses; Python device models, Z3, host liboqs. No bitcoind, no hardware. No rule change; R5.4 and R8 remain v0.4.",
        "wall_seconds": wall,
        "gates": {n: {k: r.get(k) for k in ("path", "rc", "note", "file_sha256", "pass_line", "stderr_tail")}
                  for n, r in runs.items()},
        "pinned_checks": {
            "r91_source_sha256": R91_SOURCE, "r8_corpus_sha256": R8_CORPUS, "r8_vectors": R8_VECTORS,
            "frozen_r9_layouts": FROZEN_LAYOUTS, "chain_body_bytes": CHAIN_BODY,
            "r9_chain": {"max_bodies": K_R9_MAX, "refuses_from_distinct_bytes": R9_REFUSES_FROM},
            "r91_chain": {"max_bodies": K_R91_MAX, "accepts_up_to_distinct_bytes": R91_ACCEPTS_UP_TO},
            "fanout": {"roots": FANOUT_ROOTS, "compared_bytes": FANOUT_COMPARED, "without_cache": FANOUT_NO_CACHE},
            "identity_mutants": list(IDENTITY_MUTANTS), "differential_cases": [DIFF_CASES, DIFF_CASES],
            "g4_required": list(G4_REQUIRED), "r9_fallback_frozen_prefix": R9_FROZEN_PREFIX,
        },
        "turn646_witness_identity": wit,
        "interface_note": ("S23-c compares the BIP-144 stripped serializations carried in the funding and parent maps "
                           "(the R8/R9/R9.1 models store f.stripped()). Two receipts for one funding transaction that "
                           "carry different valid witnesses therefore still alias; a host that supplied witness "
                           "serializations would only lose the S23-c saving, never change an R8 outcome."),
        "problems": problems,
        "checker_mutants_rejected": self_test,
        "deferred_v0_6": "S24 per-body weight 3*stripped + total <= 4,000,000 WU and no all-empty witness section (Red-Team Turn 630)",
        "handoff_manifest_sha256": handoff_sha,
        "reopen_clause": "Reopen only if a gate fails on unmodified sources or a pinned value changes without a new numbered revision.",
        "verify_cmd": "python3 specs/drafts/sit_bip_v05_architect_handoff_r2.py",
        "source_sha256": sha256_file(os.path.abspath(__file__)),
        "failures": failures,
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if failures:
        print("FAIL v0.5 Architect handoff R2: " + "; ".join(failures)[:4000])
        sys.exit(1)
    print("PASS v0.5 Architect handoff R2: R9.1 + g4 and R9 fallback green in %.1fs; R9.1 source %s corpus %s (%d); "
          "chain %d B bodies: R9 max %d (refuses %d B), R9.1 max %d (%d B); fan-out %d roots compared %d vs %d B; "
          "identity mutants 3/3; diffs %d+%d 0 mismatches; T646 witness: stripped/txid identical, wtxid differs (+%d B); "
          "checker mutants %d/%d rejected; manifest %s"
          % (wall, R91_SOURCE[:16], R8_CORPUS[:16], R8_VECTORS, CHAIN_BODY, K_R9_MAX, R9_REFUSES_FROM, K_R91_MAX,
             R91_ACCEPTS_UP_TO, FANOUT_ROOTS, FANOUT_COMPARED, FANOUT_NO_CACHE, DIFF_CASES, DIFF_CASES,
             wit["full_byte_delta"], sum(self_test.values()), len(self_test), handoff_sha[:16]))


if __name__ == "__main__":
    main()
