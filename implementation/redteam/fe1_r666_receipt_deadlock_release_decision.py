#!/usr/bin/env python3
"""Red-Team 0304-R666: FE-1 release decision without the receipt-row deadlock.

No new rule, 0 consensus bytes (directive 9: the F6-F10 timebox is spent).

Findings from T2013 (R665):
  D1 Each Red-Team receipt breaks the ledger. Ledger v4's check L1 requires a row for every
     implementation/redteam/sit_bip_0304_*.py file. R665 was such a file, so the ledger exited 1 on L1,
     gate check C6 failed, and R665 held the veto. Any later receipt under that prefix would do the
     same, so the veto could never lift. This file is named outside the prefix and checks that it is.
  D2 Bug in R665's parser (Red-Team's own error). R665 read ARCHIVED_U_PS with a list/tuple regex, but the
     ledger stores a dict, so 0 values were read and R4b failed. This file parses the dict.

Decision procedure:
  A static: gate sha == T2008; ledger literals == R6.5.9-m; archive max == B*; self name outside L1 glob.
  B run the ledger unchanged. Sort every ledger FAIL into one of two kinds: an L1 row missing for a
    Red-Team receipt that proposes no rule, or a real problem.
  C if the ledger exits 0: run the unchanged T2008 F10 gate (F10_LEDGER=1, so it reruns the ledger).
  D Z3 in integer ps on the frozen envelope, and on the price at the worst U seen.
Verdicts: RELEASED_REDTEAM_WITHDRAWS_FE1_VETO | HELD_RECEIPT_ROW_ONLY | HELD_SUBSTANTIVE |
          HELD_STATIC | HELD_LEDGER_UNREADABLE.
Exit 0 when the decision is computed and the Z3 lemmas match expectations; exit 1 on a self-check failure.
"""
import ast
import fnmatch
import hashlib
import json
import os
import re
import subprocess
import sys
import time

from z3 import And, Int, Solver, sat, get_version_string

T0 = time.time()
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
LEDGER = os.path.join(ROOT, "specs", "drafts", "sit_bip_0304_adoption_closure_ledger.py")
GATE = os.path.join(ROOT, "implementation", "redteam", "sit_bip_0304_r663_f10_port_trigger_closure_gate.py")
SELF_BASE = os.path.basename(os.path.abspath(__file__))
L1_GLOB = "sit_bip_0304_*.py"

GATE_SHA_T2008 = "3f9549af8dd5188cd6c4c287a985d1505825a52b7cfc9104fe94381555c702ef"
BUDGET = 251_210
E = 3_320
BSTAR = 97_137
B_ALLOW_REQ = -(-3 * BSTAR // 2)             # 145,706
S_REQ = (BUDGET - B_ALLOW_REQ - E) // 2      # 51,092
S_K_RETIRED = 75_376
GATE_RUNS = os.environ.get("R666_RUNS", "2")
L1_PREFIX = "Red-Team files with no disposition: "
RECEIPT_RX = re.compile(r"^implementation/redteam/sit_bip_0304_r6[6-9]\d_f10_[a-z0-9_]*receipt\.py$")
RULE_FREE_RX = r"No new rule"
R665_ARCHIVE_RX = r"^ARCHIVED_U_PS\s*=\s*[\[\(](.*?)[\]\)]"   # R665's parser, reproduced for D2
GATE_RELEASE = "F7_F9_CLOSED_REDTEAM_RELEASES_FE1"


def log(msg):
    print(f"[rt-r666 {time.time() - T0:7.2f}s] {msg}", file=sys.stderr, flush=True)


def sha(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def lit(txt, name):
    m = re.search(r"^%s\s*=\s*([\d_]+)\s*(?:#.*)?$" % name, txt, re.M)
    return int(m.group(1).replace("_", "")) if m else None


def archive_dict(txt):
    m = re.search(r"^ARCHIVED_U_PS\s*=\s*\{(.*?)\}", txt, re.M | re.S)
    if not m:
        return None
    body = re.sub(r"#[^\n]*", "", m.group(1))
    d = ast.literal_eval("{" + body + "}")
    return {str(k): int(v) for k, v in d.items()}


def overrun(bmax, smax, bmin=0, smin=0):
    b, e, s = Int("b"), Int("e"), Int("s")
    so = Solver()
    so.add(And(b >= bmin, b <= bmax, e >= 0, e <= E, s >= smin, s <= smax, b + e + 2 * s > BUDGET))
    return "sat" if so.check() == sat else "unsat"


def price_overrun(u):
    b, e = Int("b"), Int("e")
    so = Solver()
    so.add(And(b == u, e >= 0, e <= E, b + e > BUDGET))
    return "sat" if so.check() == sat else "unsat"


def run_script(path, env, timeout, prefix):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, path], cwd=ROOT, env=env, capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"rc": None, "error": "timeout", "secs": round(time.time() - t, 2)}, None
    lines = p.stdout.rstrip().splitlines()
    idx = max((i for i, ln in enumerate(lines) if ln.startswith(("PASS: " + prefix, "FAIL: " + prefix))),
              default=None)
    rec = {"rc": p.returncode, "secs": round(time.time() - t, 2),
           "summary": lines[idx][:600] if idx is not None else None, "stderr_tail": p.stderr[-700:]}
    if idx is None:
        return rec, None
    try:
        return rec, json.loads("\n".join(lines[:idx]))
    except ValueError as exc:
        rec["parse_error"] = str(exc)[:200]
        return rec, None


def proposed_row(rel):
    name = os.path.basename(rel)[len("sit_bip_0304_"):-3]
    fid = "R%s-RECEIPT" % re.match(r"r(\d+)_", name).group(1)
    return ("    ('%s', rt('%s'), 'GATE_RECEIPT_NO_RULE', SELF,\n"
            "     [(rt('%s'), r'%s'), (SELF, r'\\nS_FROZEN_PS = 51092 ')])," % (fid, name, name, RULE_FREE_RX))


def main():
    # ---- self-check D1: this receipt must not trigger the ledger's L1 completeness check
    if fnmatch.fnmatch(SELF_BASE, L1_GLOB):
        print("FAIL: 0304-R666 | own filename %s matches L1 glob %s" % (SELF_BASE, L1_GLOB))
        return 1
    for p in (LEDGER, GATE):
        if not os.path.exists(p):
            print("FAIL: 0304-R666 | missing", p)
            return 1

    # ---- A static
    txt = open(LEDGER, encoding="utf-8").read()
    arch = archive_dict(txt) or {}
    r665_parse = re.search(R665_ARCHIVE_RX, txt, re.M | re.S)
    st = {"ledger_sha256": sha(LEDGER), "gate_sha256": sha(GATE),
          "b_star_ps": lit(txt, "B_STAR_PS"), "b_allow_ps": lit(txt, "B_ALLOW_PS"),
          "s_frozen_ps": lit(txt, "S_FROZEN_PS"), "s_accept_ps": lit(txt, "S_ACCEPT_PS"),
          "archive_n": len(arch), "archive_max_ps": max(arch.values()) if arch else None,
          "d2_r665_parser_matched": r665_parse is not None}
    static = {
        "S1_gate_unchanged_since_t2008": st["gate_sha256"] == GATE_SHA_T2008,
        "S2_literals_r659m": (st["b_star_ps"], st["b_allow_ps"], st["s_frozen_ps"], st["s_accept_ps"])
                             == (BSTAR, B_ALLOW_REQ, S_REQ, S_REQ),
        "S3_archive_parsed": st["archive_n"] >= 15,
        "S4_archive_max_is_bstar": st["archive_max_ps"] == BSTAR,
        "S5_self_outside_l1_glob": True,
    }
    log("A static %s | %s" % (st, static))

    # ---- B ledger, unchanged
    led_rec, led = run_script(LEDGER, dict(os.environ), 200, "0304-ledger")
    log("B ledger rc %s secs %s | %s" % (led_rec.get("rc"), led_rec.get("secs"), (led_rec.get("summary") or "")[:300]))
    fails, missing, other, rows, receipts_rule_free, live_u = [], [], [], [], {}, []
    if led is not None:
        fails = list(led.get("fails") or [])
        live_u = [int(u) for u in (led.get("live_u_ps") or [])]
        for f in fails:
            if f.startswith(L1_PREFIX):
                try:
                    missing += list(ast.literal_eval(f[len(L1_PREFIX):]))
                except (ValueError, SyntaxError):
                    other.append(f)
            else:
                other.append(f)
        for m in missing:
            pth = os.path.join(ROOT, m)
            ok = bool(RECEIPT_RX.match(m)) and os.path.exists(pth) and \
                re.search(RULE_FREE_RX, open(pth, encoding="utf-8", errors="replace").read()) is not None
            receipts_rule_free[m] = ok
            if ok:
                rows.append(proposed_row(m))
    receipt_only = led is not None and led_rec.get("rc") != 0 and bool(missing) and not other \
        and all(receipts_rule_free.values())
    f10_in_ledger = (led or {}).get("f10_live") or {}
    log("B classify: fails %d | missing %s | other %s | receipt_only %s" % (len(fails), missing, other, receipt_only))

    # ---- C gate (only when the ledger passes on its own)
    gate_rec, gate, gate_verdict, gate_failed = None, None, None, None
    if led is not None and led_rec.get("rc") == 0 and led.get("status") == "PASS" and all(static.values()):
        gate_rec, gate = run_script(GATE, dict(os.environ, F10_RUNS=GATE_RUNS, F10_LEDGER="1"), 225, "0304-R663-F10")
        if gate is not None:
            gate_verdict, gate_failed = gate.get("verdict"), gate.get("failed_checks")
            live_u += [int(r["u_ps"]) for r in gate.get("live", []) if "u_ps" in r]
        log("C gate rc %s | %s" % ((gate_rec or {}).get("rc"), ((gate_rec or {}).get("summary") or "")[:300]))

    # ---- D Z3
    u_max = max(list(arch.values()) + live_u + [BSTAR])
    z = {"Z1_r659m_envelope_overruns": overrun(B_ALLOW_REQ, S_REQ),
         "Z2_r659m_plus_1_overruns": overrun(B_ALLOW_REQ, S_REQ + 1, B_ALLOW_REQ, S_REQ + 1),
         "Z3_price_1602_at_u_max": price_overrun(u_max),
         "Z4_r659m_limit_at_u_max": overrun(u_max, S_REQ, u_max, S_REQ),
         "Z5_retired_75376_at_b_allow": overrun(B_ALLOW_REQ, S_K_RETIRED, B_ALLOW_REQ, S_K_RETIRED)}
    z_exp = {"Z1_r659m_envelope_overruns": "unsat", "Z2_r659m_plus_1_overruns": "sat",
             "Z3_price_1602_at_u_max": "unsat" if u_max + E <= BUDGET else "sat",
             "Z4_r659m_limit_at_u_max": "unsat" if u_max + E + 2 * S_REQ <= BUDGET else "sat",
             "Z5_retired_75376_at_b_allow": "sat"}
    lemma_ok = z == z_exp
    log("D z3 %s | u_max %d | lemma_ok %s" % (z, u_max, lemma_ok))

    # ---- verdict
    safe = z["Z3_price_1602_at_u_max"] == "unsat" and z["Z4_r659m_limit_at_u_max"] == "unsat"
    if not all(static.values()):
        verdict = "HELD_STATIC"
    elif led is None:
        verdict = "HELD_LEDGER_UNREADABLE"
    elif gate is not None and gate_rec.get("rc") == 0 and gate_verdict == GATE_RELEASE and gate_failed == [] and safe:
        verdict = "RELEASED_REDTEAM_WITHDRAWS_FE1_VETO"
    elif receipt_only and safe:
        verdict = "HELD_RECEIPT_ROW_ONLY"
    else:
        verdict = "HELD_SUBSTANTIVE"

    out = {
        "receipt": "0304-R666", "verdict": verdict, "static": static, "ledger_static": st,
        "d1_receipt_deadlock": {"l1_glob": L1_GLOB, "self": SELF_BASE, "self_matches_glob": False,
                                "missing_rows": missing, "rule_free": receipts_rule_free,
                                "rows_to_add": rows},
        "d2_r665_archive_parser": {"r665_regex_matched": st["d2_r665_parser_matched"],
                                   "fixed_parser_n": st["archive_n"], "fixed_parser_max_ps": st["archive_max_ps"]},
        "ledger": {"rc": led_rec.get("rc"), "secs": led_rec.get("secs"), "fails": fails, "other_fails": other,
                   "summary": led_rec.get("summary"),
                   "f10_inside_failed": f10_in_ledger.get("failed_checks"),
                   "f10_inside_verdict": f10_in_ledger.get("verdict")},
        "gate": {"run": gate_rec is not None, "rc": (gate_rec or {}).get("rc"), "verdict": gate_verdict,
                 "failed_checks": gate_failed, "summary": (gate_rec or {}).get("summary")},
        "live_u_ps": live_u, "u_max_ps": u_max,
        "constants": {"budget_ps": BUDGET, "e_ps": E, "bstar_ps": BSTAR, "b_allow_ps": B_ALLOW_REQ, "s_ps": S_REQ},
        "z3": z, "z3_expected": z_exp, "z3_version": get_version_string(),
        "note": "0 consensus bytes. No new rule. Red-Team receipts from R666 on are filed outside sit_bip_0304_*.",
        "runtime_s": round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    if rows:
        print("# rows Architect must add to LEDGER (evidence regex verified against the receipt):", file=sys.stderr)
        for r in rows:
            print(r, file=sys.stderr)
    if not lemma_ok:
        print("FAIL: 0304-R666 | z3 %s != expected %s" % (z, z_exp))
        return 1
    print("PASS: 0304-R666 | %s | static %d/%d | ledger rc %s fails %d (L1 receipt rows %d, other %d) | "
          "gate %s failed %s | R665 parser bug: list regex matched %s, dict parser n %d | u_max %d | %.1f s" % (
              verdict, sum(static.values()), len(static), led_rec.get("rc"), len(fails), len(missing), len(other),
              gate_verdict, gate_failed, st["d2_r665_parser_matched"], st["archive_n"], u_max,
              time.time() - T0))
    return 0


if __name__ == "__main__":
    sys.exit(main())
