#!/usr/bin/env python3
"""SIT-BIP-0304 R6.5.9 -- FE-1 x86 pricing freeze (0 consensus bytes).

Closes the R6.5.4..R6.5.8 revision loop under Standing Directive 9.

What this script does:
  1. Hash the five source drafts R6.5.4..R6.5.8 into a freeze manifest. If a
     draft is missing, the script fails.
  2. Rerun R6.5.8 live. It must exit 0 and print KEEP_1602_WITH_REENTRANT_DECODER.
  3. Read the measured binding cost u_bind_ns and the budget u_mix_1602_ns from
     the R6.5.8 output.
  4. Integer Z3 in picoseconds:
       L1  bind > budget                         -> unsat  (1,602 WU holds)
       L2  bind + 2*s > budget for s <= s_max    -> unsat  (headroom proven)
       L3  bind + 2*(s_max+1) > budget           -> sat    (s_max is tight)
  5. Print the frozen rule text and the triggers that allow repricing.
"""
import hashlib, json, os, re, subprocess, sys, time

T0 = time.time()
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
D = os.path.join(ROOT, "specs", "drafts")
SOURCES = [
    "sit_bip_0304_r6_5_4_per_byte_surcharge_envelope.py",
    "sit_bip_0304_r6_5_5_band_top_content_reprice.py",
    "sit_bip_0304_r6_5_6_mixed_block_freeze.py",
    "sit_bip_0304_r6_5_7_constant_flow_s1_stage.py",
    "sit_bip_0304_r6_5_8_reentrant_s1_decoder.py",
]
C_FE = 1602
K_FE = 3
BAND_TOP = 685
ARCHIVE_BIND_NS = 34.975   # Turn 1986
ARCHIVE_UMIX_NS = 251.21   # R6.5.6

fails, notes = [], []

def log(m):
    print(f"[r6.5.9 {time.time()-T0:6.2f}s] {m}", file=sys.stderr, flush=True)

# 1. manifest
manifest = {}
for f in SOURCES:
    p = os.path.join(D, f)
    if not os.path.isfile(p):
        fails.append(f"missing source draft {f}")
        continue
    with open(p, "rb") as fh:
        manifest[f] = hashlib.sha256(fh.read()).hexdigest()
log(f"manifest {len(manifest)}/{len(SOURCES)} drafts hashed")

# 2. live rerun of R6.5.8
live = {"ran": False}
r658 = os.path.join(D, SOURCES[-1])
if os.path.isfile(r658):
    try:
        pr = subprocess.run([sys.executable, r658], cwd=ROOT, capture_output=True,
                            text=True, timeout=900)
        out = pr.stdout + "\n" + pr.stderr
        live = {"ran": True, "rc": pr.returncode,
                "keep_token": "KEEP_1602_WITH_REENTRANT_DECODER" in out}
        if pr.returncode != 0:
            fails.append(f"R6.5.8 rerun exit {pr.returncode}")
        if not live["keep_token"]:
            fails.append("R6.5.8 rerun did not return KEEP_1602_WITH_REENTRANT_DECODER")
        m = re.search(r'"u_bind_ns"\s*:\s*([0-9.]+)', out)
        if not m:
            m = re.search(r"=\s*([0-9.]+)\s*ns vs U_mix", out)
        u = re.search(r'"u_mix_1602_ns"\s*:\s*([0-9.]+)', out)
        live["u_bind_ns"] = float(m.group(1)) if m else None
        live["u_mix_ns"] = float(u.group(1)) if u else None
        tail = [l for l in out.splitlines() if l.startswith("PASS: R6.5.8")]
        live["pass_line"] = tail[-1][:400] if tail else None
    except subprocess.TimeoutExpired:
        fails.append("R6.5.8 rerun timed out")
log(f"R6.5.8 rerun: {live}")

bind_ns = live.get("u_bind_ns")
if bind_ns is None:
    notes.append("live u_bind_ns not parsed; the archived T1986 value is used and recorded as such")
    bind_ns = ARCHIVE_BIND_NS
umix_ns = live.get("u_mix_ns") or ARCHIVE_UMIX_NS
if abs(umix_ns - ARCHIVE_UMIX_NS) > 1e-9:
    fails.append(f"U_mix drifted: {umix_ns} vs frozen {ARCHIVE_UMIX_NS}")
# Use the larger of the live and archived values so the freeze stays conservative.
bind_used_ns = max(bind_ns, ARCHIVE_BIND_NS)
bind_ps = -(-int(round(bind_used_ns * 1000 * 1000)) // 1000)  # ceil to ps
budget_ps = int(round(umix_ns * 1000))

# 4. Z3
z3res = {}
try:
    import z3
    s_max = (budget_ps - bind_ps) // 2
    def chk(extra_lo, extra_hi):
        sv = z3.Solver()
        b, s = z3.Int("b"), z3.Int("s")
        sv.add(b == bind_ps, s >= extra_lo, s <= extra_hi, b + 2 * s > budget_ps)
        return str(sv.check())
    z3res["L1_bind_over_budget"] = chk(0, 0)
    z3res["L2_slowdown_le_smax_over_budget"] = chk(0, s_max)
    z3res["L3_slowdown_smax_plus_1_over_budget"] = chk(s_max + 1, s_max + 1)
    z3res["s_max_ps"] = s_max
    z3res["z3_version"] = z3.get_version_string()
    exp = {"L1_bind_over_budget": "unsat", "L2_slowdown_le_smax_over_budget": "unsat",
           "L3_slowdown_smax_plus_1_over_budget": "sat"}
    for k, v in exp.items():
        if z3res[k] != v:
            fails.append(f"z3 {k} = {z3res[k]} (expected {v})")
    if s_max < 0:
        fails.append("binding cost exceeds budget; the R6.5.5 room-rule fallback applies")
except ImportError:
    fails.append("z3 unavailable")
log(f"z3 {z3res}")

rule_text = {
    "R6.5.9-a": f"FE-1 (tapleaf 0xc4) charge on x86 is FROZEN: C_FE = {C_FE} WU per check, plus K_FE = {K_FE} WU per operand byte above {BAND_TOP} B (R6.5.4). The price covers the slowest of the 5 benchmarked encodings (R6.5.4/R6.5.5) and is bound by the mixed 4M-WU block budget U_mix(1,602) = 251.21 ns (R6.5.6).",
    "R6.5.9-b": "Conforming validators MUST decode s1 with branch-free 64-bit-window logic: one count-leading-zeros per run and error flags OR-ed and tested once (R6.5.7). FE-1 validation code MUST NOT keep mutable static or thread-local storage; scratch space lives on the calling thread's stack (R6.5.8, fe1r_decode_acc, 8,208 B).",
    "R6.5.9-c": "A kernel accept is not an FE-1 accept. V4 exact tail consumption MUST run after the kernel and rejects 1- and 3-byte trailing tails (R6.5.7).",
    "R6.5.9-d": "Repricing triggers (pre-registered; nothing else reopens R6.5): (i) a conforming build or host measures max(2*median uplift, round max) > 251.21 ns; (ii) a non-x86 result from V2 bounty T-FE1-PORT-01 exceeds that budget under the same harness; (iii) a Red-Team equivalence or race counterexample against fe1r_decode_acc. On a trigger, C_FE moves to the R6.5.5 room-rule price for that host class. With no trigger, changes are deferred to v1.3.",
    "R6.5.9-e": "0 consensus bytes. No change to the witness layout, sighash, or the accept set relative to R6.5.8.",
}

verdict = "FREEZE_FE1_X86_AT_1602" if not fails else "FREEZE_BLOCKED"
report = {
    "rule": "SIT-BIP-0304 R6.5.9",
    "verdict": verdict,
    "C_FE_wu": C_FE, "K_FE_wu_per_byte": K_FE, "band_top_bytes": BAND_TOP,
    "bind_live_ns": live.get("u_bind_ns"), "bind_used_ns": bind_used_ns,
    "bind_ps": bind_ps, "budget_ps": budget_ps,
    "headroom_ns": round((budget_ps - bind_ps) / 1000, 3),
    "z3": z3res, "live_rerun": live, "manifest_sha256": manifest,
    "rule_text": rule_text, "notes": notes, "fails": fails,
    "status": "PASS" if not fails else "FAIL",
    "runtime_s": round(time.time() - T0, 2),
}
print(json.dumps(report, indent=1))
if fails:
    print("FAIL: R6.5.9 | " + "; ".join(fails))
    sys.exit(1)
print(f"PASS: R6.5.9 | manifest {len(manifest)}/5 | R6.5.8 live rc 0 KEEP | bind {bind_used_ns:.3f} ns vs U_mix {umix_ns} | "
      f"s_max {z3res['s_max_ps']/1000:.3f} ns | z3 L1 unsat L2 unsat L3 sat | {verdict} | {report['runtime_s']} s")
