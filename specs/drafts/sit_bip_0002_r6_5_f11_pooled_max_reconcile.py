#!/usr/bin/env python3
"""SIT-BIP-0002 R6.5-F11: reconcile F10 (rule H headroom, T2381) with RT-Q3D.12 pooled-max seal (T2379).

No price is changed. The gate:
  1. reruns the F10 draft and checks its printed tables against pinned literals and its sha16;
  2. checks F10 >= RT-Q3D.12 SEAL row by row (pooled-max rule => F10 is a fixed point);
  3. recovers the pool sizes behind RT-Q3D.12's printed repeat-raise bounds;
  4. checks block work under F10 prices with pooled-max work estimates (<= 1.2x);
  5. Z3: pooled-max reports <= SEAL cannot move F10; budget lemma; controls.
Rule after F11: Red-Team same-harness retimes raise a row to max(current, pooled max);
external cross-CPU reports keep X1 (2nd-highest of >=3 per class, 1.25x cap). Rule H retired.
Deterministic; no timing. 0 consensus bytes.
"""
import ast, json, os, re, subprocess, sys, time

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
F10_PATH = os.path.join(HERE, "sit_bip_0002_r6_5_f10_rtq3d11_headroom_seal.py")

ROWS = ["OV-Ip", "OV-Is", "MAYO-2", "MAYO-1", "OV-Ip-pkc", "OV-Ip-pkc-skc", "OV-Is-pkc",
        "OV-Is-pkc-skc", "QRUOV-1q127L3-aes", "MAYO-3", "QRUOV-1q31L3-aes", "QRUOV-1q31L3-shake"]
Q31 = ["QRUOV-1q31L3-aes", "QRUOV-1q31L3-shake"]
BLOCK = 4_000_000

F10_SHA16 = "c7357f17e5963429"
F10_REF_LIT = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 41293}
F10_FIRST_LIT = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41363}

# RT-Q3D.12 (T2379) printed seal, token RTQ3D12_POOLED_MAX_HOLDS
SEAL_SHA16 = "0c4bfddcecfd5ab7"
SEAL_REF = {'OV-Ip': 1146, 'OV-Is': 1632, 'MAYO-2': 1041, 'MAYO-1': 1997, 'OV-Ip-pkc': 2436, 'OV-Ip-pkc-skc': 2436, 'OV-Is-pkc': 2799, 'OV-Is-pkc-skc': 2799, 'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 5216, 'QRUOV-1q31L3-shake': 40992}
SEAL_FIRST = {'OV-Ip': 321441, 'OV-Is': 412262, 'MAYO-2': 3171, 'MAYO-1': 1997, 'OV-Ip-pkc': 46730, 'OV-Ip-pkc-skc': 46730, 'OV-Is-pkc': 66678, 'OV-Is-pkc-skc': 66678, 'QRUOV-1q127L3-aes': 24460, 'MAYO-3': 4629, 'QRUOV-1q31L3-aes': 23802, 'QRUOV-1q31L3-shake': 41060}
P_REPEAT_PRINTED = {"QRUOV-1q31L3-aes": 0.0769, "QRUOV-1q31L3-shake": 0.0441}
K_NEW = 4
SHAKE_REPORT_RANGE = (40719, 40992)          # T2379 summary
SHAKE_MAX_STEP = {"ref": 38, "first": 92}    # T2375 raise over F9
RTQ3D11_ATTACK = {"n": 140, "work_total_wu": 4707551.0}  # T2375 r1_attack

checks, failures = [], []


def check(name, ok, detail=None):
    checks.append(name)
    if not ok:
        failures.append({"check": name, "detail": detail})
    return ok


# 1. rerun F10
proc = subprocess.run([sys.executable, F10_PATH], cwd=ROOT, capture_output=True, text=True, timeout=600)
out = proc.stdout
check("f10_exit0", proc.returncode == 0, proc.stderr[-400:])
check("f10_token", "F10_HEADROOM_FROZEN" in out)
m = re.search(r'"f10_table_sha256":\s*"([0-9a-f]{64})"', out)
f10_sha = m.group(1) if m else None
check("f10_sha16", bool(f10_sha) and f10_sha.startswith(F10_SHA16), f10_sha)


def grab(prefix):
    for line in out.splitlines():
        if line.startswith(prefix):
            return ast.literal_eval(line[len(prefix):].strip())
    return None


f10_ref = grab("F10_REF = ")
f10_first = grab("F10_FIRST = ")
check("f10_ref_matches_literals", f10_ref == F10_REF_LIT, f10_ref)
check("f10_first_matches_literals", f10_first == F10_FIRST_LIT, f10_first)
check("rows_complete", set(F10_REF_LIT) == set(ROWS) == set(SEAL_REF) == set(SEAL_FIRST))

# 2. dominance
equal_rows, margins = 0, {}
for tbl_f10, tbl_seal, tag in ((F10_REF_LIT, SEAL_REF, "ref"), (F10_FIRST_LIT, SEAL_FIRST, "first")):
    for r in ROWS:
        check(f"dominates_{tag}_{r}", tbl_f10[r] >= tbl_seal[r], (tbl_f10[r], tbl_seal[r]))
        if tbl_f10[r] == tbl_seal[r]:
            equal_rows += 1
        else:
            margins[f"{r}/{tag}"] = tbl_f10[r] - tbl_seal[r]
check("equal_entries_22", equal_rows == 22, equal_rows)
check("only_shake_differs", set(margins) == {"QRUOV-1q31L3-shake/ref", "QRUOV-1q31L3-shake/first"}, margins)
sm_ref = margins.get("QRUOV-1q31L3-shake/ref", 0)
sm_first = margins.get("QRUOV-1q31L3-shake/first", 0)
check("shake_margin_301_303", (sm_ref, sm_first) == (301, 303), (sm_ref, sm_first))
check("margin_ge_3x_step", sm_ref >= 3 * SHAKE_MAX_STEP["ref"] and sm_first >= 3 * SHAKE_MAX_STEP["first"])
check("seal_is_top_of_report_range", SEAL_REF["QRUOV-1q31L3-shake"] == SHAKE_REPORT_RANGE[1])

# 3. recover pool sizes behind printed p_repeat
pools = {}
for r, p in P_REPEAT_PRINTED.items():
    ns = [n for n in range(1, 500)
          if round(K_NEW * (K_NEW - 1) / ((n + K_NEW) * (n + K_NEW - 1)), 4) == p]
    check(f"pool_unique_{r}", len(ns) == 1, ns)
    if ns:
        n = ns[0]
        pr = K_NEW * (K_NEW - 1) / ((n + K_NEW) * (n + K_NEW - 1))
        pools[r] = {"n": n, "p_repeat": round(pr, 6)}
        check(f"p_repeat_le_10pct_{r}", pr <= 0.10, pr)
check("pools_9_13", pools.get("QRUOV-1q31L3-aes", {}).get("n") == 9 and pools.get("QRUOV-1q31L3-shake", {}).get("n") == 13, pools)

# 4. block work at F10 prices, pooled-max work estimates
budget = {}
for r in ROWS:
    n = BLOCK // F10_FIRST_LIT[r]
    ratio = n * SEAL_FIRST[r] / BLOCK
    budget[r] = {"n_first": n, "work_ratio": round(ratio, 4)}
    check(f"budget_{r}", ratio <= 1.0, ratio)
check("shake_n96", budget["QRUOV-1q31L3-shake"]["n_first"] == 96)
check("shake_ratio_0p9854", abs(budget["QRUOV-1q31L3-shake"]["work_ratio"] - 0.9854) < 1e-3, budget["QRUOV-1q31L3-shake"])
per = RTQ3D11_ATTACK["work_total_wu"] / RTQ3D11_ATTACK["n"]
attack_ratio = 96 * per / BLOCK
check("rtq3d11_attack_closed", attack_ratio <= 1.2, attack_ratio)

# 5. Z3
import z3
zres = {}
for tag, tf, ts in (("ref", F10_REF_LIT, SEAL_REF), ("first", F10_FIRST_LIT, SEAL_FIRST)):
    for r in Q31:
        xs = [z3.Int(f"x{i}") for i in range(13)]
        price = z3.IntVal(tf[r])
        for x in xs:
            price = z3.If(x > price, x, price)
        s = z3.Solver()
        s.add([z3.And(x >= 0, x <= ts[r]) for x in xs])
        s.add(price != tf[r])
        zres[f"fixed_point_{tag}_{r}"] = str(s.check())
        c = z3.Solver()
        c.add([z3.And(x >= 0, x <= tf[r] + 1) for x in xs])
        c.add(price != tf[r])
        zres[f"ctrl_move_{tag}_{r}"] = str(c.check())
n, w = z3.Ints("n w")
s = z3.Solver()
s.add(n >= 0, n * F10_FIRST_LIT["QRUOV-1q31L3-shake"] <= BLOCK, w >= 0,
      w <= SEAL_FIRST["QRUOV-1q31L3-shake"], 5 * n * w > 6 * BLOCK)
zres["budget_lemma"] = str(s.check())
c = z3.Solver()
c.add(n >= 0, n * F10_FIRST_LIT["QRUOV-1q31L3-shake"] <= BLOCK, w >= 0, 5 * n * w > 6 * BLOCK)
zres["ctrl_budget_unbounded_w"] = str(c.check())
zres["version"] = z3.get_version_string()
for k, v in zres.items():
    if k.startswith("fixed_point") or k == "budget_lemma":
        check(f"z3_{k}", v == "unsat", v)
    elif k.startswith("ctrl"):
        check(f"z3_{k}", v == "sat", v)

token = "F11_POOLED_MAX_RECONCILED_R65_CLOSED" if not failures else "F11_FAIL"
report = {
    "spec": "SIT-BIP-0002 R6.5-F11",
    "f10_sha16": F10_SHA16, "seal_sha16": SEAL_SHA16,
    "price_change": "none (F10 literals retained)",
    "shake_margin_over_pooled_max": {"ref": sm_ref, "first": sm_first},
    "pools": pools, "block_budget_at_f10": budget,
    "rtq3d11_attack_ratio_at_f10": round(attack_ratio, 4),
    "z3": zres,
    "rules_after_f11": {
        "red_team_same_harness": "price := max(current, pooled max of all non-void reports); no headroom multiplier",
        "external_cross_cpu": "X1 unchanged: 2nd-highest of >=3 per class, 1 report/submitter, 1.25x cap, escalate above",
        "rule_H": "retired; F10 headroom kept as literals because it dominates the pooled max",
        "architect_hand_edits": "none further (directive 9); R6.5 changes only via the two rules above"},
    "red_team_handoff": "Rerun RT-Q3D.12 with SEAL table = F10 literals (sha16 c7357f17e5963429). Expected POOLED_MAX_HOLDS with no raise. Only the T-R65-F9-XCPU / T-412 cross-CPU reports can still raise q31.",
    "scope": "Deterministic; no timing. Inputs: F10 rerun + T2375/T2379 printed values. 0 consensus bytes.",
    "checks_passed": len(checks) - len(failures), "checks_total": len(checks),
    "failures": failures, "token": token, "runtime_s": round(time.time() - T0, 2)}
print(json.dumps(report, indent=1))
print(f"{'PASS' if not failures else 'FAIL'}: SIT-BIP-0002 R6.5-F11 | {token} | f10={F10_SHA16} >= seal={SEAL_SHA16} | shake_margin={sm_ref}/{sm_first} | {len(checks)-len(failures)}/{len(checks)} checks")
sys.exit(0 if not failures else 1)
