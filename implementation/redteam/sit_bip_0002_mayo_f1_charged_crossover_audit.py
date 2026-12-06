#!/usr/bin/env python3
"""Red-Team MAYO-F1: do MAYO witness-byte crossovers survive SIT-BIP-0002 per-check charges?

Turns 1905/1909/1910 compared MAYO-2 and Falcon-padded-512 by literal key+signature
bytes. SIT-BIP-0002 R6.5/R6.8 charges every PQ check at least its per-algorithm
floor (Falcon 1,446 WU, ML-DSA-44 3,256 WU). This audit:
  1. builds 8 fresh keys x 32 signed digests for MAYO-1, MAYO-2, Falcon-padded-512
     and ML-DSA-44; every signature must verify and every tampered digest must fail;
  2. times warm verification on one pinned core in order-balanced rounds and derives
     a Falcon-anchored floor estimate C_a = ceil(1446 * t_a / t_Falcon);
  3. recomputes the 32-input crossover in charged weight, charge = max(literal, floor);
  4. proves with Z3 (timing-independent) that MAYO-2 is charged strictly more than
     Falcon for every payment/key count whenever its floor is >= 1,446 WU.
Python-binding overhead per call is uncorrected; it compresses ratios toward 1.
"""
import json
import math
import os
import random
import statistics
import sys
import time

_REAL_STDOUT = sys.stdout
sys.stdout = sys.stderr
import oqs  # noqa: E402
import z3  # noqa: E402
sys.stdout = _REAL_STDOUT

FAL = "Falcon-padded-512"
ML = "ML-DSA-44"
M1 = "MAYO-1"
M2 = "MAYO-2"
ALGS = [M1, M2, FAL, ML]
FALCON_FLOOR = 1446
ML_FLOOR = 3256
N_KEYS = 8
N_MSGS = 32
WARMUP = 2
ROUNDS = 48
SEED = 1912


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def field(n):
    return n + cs(n)


def zmax(a, b):
    return z3.If(a >= b, a, b)


def build(alg, rng):
    recs = []
    for _ in range(N_KEYS):
        with oqs.Signature(alg) as s:
            pk = s.generate_keypair()
            for _ in range(N_MSGS):
                m = rng.randbytes(32)
                recs.append((m, s.sign(m), pk))
    return recs


def time_task(verify, recs):
    t0 = time.perf_counter_ns()
    for m, sig, pk in recs:
        verify(m, sig, pk)
    return (time.perf_counter_ns() - t0) / len(recs)


def boot_ci(xs, seed, B=4000):
    r = random.Random(seed)
    meds = sorted(statistics.median(r.choices(xs, k=len(xs))) for _ in range(B))
    return meds[int(0.025 * B)], meds[int(0.975 * B) - 1]


def main():
    t_start = time.time()
    fails, notes = [], []
    enabled = set(oqs.get_enabled_sig_mechanisms())
    missing = [a for a in ALGS if a not in enabled]
    if missing:
        print(json.dumps({"status": "FAIL", "fails": [f"missing {missing}"]}))
        return 1
    cpus = sorted(os.sched_getaffinity(0))
    core = cpus[len(cpus) // 2]
    os.sched_setaffinity(0, {core})

    rng = random.Random(SEED)
    recs = {a: build(a, rng) for a in ALGS}
    ver = {a: oqs.Signature(a) for a in ALGS}

    pk_len, sig_len = {}, {}
    for a in ALGS:
        pks = {len(pk) for _, _, pk in recs[a]}
        sigs = {len(s) for _, s, _ in recs[a]}
        if len(pks) != 1 or len(sigs) != 1:
            fails.append(f"{a}: variable lengths pk={sorted(pks)} sig={sorted(sigs)}")
        pk_len[a], sig_len[a] = max(pks), max(sigs)
        bad = sum(1 for m, s, pk in recs[a] if not ver[a].verify(m, s, pk))
        if bad:
            fails.append(f"{a}: {bad} valid signatures rejected")
        tampered_ok = 0
        for i in range(0, len(recs[a]), N_MSGS):
            m, s, pk = recs[a][i]
            if ver[a].verify(bytes([m[0] ^ 1]) + m[1:], s, pk):
                tampered_ok += 1
        if tampered_ok:
            fails.append(f"{a}: {tampered_ok} tampered digests accepted")

    disc = {a: field(pk_len[a]) + field(sig_len[a]) for a in ALGS}
    ref = {a: field(sig_len[a]) for a in ALGS}

    # ---- timing: order-balanced rounds on one pinned core ----
    per_round = []
    for r in range(WARMUP + ROUNDS):
        rot = ALGS[r % 4:] + ALGS[:r % 4]
        if (r // 4) % 2:
            rot = rot[::-1]
        t = {}
        for a in rot:
            t[a] = time_task(ver[a].verify, recs[a])
        if r >= WARMUP:
            per_round.append(t)
    med_ns = {a: statistics.median(t[a] for t in per_round) for a in ALGS}
    ratio_vs_fal, ci_vs_fal, C_est = {}, {}, {}
    for i, a in enumerate([M1, M2, ML]):
        xs = [t[a] / t[FAL] for t in per_round]
        med = statistics.median(xs)
        lo, hi = boot_ci(xs, SEED + i)
        ratio_vs_fal[a] = med
        ci_vs_fal[a] = [lo, hi]
        C_est[a] = {"lo": math.ceil(FALCON_FLOOR * lo),
                    "hat": math.ceil(FALCON_FLOOR * med),
                    "hi": math.ceil(FALCON_FLOOR * hi)}
    fal_over_ml = statistics.median(t[FAL] / t[ML] for t in per_round)
    ml_anchor = {a: math.ceil(ML_FLOOR * statistics.median(t[a] / t[ML] for t in per_round)) for a in (M1, M2)}

    falc_disc = max(disc[FAL], FALCON_FLOOR)
    falc_ref = max(ref[FAL], FALCON_FLOOR)

    def charged_diff(a, C, n, k):
        return (k * max(disc[a], C) + (n - k) * max(ref[a], C)) - (k * falc_disc + (n - k) * falc_ref)

    def literal_diff(a, n, k):
        return (k * disc[a] + (n - k) * ref[a]) - (k * disc[FAL] + (n - k) * ref[FAL])

    def last_win(diffs):
        w = [k for k, d in enumerate(diffs, 1) if d < 0]
        return max(w) if w else None

    def refs_to_win(a, C):
        dd = max(disc[a], C) - falc_disc
        dr = max(ref[a], C) - falc_ref
        if dr < 0 and dd >= 0:
            return {"dd": dd, "dr": dr, "refs_per_disclosed_key": dd // (-dr) + 1}
        if dr >= 0 and dd > 0:
            return {"dd": dd, "dr": dr, "refs_per_disclosed_key": None}
        return {"dd": dd, "dr": dr, "refs_per_disclosed_key": 0}

    sweep32 = {}
    for a in (M1, M2):
        lit = [literal_diff(a, 32, k) for k in range(1, 33)]
        row = {"literal_last_mayo_win_keys": last_win(lit),
               "literal_first_shared_win_payments": next((n for n in range(1, 10001) if literal_diff(a, n, 1) < 0), None)}
        for lab in ("lo", "hat", "hi"):
            ch = [charged_diff(a, C_est[a][lab], 32, k) for k in range(1, 33)]
            row[f"charged_last_mayo_win_keys@C_{lab}"] = last_win(ch)
            row[f"charged_diff_k1_k32@C_{lab}"] = [ch[0], ch[-1]]
            row[f"refs_to_win@C_{lab}"] = refs_to_win(a, C_est[a][lab])
        sweep32[a] = row

    # ---- Z3: timing-independent lemma for MAYO-2 ----
    premise = disc[M2] > falc_disc and ref[M2] <= FALCON_FLOOR
    C = z3.Int("C")
    s = z3.Solver()
    s.add(C >= FALCON_FLOOR)
    s.add(z3.Or(zmax(z3.IntVal(disc[M2]), C) <= falc_disc,
                zmax(z3.IntVal(ref[M2]), C) < falc_ref))
    lemma_per_check = str(s.check())
    if premise and lemma_per_check != "unsat":
        fails.append(f"per-check lemma returned {lemma_per_check}")
    if not premise:
        notes.append("lemma premise false: MAYO-2 disclosure not heavier than Falcon or ref above floor")

    def full_sum(a, Cc):
        n, k = z3.Ints("n k")
        sv = z3.Solver()
        sv.add(k >= 1, n >= k, n <= 10**6)
        sv.add(k * max(disc[a], Cc) + (n - k) * max(ref[a], Cc) <= k * falc_disc + (n - k) * falc_ref)
        res = sv.check()
        wit = None
        if res == z3.sat:
            mdl = sv.model()
            wit = {"n": mdl[n].as_long(), "k": mdl[k].as_long()}
        return str(res), wit

    z3_m2_at_lo, wit_lo = full_sum(M2, C_est[M2]["lo"])
    z3_m2_at_floor, _ = full_sum(M2, FALCON_FLOOR)
    z3_m2_at_1445, wit_1445 = full_sum(M2, FALCON_FLOOR - 1)
    if z3_m2_at_floor != "unsat":
        fails.append("full-sum lemma at C=1446 not unsat")

    finding_m2 = ci_vs_fal[M2][0] > 1.0
    unfloored_amp = C_est[M2]["hat"] / ref[M2]

    verdict = (
        f"MAYO-F1 {'CONFIRMED' if finding_m2 else 'NOT CONFIRMED'} on this host: MAYO-2 verify = "
        f"{ratio_vs_fal[M2]:.3f}x Falcon (95% CI {ci_vs_fal[M2][0]:.3f}-{ci_vs_fal[M2][1]:.3f}), floor estimate "
        f"{C_est[M2]['hat']} WU (lo {C_est[M2]['lo']}). Literal-byte 32-input crossover: MAYO-2 wins up to "
        f"{sweep32[M2]['literal_last_mayo_win_keys']} keys; charged: "
        f"{sweep32[M2]['charged_last_mayo_win_keys@C_lo']} at C_lo. MAYO-1 verify = {ratio_vs_fal[M1]:.3f}x Falcon.")

    out = {
        "audit": "Red-Team MAYO-F1 charged crossover vs Falcon-padded-512",
        "pinned_core": core,
        "rounds": ROUNDS,
        "records_per_alg": N_KEYS * N_MSGS,
        "pk_bytes": pk_len, "sig_bytes": sig_len,
        "literal_disclosure_wu": disc, "literal_reference_wu": ref,
        "median_verify_ns": med_ns,
        "ratio_vs_falcon": ratio_vs_fal, "ratio_vs_falcon_ci95": ci_vs_fal,
        "falcon_over_mldsa_measured": fal_over_ml,
        "falcon_over_mldsa_adopted_floors": FALCON_FLOOR / ML_FLOOR,
        "floor_estimate_falcon_anchor": C_est,
        "floor_estimate_mldsa_anchor": ml_anchor,
        "sweep_32_inputs": sweep32,
        "z3": {"mayo2_per_check_lemma_C_ge_1446": lemma_per_check,
               "mayo2_full_sum_at_C_lo": z3_m2_at_lo, "witness_at_C_lo": wit_lo,
               "mayo2_full_sum_at_1446": z3_m2_at_floor,
               "mayo2_full_sum_at_1445": z3_m2_at_1445, "witness_at_1445": wit_1445},
        "mayo2_unfloored_work_amplification": unfloored_amp,
        "finding_mayo2_never_wins_charged": finding_m2,
        "verdict": verdict,
        "release_blocking": False,
        "scope": "One server host, liboqs via Python bindings (per-call overhead uncorrected; compresses ratios toward 1). Floors are Falcon-anchored proportional estimates, not a W3.1-d gate run. Charge model: max(literal field WU, floor) per check, common tapleaf/control-block bytes cancel. MAYO is not in v0.9.",
        "notes": notes, "fails": fails,
        "status": "PASS" if not fails else "FAIL",
        "runtime_s": round(time.time() - t_start, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    print(f"{out['status']}: MAYO-F1 | core {core} | MAYO-2/Falcon {ratio_vs_fal[M2]:.3f} "
          f"[{ci_vs_fal[M2][0]:.3f},{ci_vs_fal[M2][1]:.3f}] C_hat {C_est[M2]['hat']} | MAYO-1/Falcon {ratio_vs_fal[M1]:.3f} "
          f"C_hat {C_est[M1]['hat']} | z3 lemma {lemma_per_check} @1446 {z3_m2_at_floor} @1445 {z3_m2_at_1445} | {out['runtime_s']} s")
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
