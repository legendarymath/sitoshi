#!/usr/bin/env python3
"""Red-Team FN-DSA-R1: is Falcon-padded-512 signing time key-dependent?

Threat: Fouque-Kirchner-Tibouchi-Wallet-Yu (2019) showed that a non-isochronous
Gaussian sampler leaks the Gram-Schmidt norms of a Falcon/NTRU secret basis via
signing time. Round-3+ Falcon claims an isochronous sampler. This audit tests
the deployed liboqs build for a *key-dependent mean signing time*.

Design (paired, interleaved):
  * K keys per algorithm. Each round draws one fresh 32-byte message and signs it
    with every key in a freshly shuffled order -> message effect and host drift
    cancel inside a round.
  * Pinned to one core, gc disabled, warm-up per key.
  * Rounds containing any sample above the pooled 99th percentile are dropped as
    a whole (pairing preserved, threshold is key-blind).
  * Friedman test across keys + paired t on every key pair (dudect |t|>4.5).
  * Replication: panel B on the SAME keys; a real key leak reproduces the per-key
    offset ranking (Spearman rho >= 0.8). Noise does not.
  * Positive control: live busy-wait of CTRL_DELAY_NS added to key 0's timing
    window; the harness must recover it, else a null result is UNDERPOWERED.

Scope limits (stated, not hidden): x86 with hardware FPU, Python-level timing,
mean wall-clock only. No power/EM, no FPU-less Cortex-M emulated-float path.

Also records whether the SIT-BIP-0304 closure ledger changed since T2010 and,
only if it did, reruns Red-Team's unchanged T2008 F10 gate.
Exit 1 only on harness failure (bad signature, missing data).
"""
import os, sys, json, time, gc, hashlib, random, subprocess, itertools
import numpy as np
from scipy import stats
import oqs

T0 = time.time()


def log(m):
    print(f"[rt-fndsa-r1 {time.time()-T0:7.2f}s] {m}", file=sys.stderr, flush=True)


HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
K = 6
ROUNDS = int(os.environ.get("RT_ROUNDS", "2500"))
WARM = 150
CTRL_ROUNDS = 1200
CTRL_DELAY_NS = 1500
ALGS = ["Falcon-padded-512", "ML-DSA-44"]
T_LEAK = 4.5
P_LEAK = 1e-4
RHO_REP = 0.8

LEDGER = os.path.join(ROOT, "specs", "drafts", "sit_bip_0304_adoption_closure_ledger.py")
GATE = os.path.join(ROOT, "implementation", "redteam", "sit_bip_0304_r663_f10_port_trigger_closure_gate.py")
T2010_LEDGER_SHA = "c5b73095c81012e83c45de2bf0d171d602184ff8968600975676653f52f71983"
RELEASE_TOKEN = "F7_F9_CLOSED_REDTEAM_RELEASES_FE1"


def pin():
    try:
        cpus = sorted(os.sched_getaffinity(0))
        c = cpus[len(cpus) // 2]
        os.sched_setaffinity(0, {c})
        return c
    except Exception:
        return None


def busy(ns):
    end = time.perf_counter_ns() + ns
    while time.perf_counter_ns() < end:
        pass


def make_keys(alg):
    signers, pks = [], []
    for _ in range(K):
        s = oqs.Signature(alg)
        pks.append(s.generate_keypair())
        signers.append(s)
    return signers, pks


def panel(alg, signers, pks, rounds, rng, delay_key=None, delay_ns=0):
    X = np.zeros((rounds, K), dtype=np.int64)
    bad = checked = 0
    order = list(range(K))
    pc = time.perf_counter_ns
    for k in range(K):
        for _ in range(WARM):
            signers[k].sign(os.urandom(32))
    check_every = max(1, rounds // 50)
    verifier = oqs.Signature(alg)
    gc.disable()
    try:
        for r in range(rounds):
            m = os.urandom(32)
            rng.shuffle(order)
            sigs = {}
            for k in order:
                s = signers[k]
                t0 = pc()
                sig = s.sign(m)
                if k == delay_key:
                    busy(delay_ns)
                X[r, k] = pc() - t0
                sigs[k] = sig
            if r % check_every == 0:
                for k in range(K):
                    checked += 1
                    if not verifier.verify(m, sigs[k], pks[k]):
                        bad += 1
    finally:
        gc.enable()
    return X, bad, checked


def analyse(X):
    thr = np.percentile(X, 99.0)
    keep = (X <= thr).all(axis=1)
    Y = X[keep].astype(float)
    n = len(Y)
    fr = stats.friedmanchisquare(*[Y[:, k] for k in range(K)])
    D = Y - Y.mean(axis=1, keepdims=True)
    offs = D.mean(axis=0)
    tmax, pair, sds = 0.0, None, []
    for a, b in itertools.combinations(range(K), 2):
        d = Y[:, a] - Y[:, b]
        sd = d.std(ddof=1)
        sds.append(sd)
        t = d.mean() / (sd / np.sqrt(n)) if sd > 0 else 0.0
        if abs(t) > abs(tmax):
            tmax, pair = float(t), [a, b]
    med = float(np.median(Y))
    mde = T_LEAK * float(np.median(sds)) / np.sqrt(n)
    return {
        "rounds_kept": int(n),
        "trim_threshold_ns": float(thr),
        "median_ns": round(med, 1),
        "friedman_stat": round(float(fr.statistic), 3),
        "friedman_p": float(fr.pvalue),
        "key_offset_ns": [round(float(x), 1) for x in offs],
        "max_abs_offset_ns": round(float(np.abs(offs).max()), 1),
        "max_abs_offset_pct": round(100 * float(np.abs(offs).max()) / med, 4),
        "max_paired_t": round(tmax, 3),
        "max_t_pair": pair,
        "mde_pair_ns_at_t4_5": round(mde, 1),
        "mde_pct_of_median": round(100 * mde / med, 4),
    }


def fe1_status():
    out = {"ledger_exists": os.path.exists(LEDGER), "gate_exists": os.path.exists(GATE)}
    if not out["ledger_exists"]:
        out["status"] = "HELD_LEDGER_MISSING"
        return out
    sha = hashlib.sha256(open(LEDGER, "rb").read()).hexdigest()
    out["ledger_sha256"] = sha
    out["changed_since_t2010"] = sha != T2010_LEDGER_SHA
    if not out["changed_since_t2010"]:
        out["status"] = "HELD_LEDGER_UNCHANGED_SINCE_T2010_GATE_FAIL"
        out["gate_run"] = False
        return out
    if not out["gate_exists"]:
        out["status"] = "HELD_GATE_MISSING"
        return out
    log("ledger changed -> running unchanged T2008 F10 gate")
    try:
        p = subprocess.run([sys.executable, GATE], cwd=ROOT, capture_output=True, text=True, timeout=170)
        txt = p.stdout + p.stderr
        last = [l for l in txt.splitlines() if l.startswith("PASS:") or l.startswith("FAIL:")]
        out.update(gate_run=True, gate_rc=p.returncode, gate_summary=last[-1][:600] if last else txt[-600:])
        out["status"] = "WITHDRAWN" if (p.returncode == 0 and RELEASE_TOKEN in txt) else "HELD_GATE_NOT_PASSED"
    except subprocess.TimeoutExpired:
        out.update(gate_run=True, gate_rc=None, status="HELD_GATE_TIMEOUT")
    return out


def main():
    core = pin()
    rng = random.Random(int.from_bytes(os.urandom(8), "big"))
    log(f"pinned core {core} | oqs {getattr(oqs, 'oqs_version', lambda: '?')()} | K {K} rounds {ROUNDS}")
    res, total_bad, total_checked = {}, 0, 0
    for alg in ALGS:
        signers, pks = make_keys(alg)
        XA, bA, cA = panel(alg, signers, pks, ROUNDS, rng)
        XB, bB, cB = panel(alg, signers, pks, ROUNDS, rng)
        total_bad += bA + bB
        total_checked += cA + cB
        A, B = analyse(XA), analyse(XB)
        rho = float(stats.spearmanr(A["key_offset_ns"], B["key_offset_ns"]).correlation)
        leak = (A["friedman_p"] < P_LEAK and B["friedman_p"] < P_LEAK and abs(A["max_paired_t"]) > T_LEAK
                and abs(B["max_paired_t"]) > T_LEAK and rho >= RHO_REP)
        res[alg] = {"panel_A": A, "panel_B": B, "offset_rank_spearman": round(rho, 4),
                    "replicated_key_signal": bool(leak)}
        log(f"{alg}: med {A['median_ns']:.0f} ns | Friedman p A {A['friedman_p']:.3g} B {B['friedman_p']:.3g} | "
            f"|t| A {abs(A['max_paired_t']):.2f} B {abs(B['max_paired_t']):.2f} | rho {rho:.3f} | "
            f"max off {A['max_abs_offset_ns']}/{B['max_abs_offset_ns']} ns | MDE {A['mde_pair_ns_at_t4_5']} ns")

    # Live positive control on Falcon: key 0 gets +CTRL_DELAY_NS inside the timing window.
    alg = ALGS[0]
    signers, pks = make_keys(alg)
    XC, bC, cC = panel(alg, signers, pks, CTRL_ROUNDS, rng, delay_key=0, delay_ns=CTRL_DELAY_NS)
    total_bad += bC
    total_checked += cC
    C = analyse(XC)
    expect = CTRL_DELAY_NS * (K - 1) / K
    got = C["key_offset_ns"][0]
    ctrl_ok = C["friedman_p"] < P_LEAK and 0.5 * expect <= got <= 1.5 * expect
    log(f"control: injected {CTRL_DELAY_NS} ns -> key0 offset {got} ns (expect {expect:.0f}) p {C['friedman_p']:.3g} ok {ctrl_ok}")

    if total_bad or total_checked == 0:
        print(json.dumps({"status": "FAIL", "bad_signatures": total_bad, "checked": total_checked}))
        print(f"FAIL: FN-DSA-R1 harness | bad signatures {total_bad}/{total_checked}")
        sys.exit(1)

    falcon_leak = res[ALGS[0]]["replicated_key_signal"]
    if falcon_leak:
        verdict = "FALCON_KEY_DEPENDENT_TIMING_REPLICATED"
    elif not ctrl_ok:
        verdict = "UNDERPOWERED_CONTROL_NOT_RECOVERED"
    else:
        verdict = "NO_REPLICATED_KEY_TIMING_SIGNAL_ABOVE_MDE"

    fe1 = fe1_status()
    log(f"FE-1: {fe1['status']}")
    report = {
        "audit": "FN-DSA-R1 keyed signing timing",
        "status": "PASS",
        "verdict": verdict,
        "pinned_core": core,
        "design": {"keys": K, "rounds_per_panel": ROUNDS, "warmup_per_key": WARM, "trim": "pooled p99, whole round",
                    "t_leak": T_LEAK, "p_leak": P_LEAK, "rho_replication": RHO_REP},
        "results": res,
        "positive_control": {"alg": alg, "delay_ns": CTRL_DELAY_NS, "expected_offset_ns": expect,
                             "recovered_offset_ns": got, "friedman_p": C["friedman_p"], "recovered": bool(ctrl_ok),
                             "panel": C},
        "signatures_verified": total_checked,
        "scope_limits": ["x86 hardware FPU only", "Python-level wall-clock timing", "mean offsets only",
                         "no power/EM", "no FPU-less emulated-float signer"],
        "fe1": fe1,
        "file_sha256": hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest(),
        "runtime_s": round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1, default=float))
    fa, ml = res[ALGS[0]], res[ALGS[1]]
    print(f"PASS: FN-DSA-R1 | Falcon p {fa['panel_A']['friedman_p']:.3g}/{fa['panel_B']['friedman_p']:.3g} "
          f"|t| {abs(fa['panel_A']['max_paired_t']):.2f}/{abs(fa['panel_B']['max_paired_t']):.2f} rho {fa['offset_rank_spearman']} "
          f"MDE {fa['panel_A']['mde_pct_of_median']}% | ML-DSA p {ml['panel_A']['friedman_p']:.3g}/{ml['panel_B']['friedman_p']:.3g} "
          f"rho {ml['offset_rank_spearman']} | control {got}/{expect:.0f} ns ok {ctrl_ok} | {verdict} | FE-1 {fe1['status']} | "
          f"{report['runtime_s']} s")


if __name__ == "__main__":
    main()
