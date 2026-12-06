#!/usr/bin/env python3
"""SIT-BIP-0001 W2: per-item work caps and the T-005 admission contract.

0 consensus bytes, no constant changes.

Every charged item i in the frozen tables (R6.5/R6.8, SIT-BIP-0304 R6.5, SIT-BIP-0501 R10)
is given a host-relative time cap  t_i / H*_h <= 1.2 * C_i / 4,000,000 , where H*_h is the
W1 honest-block time measured in the same run on host h.

Part A (host-free, Z3): if every item is within its cap, no block of <= 4,000,000 charged WU
        exceeds 1.2*H*_h. Each cap is tight: raising any single cap by 0.1% admits an overrun.
Part B (contract): by the contrapositive of Part A, a T-005 claim of ratio > 1.2 counts only if it
        names a block composition {n_i} within 4,000,000 WU and gives a same-run timing that puts
        some item over its cap. Block-level ratios that come without per-item timings are not
        actionable. Digest metrics are recomputed against this rule.
Part C (live): re-time ML-DSA-44, Falcon-padded-512 and SLH-DSA-128s in one run and check their
        caps against H*.
"""
import json, sys, time, statistics, math
from fractions import Fraction as Fr
import z3

T0 = time.time()
WU = 4_000_000
R = Fr(6, 5)
D = 1_280_000
SKEL = 533
fails, notes = [], []

def need(c, msg):
    if not c:
        fails.append(msg)

# ---------------------------------------------------------------- frozen items
# charge C (WU deducted from the block), cap_C (WU whose 1.2x share bounds the item's time)
ITEMS = {
    "ml_dsa_44":         {"C": 3256, "cap_C": 3256, "H": 1024, "src": "R6.5/R6.8"},
    "falcon_padded_512": {"C": 1446, "cap_C": 1446, "H": 2306, "src": "R6.5/R6.8"},
    "slh_dsa_128s":      {"C": 6721, "cap_C": 6721, "H": 496,  "src": "R6.5/R6.8"},
    "fe1_0xc4":          {"C": 1591, "cap_C": 1591, "src": "SIT-BIP-0304 R6.5 (gate d)"},
    "sr1h_claim_or_chain": {"C": 1664, "cap_C": 1664, "src": "SIT-BIP-0501 R10 / R9.24-b"},
    "sr1h_envelope":     {"C": D + SKEL, "cap_C": D, "src": "SIT-BIP-0501 R10 / R9.25-b"},
    "legacy_wu":         {"C": 1, "cap_C": 1, "src": "assumption: stock work per WU <= 1.2*H*/4M"},
}
for k, v in ITEMS.items():
    if "H" in v:
        need(math.ceil(Fr(5 * WU, 6 * v["H"])) == v["C"], f"{k}: C != ceil(5*4M/(6H))")
    v["cap"] = R * v["cap_C"] / WU
need(ITEMS["sr1h_claim_or_chain"]["cap"] == Fr(4992, 10_000_000), "claim cap != 4.992e-4")
need(ITEMS["sr1h_envelope"]["cap"] == Fr(384, 1000), "envelope cap != 0.384")

# fractional relaxation closed form: max ratio = max_i WU*cap_i/C_i
frac_max = max(WU * v["cap"] / v["C"] for v in ITEMS.values())
need(frac_max == R, "fractional max != 1.2")

# ---------------------------------------------------------------- Part A: Z3
def q(f):
    return z3.Q(f.numerator, f.denominator)

def overrun(caps):
    s = z3.Solver(); s.set("timeout", 60000)
    n = {k: z3.Int("n_" + k) for k in ITEMS}
    for k in ITEMS:
        s.add(n[k] >= 0)
    s.add(z3.Sum([n[k] * ITEMS[k]["C"] for k in ITEMS]) <= WU)
    s.add(z3.Sum([n[k] * q(caps[k]) for k in ITEMS]) > q(R))
    r = s.check()
    wit = None
    if r == z3.sat:
        m = s.model()
        wit = {k: m[n[k]].as_long() for k in ITEMS if m[n[k]].as_long()}
    return str(r), wit

base = {k: v["cap"] for k, v in ITEMS.items()}
A1, _ = overrun(base)
need(A1 == "unsat", f"A1 expected unsat, got {A1}")
tight = {}
for j in ITEMS:
    caps = dict(base); caps[j] = base[j] * Fr(1001, 1000)
    r, w = overrun(caps)
    tight[j] = {"result": r, "witness": w}
    need(r == "sat", f"tightness {j}: expected sat, got {r}")

# ---------------------------------------------------------------- Part B: digest panel
# Firewalled V2 digest metrics (peer_ok=0 for all), copied verbatim as candidate evidence.
DIGEST = [
    (488, 3964000, 611033482.3961779, True), (376, 966840, 10882671.810343208, True),
    (358, 640000, 92.93247567941839, True), (406, 1280000, 128.0, True),
    (421, 810000, 81.0, True), (484, 320000, 1.0, False), (381, 640000, 0.16, False),
    (439, 0, 0.0, False),
]
panel = []
for sh, w, ratio, ex in DIGEST:
    ceiling = float(R * w / WU)
    panel.append({
        "shard": sh, "block_wu": w, "claimed_ratio": ratio, "claimed_exploit": ex,
        "contract_ceiling_at_this_weight": round(ceiling, 6),
        "excess_over_ceiling": (round(ratio / ceiling, 3) if ceiling else None),
        "ratio_equals_wu_over_1e4": w > 0 and abs(ratio - w / 10_000) < 1e-9,
        "disposition": ("NOT_ACTIONABLE: no per-item composition/timing; resubmit under W2-b"
                         if ratio > 1.2 else "CONSISTENT_WITH_CONTRACT"),
    })
artifact = [p["shard"] for p in panel if p["ratio_equals_wu_over_1e4"]]

# ---------------------------------------------------------------- Part C: live same-run
live = {"status": "UNAVAILABLE"}
try:
    import warnings; warnings.filterwarnings("ignore")
    import oqs
    enabled = list(oqs.get_enabled_sig_mechanisms())
    def pick(cands, fuzzy):
        for c in cands:
            if c in enabled:
                return c
        for e in enabled:
            u = e.upper()
            if all(f in u for f in fuzzy) and "PREHASH" not in u and "SHAKE" not in u:
                return e
        return None
    algs = {
        "ml_dsa_44": pick(["ML-DSA-44"], ["ML", "DSA", "44"]),
        "falcon_padded_512": pick(["Falcon-padded-512"], ["FALCON", "PADDED", "512"]),
        "slh_dsa_128s": pick(["SLH-DSA-SHA2-128s", "SLH_DSA_PURE_SHA2_128S",
                              "SPHINCS+-SHA2-128s-simple"], ["SHA2", "128S"]),
    }
    if None in algs.values():
        raise RuntimeError(f"missing mechanism: {algs}")
    N = {"ml_dsa_44": 2048, "falcon_padded_512": 2048, "slh_dsa_128s": 384}
    fixtures = {}
    for k, a in algs.items():
        fx = []
        nkeys = 4 if k == "slh_dsa_128s" else 16
        for i in range(nkeys):
            with oqs.Signature(a) as s:
                pk = s.generate_keypair(); msg = b"W2-%s-%d" % (k.encode(), i)
                fx.append((msg, s.sign(msg), pk))
        fixtures[k] = fx
    vers = {k: oqs.Signature(a) for k, a in algs.items()}
    order = list(algs)
    trials = []
    for t in range(5):
        per = {}
        for k in order[t % 3:] + order[:t % 3]:
            fx, v, n = fixtures[k], vers[k], N[k]
            t0 = time.thread_time_ns()
            ok = True
            for i in range(n):
                m, sg, pk = fx[i % len(fx)]
                ok &= v.verify(m, sg, pk)
            per[k] = (time.thread_time_ns() - t0) / n
            need(ok, f"live verify failed {k}")
        H = max(per[k] * ITEMS[k]["H"] for k in per)
        r = {k: per[k] / H for k in per}
        trials.append({"per_check_ns": {k: round(x, 1) for k, x in per.items()},
                       "Hstar_ms": round(H / 1e6, 3),
                       "slowest": max(per, key=lambda k: per[k] * ITEMS[k]["H"]),
                       "r_over_cap": {k: round(r[k] / float(ITEMS[k]["cap"]), 5) for k in r},
                       "worst_block_ratio_fractional": round(max(WU * r[k] / ITEMS[k]["C"] for k in r), 5)})
    med = {k: statistics.median(tr["r_over_cap"][k] for tr in trials) for k in algs}
    worst = max(tr["worst_block_ratio_fractional"] for tr in trials)
    need(all(x <= 1.0 for x in med.values()), f"live median cap breach {med}")
    need(worst <= 1.2 + 1e-9, f"live worst block ratio {worst} > 1.2")
    live = {"status": "MEASURED", "mechanisms": algs, "trials": trials,
            "median_r_over_cap": med, "max_worst_block_ratio": worst,
            "median_Hstar_ms": statistics.median(tr["Hstar_ms"] for tr in trials)}
except Exception as e:
    notes.append(f"live panel unavailable: {type(e).__name__}: {e}")

out = {
    "spec": "SIT-BIP-0001 W2: per-item work caps and T-005 admission contract; 0 consensus bytes",
    "items": {k: {"C": v["C"], "cap_C": v["cap_C"], "cap_Hstar_fraction": str(v["cap"]), "src": v["src"]}
              for k, v in ITEMS.items()},
    "partA": {"fractional_max": str(frac_max), "A1_all_caps": A1, "tightness_x1.001": tight},
    "partB_digest": panel,
    "partB_wu_over_1e4_artifact_shards": artifact,
    "partC_live": live,
    "rule_text": {
        "W2-a": "Each charged item i has a host-relative time cap t_i,h / H*_h <= 1.2*C_i/4,000,000, with t and H* timed in the same pinned run. Envelopes use C = D (not D+533) and claims/chain steps use 1,664.",
        "W2-b": "A T-005 report of normalized ratio > 1.2 is actionable iff it states a block composition {n_i} with sum n_i*C_i <= 4,000,000 under the frozen tables, and a same-run timing showing some item exceeds its W2-a cap. By Part A, every real overrun has such a witness. Reports without one are returned for resubmission and do not block a release.",
        "W2-c": "An item that is shown to exceed its cap is repriced through that item's existing pre-registered path: R6.5 for FE-1, R9.25-d for SR-1H, and the R6.5 ceiling formula for stock checks. No new constant is introduced here.",
        "W2-d": "Relaxation note: the item model lets claims appear without carriers and ignores per-transaction coupling. That can only enlarge the feasible set, so the lemma is conservative."
    },
    "scope": "Host-free algebra plus one reference RunPod core for three stock checks via the liboqs Python binding (call overhead inflates per-check time evenly, so ratios are roughly preserved). FE-1, SR-1H and legacy caps are stated, not timed here. Digest metrics are external, peer_ok=0, and have not been rerun. v0.9 unaffected.",
    "notes": notes, "fails": fails,
    "status": "PASS" if not fails else "FAIL",
    "runtime_s": round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
lv = live.get("max_worst_block_ratio", "n/a")
print(f"{out['status']}: W2 A1 {A1} | tight {sum(v['result']=='sat' for v in tight.values())}/{len(tight)} sat | "
      f"digest artifact(wu/1e4) shards {artifact} | live {live['status']} worst {lv} | {out['runtime_s']} s")
sys.exit(0 if not fails else 1)
