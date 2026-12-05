#!/usr/bin/env python3
"""SIT-BIP-0401 R22 (FROZEN for v0.2): bounded short-window hold, H = 288.

Normative rule (advisory wallet depth, no consensus effect):
  records  = last 2,016 active-chain canary records; a missing record (short
             history) or an unreadable record counts as an omission; any record
             type other than C (canary seen), N (no canary), U (unreadable) is
             rejected.
  k_L      = omissions in the 2,016-record window.
  k_S(j)   = omissions in the 144-record window ending j blocks before the tip.
  Z        = max( T_L[k_L], max_{0<=j<H} T_S[k_S(j)] ),  H = 288.
  A row past the end of either table, or any depth above 144, means
  FULL_VALIDATION, which dominates every finite depth.
  T_L and T_S are the Clopper-Pearson alpha = 5e-4 tables from R21 (Turn 230),
  reproduced by Red-Team R24 (Turn 235): T_L points 9/14/544, T_S z0=14 kmax=25.
  H = 1 is exactly R21.

This file does two things:
  1. Re-executes Red-Team's committed freeze gate and requires that
     H*_10 = 288, freeze_ready = True and R20 = 9/14/548 all reproduce.
  2. Replays structural evaluator vectors. These use STAND-IN tables that
     match the published anchor points but not every intermediate row. They
     test the hold mechanics only; they do not set any depth value.
"""
import hashlib
import json
import os
import random
import re
import subprocess
import sys

FULL = "FULL_VALIDATION"
CAP = 144
W_L = 2016
W_S = 144
H_STAR = 288
H_MAX = W_L - W_S + 1
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
GATE = os.path.join("implementation", "redteam", "sit_bip_0401_r24_freeze_gate_audit.py")


def standin(n_rows, pts):
    """Nondecreasing integer table through the given (k, z) anchor points."""
    t = []
    for k in range(n_rows):
        for (k0, z0), (k1, z1) in zip(pts, pts[1:]):
            if k0 <= k <= k1:
                num = (z1 - z0) * (k - k0)
                t.append(z0 + (num + (k1 - k0) - 1) // (k1 - k0))
                break
    for a, b in zip(t, t[1:]):
        assert b >= a
    return t


TS = standin(26, [(0, 14), (25, 144)])
TL = standin(545, [(0, 9), (80, 14), (544, 144)])
assert TS[0] == 14 and TS[25] == 144 and len(TS) == 26
assert TL[0] == 9 and TL[80] == 14 and TL[544] == 144 and len(TL) == 545


def depth(table, k):
    if k >= len(table) or table[k] > CAP:
        return FULL
    return table[k]


def rank(z):
    return CAP + 1 if z == FULL else z


def zmax(a, b):
    return a if rank(a) >= rank(b) else b


def evaluate(records, H=H_STAR, ts=TS, tl=TL):
    if not (1 <= H <= H_MAX):
        raise ValueError("hold out of range")
    for r in records:
        if r not in ("C", "N", "U"):
            raise ValueError("unknown record type")
    recs = list(records[-W_L:])
    omit = [1] * (W_L - len(recs)) + [0 if r == "C" else 1 for r in recs]
    pre = [0]
    for o in omit:
        pre.append(pre[-1] + o)
    k_l = pre[W_L]
    z_l = depth(tl, k_l)
    z_s = None
    k_s_now = pre[W_L] - pre[W_L - W_S]
    for j in range(H):
        end = W_L - j
        z = depth(ts, pre[end] - pre[end - W_S])
        z_s = z if z_s is None else zmax(z_s, z)
    return {"z": zmax(z_l, z_s), "z_l": z_l, "z_s": z_s, "k_l": k_l, "k_s_now": k_s_now}


def burst_elevation(b, H):
    stream = ["C"] * W_L + ["N"] * b + ["C"] * 700
    elevated = 0
    for t in range(W_L - 1, len(stream)):
        r = evaluate(stream[: t + 1], H)
        if rank(r["z_s"]) > TS[0]:
            elevated += 1
    return elevated


def structural_vectors():
    out = {}
    # V1: burst expiry is exact. Elevated tips = b + (W_S - 1) + (H - 1).
    burst = {}
    for b in (6, 24, 48, 144):
        for H in (1, H_STAR):
            got = burst_elevation(b, H)
            want = b + W_S + H - 2
            assert got == want, (b, H, got, want)
            burst["b%d_H%d" % (b, H)] = {"elevated_tips": got, "amplification": round(got / b, 3)}
    out["burst_expiry"] = burst
    # V2: H = 1 is exactly R21, and depth never decreases as H grows.
    rng = random.Random(402022)
    hs = [1, 144, H_STAR, 432, 576, 864, 1152, H_MAX]
    checked = 0
    for p in (0.005, 0.05, 0.2):
        for _ in range(40):
            recs = ["N" if rng.random() < p else "C" for _ in range(W_L)]
            s = rng.randrange(0, W_L - 60)
            for i in range(s, s + rng.randrange(1, 60)):
                recs[i] = "N"
            r1 = evaluate(recs, 1)
            assert r1["z"] == zmax(depth(TL, r1["k_l"]), depth(TS, r1["k_s_now"]))
            ranks = [rank(evaluate(recs, H)["z"]) for H in hs]
            assert all(b >= a for a, b in zip(ranks, ranks[1:])), ranks
            checked += 1
    out["monotone_traces"] = checked
    # V3: Turn 208 fixture, 588 omissions plus 1 unreadable, gives k = 589.
    fx = ["N"] * 588 + ["U"] + ["C"] * (W_L - 589)
    r = evaluate(fx)
    assert r["k_l"] == 589 and r["z"] == FULL
    out["turn208"] = {"k_l": r["k_l"], "advice": r["z"]}
    # V4: short history pads with omissions, so a 1,000-record wallet is FULL.
    r = evaluate(["C"] * 1000)
    assert r["k_l"] == 1016 and r["z"] == FULL
    out["short_history_1000"] = r["z"]
    # V5: unknown record type is rejected.
    try:
        evaluate(["C"] * 2015 + ["X"])
        raise AssertionError("unknown type accepted")
    except ValueError:
        out["unknown_type_rejected"] = True
    # V6: a clean window gives max(9, 14) = 14 at every hold.
    assert all(evaluate(["C"] * W_L, H)["z"] == 14 for H in hs)
    out["clean_advice"] = 14
    return out


def gate_replay():
    path = os.path.join(ROOT, GATE)
    assert os.path.exists(path), "Red-Team R24 gate missing"
    p = subprocess.run([sys.executable, GATE], cwd=ROOT, capture_output=True, text=True, timeout=2700)
    assert p.returncode == 0, p.stderr[-2000:]
    line = [l for l in p.stdout.splitlines() if l.startswith("PASS R24")]
    assert line, "no PASS R24 line"
    s = line[-1]
    h = int(re.search(r"H[*]_10=([0-9]+)", s).group(1))
    ready = re.search(r"freeze_ready=(True|False)", s).group(1) == "True"
    r20 = [int(x) for x in re.search(r"R20 pts=.([0-9]+), ([0-9]+), ([0-9]+).", s).groups()]
    duty = [float(x) for x in re.search(r"duty worst.[+]2se. h=5/10% = ([0-9.eE+-]+)/([0-9.eE+-]+)", s).groups()]
    grief = float(re.search(r"grief g=10% elevated=([0-9.]+)", s).group(1))
    sw = re.search(r"switch h=5/10/20% = ([0-9.eE+-]+)/([0-9.eE+-]+)/([0-9.eE+-]+)", s)
    switch = [float(x) for x in sw.groups()]
    assert h == H_STAR, h
    assert ready
    assert r20 == [9, 14, 548], r20
    assert duty[1] < 1e-3 and switch[1] < 1e-3, (duty, switch)
    return {"h_star_10": h, "freeze_ready": ready, "r20_points": r20,
            "duty_worst_plus2se_h5_h10": duty, "switch_h5_h10_h20": switch,
            "grief_g10_elevated": grief,
            "disclosed_residual_h20_switch": switch[2],
            "gate_stdout_sha256": hashlib.sha256(p.stdout.encode()).hexdigest()}


def main():
    vec = structural_vectors()
    gate = gate_replay()
    vec_blob = json.dumps(vec, sort_keys=True, separators=(",", ":")).encode()
    src = open(os.path.abspath(__file__), "rb").read()
    report = {
        "schema": 1,
        "rule": "SIT-BIP-0401 R22 frozen: Z = max(T_L[k_L], max_{0<=j<288} T_S[k_S(tip-j)]), cap 144, alpha 5e-4 each",
        "status": "FROZEN_V0.2_ADVISORY",
        "h_star": H_STAR,
        "gate": gate,
        "structural_vectors": vec,
        "vectors_sha256": hashlib.sha256(vec_blob).hexdigest(),
        "scope": "Structural vectors use stand-in tables matching the published anchor points only. Loss figures come from the Red-Team R24 Monte Carlo replay. Advisory wallet depth, no consensus effect. The h>=20% sudden switch is disclosed, not gated, and is deferred to v0.3.",
        "source_sha256": hashlib.sha256(src).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print("PASS SIT-BIP-0401 R22 freeze: H*=%d gate_ready=%s R20=%s duty_h10=%.3e grief_g10=%.3f residual_h20=%.3e vectors=%s" % (
        gate["h_star_10"], gate["freeze_ready"], gate["r20_points"], gate["duty_worst_plus2se_h5_h10"][1],
        gate["grief_g10_elevated"], gate["disclosed_residual_h20_switch"], report["vectors_sha256"][:16]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
