#!/usr/bin/env python3
"""Red-Team (Agent 04): exact-width rule R7 for SIT-BIP-0002 PQ operands.

Bounded-runtime retry of Turn 36 (which timed out at 180 s because of a
4,096-signature grind). This version:
  1. Signs distinct messages with liboqs ML-DSA-44, Falcon-padded-512 and
     SLH-DSA-SHA2-128s and builds off-width encodings: every trailing-zero
     strip, truncate-by-one and append-one-zero.
  2. Compares a raw liboqs verifier with an R7 verifier that rejects any
     pk/sig whose length differs from the registered constant BEFORE the
     backend is called. Counts disagreements and backend calls.
  3. Tests R6 key-reference type confusion: a key disclosed under one alg_id
     referenced under another.
  4. Z3: under Turn 32 ceiling floors, can any mixed block exceed 1.2 honest
     blocks of verification work, with and without R7 (stripped Falcon
     disclosures are lighter than the honest calibration assumes)?

Model assumptions (stated, not measured): an honest full-key check weighs
W_i = B // H_i, and H_i comes from Turn 28 (ML 1024, Falcon 2306, SLH 496).
A key-referencing check is charged at least ceil(5B/(6H_i)), the Turn 32
ceiling-floor total o_i + d_i.
"""
import json
import math
import sys
import time
from fractions import Fraction

import oqs
import z3

B = 4_000_000
REG = {
    "ML-DSA-44": {"names": ["ML-DSA-44"], "pk": 1312, "sig": 2420, "H": 1024},
    "Falcon-padded-512": {"names": ["Falcon-padded-512"], "pk": 897, "sig": 666, "H": 2306},
    "SLH-DSA-SHA2-128s": {"names": ["SLH_DSA_PURE_SHA2_128S", "SPHINCS+-SHA2-128s-simple"],
                          "pk": 32, "sig": 7856, "H": 496},
}
SAMPLES = {"ML-DSA-44": 32, "Falcon-padded-512": 256, "SLH-DSA-SHA2-128s": 2}
T0 = time.monotonic()
BUDGET_S = 120.0


def mech_name(alg):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for n in REG[alg]["names"]:
        if n in enabled:
            return n
    return None


class Backend:
    def __init__(self, name):
        self.v = oqs.Signature(name)
        self.calls = 0

    def verify(self, msg, sig, pk):
        self.calls += 1
        try:
            return bool(self.v.verify(msg, sig, pk))
        except Exception:
            return False


def r7_verify(alg, backend, msg, sig, pk):
    r = REG[alg]
    if len(pk) != r["pk"] or len(sig) != r["sig"]:
        return False  # rejected at the witness boundary; backend never called
    return backend.verify(msg, sig, pk)


def variants(sig):
    out = [("truncate_1", sig[:-1], 1), ("append_zero", sig + b"\x00", -1)]
    t = len(sig) - len(sig.rstrip(b"\x00"))
    for k in range(1, t + 1):
        out.append(("strip_trailing_zeros", sig[:-k], k))
    return out, t


def audit_alg(alg):
    name = mech_name(alg)
    if name is None:
        return {"enabled": False}
    signer = oqs.Signature(name)
    pk = signer.generate_keypair()
    raw_b, r7_b = Backend(name), Backend(name)
    s = {"enabled": True, "mechanism": name, "pk_B": len(pk), "signed": 0,
         "full_raw_accept": 0, "full_r7_accept": 0, "changed_msg_accepts": 0,
         "offwidth_tried": 0, "offwidth_raw_accept": {}, "offwidth_r7_accept": 0,
         "r7_backend_calls_on_offwidth": 0, "raw_vs_r7_disagreements": 0,
         "max_trailing_zeros": 0, "max_raw_accepted_strip_B": 0,
         "max_raw_valid_encodings_per_input": 1}
    for i in range(SAMPLES[alg]):
        if time.monotonic() - T0 > BUDGET_S:
            s["budget_stop"] = True
            break
        msg = ("sitoshi-r7|%s|%d" % (alg, i)).encode()
        sig = signer.sign(msg)
        s["signed"] += 1
        s["full_raw_accept"] += raw_b.verify(msg, sig, pk)
        s["full_r7_accept"] += r7_verify(alg, r7_b, msg, sig, pk)
        bad = msg + b"!"
        s["changed_msg_accepts"] += raw_b.verify(bad, sig, pk) + r7_verify(alg, r7_b, bad, sig, pk)
        vs, t = variants(sig)
        s["max_trailing_zeros"] = max(s["max_trailing_zeros"], t)
        encodings = 1
        for kind, v, removed in vs:
            s["offwidth_tried"] += 1
            raw_ok = raw_b.verify(msg, v, pk)
            before = r7_b.calls
            r7_ok = r7_verify(alg, r7_b, msg, v, pk)
            s["r7_backend_calls_on_offwidth"] += r7_b.calls - before
            s["offwidth_r7_accept"] += r7_ok
            if raw_ok:
                s["offwidth_raw_accept"][kind] = s["offwidth_raw_accept"].get(kind, 0) + 1
                encodings += 1
                if removed > 0:
                    s["max_raw_accepted_strip_B"] = max(s["max_raw_accepted_strip_B"], removed)
            if raw_ok != r7_ok:
                s["raw_vs_r7_disagreements"] += 1
        s["max_raw_valid_encodings_per_input"] = max(s["max_raw_valid_encodings_per_input"], encodings)
    s["_pk"] = pk
    return s


def key_reference_confusion(audits):
    """Disclose a key under alg A, reference it under alg B != A."""
    widths = {a: REG[a]["pk"] for a in REG}
    distinct = len(set(widths.values())) == len(widths)
    rows = []
    for a in REG:
        if not audits[a].get("enabled"):
            continue
        pk = audits[a]["_pk"]
        for b in REG:
            if b == a or not audits[b].get("enabled"):
                continue
            be = Backend(audits[b]["mechanism"])
            dummy_sig = bytes(REG[b]["sig"])
            ok = r7_verify(b, be, b"ref", dummy_sig, pk)
            rows.append({"disclosed_as": a, "referenced_as": b,
                         "r7_width_blocks": be.calls == 0, "accepted": ok})
    return {"registered_pk_widths_distinct": distinct, "rows": rows,
            "finding": "R7 blocks cross-scheme reuse of a disclosed key only because registered pk widths differ; "
                       "R6 must bind each reference to the alg_id of its disclosure."}


def work_model(strip):
    """strip[alg] = bytes a disclosure can shed while still verifying."""
    algs = list(REG)
    H = {a: REG[a]["H"] for a in algs}
    W = {a: B // H[a] for a in algs}
    R = {a: -(-5 * B // (6 * H[a])) for a in algs}
    L = 1
    for a in algs:
        L = L * H[a] // math.gcd(L, H[a])
    nf = {a: z3.Int("nf_" + a) for a in algs}
    nr = {a: z3.Int("nr_" + a) for a in algs}
    base = []
    for a in algs:
        base += [nf[a] >= 0, nr[a] >= 0]
    base.append(z3.Sum([nf[a] * (W[a] - strip[a]) + nr[a] * R[a] for a in algs]) <= B)
    work = z3.Sum([(nf[a] + nr[a]) * (L // H[a]) for a in algs])
    s1 = z3.Solver()
    s1.set("timeout", 30000)
    s1.add(base + [5 * work > 6 * L])
    above = str(s1.check())
    s2 = z3.Solver()
    s2.set("timeout", 30000)
    fa = "Falcon-padded-512"
    s2.add(nf[fa] >= 0, nf[fa] * (W[fa] - strip[fa]) <= B, nf[fa] > H[fa])
    falcon_over = str(s2.check())
    eff = {a: max(Fraction(B, H[a] * (W[a] - strip[a])), Fraction(B, H[a] * R[a])) for a in algs}
    bound = max(eff.values())
    return {"W_full": W, "ref_charge_min": R, "strip_B": strip,
            "work_above_6_5": above, "falcon_full_checks_above_H": falcon_over,
            "max_falcon_full_checks": B // (W[fa] - strip[fa]),
            "relaxed_ratio_bound": float(bound), "relaxed_ratio_bound_exact": str(bound)}


def main():
    audits = {a: audit_alg(a) for a in REG}
    conf = key_reference_confusion(audits)
    raw_strip = {a: (audits[a].get("max_raw_accepted_strip_B", 0) if audits[a].get("enabled") else 0) for a in REG}
    z_raw = work_model(raw_strip)
    z_r7 = work_model({a: 0 for a in REG})
    for a in audits:
        audits[a].pop("_pk", None)
    report = {"audits": audits, "key_reference_confusion": conf,
              "z3_without_r7": z_raw, "z3_with_r7": z_r7,
              "z3_version": z3.get_version_string(),
              "elapsed_s": round(time.monotonic() - T0, 2)}
    print(json.dumps(report, indent=2, sort_keys=True))

    fails = []
    for a, s in audits.items():
        if not s.get("enabled"):
            fails.append(a + " not enabled")
            continue
        if s["full_raw_accept"] != s["signed"] or s["full_r7_accept"] != s["signed"]:
            fails.append(a + " full-width valid signature rejected")
        if s["changed_msg_accepts"]:
            fails.append(a + " changed message accepted")
        if s["offwidth_r7_accept"] or s["r7_backend_calls_on_offwidth"]:
            fails.append(a + " off-width encoding reached backend under R7")
    if not conf["registered_pk_widths_distinct"] or any(r["accepted"] or not r["r7_width_blocks"] for r in conf["rows"]):
        fails.append("cross-scheme key reference not blocked")
    if z_r7["work_above_6_5"] != "unsat" or z_r7["falcon_full_checks_above_H"] != "unsat":
        fails.append("R7 work bound not proven")
    for a, s in audits.items():
        if s.get("enabled"):
            print("[R7] %-18s signed=%d offwidth=%d raw_accepts=%s r7_accepts=%d disagreements=%d max_encodings=%d" % (
                a, s["signed"], s["offwidth_tried"], json.dumps(s["offwidth_raw_accept"]),
                s["offwidth_r7_accept"], s["raw_vs_r7_disagreements"], s["max_raw_valid_encodings_per_input"]))
    print("[Z3] without R7: >1.2=%s falcon>H=%s max_falcon_full=%d bound=%.5f" % (
        z_raw["work_above_6_5"], z_raw["falcon_full_checks_above_H"], z_raw["max_falcon_full_checks"], z_raw["relaxed_ratio_bound"]))
    print("[Z3] with R7:    >1.2=%s falcon>H=%s max_falcon_full=%d bound=%.5f" % (
        z_r7["work_above_6_5"], z_r7["falcon_full_checks_above_H"], z_r7["max_falcon_full_checks"], z_r7["relaxed_ratio_bound"]))
    if fails:
        print("[FAIL] " + "; ".join(fails))
        sys.exit(1)
    print("[PASS] R7 rejects every off-width encoding before the backend; cross-scheme references blocked; "
          "Z3 bounds hold with R7")


if __name__ == "__main__":
    main()
