#!/usr/bin/env python3
"""Red-Team: minimum safe debit for SIT-BIP-0301 key-omitting PQ checks.

Question: SIT-BIP-0301 lets later inputs that spend an already-disclosed PQ key
omit the key. Turn 19 showed that charging such a check only for its own bytes
lets a worst-case block force many more verifications than an honest block.
Full key+sig pricing removes the saving entirely. What is the SMALLEST debit d
for a key-omitting check such that the worst-case block forces <= 1.2x (and
<= 1.0x) the checks of an honest full-key block, and how much of Turn 9's
saving survives?

Model (byte level, one attacker transaction, key references within the tx):
  * Every input: 41 B non-witness (outpoint 36 + scriptSig len 1 + nSequence 4).
  * Key-carrying witness: count(1) + sig item + pk item + L (leaf/control bytes).
  * Key-omitting witness: count(1) + sig item + L, plus a taproot annex (0x50..)
    used as padding so that witness_bytes + 50 >= d. The annex is never pushed
    on the stack, so the 520 B item limit / typed-operand rule does not apply.
  * Per-input budget = witness bytes + 50 (BIP-342 style). Carrying checks debit
    len(pk)+len(sig); omitting checks debit d.
  * Fixed tx overhead: version 4, vin varint 5 (worst case), vout 1, one P2TR
    output 43, locktime 4 (x4) + marker/flag 2. Block header/coinbase ignored
    (equal for both blocks).
  * Verification time per check is constant (liboqs exposes no expanded-key
    cache), so time ratio == check-count ratio. Timings are measured fresh.

Self-tests: reproduces Turn 15 budgets (3,789 / 2,474) and Turn 9 savings
(5,260 / 9,205 WU) for ML-DSA-44 at L=0; Z3 Optimize optima match the closed
form; Z3 proves UNSAT for exceeding the cap at each threshold and SAT one unit
below it.
"""
import json
import statistics
import sys
import time

import z3

W = 4_000_000
NONWIT_IN = 41
FIXED_WU = 4 * (4 + 5 + 1 + 43 + 4) + 2  # 230
BUDGET_BASE = 50

ALGS = {
    "ML-DSA-44": dict(pk=1312, sig=2420, names=["ML-DSA-44"], reps=200),
    "Falcon-padded-512": dict(pk=897, sig=666, names=["Falcon-padded-512"], reps=200),
    "SLH-DSA-SHA2-128s": dict(pk=32, sig=7856,
                              names=["SLH_DSA_PURE_SHA2_128S", "SLH-DSA-SHA2-128s",
                                     "SPHINCS+-SHA2-128s-simple"], reps=40),
}

failures = []


def check(cond, msg):
    if not cond:
        failures.append(msg)
        print("[FAIL]", msg)


def vl(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def carry_w(a, L):
    return 1 + vl(a["sig"]) + a["sig"] + vl(a["pk"]) + a["pk"] + L


def omit_base(a, L):
    return 1 + vl(a["sig"]) + a["sig"] + L


def omit_w(a, d, L):
    """Witness bytes of a key-omitting input that funds debit d; returns (bytes, annex_len)."""
    base = omit_base(a, L)
    need = d - BUDGET_BASE - base
    if need <= 0:
        return base, 0
    p = max(1, need - 5)
    while vl(p) + p < need:
        p += 1
    return base + vl(p) + p, p


def per_input(a, d, L):
    per_c = 4 * NONWIT_IN + carry_w(a, L)
    per_o = 4 * NONWIT_IN + omit_w(a, d, L)[0]
    return per_c, per_o


def n_honest(a, L):
    per_c = 4 * NONWIT_IN + carry_w(a, L)
    return (W - FIXED_WU) // per_c


def n_attack(a, d, L):
    per_c, per_o = per_input(a, d, L)
    if per_o >= per_c:
        return (W - FIXED_WU) // per_c
    return 1 + (W - FIXED_WU - per_c) // per_o


def z3_base(per_c, per_o):
    c, o = z3.Ints("c o")
    cons = [c >= 1, o >= 0, FIXED_WU + c * per_c + o * per_o <= W]
    return c, o, cons


def z3_max(per_c, per_o):
    c, o, cons = z3_base(per_c, per_o)
    opt = z3.Optimize()
    opt.add(*cons)
    opt.maximize(c + o)
    if opt.check() != z3.sat:
        return None, "no-model"
    best = opt.model().eval(c + o).as_long()
    s = z3.Solver()
    s.add(*cons)
    s.add(c + o >= best + 1)
    return best, str(s.check())


def z3_exceeds(per_c, per_o, cap):
    c, o, cons = z3_base(per_c, per_o)
    s = z3.Solver()
    s.add(*cons)
    s.add(c + o > cap)
    return str(s.check())


def measure(name_key, a):
    import oqs
    enabled = set(oqs.get_enabled_sig_mechanisms())
    mech = next((n for n in a["names"] if n in enabled), None)
    if mech is None:
        raise SystemExit(f"FAIL: none of {a['names']} enabled in liboqs")
    msg = bytes(range(32))
    with oqs.Signature(mech) as s:
        pk = s.generate_keypair()
        sig = s.sign(msg)
        check(len(pk) == a["pk"], f"{name_key} pk {len(pk)} != {a['pk']}")
        check(len(sig) == a["sig"], f"{name_key} sig {len(sig)} != {a['sig']}")
        check(s.verify(msg, sig, pk), f"{name_key} honest verify failed")
        bad = bytearray(sig)
        bad[len(bad) // 2] ^= 1
        check(not s.verify(msg, bytes(bad), pk), f"{name_key} tampered sig accepted")
        batches = []
        for _ in range(7):
            t0 = time.perf_counter_ns()
            for _ in range(a["reps"]):
                s.verify(msg, sig, pk)
            batches.append((time.perf_counter_ns() - t0) / a["reps"] / 1e6)
    return mech, statistics.median(batches)


def threshold(a, L, cap):
    start = a["sig"]
    stop = carry_w(a, L) + BUDGET_BASE + 64
    for d in range(start, stop + 1):
        if n_attack(a, d, L) <= cap:
            return d, start
    return None, start


def analyse(name, a, t_ms, L):
    nh = n_honest(a, L)
    cap12 = (12 * nh) // 10
    wc = carry_w(a, L)
    out = {"L_leaf_bytes": L, "honest_checks": nh, "honest_ms": round(nh * t_ms, 2),
           "carry_witness_B": wc, "carry_budget": wc + BUDGET_BASE}

    d_sig = a["sig"]
    pc, po = per_input(a, d_sig, L)
    best, proof = z3_max(pc, po)
    na = n_attack(a, d_sig, L)
    check(best == na, f"{name} L={L} z3 optimum {best} != closed form {na}")
    check(proof == "unsat", f"{name} L={L} sig-only optimum not proven ({proof})")
    wo0 = omit_w(a, d_sig, L)[0]
    out["sig_only"] = {"debit": d_sig, "omit_witness_B": wo0, "omit_budget": wo0 + BUDGET_BASE,
                       "checks": na, "ms": round(na * t_ms, 2), "ratio": round(na / nh, 4),
                       "z3_optimum_proof": proof,
                       "saved_per_omitting_input_WU": wc - wo0}

    for label, cap in (("floor_1_2x", cap12), ("floor_1_0x", nh)):
        d, start = threshold(a, L, cap)
        check(d is not None, f"{name} L={L} no {label} threshold found")
        if d is None:
            continue
        pc, po = per_input(a, d, L)
        best, proof = z3_max(pc, po)
        above = z3_exceeds(pc, po, cap)
        check(above == "unsat", f"{name} L={L} {label}: cap exceedable at d={d}")
        check(proof == "unsat", f"{name} L={L} {label}: optimum unproven")
        below = None
        if d > start:
            pcb, pob = per_input(a, d - 1, L)
            below = z3_exceeds(pcb, pob, cap)
            check(below == "sat", f"{name} L={L} {label}: d-1 not tight ({below})")
        wo, annex = omit_w(a, d, L)
        saved = wc - wo
        out[label] = {"debit": d, "cap_checks": cap, "attack_checks": best,
                      "ms": round(best * t_ms, 2), "ratio": round(best / nh, 4),
                      "annex_payload_B": annex, "omit_witness_B": wo,
                      "saved_per_omitting_input_WU": saved,
                      "turn9_interleaved_saved_WU": 4 * saved,
                      "turn9_shared_saved_WU": 7 * saved,
                      "z3_cap_exceeded_at_d": above, "z3_cap_exceeded_at_d_minus_1": below,
                      "z3_optimum_proof": proof}
    return out


def main():
    t0 = time.time()
    ml = ALGS["ML-DSA-44"]
    check(carry_w(ml, 0) + BUDGET_BASE == 3789, "Turn 15 carrying budget 3789 not reproduced")
    check(omit_base(ml, 0) + BUDGET_BASE == 2474, "Turn 15 omitting budget 2474 not reproduced")
    s0 = carry_w(ml, 0) - omit_w(ml, ml["sig"], 0)[0]
    check(4 * s0 == 5260, f"Turn 9 interleaved saving {4 * s0} != 5260")
    check(7 * s0 == 9205, f"Turn 9 shared saving {7 * s0} != 9205")

    report = {"model": {"block_WU": W, "fixed_tx_WU": FIXED_WU, "nonwitness_per_input_B": NONWIT_IN,
                        "budget_base": BUDGET_BASE, "padding": "taproot annex (not a stack item)"},
              "schemes": {}}
    honest_ms_l0 = {}
    for name, a in ALGS.items():
        mech, t_ms = measure(name, a)
        entry = {"liboqs_mechanism": mech, "verify_median_ms": round(t_ms, 5), "cases": []}
        for L in (0, 70):
            entry["cases"].append(analyse(name, a, t_ms, L))
        honest_ms_l0[name] = entry["cases"][0]["honest_ms"]
        report["schemes"][name] = entry

    envelope = 1.2 * max(honest_ms_l0.values())
    report["global_envelope_ms"] = round(envelope, 2)
    for name, entry in report["schemes"].items():
        c0 = entry["cases"][0]
        c0["sig_only"]["within_global_envelope"] = c0["sig_only"]["ms"] <= envelope
    report["elapsed_s"] = round(time.time() - t0, 2)
    report["failures"] = failures
    report["scope"] = ("Byte-level witness model, one attacker transaction, key references within the "
                       "transaction, constant per-check verify time (no expanded-key cache), liboqs host timings. "
                       "Annex padding is consensus-valid today but nonstandard; a virtual-weight surcharge is "
                       "the byte-free alternative with identical block-capacity numbers.")
    print(json.dumps(report, indent=2))

    for name, entry in report["schemes"].items():
        c0 = entry["cases"][0]
        f12 = c0.get("floor_1_2x", {})
        f10 = c0.get("floor_1_0x", {})
        print(f"[{'PASS' if not failures else 'FAIL'}] {name:18s} honest={c0['honest_checks']} "
              f"({c0['honest_ms']} ms)  sig_only={c0['sig_only']['checks']} ({c0['sig_only']['ratio']}x)  "
              f"floor1.2x d={f12.get('debit')} keeps {f12.get('turn9_interleaved_saved_WU')} WU/4 inputs  "
              f"floor1.0x d={f10.get('debit')} keeps {f10.get('turn9_interleaved_saved_WU')} WU")
    if failures:
        print(f"[FAIL] {len(failures)} check(s) failed")
        sys.exit(1)
    print("[PASS] Turn 9/15 figures reproduced; every floor proven tight by Z3 (UNSAT at d, SAT at d-1)")


if __name__ == "__main__":
    main()
