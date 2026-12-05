#!/usr/bin/env python3
"""Red-Team (Agent 04): signer hash-type policy for SIT-BIP-0002 R6.10.

Turn 297 showed that R6.10 inherits BIP-341 hash-type semantics, so 0x82 lets
any observer redirect the whole signed input and 0x83 releases the change.
This file states a wallet signing rule and checks it against an exhaustive
enumeration of digest-preserving rewrites on small fixtures, plus Z3 bounds.

Model: the digest commits exactly the fields BIP-341 commits for each hash
type (version/locktime/annex held fixed). Byte layout does not matter here,
only which fields are committed, so we hash a canonical field list.

exposure(rewrite) = own input amount - value paid to reviewed beneficiaries.
Rule under test: every APPROVED request has worst-case exposure <= cap, where
cap is the signer's approved fee share. Every REFUSED request must have some
rewrite with exposure > cap (the refusal is necessary).
"""
import hashlib
import itertools
import json
import sys

from z3 import Int, Solver, sat, unsat, get_version_string

FEE_MIN = 200
HTS = [0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83]
SEQ = 0xFFFFFFFD


def H(*parts):
    h = hashlib.sha256()
    for p in parts:
        b = repr(p).encode()
        h.update(len(b).to_bytes(4, "little"))
        h.update(b)
    return h.hexdigest()


def sigmsg_digest(tx, i, ht):
    ins, outs = tx
    base = ht & 3
    acp = bool(ht & 0x80)
    fields = [("ht", ht)]
    if not acp:
        fields.append(("prevouts", tuple(x["op"] for x in ins)))
        fields.append(("amounts", tuple(x["amt"] for x in ins)))
        fields.append(("spks", tuple(x["spk"] for x in ins)))
        fields.append(("seqs", tuple(x["seq"] for x in ins)))
    if base not in (2, 3):
        fields.append(("outputs", tuple(outs)))
    if acp:
        me = ins[i]
        fields.append(("own", (me["op"], me["amt"], me["spk"], me["seq"])))
    else:
        fields.append(("index", i))
    if base == 3:
        if i >= len(outs):
            # BIP-341: SINGLE without a matching output fails (no legacy '1' bug)
            raise ValueError("SINGLE without matching output")
        fields.append(("single", outs[i]))
    return H(*fields)


def rewrites(fx):
    S = fx["signer"]
    pool = [S] + fx["others"] + [fx["attacker_in"]]
    templates = list(fx["outputs"])
    for k in range(1, len(pool) + 1):
        for ins in itertools.permutations(pool, k):
            if S["op"] not in [x["op"] for x in ins]:
                continue
            total = sum(x["amt"] for x in ins)
            for m in range(0, len(templates) + 1):
                for outs in itertools.permutations(templates, m):
                    rest = total - sum(v for v, _ in outs)
                    if rest < 0:
                        continue
                    if outs:
                        yield list(ins), list(outs), rest
                    if rest - FEE_MIN > 0:
                        for pos in range(len(outs) + 1):
                            o = list(outs)
                            o.insert(pos, (rest - FEE_MIN, "attacker"))
                            yield list(ins), o, FEE_MIN


def signer_index(ins, op):
    return [x["op"] for x in ins].index(op)


def analyse(fx, ht):
    S = fx["signer"]
    benef = set(fx["beneficiaries"])
    ins0, outs0 = fx["inputs"], fx["outputs"]
    i0 = signer_index(ins0, S["op"])
    try:
        d0 = sigmsg_digest((ins0, outs0), i0, ht)
    except ValueError:
        return {"signable": False}
    r0 = sum(v for v, s in outs0 if s in benef)
    a = S["amt"]
    out = {"signable": True, "matches": 0, "worst_exposure": None,
           "worst_observer": None, "worst_cosigner": None,
           "fee_min": None, "fee_max": None, "reviewed_found": False,
           "worst_rewrite": None}
    min_r = None
    for ins, outs, fee in rewrites(fx):
        i = signer_index(ins, S["op"])
        try:
            d = sigmsg_digest((ins, outs), i, ht)
        except ValueError:
            continue
        if d != d0:
            continue
        out["matches"] += 1
        if [x["op"] for x in ins] == [x["op"] for x in ins0] and outs == list(outs0):
            out["reviewed_found"] = True
        r = sum(v for v, s in outs if s in benef)
        e = a - r
        cos = any(x["op"] in fx["cosigner_ops"] for x in ins)
        key = "worst_cosigner" if cos else "worst_observer"
        if out[key] is None or e > out[key]:
            out[key] = e
        if out["worst_exposure"] is None or e > out["worst_exposure"]:
            out["worst_exposure"] = e
            out["worst_rewrite"] = {"inputs": [x["op"] for x in ins], "outputs": outs,
                                    "fee": fee, "adversary": "co-signer" if cos else "observer"}
        min_r = r if min_r is None else min(min_r, r)
        out["fee_min"] = fee if out["fee_min"] is None else min(out["fee_min"], fee)
        out["fee_max"] = fee if out["fee_max"] is None else max(out["fee_max"], fee)
    out["shortfall"] = r0 - min_r
    return out


def policy(fx, ht):
    S = fx["signer"]
    benef = set(fx["beneficiaries"])
    cap = fx["cap"]
    a = S["amt"]
    outs = fx["outputs"]
    i0 = signer_index(fx["inputs"], S["op"])
    base = ht & 3
    acp = bool(ht & 0x80)
    if base == 2:
        return "refuse", "NONE: outputs unbound, whole input at risk"
    if base == 3:
        if i0 >= len(outs):
            return "refuse", "SINGLE without matched output is invalid"
        v, s = outs[i0]
        if s not in benef:
            return "refuse", "matched output does not pay a reviewed beneficiary"
        if a - v > cap:
            return "refuse", f"input minus matched output = {a - v} > approved fee {cap}"
        return "approve", f"exposure bounded by {a - v}"
    e0 = a - sum(v for v, s in outs if s in benef)
    if e0 > cap:
        return "refuse", f"reviewed fee share {e0} > approved {cap}"
    if acp:
        return "approve", "your input and all outputs fixed; total fee not bound"
    return "approve", "signature binds exact fee"


def turn293_label_policy(ht):
    # Control: Turn 293 labelled 0x81/0x82/0x83 'reviewed transaction fee only'.
    return "approve"


def mk(op, amt, spk):
    return {"op": op, "amt": amt, "spk": spk, "seq": SEQ}


S = mk("s0", 1_000_000, "signer")
C = mk("c0", 300_000, "cosigner")
X = mk("x0", 50_000, "attacker")

FIX_A = {"name": "A_change_output", "signer": S, "others": [C], "attacker_in": X,
         "inputs": [S, C],
         "outputs": [(700_000, "merchant"), (280_000, "signer_change"), (280_000, "cosigner_change")],
         "beneficiaries": ["merchant", "signer_change"], "cosigner_ops": ["c0"], "cap": 20_000}
FIX_B = {"name": "B_exact_matched_output", "signer": S, "others": [C], "attacker_in": X,
         "inputs": [S, C],
         "outputs": [(990_000, "merchant"), (290_000, "cosigner_change")],
         "beneficiaries": ["merchant"], "cosigner_ops": ["c0"], "cap": 10_000}


def run_fixture(fx, fails):
    res = {}
    for ht in HTS:
        k = f"0x{ht:02x}"
        an = analyse(fx, ht)
        pol, why = policy(fx, ht)
        an["policy"] = pol
        an["policy_reason"] = why
        if not an["reviewed_found"]:
            fails.append(f"{fx['name']} {k}: reviewed tx not in rewrite set")
        if pol == "approve" and an["worst_exposure"] > fx["cap"]:
            fails.append(f"{fx['name']} {k}: approved but exposure {an['worst_exposure']} > cap")
        if pol == "refuse" and an["worst_exposure"] <= fx["cap"]:
            fails.append(f"{fx['name']} {k}: refusal not necessary (exposure {an['worst_exposure']})")
        res[k] = an
    return res


def z3_checks():
    a, m, r, r0, cap = Int("a"), Int("m"), Int("r"), Int("r0"), Int("cap")
    out = {}
    s = Solver(); s.add(a - m <= cap, r >= m, m >= 0, a - r > cap)
    out["single_policy_bound_negation"] = str(s.check())
    s = Solver(); s.add(r == r0, a - r0 <= cap, a - r > cap)
    out["all_policy_bound_negation"] = str(s.check())
    s = Solver(); s.add(a > cap, cap >= 0, r >= 0, a - r > cap)
    out["none_refusal_necessary"] = str(s.check())
    s = Solver(); s.add(a - m > cap, r >= m, m >= 0, a - r > cap)
    out["single_without_rule_control"] = str(s.check())
    return out


def main():
    fails = []
    A = run_fixture(FIX_A, fails)
    B = run_fixture(FIX_B, fails)

    expect_short = {"0x00": 0, "0x01": 0, "0x81": 0, "0x02": 980_000,
                    "0x03": 280_000, "0x82": 980_000, "0x83": 280_000}
    for k, v in expect_short.items():
        if A[k]["shortfall"] != v:
            fails.append(f"A {k}: shortfall {A[k]['shortfall']} != Turn 297 {v}")
    for k in ("0x82", "0x83"):
        if (A[k]["worst_observer"] or 0) <= FIX_A["cap"]:
            fails.append(f"A {k}: expected observer-only theft")
    for k in ("0x02", "0x03"):
        if (A[k]["worst_observer"] is not None) and A[k]["worst_observer"] > FIX_A["cap"]:
            fails.append(f"A {k}: expected co-signer needed")
    if [B[k]["policy"] for k in ("0x03", "0x83")] != ["approve", "approve"]:
        fails.append("B: exact-matched SINGLE should be approved (no over-refusal)")

    control = {}
    for name, fx, R in (("A", FIX_A, A), ("B", FIX_B, B)):
        control[name] = sorted(k for k in ("0x81", "0x82", "0x83")
                               if turn293_label_policy(int(k, 16)) == "approve"
                               and R[k]["worst_exposure"] > fx["cap"])
    if control["A"] != ["0x82", "0x83"]:
        fails.append(f"control A leak set {control['A']} != ['0x82','0x83']")

    C1 = mk("c1", 200_000, "cosigner")
    fxC = {"name": "C_single_oob", "signer": S, "others": [C, C1], "attacker_in": X,
           "inputs": [C, C1, S], "outputs": [(1_200_000, "merchant"), (280_000, "signer_change")],
           "beneficiaries": ["merchant", "signer_change"], "cosigner_ops": ["c0", "c1"], "cap": 20_000}
    oob = {}
    for ht in (0x03, 0x83, 0x01):
        try:
            sigmsg_digest((fxC["inputs"], fxC["outputs"]), 2, ht)
            signable = True
        except ValueError:
            signable = False
        oob[f"0x{ht:02x}"] = {"signable": signable, "policy": policy(fxC, ht)[0]}
    if oob["0x03"] != {"signable": False, "policy": "refuse"} or oob["0x83"] != {"signable": False, "policy": "refuse"}:
        fails.append("SINGLE out-of-range must be unsignable and refused")
    if not oob["0x01"]["signable"]:
        fails.append("ALL with out-of-range index should still sign")

    z = z3_checks()
    if z != {"single_policy_bound_negation": "unsat", "all_policy_bound_negation": "unsat",
             "none_refusal_necessary": "sat", "single_without_rule_control": "sat"}:
        fails.append(f"z3 {z}")

    src = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
    report = {"fixture_A": A, "fixture_B": B, "turn293_label_control_leaks": control,
              "single_out_of_range": oob, "z3": z, "z3_version": get_version_string(),
              "rule": {"0x02/0x82": "refuse",
                       "0x03/0x83": "approve iff matched output pays beneficiary and input-matched <= approved fee",
                       "0x00/0x01": "approve; exact fee",
                       "0x81": "approve; display own input and outputs fixed, total fee unbound"},
              "failures": fails, "source_sha256": src}
    print(json.dumps(report, indent=1, default=str))
    if fails:
        print("FAIL r610 signer policy: " + "; ".join(fails))
        sys.exit(1)
    print("PASS r610 signer policy: A shortfalls match Turn 297; approvals bounded by cap; refusals necessary; "
          f"control leaks A={control['A']}; SINGLE-OOB unsignable; z3={list(z.values())}")


if __name__ == "__main__":
    main()
