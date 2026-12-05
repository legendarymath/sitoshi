#!/usr/bin/env python3
"""Red-Team audit: aggregation of the SIT-BIP-0002 R6.12 signer cap.

R6.12 (Turn 303): a PQ signer releases a signature only if
  U = own input amount - approved outputs committed by the hash type <= A.
The text does not say whether A bounds each signature or the whole approval.

This file shows that under a per-signature reading, k ACP|SINGLE inputs with
U = A each pass the rule while an observer can redirect k*A. It also checks the
proposed fix R6.12-S: one exposure ledger keyed by outpoint, where each live
outpoint counts at the max U of its released signatures, and the signer signs
only if total exposure <= A. Entries leave the ledger only once the outpoint
is spent. Per-input extraction <= U is the Turn 303 closed-form bound and is
taken as given here.

This is wallet and signer policy only. Consensus is unchanged.
"""
import hashlib
import json
import os
import sys

from z3 import Int, Solver, Sum, sat, unsat, get_version_string

SINGLE = {0x03, 0x83}
NONE = {0x02, 0x82}
ALL = {0x00, 0x01, 0x81}
VALID = SINGLE | NONE | ALL
RELAY_FEE_PER_INPUT = 200  # attacker's per-input fee, as in Turn 297


def exposure(sig):
    """Value leaving the signer that may not reach a reviewed beneficiary."""
    ht = sig["hash_type"]
    if ht not in VALID:
        return None
    if ht in SINGLE:
        if sig.get("matched_out") is None:
            return None
        return sig["amount"] - sig["matched_out"]
    if ht in NONE:
        if not sig.get("release_ack"):
            return None
        return sig["amount"]
    # ALL family: outputs fixed; exposure is the reviewed fee share.
    return sig["fee_share"]


class PerSignatureSigner:
    """R6.12 read literally per signature: sign iff U <= A."""

    def __init__(self):
        self.released = []

    def sign(self, sig, cap):
        u = exposure(sig)
        if u is None or u > cap:
            return False
        self.released.append(dict(sig, U=u))
        return True


class LedgerSigner:
    """R6.12-S: outpoint-keyed exposure ledger shared across sessions."""

    def __init__(self):
        self.ledger = {}
        self.released = []

    def total(self):
        return sum(self.ledger.values())

    def sign(self, sig, cap):
        u = exposure(sig)
        if u is None:
            return False
        op = sig["outpoint"]
        old = self.ledger.get(op, 0)
        new_total = self.total() - old + max(old, u)
        if new_total > cap:
            return False
        self.ledger[op] = max(old, u)
        self.released.append(dict(sig, U=u))
        return True

    def mark_spent(self, op):
        self.ledger.pop(op, None)
        self.released = [s for s in self.released if s["outpoint"] != op]


def observer_extraction(released, spent=()):
    """Attacker uses, per unspent outpoint, the released sig with largest U."""
    best = {}
    for s in released:
        if s["outpoint"] in spent:
            continue
        best[s["outpoint"]] = max(best.get(s["outpoint"], 0), s["U"])
    exposed = sum(best.values())
    take = sum(max(0, u - RELAY_FEE_PER_INPUT) for u in best.values())
    return exposed, take


def single_input(i, amount=1_000_000, matched=990_000, ht=0x83):
    return {"outpoint": f"coin{i}:0", "hash_type": ht, "amount": amount,
            "matched_out": matched}


def z3_bounds(cap, kmax):
    res = {}
    for k in range(1, kmax + 1):
        u = [Int(f"u{i}") for i in range(k)]
        e = [Int(f"e{i}") for i in range(k)]
        base = []
        for i in range(k):
            base += [u[i] >= 0, e[i] >= 0, e[i] <= u[i]]
        s1 = Solver()
        s1.add(base + [u[i] <= cap for i in range(k)] + [Sum(e) > cap])
        s2 = Solver()
        s2.add(base + [Sum(u) <= cap, Sum(e) > cap])
        res[k] = (str(s1.check()), str(s2.check()))
    return res


def main():
    cap = 10_000
    fails = []
    out = {"cap_sat": cap}

    # 1. Same session, k SINGLE inputs with U = A each.
    per_k = {}
    for k in range(1, 9):
        ps, lg = PerSignatureSigner(), LedgerSigner()
        ps_signed = sum(ps.sign(single_input(i), cap) for i in range(k))
        lg_signed = sum(lg.sign(single_input(i), cap) for i in range(k))
        ps_exp, ps_take = observer_extraction(ps.released)
        lg_exp, _ = observer_extraction(lg.released)
        per_k[k] = {"per_sig_signed": ps_signed, "per_sig_exposed": ps_exp,
                    "per_sig_attacker_take": ps_take,
                    "ledger_signed": lg_signed, "ledger_exposed": lg_exp}
        if ps_signed != k or ps_exp != k * cap:
            fails.append(f"per-sig k={k}")
        if lg_signed != 1 or lg_exp > cap:
            fails.append(f"ledger k={k}")
    out["same_session"] = per_k

    # 2. Ledger signs k inputs when U = A // k each.
    split = {}
    for k in (2, 4, 8):
        lg = LedgerSigner()
        matched = 1_000_000 - cap // k
        n = sum(lg.sign(single_input(i, matched=matched), cap) for i in range(k))
        exp, _ = observer_extraction(lg.released)
        split[k] = {"signed": n, "exposed": exp}
        if n != k or exp > cap:
            fails.append(f"ledger split k={k}")
    out["ledger_split"] = split

    # 3. Cross-session: coin0 released in session 1, coin1 in session 2.
    ps, lg = PerSignatureSigner(), LedgerSigner()
    ps.sign(single_input(0), cap)
    ps.sign(single_input(1), cap)
    lg.sign(single_input(0), cap)
    lg_s2_before = lg.sign(single_input(1), cap)
    lg.mark_spent("coin0:0")
    lg_s2_after = lg.sign(single_input(1), cap)
    cross = {"per_sig_exposed": observer_extraction(ps.released)[0],
             "ledger_session2_before_spend": lg_s2_before,
             "ledger_session2_after_spend": lg_s2_after,
             "ledger_exposed": observer_extraction(lg.released)[0]}
    if cross["per_sig_exposed"] != 2 * cap or lg_s2_before or not lg_s2_after:
        fails.append("cross-session")
    out["cross_session"] = cross

    # 4. Re-signing one outpoint counts once, at the max U.
    lg = LedgerSigner()
    a = lg.sign(single_input(0, matched=995_000), cap)
    b = lg.sign(single_input(0, matched=992_000), cap)
    if not (a and b and lg.total() == 8_000):
        fails.append("same-outpoint max")
    out["same_outpoint_resign_total"] = lg.total()

    # 5. Refusals carry over: NONE without ack, SINGLE without match, 0x04.
    lg = LedgerSigner()
    refusals = {
        "none_no_ack": lg.sign({"outpoint": "x:0", "hash_type": 0x82,
                                "amount": 5_000}, cap),
        "single_no_match": lg.sign({"outpoint": "x:1", "hash_type": 0x83,
                                    "amount": 5_000, "matched_out": None}, cap),
        "invalid_0x04": lg.sign({"outpoint": "x:2", "hash_type": 0x04,
                                 "amount": 5_000}, cap),
    }
    if any(refusals.values()):
        fails.append("refusals")
    out["refusals_signed"] = refusals

    # 6. Z3: per-signature control sat for k >= 2; ledger bound unsat.
    z = z3_bounds(cap, 16)
    out["z3"] = {str(k): {"per_sig_exceeds_cap": v[0], "ledger_exceeds_cap": v[1]}
                 for k, v in z.items()}
    for k, (p, l) in z.items():
        if l != "unsat" or (k >= 2 and p != "sat") or (k == 1 and p != "unsat"):
            fails.append(f"z3 k={k}")
    out["z3_version"] = get_version_string()

    # Informational: does the R6.12 draft mention aggregation?
    r612 = "specs/drafts/sit_bip_0002_r612_signer_hash_type_policy.py"
    if os.path.exists(r612):
        src = open(r612, encoding="utf-8").read().lower()
        out["r612_mentions_aggregation"] = any(
            w in src for w in ("cumulative", "ledger", "session", "sum(u"))
    else:
        out["r612_mentions_aggregation"] = "file not found"

    out["rule_r612s"] = ("keep one exposure ledger keyed by outpoint; each unspent outpoint "
                         "counts at the max U of its released signatures; sign only if the "
                         "ledger total stays <= A; remove an entry only when the outpoint is spent")
    out["scope"] = "signer policy only; consensus unchanged; per-input bound from Turn 303"
    out["failures"] = fails
    out["source_sha256"] = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
    print(json.dumps(out, indent=1, sort_keys=True))
    if fails:
        print("FAIL r612 cumulative cap:", fails)
        sys.exit(1)
    print(f"PASS r612 cumulative cap: per-sig k=8 exposes {per_k[8]['per_sig_exposed']} "
          f"(cap {cap}); ledger exposes <= {cap} for k=1..8; cross-session closed after spend; "
          f"z3 per-sig sat k>=2, ledger unsat k=1..16")


if __name__ == "__main__":
    main()
