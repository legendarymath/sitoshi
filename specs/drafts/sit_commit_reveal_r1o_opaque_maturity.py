#!/usr/bin/env python3
"""Commit-reveal CR-R1o: opaque commitment, 144-block maturity, C+2016 deadline.

Normative rule (catalog id commit-reveal-migration, canonical priority rule):

  CR.1 Commitment entry: any output `OP_RETURN PUSH32 c` (8+1+34 = 43 vB). Nodes keep
       (c, height) entries for W = 2016 blocks; nothing else is indexed.
  CR.2 c = TaggedHash("SitoshiPQ/MigrateCommit", pk || outpoint(36) || dest), where
       dest = TaggedHash("SitoshiPQ/MigrateDest", serialized outputs of the opening tx)
       (BIP-341 sha_outputs analogue: binds every output and therefore the fee).
  CR.3 Opening: spends a hashed-key legacy output O, reveals pk with keyhash(pk) == O's
       committed hash, carries a legacy signature over open_msg(O, dest), and is valid at
       height h iff SOME entry of c has height x with x + D <= h <= x + W, D = 144.
  CR.4 The first valid opening to confirm spends O (ordinary UTXO semantics; no
       override or pending state).
  CR.5 Exposed-key outputs (pk already public) receive no protection from CR.1-CR.4;
       a quantum thief can commit before the owner. Disclosed residual.
  Wallet policy: broadcast the opening at commitment height + D, and no later than C + W - D.

Why not R2/R3 (Red-Team Turn 244): any priority index that is visible on chain (an
outpoint tag, or a secret tag t = H(pk||O)) is visible in the mempool before the owner's
commitment confirms. With b = H(t||dest) the thief front-runs and later steals; with b
binding pk an unopenable copy of t squats. CR-R1o publishes nothing linkable.
"""
import hashlib
import json
import os
import sys

from z3 import Ints, Int, Bool, Solver, Or, And, Not, is_int_value, is_true, is_false

D = 144
W = 2016
EPS = 1e-6

# ---------------- BIP-340 (pure Python; stand-in for the legacy signature) -------------
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def padd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], P - 2, P) % P
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], P - 2, P) % P
    x = (lam * lam - a[0] - b[0]) % P
    return (x, (lam * (a[0] - x) - a[1]) % P)


def pmul(pt, k):
    r = None
    while k:
        if k & 1:
            r = padd(r, pt)
        pt = padd(pt, pt)
        k >>= 1
    return r


def thash(tag, data):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + data).digest()


def lift_x(x):
    if x >= P:
        return None
    y2 = (pow(x, 3, P) + 7) % P
    y = pow(y2, (P + 1) // 4, P)
    if pow(y, 2, P) != y2:
        return None
    return (x, y if y % 2 == 0 else P - y)


def xonly(sk):
    return pmul(G, sk)[0].to_bytes(32, "big")


def sign(sk, msg, aux=b"\x00" * 32):
    pt = pmul(G, sk)
    d = sk if pt[1] % 2 == 0 else N - sk
    t = (d ^ int.from_bytes(thash("BIP0340/aux", aux), "big")).to_bytes(32, "big")
    k0 = int.from_bytes(thash("BIP0340/nonce", t + pt[0].to_bytes(32, "big") + msg), "big") % N
    R = pmul(G, k0)
    k = k0 if R[1] % 2 == 0 else N - k0
    e = int.from_bytes(thash("BIP0340/challenge", R[0].to_bytes(32, "big") + pt[0].to_bytes(32, "big") + msg), "big") % N
    return R[0].to_bytes(32, "big") + ((k + e * d) % N).to_bytes(32, "big")


def verify(pk, msg, sig):
    pt = lift_x(int.from_bytes(pk, "big"))
    if pt is None or len(sig) != 64:
        return False
    r = int.from_bytes(sig[:32], "big")
    s = int.from_bytes(sig[32:], "big")
    if r >= P or s >= N:
        return False
    e = int.from_bytes(thash("BIP0340/challenge", sig[:32] + pk + msg), "big") % N
    R = padd(pmul(G, s), pmul(pt, N - e))
    return R is not None and R[1] % 2 == 0 and R[0] == r


# ---------------- CR-R1o objects ----------------
def keyhash(pk):
    return thash("vec/keyhash", pk)


def outpoint(i):
    return thash("vec/txid", bytes([i])) + (0).to_bytes(4, "little")


def dest_hash(outs):
    return thash("SitoshiPQ/MigrateDest", b"".join(v.to_bytes(8, "little") + bytes([len(s)]) + s for v, s in outs))


def commit_value(pk, O, dest):
    return thash("SitoshiPQ/MigrateCommit", pk + O + dest)


def open_msg(O, dest):
    return thash("SitoshiPQ/MigrateOpen", O + dest)


class Node:
    def __init__(self, slots):
        self.entries = {}
        self.slots = dict(slots)

    def commit(self, c, h):
        self.entries.setdefault(c, []).append(h)

    def open(self, O, pk, outs, sig, h):
        kh = self.slots.get(O)
        if kh is None:
            return "NO_LEGACY_OUTPUT"
        if keyhash(pk) != kh:
            return "KEY_MISMATCH"
        dest = dest_hash(outs)
        hs = self.entries.get(commit_value(pk, O, dest), [])
        if not hs:
            return "NO_COMMITMENT"
        if not any(x + D <= h <= x + W for x in hs):
            return "COMMITMENT_IMMATURE" if any(h < x + D for x in hs) else "COMMITMENT_EXPIRED"
        if not verify(pk, open_msg(O, dest), sig):
            return "BAD_SIGNATURE"
        del self.slots[O]
        return "SPENT:" + dest.hex()


def run_vectors():
    sk_o = int.from_bytes(thash("vec/sk", b"owner"), "big") % N
    sk_x = int.from_bytes(thash("vec/sk", b"other"), "big") % N
    pk_o, pk_x = xonly(sk_o), xonly(sk_x)
    O1 = outpoint(1)
    outs_o = [(99_000, b"\x51\x20" + thash("vec/spk", b"owner"))]
    outs_t = [(99_000, b"\x51\x20" + thash("vec/spk", b"thief"))]
    outs_fee = [(50_000, b"\x51\x20" + thash("vec/spk", b"owner"))]
    d_o, d_t = dest_hash(outs_o), dest_hash(outs_t)
    label = {"SPENT:" + d_o.hex(): "SPENT_OWNER", "SPENT:" + d_t.hex(): "SPENT_THIEF"}
    c_o, c_t = commit_value(pk_o, O1, d_o), commit_value(pk_o, O1, d_t)
    sig_o = sign(sk_o, open_msg(O1, d_o))
    sig_t = sign(sk_o, open_msg(O1, d_t))  # quantum forgery after pk reveal
    bad = bytes([sig_o[0] ^ 1]) + sig_o[1:]
    slots = {O1: keyhash(pk_o)}

    def L(r):
        return label.get(r, r)

    def fresh(*commits):
        n = Node(slots)
        for c, h in commits:
            n.commit(c, h)
        return n

    owner = (O1, pk_o, outs_o, sig_o)
    thief = (O1, pk_o, outs_t, sig_t)
    res = {}
    n = fresh((c_o, 100)); res["v01_honest_at_C_plus_D"] = [L(n.open(*owner, 244))]
    n = fresh((c_o, 100)); res["v02_one_block_early"] = [L(n.open(*owner, 243))]
    n = fresh((c_o, 100)); res["v03a_last_deadline_block"] = [L(n.open(*owner, 100 + W))]
    n = fresh((c_o, 100)); res["v03b_past_deadline"] = [L(n.open(*owner, 100 + W + 1))]
    # race: owner broadcasts at r=244, thief commits c_t at 244, earliest thief open 388
    n = fresh((c_o, 100), (c_t, 244))
    res["v04_owner_delay_143"] = [L(n.open(*owner, 244 + 143)), L(n.open(*thief, 388))]
    n = fresh((c_o, 100), (c_t, 244))
    res["v05_owner_delay_144_residual"] = [L(n.open(*thief, 388)), L(n.open(*owner, 388))]
    n = fresh((c_o, 100), (c_t, 244)); res["v06_thief_one_block_early"] = [L(n.open(*thief, 387))]
    n = fresh((c_o, 100))
    for i in range(500):
        n.commit(thash("vec/junk", i.to_bytes(4, "big")), 90 + i % 10)
    res["v07_keyless_junk_entries"] = [L(n.open(*owner, 244))]
    n = fresh((c_o, 100), (c_o, 99)); res["v08_copied_commitment"] = [L(n.open(*owner, 243))]
    n = fresh((c_t, 50), (c_o, 100)); res["v09_exposed_key_residual"] = [L(n.open(*thief, 194)), L(n.open(*owner, 244))]
    n = fresh((c_o, 100)); res["v10_bad_signature"] = [L(n.open(O1, pk_o, outs_o, bad, 244))]
    n = fresh((c_o, 100)); res["v11_fee_rewrite"] = [L(n.open(O1, pk_o, outs_fee, sign(sk_o, open_msg(O1, dest_hash(outs_fee))), 244))]
    c_x = commit_value(pk_x, O1, d_o)
    n = fresh((c_x, 100)); res["v12_wrong_key"] = [L(n.open(O1, pk_x, outs_o, sign(sk_x, open_msg(O1, d_o)), 244))]
    n = fresh((c_o, 100)); res["v13_same_block"] = [L(n.open(*owner, 100))]
    n = fresh((c_o, 100)); n.open(*owner, 244); res["v14_replay_after_spend"] = [L(n.open(*owner, 245))]

    expected = {
        "v01_honest_at_C_plus_D": ["SPENT_OWNER"],
        "v02_one_block_early": ["COMMITMENT_IMMATURE"],
        "v03a_last_deadline_block": ["SPENT_OWNER"],
        "v03b_past_deadline": ["COMMITMENT_EXPIRED"],
        "v04_owner_delay_143": ["SPENT_OWNER", "NO_LEGACY_OUTPUT"],
        "v05_owner_delay_144_residual": ["SPENT_THIEF", "NO_LEGACY_OUTPUT"],
        "v06_thief_one_block_early": ["COMMITMENT_IMMATURE"],
        "v07_keyless_junk_entries": ["SPENT_OWNER"],
        "v08_copied_commitment": ["SPENT_OWNER"],
        "v09_exposed_key_residual": ["SPENT_THIEF", "NO_LEGACY_OUTPUT"],
        "v10_bad_signature": ["BAD_SIGNATURE"],
        "v11_fee_rewrite": ["NO_COMMITMENT"],
        "v12_wrong_key": ["KEY_MISMATCH"],
        "v13_same_block": ["COMMITMENT_IMMATURE"],
        "v14_replay_after_spend": ["NO_LEGACY_OUTPUT"],
    }
    for k, v in expected.items():
        assert res[k] == v, (k, res[k], v)
    return res


# ---------------- Z3 ----------------
def solve(name, cons, expected):
    s = Solver()
    s.add(*cons)
    r = str(s.check())
    w = None
    if r == "sat":
        m = s.model()
        w = {}
        for dcl in m.decls():
            v = m[dcl]
            if is_int_value(v):
                w[dcl.name()] = v.as_long()
            elif is_true(v) or is_false(v):
                w[dcl.name()] = bool(is_true(v))
    assert r == expected, (name, r, expected)
    return {"name": name, "expected": expected, "result": r, "witness": w}


def z3_checks():
    Co, Ct, r, dl, ht = Ints("Co Ct r dl ht")
    window = [Co >= 0, r >= Co + D, r <= Co + W - D, dl >= 0, ht >= Ct + D]
    theft = Or(ht <= r + dl, r + dl > Co + W)  # ties resolved in thief's favour
    out = [
        solve("CR_R1o_hashed_theft_owner_delay_le_D_minus_1", window + [Ct >= r, dl <= D - 1, theft], "unsat"),
        solve("CR_R1o_hashed_theft_owner_delay_eq_D", window + [Ct >= r, dl == D, theft], "sat"),
        solve("CR_R1o_exposed_key_theft_zero_delay", window + [Ct >= 0, dl == 0, theft], "sat"),
    ]
    m, Cg, h = Ints("m Cg h")
    tf = Bool("thief_first_in_block")
    out.append(solve("R3_visible_tag_mempool_frontrun",
                     [m >= 0, Co >= m, Cg >= m, Co <= m + 1, Or(Cg < Co, And(Cg == Co, tf))], "sat"))
    out.append(solve("R3_pk_bound_tag_squat_window_1_block",
                     [m >= 0, Cg >= m, Co == Cg + 1, h > Cg + W, h >= Co + 1, h <= Co + W], "sat"))
    same = Bool("copy_has_same_c")
    v_wo = And(Co + D <= h, h <= Co + W)
    v_w = Or(v_wo, And(same, Cg + D <= h, h <= Cg + W))
    out.append(solve("CR_R1o_griefer_or_copy_shrinks_owner_window", [Co >= 0, Cg >= 0, v_wo, Not(v_w)], "unsat"))
    return out


def min_maturity(q):
    d = 1
    while q ** d > EPS:
        d += 1
    return d


def main():
    v0_sk, v0_pk = 3, bytes.fromhex("F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9")
    assert xonly(v0_sk) == v0_pk
    v0_sig = bytes.fromhex("E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA821525F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0")
    bip340_v0 = {"sign_match": sign(v0_sk, b"\x00" * 32) == v0_sig, "verify": verify(v0_pk, b"\x00" * 32, v0_sig)}

    vectors = run_vectors()
    z3res = z3_checks()

    margins = {f"q={q}": min_maturity(q) for q in (0.1, 0.2, 0.3, 0.4, 0.5, 0.67, 0.8, 0.9)}
    assert margins["q=0.3"] == 12 and margins["q=0.5"] == 20  # Red-Team Turn 244 reproduction
    q_max = EPS ** (1.0 / D)
    assert 0.90 < q_max < 0.92

    out_vb = 8 + 1 + 34
    per_block = 4_000_000 // (out_vb * 4)
    assert out_vb == 43 and per_block == 23255
    entries = per_block * W
    index = {"commit_output_vb": out_vb, "max_entries_per_block": per_block,
             "max_entries_window": entries, "index_bytes_36B_entries": entries * 36,
             "fill_cost_btc_at_1_sat_vb": round(out_vb * entries / 1e8, 3),
             "note": "upper bound on entries (tx overhead ignored); entries expire after W"}

    blob = json.dumps(vectors, sort_keys=True).encode()
    report = {
        "rule": "CR-R1o", "D": D, "W": W, "schema": 1,
        "bip340_vector0": bip340_v0,
        "vectors": vectors, "vectors_sha256": hashlib.sha256(blob).hexdigest(),
        "z3": z3res,
        "min_maturity_for_1e-6": margins,
        "d144_max_censor_share_for_1e-6": round(q_max, 4),
        "d144_miss_at_50pct": 0.5 ** D,
        "honest_latency_blocks_commit_to_open": D,
        "index_bound": index,
        "scope": "Independent-block censorship model; every non-censoring block includes the owner's opening. BIP-340 x-only keys stand in for legacy ECDSA/hash160. Exposed-key outputs unprotected (disclosed). No bitcoind integration.",
        "source_sha256": hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print(f"PASS CR-R1o: vectors={len(vectors)} z3={[(c['name'], c['result']) for c in z3res]} "
          f"margins q0.3/q0.5={margins['q=0.3']}/{margins['q=0.5']} qmax@144={q_max:.4f} "
          f"index={entries} entries bip340_v0={bip340_v0}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
