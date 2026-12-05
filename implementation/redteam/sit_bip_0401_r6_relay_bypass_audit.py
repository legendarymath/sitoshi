#!/usr/bin/env python3
"""Red-Team audit of SIT-BIP-0401 R6 (Architect, Turn 109).

Three checks:
  1. Pinning: re-derive R6.1's net-value threshold (12,083 sat at p = 2 sat/vB)
     with Z3 and record that Turn 101's pinning blocker is closed.
  2. Relay-gate bypass: R6.3 only restricts what *upgraded* nodes announce.
     A Bitcoin Core 28 regtest node is used to show that a P2PK spend handed
     to it directly is accepted and mined (the old node would then relay it to
     every old peer). A seeded Monte Carlo plus closed form gives the old-node
     reorg depth when old miners mine the injected over-cap spends.
  3. Marker: the same regtest node must reject the identical spend at
     nVersion=4 with reason "version" yet accept it inside a block via
     generateblock (consensus-valid => soft-fork compatible). The measured set
     of standard versions feeds a Z3 query: with the marker, no old-miner block
     built from policy-following mempools can carry tagged flow above the cap.

Scope: regtest, Core policy as shipped. Miners that accept non-standard
transactions out of band are NOT covered by the marker (same assumption as
prior soft-fork upgrade hooks). Monte Carlo ignores propagation delay.
"""
import hashlib
import json
import random
import shutil
import socket
import struct
import subprocess
import sys
import tempfile

import z3

# ---------------------------------------------------------------- secp256k1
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
        lam = 3 * a[0] * a[0] * pow(2 * a[1], -1, P) % P
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], -1, P) % P
    x = (lam * lam - a[0] - b[0]) % P
    y = (lam * (a[0] - x) - a[1]) % P
    return (x, y)


def pmul(k):
    r, q = None, G
    while k:
        if k & 1:
            r = padd(r, q)
        q = padd(q, q)
        k >>= 1
    return r


def compressed(pt):
    return (b"\x02" if pt[1] % 2 == 0 else b"\x03") + pt[0].to_bytes(32, "big")


def dsha(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def b58check(payload):
    data = payload + dsha(payload)[:4]
    n = int.from_bytes(data, "big")
    s = ""
    while n:
        n, r = divmod(n, 58)
        s = B58[r] + s
    pad = len(data) - len(data.lstrip(b"\x00"))
    return "1" * pad + s


assert compressed(pmul(1)).hex() == "02" + format(G[0], "064x"), "secp self-test"

# ---------------------------------------------------------------- regtest node

def free_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    p = s.getsockname()[1]
    s.close()
    return p


class Node:
    def __init__(self):
        self.bitcoind = shutil.which("bitcoind")
        self.cli = shutil.which("bitcoin-cli")
        if not self.bitcoind or not self.cli:
            raise SystemExit("FAIL bitcoind/bitcoin-cli not found on PATH")
        self.dir = tempfile.mkdtemp(prefix="rt0401r6_")
        self.rpcport = free_port()
        self.p2pport = free_port()
        self.proc = subprocess.Popen(
            [self.bitcoind, "-regtest", f"-datadir={self.dir}",
             f"-rpcport={self.rpcport}", f"-port={self.p2pport}", "-listen=0",
             "-server=1", "-acceptnonstdtxn=0", "-fallbackfee=0.0002",
             "-printtoconsole=0"],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.call("getblockchaininfo", wait=True)

    def call(self, method, *params, wallet=None, wait=False):
        cmd = [self.cli, "-regtest", f"-datadir={self.dir}", f"-rpcport={self.rpcport}"]
        if wait:
            cmd += ["-rpcwait", "-rpcwaittimeout=120"]
        if wallet:
            cmd.append(f"-rpcwallet={wallet}")
        cmd.append(method)
        for p in params:
            cmd.append(p if isinstance(p, str) else json.dumps(p))
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=180)
        if r.returncode != 0:
            raise RuntimeError(f"{method} failed: {r.stderr.strip()}")
        out = r.stdout.strip()
        try:
            return json.loads(out)
        except json.JSONDecodeError:
            return out

    def close(self):
        try:
            self.call("stop")
            self.proc.wait(timeout=60)
        except Exception:
            self.proc.kill()
        shutil.rmtree(self.dir, ignore_errors=True)


def regtest_policy_receipt():
    secret = int.from_bytes(hashlib.sha256(b"sitoshi-redteam-turn112-tagged-p2pk").digest(), "big") % N
    pub = compressed(pmul(secret)).hex()
    wif = b58check(b"\xef" + secret.to_bytes(32, "big") + b"\x01")
    node = Node()
    try:
        core = node.call("getnetworkinfo")
        node.call("createwallet", "rt", False, True)
        priv_desc = f"pk({wif})"
        chk = node.call("getdescriptorinfo", priv_desc)["checksum"]
        imp = node.call("importdescriptors", [{"desc": f"{priv_desc}#{chk}", "timestamp": "now"}], wallet="rt")
        assert imp[0]["success"], imp
        pub_desc = node.call("getdescriptorinfo", f"pk({pub})")["descriptor"]
        node.call("createwallet", "dest")
        dest = node.call("getnewaddress", "", "bech32", wallet="dest")
        hashes = node.call("generatetodescriptor", 110, pub_desc)

        coins = []
        for h in hashes[:2]:
            txid = node.call("getblock", h)["tx"][0]
            out = node.call("gettxout", txid, 0)
            spk = out["scriptPubKey"]["hex"]
            assert spk == "21" + pub + "ac", "coinbase is not P2PK"
            coins.append((txid, spk, out["value"]))

        def signed(coin, version):
            txid, spk, val = coin
            amt = round(val - 0.0001, 8)
            raw = node.call("createrawtransaction", [{"txid": txid, "vout": 0}], [{dest: amt}])
            raw = struct.pack("<I", version).hex() + raw[8:]
            r = node.call("signrawtransactionwithwallet", raw,
                          [{"txid": txid, "vout": 0, "scriptPubKey": spk, "amount": val}], wallet="rt")
            assert r["complete"], r
            return r["hex"]

        policy = {}
        for v in (1, 2, 3, 4):
            r = node.call("testmempoolaccept", [signed(coins[0], v)])[0]
            policy[v] = {"allowed": bool(r["allowed"]), "reject_reason": r.get("reject-reason")}
        assert policy[1]["allowed"] and policy[2]["allowed"], policy
        assert not policy[4]["allowed"] and policy[4]["reject_reason"] == "version", policy

        # R6.3 bypass: direct submission to an old node of a v2 P2PK spend.
        hx2 = signed(coins[1], 2)
        txid2 = node.call("sendrawtransaction", hx2)
        in_mempool = txid2 in node.call("getrawmempool")
        bh2 = node.call("generatetoaddress", 1, dest)[0]
        mined_v2 = txid2 in node.call("getblock", bh2)["tx"]
        assert in_mempool and mined_v2

        # Marker is consensus-valid for old nodes: v4 spend accepted in a block.
        hx4 = signed(coins[0], 4)
        txid4 = node.call("decoderawtransaction", hx4)["txid"]
        gb = node.call("generateblock", dest, [hx4])
        mined_v4 = txid4 in node.call("getblock", gb["hash"])["tx"]
        v4_version = node.call("getrawtransaction", txid4, 1, gb["hash"])["version"]
        assert mined_v4 and v4_version == 4
        return {
            "bitcoin_core": core["subversion"],
            "core_version": core["version"],
            "p2pk_spend_policy_by_nversion": policy,
            "direct_submit_v2_accepted": in_mempool,
            "direct_submit_v2_mined": mined_v2,
            "v4_mined_via_generateblock": mined_v4,
            "v4_confirmed_version": v4_version,
            "standard_versions_measured": sorted(v for v, r in policy.items() if r["allowed"]),
        }
    finally:
        node.close()

# ---------------------------------------------------------------- fork depth

def fork_depth(h, trials, rng):
    """Old nodes follow first-seen invalid branch; reorg when valid chain is longer."""
    total, ge6 = 0, 0
    for _ in range(trials):
        lead, length = 1, 1
        while lead > -1:
            if rng.random() < h:
                lead += 1
                length += 1
            else:
                lead -= 1
        total += length
        ge6 += length >= 6
    return total / trials, ge6 / trials

# ---------------------------------------------------------------- Z3

def z3_checks(standard_versions):
    out = {}
    # R6.1 net-value threshold at p = 2 (strict win, flows equal 1 BTC).
    W = z3.Int("W")
    p, att_fee, att_vb, wal_vb = 2, 7750, 155, 2321
    s = z3.Solver(); s.add(W <= 12082, W - p * wal_vb > att_fee - p * att_vb)
    out["r61_wallet_wins_below_12083"] = str(s.check())
    s = z3.Solver(); s.add(W == 12083, W - p * wal_vb > att_fee - p * att_vb)
    out["r61_wallet_wins_at_12083"] = str(s.check())

    cap = 100_000_000

    def old_block(marker):
        s = z3.Solver()
        tot = 0
        for i in range(4):
            ver, flow = z3.Int(f"v{i}"), z3.Int(f"f{i}")
            tagged, inc = z3.Bool(f"t{i}"), z3.Bool(f"in{i}")
            s.add(flow >= 0, flow <= 2 * cap, ver >= 1, ver <= 2**31 - 1)
            s.add(z3.Implies(flow > 0, tagged))
            # old miner only includes what its policy-following mempool admitted
            s.add(z3.Implies(inc, z3.Or([ver == v for v in standard_versions])))
            if marker:
                s.add(z3.Implies(tagged, ver == 4))
            tot = tot + z3.If(inc, flow, 0)
        s.add(tot > cap)
        return str(s.check())

    out["old_miner_over_cap_r63_only_with_injector"] = old_block(False)
    out["old_miner_over_cap_with_nversion4_marker"] = old_block(True)
    out["z3_version"] = z3.get_version_string()
    return out


def main():
    receipt = regtest_policy_receipt()
    std = receipt["standard_versions_measured"]
    assert 4 not in std

    rng = random.Random(112)
    depth = {}
    for h in (0.05, 0.10, 0.25):
        mc, tail = fork_depth(h, 100_000, rng)
        analytic = 1 / (1 - 2 * h)
        assert abs(mc - analytic) / analytic < 0.02, (h, mc, analytic)
        depth[str(h)] = {
            "old_hashrate": h,
            "invalid_old_blocks_per_day_with_injector": round(144 * h, 1),
            "mean_old_node_reorg_blocks_mc": round(mc, 4),
            "mean_old_node_reorg_blocks_analytic": round(analytic, 4),
            "p_reorg_ge_6": round(tail, 5),
            "invalid_old_blocks_per_day_with_marker": 0,
        }

    z = z3_checks(std)
    assert z["r61_wallet_wins_below_12083"] == "unsat"
    assert z["r61_wallet_wins_at_12083"] == "sat"
    assert z["old_miner_over_cap_r63_only_with_injector"] == "sat"
    assert z["old_miner_over_cap_with_nversion4_marker"] == "unsat"

    print(json.dumps({
        "proposal": "sit-bip-0401-exposed-key-rate-limit",
        "audited_revision": "R6 (Turn 109)",
        "pinning": {"r61_min_wallet_fee_sat_at_p2": 12083, "blocker": "closed"},
        "regtest": receipt,
        "fork_depth": depth,
        "z3": z,
        "injector_cost_on_upgraded_chain_sat": 0,
        "open_risk": "Consensus nVersion=4 marker invalidates pre-signed v1/v2/v3 spends of tagged coins; TRUC (v3) cannot be combined with tagged spends; miners mining non-standard txs out of band are outside the marker's guarantee.",
        "scope": "Bitcoin Core regtest policy and consensus acceptance; Monte Carlo ignores propagation delay and ties beyond first-seen; no bitcoind patch for SIT-BIP-0401 itself.",
    }, indent=1, sort_keys=True))
    print("PASS SIT-BIP-0401 R6 audit: R6.1 pinning closed (Z3), direct submission bypasses R6.3 on Core regtest, nVersion=4 rejected by policy but valid in blocks, marker removes old-miner over-cap blocks (Z3)")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"FAIL {e!r}")
        sys.exit(1)
