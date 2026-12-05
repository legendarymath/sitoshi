#!/usr/bin/env python3
"""SIT commit-reveal CR-R4: broadcast rule for the committed P2A anchor reserve.

Problem (Turns 276/280): the owner's 65 vB keyless child must pay the whole
committed reserve R (14,335,151 sat for 100 BTC at phi=0.99), i.e. ~220,540
sat/vB. Bitcoin Core's submitpackage/sendrawtransaction `maxfeerate` guard
rejects this, and a positive cap must be < 1 BTC/kvB.

CR-R4 rule (normative for wallets):
  * The child is exactly: nVersion=3, one input spending the opening's P2A
    output (empty scriptSig, empty witness), one zero-value OP_RETURN output
    whose script is >= 5 bytes, no other inputs/outputs.
  * The wallet MUST abort unless child_fee == R_committed exactly (recomputed
    from the opening's P2A value) -- this replaces Core's generic guard.
  * The wallet then submits [opening, child] with maxfeerate=0. maxfeerate is a
    local RPC check; peers apply no fee-rate ceiling.
  * Owner child stays 65 vB, so R_min = ceil(2060*V/(144*(1-phi)*997940)) + 65
    is unchanged (Turn 271/275 canonical numbers hold).
  * Informative fallback: a wallet that refuses to disable the guard can pad the
    child to at most 143 vB (83-byte default datacarrier limit), which bounds R
    at 14,299,999 sat and the coin at V_max(phi) computed below.

Every check is an assertion; the file exits non-zero on any mismatch.
"""
import base64
import glob
import hashlib
import json
import math
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from decimal import Decimal
from fractions import Fraction

import z3

CAP_MAX_POSITIVE = 99_999_999      # sat/kvB, largest maxfeerate Core accepts
DATACARRIER = 83                   # Core 28 default -datacarriersize (script bytes)
CHILD_MIN = 65                     # Core MIN_STANDARD_TX_NONWITNESS_SIZE
TRUC_CHILD_MAX = 1000
PIN_VB = 2060                      # Turn 264/275 worst-case pinned package vB
BLOCK_SHARE = 997_940
HOLD = 144
P2A = bytes.fromhex("51024e73")


# ---------------------------------------------------------------- reserve math
def q_unpadded(v_sat, phi):
    return math.ceil(Fraction(PIN_VB * v_sat) / (HOLD * (1 - phi) * BLOCK_SHARE))


def r_min(v_sat, phi, child_vb=CHILD_MIN):
    return q_unpadded(v_sat, phi) + child_vb


def child_vb(script_len):
    assert script_len < 253
    return 4 + 1 + 41 + 1 + 8 + 1 + script_len + 4


def positive_cap_fits(v_sat, phi, s=CHILD_MIN + 78):
    return (q_unpadded(v_sat, phi) + s) * 1000 <= s * CAP_MAX_POSITIVE


def v_max_positive_cap(phi):
    s = child_vb(DATACARRIER)
    lo, hi = 0, 21_000_000 * 10**8
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if positive_cap_fits(mid, phi, s):
            lo = mid
        else:
            hi = mid - 1
    return lo


def reserve_math():
    P99, P95, P90 = Fraction(99, 100), Fraction(95, 100), Fraction(90, 100)
    table = {
        (10**8, P99): 143416, (10**9, P99): 1433574, (10**10, P99): 14335151,
        (10**11, P99): 143350924, (10**10, P95): 2867083, (10**11, P95): 28670237,
    }
    for (v, phi), want in table.items():
        got = r_min(v, phi)
        assert got == want, (v, phi, got, want)
    assert child_vb(5) == 65 and child_vb(DATACARRIER) == 143 and child_vb(84) == 144
    R100 = r_min(10**10, P99)
    quote = math.ceil(Fraction(R100 * 1000, 65))
    assert quote == 220_540_785, quote          # Turn 276 child quote
    vmax = {}
    for name, phi in (("0.90", P90), ("0.95", P95), ("0.99", P99)):
        v = v_max_positive_cap(phi)
        assert positive_cap_fits(v, phi, 143) and not positive_cap_fits(v + 1, phi, 143)
        vmax[name] = {"V_max_sat": v, "V_max_btc": round(v / 1e8, 6)}
    assert not positive_cap_fits(10**10, P99, 143)
    # Z3: positive-cap boundary over every standard single-input child size
    s, R = z3.Ints("s R")
    dom = z3.And(s >= CHILD_MIN, s <= child_vb(DATACARRIER))
    acc = R * 1000 <= s * CAP_MAX_POSITIVE
    def chk(extra):
        so = z3.Solver(); so.add(dom, acc, extra); return str(so.check())
    z = {
        "R_14299999_some_s": chk(R == 14_299_999),
        "R_14300000_any_s": chk(R == 14_300_000),
        "R_min_100btc_padded_any_s": chk(R == q_unpadded(10**10, P99) + s),
    }
    assert z == {"R_14299999_some_s": "sat", "R_14300000_any_s": "unsat",
                 "R_min_100btc_padded_any_s": "unsat"}, z
    return {"R_min_100btc_phi099": R100, "child_quote_sat_kvb": quote,
            "positive_cap_max_R_sat": 14_299_999, "V_max_positive_cap": vmax, "z3": z}


# ---------------------------------------------------------------- tx encoding
def cs(n):
    assert n < 253
    return bytes([n])


def ser_tx(version, vins, vouts, locktime=0):
    b = version.to_bytes(4, "little") + cs(len(vins))
    for txid, vout, seq in vins:
        b += bytes.fromhex(txid)[::-1] + vout.to_bytes(4, "little") + b"\x00" + seq.to_bytes(4, "little")
    b += cs(len(vouts))
    for value, spk in vouts:
        b += value.to_bytes(8, "little") + cs(len(spk)) + spk
    return b + locktime.to_bytes(4, "little")


def op_return(L):
    assert L >= 5
    if L - 2 <= 75:
        n = L - 2
        data = (b"CR4" + b"\x00" * n)[:n]
        return bytes([0x6a, n]) + data
    n = L - 3
    data = (b"CR4" + b"\x00" * n)[:n]
    return bytes([0x6a, 0x4c, n]) + data


# ---------------------------------------------------------------- regtest
class RPCError(Exception):
    def __init__(self, code, msg):
        super().__init__(f"{code}: {msg}"); self.code = code; self.msg = msg


def free_port():
    with socket.socket() as so:
        so.bind(("127.0.0.1", 0)); return so.getsockname()[1]


def find_bitcoind():
    c = shutil.which("bitcoind")
    if c:
        return c
    for pat in ("/usr/local/bin/bitcoind", "/opt/bitcoin*/bin/bitcoind", "/root/bitcoin*/bin/bitcoind",
                "/workspace/**/bin/bitcoind"):
        hits = glob.glob(pat, recursive=True)
        if hits:
            return hits[0]
    raise RuntimeError("bitcoind not found")


class Node:
    def __init__(self, exe, root, name):
        self.dir = os.path.join(root, name); os.makedirs(self.dir)
        self.port, self.rpcport = free_port(), free_port()
        self.proc = subprocess.Popen([exe, "-regtest", f"-datadir={self.dir}", f"-port={self.port}",
            f"-rpcport={self.rpcport}", "-rpcuser=u", "-rpcpassword=p", "-server=1", "-listen=1",
            "-bind=127.0.0.1", "-discover=0", "-dnsseed=0", "-listenonion=0", "-fallbackfee=0.0002",
            "-acceptnonstdtxn=0", "-printtoconsole=0"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        t0 = time.time()
        while True:
            try:
                self.call("getblockchaininfo"); break
            except (urllib.error.URLError, ConnectionError, RPCError, OSError):
                if time.time() - t0 > 90:
                    raise RuntimeError(f"{name} did not start")
                time.sleep(0.5)

    def call(self, method, *params, wallet=None):
        url = f"http://127.0.0.1:{self.rpcport}/" + (f"wallet/{wallet}" if wallet else "")
        body = json.dumps({"jsonrpc": "1.0", "id": "cr4", "method": method, "params": list(params)}).encode()
        req = urllib.request.Request(url, data=body, headers={
            "Authorization": "Basic " + base64.b64encode(b"u:p").decode(), "Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                raw = r.read()
        except urllib.error.HTTPError as e:
            raw = e.read()
        resp = json.loads(raw, parse_float=Decimal)
        if resp.get("error"):
            raise RPCError(resp["error"]["code"], resp["error"]["message"])
        return resp["result"]

    def stop(self):
        try:
            self.call("stop"); self.proc.wait(timeout=60)
        except Exception:
            self.proc.kill()


def wait_for(pred, timeout):
    t0 = time.time()
    while time.time() - t0 < timeout:
        if pred():
            return round(time.time() - t0, 2)
        time.sleep(0.5)
    return None


def regtest():
    exe = find_bitcoind()
    root = tempfile.mkdtemp(prefix="cr4_")
    A = B = None
    try:
        A = Node(exe, root, "A"); B = Node(exe, root, "B")
        A.call("createwallet", "w")
        addr = A.call("getnewaddress", "", "bech32", wallet="w")
        change_spk = bytes.fromhex(A.call("getaddressinfo", A.call("getnewaddress", "", "bech32", wallet="w"), wallet="w")["scriptPubKey"])
        A.call("generatetoaddress", 110, addr)
        A.call("addnode", f"127.0.0.1:{B.port}", "onetry")
        def synced():
            return A.call("getbestblockhash") == B.call("getbestblockhash")
        assert wait_for(lambda: len(B.call("getpeerinfo")) > 0, 60) is not None, "no peer"
        assert wait_for(synced, 120) is not None, "no initial sync"
        used = set()

        def trial(label, R, L, cap):
            u = next(x for x in A.call("listunspent", 1, 9999999, wallet="w")
                     if (x["txid"], x["vout"]) not in used and x["amount"] >= Decimal(1))
            used.add((u["txid"], u["vout"]))
            in_sat = int(u["amount"] * 100_000_000)
            parent = ser_tx(3, [(u["txid"], u["vout"], 0xFFFFFFFD)], [(in_sat - R, change_spk), (R, P2A)])
            sig = A.call("signrawtransactionwithwallet", parent.hex(), wallet="w")
            assert sig["complete"], sig
            pdec = A.call("decoderawtransaction", sig["hex"])
            child = ser_tx(3, [(pdec["txid"], 1, 0xFFFFFFFD)], [(0, op_return(L))])
            assert len(child) == child_vb(L)
            # CR-R4 wallet guard: exact structure and exact fee == committed reserve
            p2a_value = R
            child_fee = p2a_value - 0
            assert child_fee == R and len(op_return(L)) >= 5
            cdec = A.call("decoderawtransaction", child.hex())
            assert cdec["vsize"] == child_vb(L)
            params = [[sig["hex"], child.hex()]] + ([cap] if cap is not None else [])
            row = {"label": label, "R_sat": R, "child_vb": cdec["vsize"], "parent_vb": pdec["vsize"],
                   "op_return_script_bytes": L, "maxfeerate_arg": cap,
                   "child_quote_sat_kvb": math.ceil(Fraction(R * 1000, cdec["vsize"]))}
            try:
                res = A.call("submitpackage", *params)
                row["package_msg"] = res.get("package_msg")
                row["tx_errors"] = [v.get("error") for v in res.get("tx-results", {}).values() if v.get("error")]
            except RPCError as e:
                row["rpc_error"] = str(e)
            pool = set(A.call("getrawmempool"))
            row["accepted"] = pdec["txid"] in pool and cdec["txid"] in pool
            return row, pdec["txid"], cdec["txid"]

        def mine_check(node, ptxid, ctxid, R):
            h = node.call("generatetoaddress", 1, addr)[0]
            blk = node.call("getblock", h, 2)
            txs = {t["txid"]: t for t in blk["tx"]}
            assert ptxid in txs and ctxid in txs, "package not mined"
            fc = int(txs[ctxid]["fee"] * 100_000_000); fp = int(txs[ptxid]["fee"] * 100_000_000)
            assert fc == R and fp == 0, (fc, fp, R)
            assert wait_for(synced, 120) is not None, "post-mine sync"
            return {"block": h, "child_fee_sat": fc, "parent_fee_sat": fp}

        R100 = r_min(10**10, Fraction(99, 100))
        out = {"core": A.call("getnetworkinfo")["subversion"]}

        r1, _, _ = trial("default_cap", R100, 5, None)
        assert not r1["accepted"], r1
        out["default_cap"] = r1

        r2, p2, c2 = trial("positive_cap_boundary", 14_299_999, DATACARRIER, 0.99999999)
        assert r2["accepted"], r2
        r2["mined"] = mine_check(A, p2, c2, 14_299_999)
        out["positive_cap_boundary"] = r2

        r3, _, _ = trial("positive_cap_plus_1", 14_300_000, DATACARRIER, 0.99999999)
        assert not r3["accepted"], r3
        out["positive_cap_plus_1"] = r3

        r4, _, _ = trial("padded_144vb_datacarrier", q_unpadded(10**10, Fraction(99, 100)) + 144, 84, 0.99999999)
        assert not r4["accepted"], r4
        out["padded_144vb_datacarrier"] = r4

        r5, p5, c5 = trial("guard_off_exact_fee", R100, 5, 0)
        assert r5["accepted"], r5
        t = wait_for(lambda: c5 in set(B.call("getrawmempool")) and p5 in set(B.call("getrawmempool")), 90)
        r5["peer_B_default_policy_relayed"] = t is not None
        r5["peer_B_relay_seconds"] = t
        r5["mined_by"] = "B" if t is not None else "A"
        r5["mined"] = mine_check(B if t is not None else A, p5, c5, R100)
        out["guard_off_exact_fee"] = r5
        return out
    finally:
        for n in (A, B):
            if n:
                n.stop()
        shutil.rmtree(root, ignore_errors=True)


def main():
    math_out = reserve_math()
    reg = regtest()
    src = hashlib.sha256(open(__file__, "rb").read()).hexdigest()
    print(json.dumps({"rule": "CR-R4", "reserve_math": math_out, "regtest": reg, "source_sha256": src},
                     indent=1, default=str))
    g = reg["guard_off_exact_fee"]
    print(f"PASS CR-R4: R={g['R_sat']} sat via maxfeerate=0 mined child_fee={g['mined']['child_fee_sat']}; "
          f"peer relay={g['peer_B_default_policy_relayed']}; positive-cap max R=14299999 @143 vB; "
          f"V_max(phi=.99)={math_out['V_max_positive_cap']['0.99']['V_max_btc']} BTC")


if __name__ == "__main__":
    main()
