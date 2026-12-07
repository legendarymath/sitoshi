#!/usr/bin/env python3
"""SIT-BIP-0002 R6.6-H1: freeze the Falcon E1' rule and its charged row, ship conformance vectors.

Inputs: R6.6-G2 (T2553) is re-run unchanged and must report G2_E1_LENGTH_RULE_FA_1630.
H1 then:
  1. pins the normative E1' text (len == 666 and stock padded Falcon verify),
  2. re-derives FA = ceil(1628 * (1 + d_len / 37680.6)) from G2's measured bound and Z3-proves
     cover (unsat) for every d in [0, d_len_upper] with a FA-1 control (sat),
  3. builds conformance vectors (8 keys x 4 digests, 10 mutant classes) with a spec-derived
     canonical decoder, requires R (canonical and verify) == R' (len 666 and verify) on every vector,
     writes them to sit-falcon-e1-vectors/1 JSON, and replays the file from disk.
Non-liboqs verifiers must reproduce every expect_accept bit in the vector file.
"""
import hashlib
import json
import math
import subprocess
import sys
import time
import warnings
from fractions import Fraction
from pathlib import Path

warnings.filterwarnings("ignore")
import oqs  # noqa: E402
import z3  # noqa: E402

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
G2 = ROOT / "specs/drafts/sit_bip_0002_r6_6_g2_falcon_length_only_e1.py"
VEC = ROOT / "specs/drafts/sit_bip_0002_r6_6_h1_falcon_e1_vectors.json"
ALG = "Falcon-padded-512"
SIG_LEN = 666
HDR = 0x39
NONCE = 40
START = 1 + NONCE
N = 512
FA_BASE = 1628
FA_G1 = 1728
FE_ROW = 1817
FA_EXPECT = 1630
T2543_STOCK_NS = Fraction("37680.603515625")
KEYS = 8
DIGESTS = 4
MIN_CLASS = 8
CLASSES = ["trimmed", "oversize_667", "header_3a", "header_29", "value_flip", "nonce_flip",
           "negzero", "padbit_first", "tail_last_byte", "wrong_payment"]
ALL_CLASSES = ["original"] + CLASSES

RULE_TEXT = (
    "SIT-BIP-0002 R6.6-H1 (normative). A Falcon-512 signature operand of a SIT-BIP-0002 Falcon check "
    "is valid only if (1) it is exactly 666 bytes and (2) FN-DSA/Falcon padded verification succeeds "
    "against the committed 897-byte public key and the SIT-BIP-0002 PQ sighash. Verification MUST reject: "
    "header byte != 0x39; any coefficient encoded as negative zero; any coefficient magnitude > 2047; "
    "any nonzero unused bit after the last coefficient; any nonzero byte after the compressed s2. "
    "Trimmed (shorter) Falcon encodings are relay-only (E1) and MUST be re-padded before validation. "
    "Charged weight per Falcon check: 1630 WU. FE-1 (0xc4) check: 1817 WU."
)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def find_json_with(out, key):
    dec = json.JSONDecoder()
    i = out.find("{")
    while i != -1:
        try:
            obj, _ = dec.raw_decode(out[i:])
            if isinstance(obj, dict) and key in obj:
                return obj
        except ValueError:
            pass
        i = out.find("{", i + 1)
    return None


def find_key(o, k):
    if isinstance(o, dict):
        if k in o:
            return o[k]
        for v in o.values():
            r = find_key(v, k)
            if r is not None:
                return r
    elif isinstance(o, list):
        for v in o:
            r = find_key(v, k)
            if r is not None:
                return r
    return None


# ---------------- spec-derived Falcon compressed decoder (canonical oracle) ----------------
def comp_decode(buf):
    if len(buf) < START + 1:
        return None
    total = (len(buf) - START) * 8

    def bit(p):
        return (buf[START + p // 8] >> (7 - p % 8)) & 1

    pos = 0
    coeffs, enc = [], []
    for _ in range(N):
        if pos + 8 > total:
            return None
        st = pos
        s = bit(pos)
        pos += 1
        low = 0
        for _j in range(7):
            low = (low << 1) | bit(pos)
            pos += 1
        k = 0
        while True:
            if pos >= total:
                return None
            b = bit(pos)
            pos += 1
            if b:
                break
            k += 1
            if k > 15:
                return None
        v = (k << 7) | low
        if v > 2047:
            return None
        if s and v == 0:
            return None
        coeffs.append(-v if s else v)
        enc.append(st)
    end = pos
    while pos % 8:
        if bit(pos):
            return None
        pos += 1
    if any(buf[START + pos // 8:]):
        return None
    return coeffs, enc, end


def setbit(b, p):
    b[START + p // 8] |= 0x80 >> (p % 8)


def flipbit(b, p):
    b[START + p // 8] ^= 0x80 >> (p % 8)


def build_mutants(sig, msg, alt_msg):
    coeffs, enc, end = comp_decode(sig)
    total = (len(sig) - START) * 8
    out = []

    def add(cls, b, m=msg):
        out.append((cls, bytes(b), m))

    add("trimmed", sig[:START + (end + 7) // 8])
    add("oversize_667", sig + b"\x00")
    b = bytearray(sig); b[0] = 0x3A; add("header_3a", b)
    b = bytearray(sig); b[0] = 0x29; add("header_29", b)
    i = next((j for j, c in enumerate(coeffs) if c >= 2), None)
    if i is not None:
        b = bytearray(sig); flipbit(b, enc[i] + 7); add("value_flip", b)
    b = bytearray(sig); b[1] ^= 0x01; add("nonce_flip", b)
    zs = [j for j, c in enumerate(coeffs) if c == 0]
    if zs:
        b = bytearray(sig); setbit(b, enc[zs[0]]); add("negzero", b)
    if end < total:
        b = bytearray(sig); setbit(b, end); add("padbit_first", b)
    if (end - 1) // 8 < len(sig) - START - 1:
        b = bytearray(sig); b[-1] |= 0x01; add("tail_last_byte", b)
    add("wrong_payment", sig, alt_msg)
    return out


def make_rules(ver):
    def stock(m, s, pk):
        try:
            return bool(ver.verify(m, s, pk))
        except Exception:
            return False

    def canonical(s):
        return len(s) == SIG_LEN and s[0] == HDR and comp_decode(s) is not None

    return stock, canonical


def main():
    checks, failures, out = {}, [], {"schema": "sit-bip-0002-r6.6-h1/1"}

    def chk(name, ok):
        checks[name] = bool(ok)
        if not ok:
            failures.append(name)

    # 1. rerun G2 unchanged
    g2_src = G2.read_bytes()
    out["g2_source_sha256"] = sha(g2_src)
    p = subprocess.run([sys.executable, str(G2)], cwd=str(ROOT), capture_output=True, text=True, timeout=900)
    g2 = find_json_with(p.stdout, "token") or {}
    chk("g2_rerun_exit0", p.returncode == 0)
    chk("g2_token", g2.get("token") == "G2_E1_LENGTH_RULE_FA_1630")
    chk("g2_all_checks", g2.get("checks_total", 0) > 0 and g2.get("checks_passed") == g2.get("checks_total"))
    rows = g2.get("rows_wu", {})
    chk("g2_rows_pinned", rows.get("FA_G2") == FA_EXPECT and rows.get("FE") == FE_ROW)
    d_up_raw = find_key(g2, "d_len_upper_ns")
    chk("g2_d_len_present", isinstance(d_up_raw, (int, float)) and d_up_raw > 0)
    d_up = Fraction(str(d_up_raw if d_up_raw else 0))
    out["g2"] = {"token": g2.get("token"), "rows_wu": rows, "d_len_upper_ns": d_up_raw,
                 "checks": f"{g2.get('checks_passed')}/{g2.get('checks_total')}"}

    # 2. price re-derivation + Z3
    fa_calc = math.ceil(FA_BASE * (1 + d_up / T2543_STOCK_NS))
    chk("fa_rederived_1630", fa_calc == FA_EXPECT)
    chk("fa_between_base_and_g1", FA_BASE <= fa_calc <= FA_G1)
    chk("fe_dominates_fa", FE_ROW >= fa_calc)

    def z3_cover(fa):
        d = z3.Real("d")
        s = z3.Q(T2543_STOCK_NS.numerator, T2543_STOCK_NS.denominator)
        S = z3.Solver()
        S.add(d >= 0, d <= z3.Q(d_up.numerator, d_up.denominator))
        S.add(fa * s < FA_BASE * (s + d))
        return str(S.check())

    zc, zk = z3_cover(FA_EXPECT), z3_cover(FA_EXPECT - 1)
    chk("z3_cover_unsat", zc == "unsat")
    chk("z3_control_minus1_sat", zk == "sat")
    out["pricing"] = {"formula": "ceil(1628*(1+d_len/37680.603515625))", "fa": fa_calc, "z3_cover": zc, "z3_control": zk}

    # 3. conformance vectors
    ver = oqs.Signature(ALG)
    stock, canonical = make_rules(ver)
    pks, vectors = [], []
    for k in range(KEYS):
        signer = oqs.Signature(ALG)
        pk = bytes(signer.generate_keypair())
        pks.append(pk)
        for d in range(DIGESTS):
            msg = hashlib.sha256(b"sit-h1|%d|%d" % (k, d)).digest()
            alt = hashlib.sha256(b"sit-h1-alt|%d|%d" % (k, d)).digest()
            sg = bytes(signer.sign(msg))
            vectors.append({"key": k, "class": "original", "msg": msg, "sig": sg, "expect_accept": True})
            if comp_decode(sg) is None:
                continue
            for cls, mb, mm in build_mutants(sg, msg, alt):
                vectors.append({"key": k, "class": cls, "msg": mm, "sig": mb, "expect_accept": False})

    origs = [v for v in vectors if v["class"] == "original"]
    chk("originals_32", len(origs) == KEYS * DIGESTS)
    chk("originals_len666_hdr39", all(len(v["sig"]) == SIG_LEN and v["sig"][0] == HDR for v in origs))
    chk("originals_canonical", all(canonical(v["sig"]) for v in origs))
    counts = {c: sum(1 for v in vectors if v["class"] == c) for c in ALL_CLASSES}
    chk("original_count_matches", counts["original"] == len(origs) == KEYS * DIGESTS)
    chk("class_coverage_min8", all(counts[c] >= MIN_CLASS for c in CLASSES))
    chk("no_unknown_class", all(v["class"] in counts for v in vectors))

    stats = {c: {"built": counts[c], "stock_accept": 0, "canonical_reject": 0, "R_accept": 0, "Rp_accept": 0}
             for c in ALL_CLASSES}
    mism_r_rp = mism_expect = 0
    gaps, gap_non_len = 0, 0
    for v in vectors:
        pk = pks[v["key"]]
        st = stock(v["msg"], v["sig"], pk)
        can = canonical(v["sig"])
        r = can and st
        rp = len(v["sig"]) == SIG_LEN and st
        v["_dec"] = (st, can, r, rp)
        s = stats[v["class"]]
        s["stock_accept"] += st
        s["canonical_reject"] += (not can)
        s["R_accept"] += r
        s["Rp_accept"] += rp
        mism_r_rp += (r != rp)
        mism_expect += (rp != v["expect_accept"])
        if st and not can:
            gaps += 1
            gap_non_len += (len(v["sig"]) == SIG_LEN)
    chk("R_eq_Rprime_all_vectors", mism_r_rp == 0)
    chk("Rprime_matches_expectation", mism_expect == 0)
    chk("every_stock_gap_is_length", gap_non_len == 0)
    chk("value_flip_canonical_but_rejected", stats["value_flip"]["canonical_reject"] == 0 and stats["value_flip"]["Rp_accept"] == 0)
    out["vectors"] = {"total": len(vectors), "per_class": stats, "stock_gaps": gaps,
                      "gap_with_len666": gap_non_len, "R_vs_Rp_mismatch": mism_r_rp}

    # 4. write + replay vector file
    doc = {
        "schema": "sit-falcon-e1-vectors/1",
        "alg": ALG,
        "rule_text": RULE_TEXT,
        "rule_text_sha256": sha(RULE_TEXT.encode()),
        "public_keys": [pk.hex() for pk in pks],
        "vectors": [{"key": v["key"], "class": v["class"], "msg": v["msg"].hex(), "sig": v["sig"].hex(),
                     "expect_accept": v["expect_accept"]} for v in vectors],
    }
    blob = json.dumps(doc, sort_keys=True, separators=(",", ":")).encode()
    VEC.write_bytes(blob)
    re = json.loads(VEC.read_bytes())
    ver2 = oqs.Signature(ALG)
    stock2, canonical2 = make_rules(ver2)
    rpk = [bytes.fromhex(h) for h in re["public_keys"]]
    replay_bad = 0
    for orig, rv in zip(vectors, re["vectors"]):
        s_, m_ = bytes.fromhex(rv["sig"]), bytes.fromhex(rv["msg"])
        st = stock2(m_, s_, rpk[rv["key"]])
        rp = len(s_) == SIG_LEN and st
        r = canonical2(s_) and st
        replay_bad += (rp != rv["expect_accept"]) or (r != rp) or (rp != orig["_dec"][3])
    chk("vector_file_replay", replay_bad == 0 and len(re["vectors"]) == len(vectors))
    out["vector_file"] = {"path": str(VEC.relative_to(ROOT)), "bytes": len(blob), "sha256": sha(blob)}

    out["rule_text"] = RULE_TEXT
    out["rows_wu_frozen"] = {"FA": fa_calc, "FE": FE_ROW}
    out["scope"] = ("One host, liboqs Falcon-padded-512 via liboqs-python. Equivalence is empirical over the "
                    "published vectors plus G2's fuzz, not a proof over all 666-byte strings. Non-liboqs "
                    "verifiers must reproduce every expect_accept bit.")
    out["veto_effect"] = "Freezes R6.6 Falcon rule/row. R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records."
    out["source_sha256"] = sha(Path(__file__).read_bytes())
    out["checks"] = checks
    out["checks_passed"] = sum(checks.values())
    out["checks_total"] = len(checks)
    out["failures"] = failures
    out["token"] = "H1_FALCON_E1P_FROZEN_FA_1630" if not failures else "H1_FAIL"
    out["runtime_s"] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    status = "PASS" if not failures else "FAIL"
    print(f"{status}: SIT-BIP-0002 R6.6-H1 | {out['token']} | FA={fa_calc} FE={FE_ROW} | vectors={len(vectors)} "
          f"R!=R'={mism_r_rp} gaps_len666={gap_non_len} | z3 {zc}/{zk} | {out['checks_passed']}/{out['checks_total']} checks")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
