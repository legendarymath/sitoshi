#!/usr/bin/env python3
"""Red-Team FN-F1: can a third party change a Falcon witness without the owner's key?

Threat: a relayer or miner who sees a signed Falcon payment rewrites the signature
bytes so they still verify under the same public key and digest. The txid does not
change, but the wtxid and witness weight do. That can break compact-block
reconstruction and the relay of a same-txid transaction.

Each mutation is checked by two verifiers:
  raw       - the stock liboqs verify() call. Recorded as a finding.
  consensus - liboqs verify() plus the SIT-BIP-0002 witness-length rule
              (specs/drafts/sit_bip_0002_r67_alg_binding.py: alg 0x02 =
              Falcon-padded-512, sig_len 666). Padded: len == 666 exactly.
              Compressed: the independent decoder must use every byte.
              GATED: must reject every mutation and accept every stock signature.

The raw liboqs verifiers (PQClean do_verify) accept both the padded and the
compressed length of the same (r, s2), so the length rule must be in consensus.
Raw acceptances are gated as well: any accepted mutation outside the length class
(padded_truncated / comp_zero_pad_to_666) fails the run.

Tests on fresh liboqs signatures for Falcon-padded-512 and Falcon-512:
  A. canonicity: an independent Python decoder/encoder must give back exactly the
     signer's bytes
  B. mutations: negative zero, nonzero trailing bits, nonzero padding, padded
     signature truncated, compressed signature with a byte appended or padded out to
     666, header byte change, and 24 random single-bit flips per signature
  C. format switch (recorded, not gated): padded <-> compressed under the other mechanism
  D. Z3: one encoding per coefficient value; the -0 ban is necessary
  E. non-gating scan of SIT-BIP-0002 drafts for the Falcon mechanism name
The script prints JSON. Exit code 0 means every gate passed.
"""
import glob
import hashlib
import json
import re
import sys
import time
import warnings
from pathlib import Path

warnings.filterwarnings("ignore")
import oqs  # noqa: E402
from z3 import Int, Solver, And, Or, Not, If, get_version_string  # noqa: E402

PADDED = "Falcon-padded-512"
COMP = "Falcon-512"
N = 512
HDR = 41
PAD_LEN = 666
N_KEYS = 16
N_MSG = 16
FLIPS = 24
T0 = time.time()
# Mutations that only switch between the padded and compressed length of the same
# (r, s2). The raw liboqs verifier may accept these; consensus must not.
LENGTH_CLASS = {PADDED: {"padded_truncated"}, COMP: {"comp_zero_pad_to_666"}}


class _Eof(Exception):
    pass


def decode(region, max_len):
    """Falcon comp_decode equivalent. Returns dict or None if invalid."""
    total = max_len * 8
    pos = 0

    def bit():
        nonlocal pos
        if pos >= total:
            raise _Eof
        b = (region[pos >> 3] >> (7 - (pos & 7))) & 1
        pos += 1
        return b

    coeffs, zero_sign = [], []
    try:
        for _ in range(N):
            sp = pos
            s = bit()
            m = 0
            for _ in range(7):
                m = (m << 1) | bit()
            while True:
                if bit():
                    break
                m += 128
                if m > 2047:
                    return None
            if s and m == 0:
                return None
            if m == 0:
                zero_sign.append(sp)
            coeffs.append(-m if s else m)
    except _Eof:
        return None
    used = (pos + 7) // 8
    if pos % 8 and (region[used - 1] & ((1 << (8 - pos % 8)) - 1)):
        return None
    return {"coeffs": coeffs, "bits": pos, "zero_sign": zero_sign, "used": used}


def encode(coeffs):
    bits = []
    for x in coeffs:
        m = abs(x)
        bits.append(1 if x < 0 else 0)
        bits.extend((m >> i) & 1 for i in range(6, -1, -1))
        bits.extend([0] * (m >> 7))
        bits.append(1)
    while len(bits) % 8:
        bits.append(0)
    out = bytearray()
    for i in range(0, len(bits), 8):
        v = 0
        for b in bits[i:i + 8]:
            v = (v << 1) | b
        out.append(v)
    return bytes(out)


def flip(buf, bitpos):
    b = bytearray(buf)
    b[bitpos >> 3] ^= 0x80 >> (bitpos & 7)
    return bytes(b)


def verify(obj, msg, sig, pk):
    try:
        return bool(obj.verify(msg, bytes(sig), pk))
    except Exception:
        return False


def consensus_frame_ok(fmt, sig):
    """SIT witness-length rule applied before the backend call."""
    if fmt == PADDED:
        return len(sig) == PAD_LEN
    if len(sig) <= HDR:
        return False
    region = sig[HDR:]
    d = decode(region, len(region))
    return d is not None and d["used"] == len(region)


def consensus_verify(fmt, obj, msg, sig, pk):
    return consensus_frame_ok(fmt, sig) and verify(obj, msg, sig, pk)


def z3_lemmas():
    def mk(tag):
        return Int("s" + tag), Int("lo" + tag), Int("hi" + tag)

    def dom(t):
        s, lo, hi = t
        return And(Or(s == 0, s == 1), lo >= 0, lo <= 127, hi >= 0, hi <= 15, hi * 128 + lo <= 2047)

    def val(t):
        s, lo, hi = t
        return If(s == 1, -(hi * 128 + lo), hi * 128 + lo)

    def no_negzero(t):
        s, lo, hi = t
        return Not(And(s == 1, lo == 0, hi == 0))

    a, b = mk("a"), mk("b")
    differ = Or(a[0] != b[0], a[1] != b[1], a[2] != b[2])
    out = {}
    s = Solver()
    s.add(dom(a), dom(b), no_negzero(a), no_negzero(b), val(a) == val(b), differ)
    out["two_encodings_same_value_with_negzero_ban"] = str(s.check())
    s = Solver()
    s.add(dom(a), dom(b), val(a) == val(b), differ)
    out["two_encodings_same_value_without_ban_control"] = str(s.check())
    ok = out["two_encodings_same_value_with_negzero_ban"] == "unsat" and out["two_encodings_same_value_without_ban_control"] == "sat"
    return out, ok


def spec_scan():
    root = Path(__file__).resolve().parents[2]
    rows = {}
    for p in sorted(glob.glob(str(root / "specs" / "drafts" / "*0002*"))):
        try:
            t = Path(p).read_text(errors="ignore")
        except Exception:
            continue
        padded = len(re.findall(r"Falcon-padded-512", t))
        bare = len(re.findall(r"Falcon-512(?![0-9])", t))
        if padded or bare:
            rows[Path(p).name] = {"falcon_padded_512": padded, "falcon_512_bare": bare}
    return rows


def main():
    fails = []
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for m in (PADDED, COMP):
        if m not in enabled:
            print(json.dumps({"status": "FAIL", "fails": [m + " not enabled"]}))
            sys.exit(1)
    ver = {PADDED: oqs.Signature(PADDED), COMP: oqs.Signature(COMP)}

    mut_names = ["neg_zero", "trailing_bit", "pad_first_nonzero", "pad_last_nonzero",
                 "padded_truncated", "comp_append_zero", "comp_zero_pad_to_666",
                 "header_xor_0x10", "header_plus_1", "random_bitflip"]
    res = {}
    for fmt in (PADDED, COMP):
        other = COMP if fmt == PADDED else PADDED
        st = {"signatures": 0, "base_verified": 0, "base_consensus_verified": 0,
              "reencode_identical": 0, "padded_len_not_666": 0,
              "headers": {}, "sig_len_min_max": [10 ** 9, 0], "comp_len_min_max": [10 ** 9, 0],
              "mut_tried": {k: 0 for k in mut_names},
              "mut_accepted_raw_liboqs": {k: 0 for k in mut_names},
              "mut_accepted_consensus": {k: 0 for k in mut_names},
              "decoder_accepted_negzero": 0,
              "cross_format_tried": 0, "cross_format_accepted": 0, "cross_witness_delta_bytes": []}
        for k in range(N_KEYS):
            signer = oqs.Signature(fmt)
            pk = signer.generate_keypair()
            for j in range(N_MSG):
                msg = hashlib.sha256(b"FN-F1|%s|%d|%d" % (fmt.encode(), k, j)).digest()
                sig = bytes(signer.sign(msg))
                st["signatures"] += 1
                st["headers"][hex(sig[0])] = st["headers"].get(hex(sig[0]), 0) + 1
                st["sig_len_min_max"] = [min(st["sig_len_min_max"][0], len(sig)), max(st["sig_len_min_max"][1], len(sig))]
                if fmt == PADDED and len(sig) != PAD_LEN:
                    st["padded_len_not_666"] += 1
                if verify(ver[fmt], msg, sig, pk):
                    st["base_verified"] += 1
                if consensus_verify(fmt, ver[fmt], msg, sig, pk):
                    st["base_consensus_verified"] += 1
                region = sig[HDR:]
                d = decode(region, len(region))
                if d is None:
                    fails.append("%s k%d j%d independent decoder rejected stock signature" % (fmt, k, j))
                    continue
                used = d["used"]
                st["comp_len_min_max"] = [min(st["comp_len_min_max"][0], used), max(st["comp_len_min_max"][1], used)]
                if fmt == COMP and used != len(region):
                    fails.append("%s k%d j%d compressed signature not fully consumed" % (fmt, k, j))
                if fmt == PADDED and any(region[used:]):
                    fails.append("%s k%d j%d stock padding nonzero" % (fmt, k, j))
                if encode(d["coeffs"]) == region[:used]:
                    st["reencode_identical"] += 1

                muts = []
                for sp in d["zero_sign"][:2]:
                    mreg = flip(region, sp)
                    if decode(mreg, len(mreg)) is not None:
                        st["decoder_accepted_negzero"] += 1
                    muts.append(("neg_zero", sig[:HDR] + mreg))
                if d["bits"] % 8:
                    muts.append(("trailing_bit", flip(sig, (HDR + used) * 8 - 1)))
                if fmt == PADDED:
                    if HDR + used < PAD_LEN:
                        b = bytearray(sig); b[HDR + used] = 0x01; muts.append(("pad_first_nonzero", bytes(b)))
                        b = bytearray(sig); b[PAD_LEN - 1] = 0x80; muts.append(("pad_last_nonzero", bytes(b)))
                        muts.append(("padded_truncated", sig[:HDR + used]))
                else:
                    muts.append(("comp_append_zero", sig + b"\x00"))
                    if len(sig) < PAD_LEN:
                        muts.append(("comp_zero_pad_to_666", sig + b"\x00" * (PAD_LEN - len(sig))))
                b = bytearray(sig); b[0] ^= 0x10; muts.append(("header_xor_0x10", bytes(b)))
                b = bytearray(sig); b[0] = (b[0] + 1) & 0xFF; muts.append(("header_plus_1", bytes(b)))
                for i in range(FLIPS):
                    h = int.from_bytes(hashlib.sha256(sig + bytes([i])).digest()[:8], "big")
                    muts.append(("random_bitflip", flip(sig, h % (len(sig) * 8))))
                for name, ms in muts:
                    st["mut_tried"][name] += 1
                    raw_ok = verify(ver[fmt], msg, ms, pk)
                    if raw_ok:
                        st["mut_accepted_raw_liboqs"][name] += 1
                    if raw_ok and consensus_frame_ok(fmt, ms):
                        st["mut_accepted_consensus"][name] += 1

                if fmt == PADDED:
                    conv = sig[:HDR + used]
                else:
                    conv = sig + b"\x00" * (PAD_LEN - len(sig)) if len(sig) <= PAD_LEN else None
                if conv is not None:
                    st["cross_format_tried"] += 1
                    if verify(ver[other], msg, conv, pk):
                        st["cross_format_accepted"] += 1
                        st["cross_witness_delta_bytes"].append(len(conv) - len(sig))
        deltas = st.pop("cross_witness_delta_bytes")
        st["cross_witness_delta_min_max"] = [min(deltas), max(deltas)] if deltas else None
        st["mutations_total"] = sum(st["mut_tried"].values())
        st["mutations_accepted_raw_liboqs_total"] = sum(st["mut_accepted_raw_liboqs"].values())
        st["mutations_accepted_consensus_total"] = sum(st["mut_accepted_consensus"].values())
        raw_kinds = {k for k, v in st["mut_accepted_raw_liboqs"].items() if v}
        st["raw_liboqs_length_malleable"] = bool(raw_kinds & LENGTH_CLASS[fmt])
        res[fmt] = st
        if st["base_verified"] != st["signatures"]:
            fails.append("%s base verify %d/%d" % (fmt, st["base_verified"], st["signatures"]))
        if st["base_consensus_verified"] != st["signatures"]:
            fails.append("%s consensus verify of stock sigs %d/%d" % (fmt, st["base_consensus_verified"], st["signatures"]))
        if st["padded_len_not_666"]:
            fails.append("%s %d stock signatures not %d bytes" % (fmt, st["padded_len_not_666"], PAD_LEN))
        if st["reencode_identical"] != st["signatures"]:
            fails.append("%s re-encode identical %d/%d" % (fmt, st["reencode_identical"], st["signatures"]))
        if st["mutations_accepted_consensus_total"]:
            fails.append("%s consensus verifier accepted mutations %s" % (
                fmt, {k: v for k, v in st["mut_accepted_consensus"].items() if v}))
        bad_raw = raw_kinds - LENGTH_CLASS[fmt]
        if bad_raw:
            fails.append("%s raw liboqs accepted non-length mutations %s" % (
                fmt, {k: st["mut_accepted_raw_liboqs"][k] for k in sorted(bad_raw)}))
        if st["decoder_accepted_negzero"]:
            fails.append("%s independent decoder accepted -0" % fmt)
        if st["mut_tried"]["neg_zero"] == 0:
            fails.append("%s no zero coefficient found to test -0" % fmt)

    z3o, z3ok = z3_lemmas()
    if not z3ok:
        fails.append("z3 lemma mismatch %s" % z3o)

    cross_total = sum(res[f]["cross_format_accepted"] for f in res)
    p, c = res[PADDED], res[COMP]
    out = {
        "audit": "FN-F1 Falcon witness re-encoding malleability",
        "liboqs": oqs.oqs_version() if hasattr(oqs, "oqs_version") else "unknown",
        "results": res,
        "z3": z3o,
        "z3_version": get_version_string(),
        "spec_scan_nongating": spec_scan(),
        "finding": ("Raw liboqs verify() is length-malleable: Falcon-padded-512 accepted %d/%d truncated "
                    "(compressed-length) witnesses and Falcon-512 accepted %d/%d witnesses zero-padded to "
                    "666 bytes. %d cross-mechanism conversions verified. So the same authorization exists "
                    "as two witness strings of different lengths, and a relayer can switch between them "
                    "without the key. With the SIT exact-length rule, the consensus verifier accepted %d "
                    "of %d mutations. Within one fixed length, each valid signature has exactly one "
                    "accepted byte string in this corpus."
                    % (p["mut_accepted_raw_liboqs"]["padded_truncated"], p["mut_tried"]["padded_truncated"],
                       c["mut_accepted_raw_liboqs"]["comp_zero_pad_to_666"], c["mut_tried"]["comp_zero_pad_to_666"],
                       cross_total,
                       p["mutations_accepted_consensus_total"] + c["mutations_accepted_consensus_total"],
                       p["mutations_total"] + c["mutations_total"])),
        "demand": ("SIT-BIP-0002 must keep a consensus check that the Falcon witness (alg 0x02, "
                   "Falcon-padded-512) is exactly 666 bytes, with the header as signed and zero padding, "
                   "before the backend call. liboqs does not enforce the length. Falcon-512 variable-length "
                   "signatures must fail under the same key type. Otherwise a relayer can change the "
                   "witness and its wtxid without the owner's key."),
        "scope": ("liboqs reference verifiers on x86-64; one-bit and structural mutations only. "
                  "Strong unforgeability against arbitrary (r, s2) is assumed, not tested."),
        "fails": fails,
        "status": "PASS" if not fails else "FAIL",
        "runtime_s": round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    line = ("FN-F1 | padded: %d sigs, re-encode %d, %d mutations, raw-liboqs accepted %d, consensus accepted %d, "
            "cross %d/%d (delta %s) | compressed: %d sigs, re-encode %d, %d mutations, raw-liboqs accepted %d, "
            "consensus accepted %d, cross %d/%d (delta %s) | z3 %s/%s | %.1f s"
            % (p["signatures"], p["reencode_identical"], p["mutations_total"],
               p["mutations_accepted_raw_liboqs_total"], p["mutations_accepted_consensus_total"],
               p["cross_format_accepted"], p["cross_format_tried"], p["cross_witness_delta_min_max"],
               c["signatures"], c["reencode_identical"], c["mutations_total"],
               c["mutations_accepted_raw_liboqs_total"], c["mutations_accepted_consensus_total"],
               c["cross_format_accepted"], c["cross_format_tried"], c["cross_witness_delta_min_max"],
               z3o["two_encodings_same_value_with_negzero_ban"], z3o["two_encodings_same_value_without_ban_control"],
               time.time() - T0))
    print(("PASS: " if not fails else "FAIL: ") + line)
    sys.exit(0 if not fails else 1)


if __name__ == "__main__":
    main()
