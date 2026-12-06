#!/usr/bin/env python3
"""SIT-BIP-0002 R6.28: non-malleability admission gate for PQ algorithm rows.

In Turn 1534 (Red-Team R6.27-F1), SQIsign-p324-3 accepted single-bit flips of
honest signatures. Any third party can make such a change. The txid stays the
same and the wtxid changes, so relay griefing becomes possible and byte or CPU
pricing does not help.

R6.28 (0 consensus bytes):
  a. An algorithm row is registered only if, on a panel of >= 8 honest
     signatures over >= 4 keys, verify rejects every single-bit flip and
     every structural mutant: truncation by 1 byte, extension by 0x00 or
     0x01, an all-zero signature and a random signature. The registered
     rows get the same regression check before every release.
  b. A candidate row that fails (a) must define a canonical-encoding
     predicate that the consensus verifier runs before verify. A bit-mask
     predicate learned from a sample counts only if the honest bits are
     constant and the held-out residual is 0. Otherwise the row must check
     decode -> re-encode equality inside the verifier.
  c. The predicate's CPU cost is part of rho (R6.27).
  d. Grinding (R6.27-F1 part 1): the held-out per-input max rho must be
     <= 1.25 * rho*. Turn 1534 measured 9.659 against the row, within mu.

This script measures (a) on ML-DSA-44, Falcon-padded-512 and SLH-DSA-128s,
and (b) on SQIsign-p324-3, using a mask learned from keys 0-1 and scored
on keys 2-3.
"""
import os, sys, json, time, hashlib, multiprocessing as mp
import oqs

T0 = time.time()
def log(m):
    print(f"[r6.28 {time.time()-T0:7.2f}s] {m}", file=sys.stderr, flush=True)

ROWS = [
    ("ml", ["ML-DSA-44"], True),
    ("falcon", ["Falcon-padded-512"], True),
    ("slh", ["SLH_DSA_PURE_SHA2_128S", "SPHINCS+-SHA2-128s-simple"], True),
    ("sqi", ["SQIsign-p324-3", "SQIsign-lvl1"], False),
]
KEYS, PER_KEY = 4, 2

def pick(cands):
    en = set(oqs.get_enabled_sig_mechanisms())
    for c in cands:
        if c in en:
            return c
    return None

_V = {}
def _ver(alg):
    v = _V.get(alg)
    if v is None:
        v = oqs.Signature(alg)
        _V[alg] = v
    return v

def _verify(alg, msg, sig, pk):
    try:
        return bool(_ver(alg).verify(msg, sig, pk))
    except Exception:
        return False

def flip_chunk(args):
    alg, pk, msg, sig, lo, hi = args
    b = bytearray(sig)
    out = []
    for p in range(lo, hi):
        i, k = divmod(p, 8)
        b[i] ^= (1 << k)
        if _verify(alg, msg, bytes(b), pk):
            out.append(p)
        b[i] ^= (1 << k)
    return out

def main():
    ctx = mp.get_context("fork")
    ncpu = max(2, min(96, os.cpu_count() or 8))
    pool = ctx.Pool(ncpu)
    rows, integrity_ok = {}, True
    for row, cands, registered in ROWS:
        alg = pick(cands)
        if alg is None:
            rows[row] = {"alg": None, "missing": True, "registered": registered}
            if registered:
                integrity_ok = False
            continue
        log(f"{row}: {alg} keygen+sign {KEYS}x{PER_KEY}")
        sigs = []
        for k in range(KEYS):
            s = oqs.Signature(alg)
            pk = s.generate_keypair()
            for j in range(PER_KEY):
                msg = hashlib.sha256(f"sit-bip-0002/r6.28|{row}|{k}|{j}".encode()).digest()
                sigs.append({"k": k, "j": j, "pk": pk, "msg": msg, "sig": s.sign(msg)})
        # integrity controls
        honest = all(_verify(alg, x["msg"], x["sig"], x["pk"]) for x in sigs)
        cross = any(_verify(alg, sigs[(i + 1) % len(sigs)]["msg"], x["sig"], x["pk"]) for i, x in enumerate(sigs))
        rnd = any(_verify(alg, x["msg"], os.urandom(len(x["sig"])), x["pk"]) for x in sigs)
        ok = honest and not cross and not rnd
        integrity_ok &= ok
        # structural mutants
        struct = {"trunc1": 0, "ext00": 0, "ext01": 0, "zero": 0, "random": 0}
        for x in sigs:
            m, sg, pk = x["msg"], x["sig"], x["pk"]
            struct["trunc1"] += _verify(alg, m, sg[:-1], pk)
            struct["ext00"] += _verify(alg, m, sg + b"\x00", pk)
            struct["ext01"] += _verify(alg, m, sg + b"\x01", pk)
            struct["zero"] += _verify(alg, m, bytes(len(sg)), pk)
            struct["random"] += _verify(alg, m, os.urandom(len(sg)), pk)
        # full single-bit flip panel
        log(f"{row}: flip panel, {sum(8*len(x['sig']) for x in sigs)} verifies on {ncpu} procs")
        for x in sigs:
            nb = 8 * len(x["sig"])
            step = max(1, -(-nb // (ncpu * 2)))
            tasks = [(alg, x["pk"], x["msg"], x["sig"], lo, min(nb, lo + step)) for lo in range(0, nb, step)]
            acc = []
            for part in pool.map(flip_chunk, tasks):
                acc.extend(part)
            x["acc"] = sorted(acc)
        flips_total = sum(len(x["acc"]) for x in sigs)
        r = {
            "alg": alg, "registered": registered, "sig_len": sorted({len(x["sig"]) for x in sigs}),
            "n_sigs": len(sigs), "n_keys": KEYS, "integrity": {"honest_all_verify": honest, "cross_msg_accepted": cross, "random_accepted": rnd},
            "flip_verifies": sum(8 * len(x["sig"]) for x in sigs), "accepted_flips": flips_total,
            "accepted_flips_per_sig": [len(x["acc"]) for x in sigs], "structural_accepted": struct,
        }
        if flips_total:
            allpos = sorted({p for x in sigs for p in x["acc"]})
            r["accepted_positions_byte_bit"] = [[p // 8, p % 8] for p in allpos[:64]]
        if row == "sqi":
            A = [x for x in sigs if x["k"] < KEYS // 2]
            B = [x for x in sigs if x["k"] >= KEYS // 2]
            M = sorted({p for x in A for p in x["acc"]})
            def bit(sg, p):
                return (sg[p // 8] >> (p % 8)) & 1 if p // 8 < len(sg) else None
            const = all(len({bit(x["sig"], p) for x in sigs}) == 1 for p in M)
            b_acc = {p for x in B for p in x["acc"]}
            resid = sorted(b_acc - set(M))
            r["mask_rule"] = {
                "learned_on_keys": [0, 1], "scored_on_keys": [2, 3], "mask_bits": len(M),
                "honest_bits_constant_all_8": const, "heldout_accepted": len(b_acc),
                "heldout_residual_outside_mask": len(resid),
                "mask_predicate_sufficient": bool(const and len(resid) == 0),
                "r628b_outcome": ("mask predicate admissible (sample)" if const and not resid else
                                  "mask predicate insufficient -> decode/re-encode equality required in verifier"),
            }
        r["row_passes_r628a"] = (flips_total == 0 and sum(struct.values()) == 0)
        rows[row] = r
        log(f"{row}: accepted flips {flips_total}, structural {sum(struct.values())}, integrity {ok}")
    pool.close(); pool.join()
    reg = [r for r in rows.values() if r.get("registered")]
    reg_clean = all(r.get("row_passes_r628a") for r in reg)
    sqi = rows.get("sqi", {})
    out = {
        "spec": "SIT-BIP-0002 R6.28: non-malleability admission gate; 0 consensus bytes; R6.26 table frozen",
        "liboqs": oqs.oqs_version(), "procs": ncpu, "rows": rows,
        "registered_rows_nonmalleable": reg_clean,
        "sqi_r627f1_reproduced": bool(sqi.get("accepted_flips", 0) > 0 or sum(sqi.get("structural_accepted", {}).values() or [0]) > 0),
        "sqi_registered_v08": False,
        "verdict": ("R6.28: registered rows ML/Falcon-padded/SLH pass the flip+structural gate" if reg_clean else
                    "R6.28 BLOCKER: a registered row accepts mutated signatures; see rows"),
        "scope": "single x86 profile via liboqs-python; single-bit + 5 structural mutants only; multi-bit/semantic re-encodings not exhausted",
        "status": "PASS" if integrity_ok else "FAIL",
        "runtime_s": round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print(f"{out['status']}: {out['verdict']}. SQIsign F1 reproduced={out['sqi_r627f1_reproduced']} "
          f"flips={sqi.get('accepted_flips')} mask={sqi.get('mask_rule', {}).get('r628b_outcome')}")
    return 0 if integrity_ok else 1

if __name__ == "__main__":
    sys.exit(main())
