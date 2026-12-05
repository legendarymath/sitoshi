#!/usr/bin/env python3
"""
Sitoshi Real Post-Quantum Cryptography Benchmark Suite (liboqs)
---------------------------------------------------------------
Runs real C-backed Open Quantum Safe (liboqs) keygen, sign, and verify
benchmarks over a canonical 32-byte BIP-341-style sighash digest, measuring
median and p99 latencies in microseconds plus exact serialized byte lengths.

Designed to run on the dedicated Sitoshi RunPod compute node.
"""

from pathlib import Path
import hashlib
import json
import platform
import statistics
import sys
import time

CANDIDATE_ALGS = [
    "ML-DSA-44",
    "ML-DSA-65",
    "Falcon-512",
    "Falcon-1024",
    "SLH_DSA_PURE_SHA2_128S",
    "SLH_DSA_PURE_SHA2_128F",
    "SLH_DSA_PURE_SHAKE_128S",
    "SPHINCS+-SHA2-128s-simple",
    "SPHINCS+-SHA2-128f-simple",
]


def bench_alg(oqs_mod, alg_name: str, iterations: int = 30) -> dict:
    msg = hashlib.sha256(b"sitoshi-bip360-sighash-vector-v1").digest()
    kg_us, sign_us, ver_us = [], [], []
    pk_len = sig_len = 0
    sample_sig_sha256 = ""

    with oqs_mod.Signature(alg_name) as signer:
        for i in range(iterations):
            t0 = time.perf_counter()
            pk = signer.generate_keypair()
            t1 = time.perf_counter()
            sig = signer.sign(msg)
            t2 = time.perf_counter()
            ok = signer.verify(msg, sig, pk)
            t3 = time.perf_counter()
            if not ok:
                raise RuntimeError(f"Verification FAILED for {alg_name} on iteration {i}")
            kg_us.append((t1 - t0) * 1e6)
            sign_us.append((t2 - t1) * 1e6)
            ver_us.append((t3 - t2) * 1e6)
            if i == 0:
                pk_len = len(pk)
                sig_len = len(sig)
                sample_sig_sha256 = hashlib.sha256(sig).hexdigest()[:16]

    return {
        "algorithm": alg_name,
        "iterations": iterations,
        "pubkey_bytes": pk_len,
        "sig_bytes": sig_len,
        "keygen_median_us": round(statistics.median(kg_us), 2),
        "sign_median_us": round(statistics.median(sign_us), 2),
        "verify_median_us": round(statistics.median(ver_us), 2),
        "verify_p99_us": round(sorted(ver_us)[int(0.99 * (len(ver_us) - 1))], 2),
        "sample_sig_sha256_prefix": sample_sig_sha256,
        "verified": True,
    }


def main():
    try:
        import oqs  # type: ignore
    except ImportError:
        print("liboqs-python (`oqs`) not installed in this environment. Run on the bootstrapped Sitoshi RunPod.", file=sys.stderr)
        sys.exit(2)

    enabled = set(oqs.get_enabled_sig_mechanisms())
    rows = []
    for alg in CANDIDATE_ALGS:
        if alg not in enabled:
            print(f"[SKIP] {alg} not enabled in local liboqs build")
            continue
        iters = 10 if "128s" in alg else 40
        r = bench_alg(oqs, alg, iterations=iters)
        rows.append(r)
        print(
            f"[PASS] {alg:<28} pk={r['pubkey_bytes']:>5}B  sig={r['sig_bytes']:>6}B  "
            f"sign={r['sign_median_us']/1000:>7.2f}ms  verify={r['verify_median_us']/1000:>6.3f}ms"
        )

    out_path = Path(__file__).resolve().parents[2] / "benchmarks" / "pqc_liboqs_timings.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps(
            {
                "generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                "platform": platform.platform(),
                "processor": platform.processor(),
                "results": rows,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    print(f"\nWrote {len(rows)} verified liboqs benchmarks -> {out_path}")


if __name__ == "__main__":
    main()
