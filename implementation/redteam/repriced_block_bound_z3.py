#!/usr/bin/env python3
"""Red-Team check: worst-case PQ verification load per block under two pricing rules.

Model (block level, attacker-favourable):
  - block weight <= 4,000,000 WU
  - each input costs >= 41 non-witness bytes (164 WU) plus its witness bytes (1 WU each)
  - each input must carry at least one PQ key+signature pair in its witness
  - per-input sigop budget = witness bytes + 50 (BIP-342 style), summed over inputs
  - opcode bytes are ignored, which gives the attacker extra room, so results are upper bounds

Pricing rules compared:
  inherited : each PQ check charges 50 units (Schnorr price)
  repriced  : each PQ check charges len(pk) + len(sig)

Z3 Optimize maximizes the number of PQ verifications in one block. The honest
baseline is one key+sig per input with ~40 B of framing. The check passes if
repriced worst-case verification time is within 1.2x of the honest block for every scheme.
"""
import json
import statistics
import time

from z3 import Int, Optimize, sat

MAX_WEIGHT = 4_000_000
MIN_INPUT_NONWITNESS_WU = 41 * 4
BIP342_BONUS = 50
INHERITED_CHARGE = 50
HONEST_FRAMING_B = 40
REPRICED_MAX_AMPLIFICATION = 1.2

# (liboqs name, pk bytes, sig bytes, verify ms) from Turn 1 / benchmarks/pqc_liboqs_timings.json
SCHEMES = {
    "ML-DSA-44": ("ML-DSA-44", 1312, 2420, 0.018),
    "Falcon-512": ("Falcon-512", 897, 654, 0.042),
    "SLH-DSA-SHA2-128s": ("SLH_DSA_PURE_SHA2_128S", 32, 7856, 0.439),
}


def measure(alg, runs=200):
    """Return (pk_len, sig_len, median verify ms, source). Falls back to Turn-1 values."""
    try:
        import oqs
    except Exception:
        return None
    with oqs.Signature(alg) as signer:
        pk = signer.generate_keypair()
        msg = b"\x11" * 32
        sig = signer.sign(msg)
        with oqs.Signature(alg) as verifier:
            samples = []
            for _ in range(runs):
                t0 = time.perf_counter()
                ok = verifier.verify(msg, sig, pk)
                samples.append((time.perf_counter() - t0) * 1000.0)
                assert ok, f"{alg}: verification failed"
            assert not verifier.verify(b"\x22" * 32, sig, pk), f"{alg}: wrong message accepted"
    return len(pk), len(sig), statistics.median(samples)


def max_checks(charge_per_check, pair_bytes):
    o = Optimize()
    n, inputs, witness = Int("n"), Int("inputs"), Int("witness")
    o.add(inputs >= 1, n >= 0)
    o.add(witness >= inputs * pair_bytes)
    o.add(MIN_INPUT_NONWITNESS_WU * inputs + witness <= MAX_WEIGHT)
    o.add(n * charge_per_check <= witness + BIP342_BONUS * inputs)
    o.maximize(n)
    assert o.check() == sat
    m = o.model()
    return m[n].as_long(), m[inputs].as_long(), m[witness].as_long()


def main():
    rows = []
    for label, (alg, pk_len, sig_len, verify_ms) in SCHEMES.items():
        source = "turn1_recorded"
        measured = measure(alg)
        if measured is not None:
            pk_len, sig_len, verify_ms = measured
            source = "liboqs_measured"
        pair = pk_len + sig_len

        honest_inputs = MAX_WEIGHT // (MIN_INPUT_NONWITNESS_WU + pair + HONEST_FRAMING_B)
        honest_ms = honest_inputs * verify_ms

        inh_n, inh_i, inh_w = max_checks(INHERITED_CHARGE, pair)
        rep_n, rep_i, rep_w = max_checks(pair, pair)

        row = {
            "scheme": label,
            "source": source,
            "pk_B": pk_len,
            "sig_B": sig_len,
            "verify_ms": round(verify_ms, 4),
            "honest_block_verifies": honest_inputs,
            "honest_block_ms": round(honest_ms, 1),
            "inherited_max_verifies": inh_n,
            "inherited_block_ms": round(inh_n * verify_ms, 1),
            "inherited_amplification_x": round(inh_n / honest_inputs, 1),
            "repriced_max_verifies": rep_n,
            "repriced_inputs": rep_i,
            "repriced_block_ms": round(rep_n * verify_ms, 1),
            "repriced_amplification_x": round(rep_n / honest_inputs, 3),
        }
        assert row["repriced_amplification_x"] < REPRICED_MAX_AMPLIFICATION, row
        assert row["inherited_amplification_x"] > 10, row
        rows.append(row)

    print(json.dumps({
        "model": {
            "max_block_weight_WU": MAX_WEIGHT,
            "min_input_nonwitness_WU": MIN_INPUT_NONWITNESS_WU,
            "budget": "sum(witness_bytes + 50) over inputs",
            "scope": "Upper bound; opcode bytes ignored; single-thread verify time; no signature cache during block connect.",
        },
        "results": rows,
    }, indent=2))
    for r in rows:
        print(f"[PASS] {r['scheme']:<18} inherited={r['inherited_max_verifies']} verifies "
              f"({r['inherited_block_ms']} ms, {r['inherited_amplification_x']}x)  "
              f"repriced={r['repriced_max_verifies']} ({r['repriced_block_ms']} ms, "
              f"{r['repriced_amplification_x']}x)  honest={r['honest_block_ms']} ms")


if __name__ == "__main__":
    main()
