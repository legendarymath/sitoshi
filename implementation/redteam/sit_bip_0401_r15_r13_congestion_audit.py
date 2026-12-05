#!/usr/bin/env python3
"""SIT-BIP-0401 R13 red-team audit (Red-Team R15).

1. Counting-convention replay (root cause of the Turn 165/171 reverts):
   per-template fixed count, Poisson count and per-block Bernoulli count,
   each asserted against its own receipt.
2. R13 (Turn 167) rule: a block counts as a NON-inclusion only if it contains a
   publicly relayed standalone tx paying <= f_c and still omits the canary.
   Every other block (coinbase-only, or all txs > f_c) counts toward k'.
   This audit measures how honest empty blocks, mempool congestion above f_c,
   and griefers inflate k' and therefore the published depth Z(k').
3. Mitigation R13.f: set f_c far above the prior period's per-block minimum
   included feerate; canaries are paid only on inclusion.

Z(k') uses Turn 167's published table at s=5%, c=0, as a LOWER bound
(depth is nondecreasing in k'): Z(k') >= table[max tabulated k <= k'].
Canary vsize 141 vB is a scenario input taken from Turn 170's payment fixture.
Scope: binomial block counting, constant rates, no bitcoind patch.
"""
import hashlib
import json
import math

N_YEAR = 52560
H_OLD = 0.05
P6_5PCT = 3.409361309e-5  # Turn 160 per-attempt probability (10 significant figures)
RECEIPT_TEMPLATE_FIXED = 0.085702750916865    # Turns 134/150/160 fixed_count
RECEIPT_TURN156_POISSON = 0.08570135442298228  # Turn 156 reverted figure
RECEIPT_TURN171_BERN = 0.08570142424621936     # Turn 171 per-block Bernoulli output

N_WINDOW = 2016
Z_TABLE_S05 = {0: 7, 5: 8, 10: 9, 20: 9, 40: 11, 80: 13}  # Turn 167 z_by_k_prime_at_s05
CANARY_VBYTES = 141
BLOCK_VBYTES = 1_000_000


def rel(a, b):
    return abs(a - b) / abs(b)


def counting_replay():
    m = round(N_YEAR * H_OLD)
    assert m == 2628
    fixed = -math.expm1(m * math.log1p(-P6_5PCT))
    poisson = -math.expm1(-m * P6_5PCT)
    bern = -math.expm1(N_YEAR * math.log1p(-H_OLD * P6_5PCT))
    assert rel(fixed, RECEIPT_TEMPLATE_FIXED) < 1e-8, fixed
    assert rel(poisson, RECEIPT_TURN156_POISSON) < 1e-8, poisson
    assert rel(bern, RECEIPT_TURN171_BERN) < 1e-8, bern
    # the three conventions must be mutually distinguishable at this tolerance
    assert rel(fixed, poisson) > 1e-6 and rel(bern, poisson) > 1e-7
    return {
        "template_attempts_per_year": m,
        "per_template_fixed": fixed,
        "poisson_count": poisson,
        "per_block_bernoulli": bern,
        "turn156_is": "poisson_count",
        "turn171_bug": "Poisson figure was asserted against the per-block Bernoulli formula",
    }


def log_pmf(n, k, p):
    if p <= 0.0:
        return 0.0 if k == 0 else -math.inf
    if p >= 1.0:
        return 0.0 if k == n else -math.inf
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
            + k * math.log(p) + (n - k) * math.log1p(-p))


def dist(p, n=N_WINDOW):
    return [math.exp(log_pmf(n, k, p)) for k in range(n + 1)]


def z_lower(k):
    z = None
    for kk in sorted(Z_TABLE_S05):
        if kk <= k:
            z = Z_TABLE_S05[kk]
    return z


Z_BY_K = [z_lower(k) for k in range(N_WINDOW + 1)]


def summarize(p):
    d = dist(p)
    cdf, median = 0.0, None
    for k, x in enumerate(d):
        cdf += x
        if median is None and cdf >= 0.5:
            median = k

    def tail(z):
        return min(1.0, sum(x for k, x in enumerate(d) if Z_BY_K[k] >= z))

    return {
        "per_block_count_rate": round(p, 6),
        "median_k_prime": median,
        "median_Z_lower": Z_BY_K[median],
        "p_k_prime_zero": d[0],
        "p_Z_ge_9": round(tail(9), 6),
        "p_Z_ge_11": round(tail(11), 6),
        "p_Z_ge_13": round(tail(13), 6),
    }


def combined_rate(e=0.0, q=0.0, g=0.0, h=0.0):
    return 1.0 - (1 - e) * (1 - q) * (1 - g) * (1 - h)


def rate_threshold(z, target=0.5):
    for i in range(1, 801):
        p = i * 1e-4
        if summarize(p)["p_Z_ge_%d" % z] >= target:
            return round(p, 4)
    return None


def main():
    replay = counting_replay()

    honest_empty = {str(e): summarize(combined_rate(e=e)) for e in (0.001, 0.0025, 0.005, 0.01, 0.02)}
    congestion = {str(q): summarize(combined_rate(q=q)) for q in (0.01, 0.02, 0.04, 0.10, 0.25)}
    griefer = {str(g): summarize(combined_rate(g=g)) for g in (0.001, 0.005, 0.01, 0.02, 0.04)}
    realistic = summarize(combined_rate(e=0.005, q=0.02))
    mitigated = summarize(combined_rate(e=0.005, q=0.0))

    thresholds = {"Z_ge_9": rate_threshold(9), "Z_ge_11": rate_threshold(11), "Z_ge_13": rate_threshold(13)}

    # Upper bound on spam spend to make B blocks contain no tx <= f_c (no organic help, pays f_c+1).
    stall = {}
    for f_c in (1, 2, 5, 10, 50, 100):
        stall[str(f_c)] = {
            "btc_for_40_blocks_Z_ge_11": 40 * BLOCK_VBYTES * (f_c + 1) / 1e8,
            "btc_for_80_blocks_Z_ge_13": 80 * BLOCK_VBYTES * (f_c + 1) / 1e8,
            "sponsor_btc_for_80_canary_inclusions": 80 * CANARY_VBYTES * f_c / 1e8,
        }

    # --- self-tests ---
    assert honest_empty["0.005"]["p_k_prime_zero"] < 1e-4
    assert honest_empty["0.005"]["median_Z_lower"] >= 9
    assert griefer["0.001"]["median_Z_lower"] == 7  # R14 veto closed: depth, not veto
    assert 0.035 <= thresholds["Z_ge_13"] <= 0.045, thresholds
    seq = [congestion[str(q)]["p_Z_ge_13"] for q in (0.01, 0.02, 0.04, 0.10, 0.25)]
    assert all(a <= b + 1e-12 for a, b in zip(seq, seq[1:])), seq
    assert congestion["0.1"]["p_Z_ge_13"] > 0.99
    assert stall["1"]["btc_for_80_blocks_Z_ge_13"] == 1.6
    assert stall["100"]["btc_for_80_blocks_Z_ge_13"] > 80
    assert stall["100"]["sponsor_btc_for_80_canary_inclusions"] < 0.02
    assert realistic["median_Z_lower"] >= 11

    with open(__file__, "rb") as fh:
        src = hashlib.sha256(fh.read()).hexdigest()

    out = {
        "counting_replay": replay,
        "z_table_used_lower_bound": Z_TABLE_S05,
        "honest_empty_block_rate": honest_empty,
        "congested_block_rate_above_fc": congestion,
        "griefer_share": griefer,
        "realistic_e0.5pct_q2pct": realistic,
        "mitigated_R13f_e0.5pct_q0": mitigated,
        "count_rate_for_50pct_depth": thresholds,
        "stall_cost_by_fc_sat_per_vb": stall,
        "blockers": [
            "B1: fee-floor rule converts congestion above f_c into k'; set f_c >= 2x prior-period P99 per-block min included feerate (floor 50 sat/vB)",
            "B2: honest empty-block baseline makes k'=0 (Z=7) unreachable; publish Z at the measured empty-block rate",
            "B3: if R12.4 whole-period continuation is retained, use a single prespecified review (Turn 169) or Turn 164 allocated cutoffs",
        ],
        "closed": ["R14: fixed-depth k_max veto replaced by published Z(k') in R13"],
        "scope": "Binomial block counts, constant rates, Z table lower bound from Turn 167 (s=5%, c=0); canary vsize 141 vB scenario input; spam cost ignores organic demand (upper bound). No bitcoind patch.",
        "source_sha256": src,
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print("PASS R15: replay poisson/bern/template exact; Z>=13 at count rate %.4f; P(k'=0|e=0.5%%)=%.2e; stall 80 blocks f_c=1 -> %.1f BTC, f_c=100 -> %.1f BTC" % (
        thresholds["Z_ge_13"], honest_empty["0.005"]["p_k_prime_zero"],
        stall["1"]["btc_for_80_blocks_Z_ge_13"], stall["100"]["btc_for_80_blocks_Z_ge_13"]))


if __name__ == "__main__":
    main()
