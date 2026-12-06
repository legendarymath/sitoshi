#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.F2: low-B Falcon-512 HashToPoint rule.

Rule: a SIT-BIP-0002 Falcon-512 check fails unless HashToPoint(nonce||m)
yields all 512 coefficients within the first 8 SHAKE256 output blocks
(1,088 bytes). 7 blocks give only 476 two-byte samples, so every valid
check uses exactly 8 blocks and signer nonce grinding (Red-Team H1/H2)
changes verifier work by 0 blocks, independent of Keccak speed.
Signers redraw the nonce (precedent: Core low-R ECDSA grinding).

Checks: exact block distribution vs H1, stock liboqs distribution,
low-B signer acceptance, strict-subset (soft-fork) property, challenge
uniformity mod q conditional on B, and Z3 lemmas. 0 new WU; C_FALCON
stays 1,468 WU (R6.5.F1). Exit 0 iff all checks pass.
'''
import hashlib, json, random, statistics, sys, time
from fractions import Fraction
import mpmath as mp
from z3 import Int, Real, RealVal, Solver
from scipy.stats import chisquare, chi2_contingency
import oqs

T0 = time.time()
Q = 12289
KQ = 5 * Q
N = 512
RATE = 136
SPB = RATE // 2
B_CAP = 8
ALG = 'Falcon-padded-512'
SIG_LEN = 666
HDR = 0x39
NB = 40
H1_P8 = 0.4074638798296493
C_FROZEN = 1468
LIMIT_TENTHS = 27672
H2_LOG = {'t_v_ns': 34386.2, 't_blk_ref_ns': 1719.0, 'delta_vt_pct': 7.03601, 'reprice_wu': 1547}
SEED = 20261206


def log(m):
    print('[fn-dsa-f2 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def h2p(nonce, msg, max_blocks):
    out = hashlib.shake_256(nonce + msg).digest(RATE * max_blocks)
    c = []
    for i in range(0, len(out), 2):
        t = (out[i] << 8) | out[i + 1]
        if t < KQ:
            c.append(t % Q)
            if len(c) == N:
                return (i + 2 + RATE - 1) // RATE, c
    return None, None


def exact():
    mp.mp.dps = 80
    p = mp.mpf(KQ) / 65536

    def p_le(b):
        n = SPB * b
        if n < N:
            return mp.mpf(0)
        return mp.fsum(mp.binomial(n, k) * p ** k * (1 - p) ** (n - k) for k in range(N, n + 1))

    cdf = {b: p_le(b) for b in range(7, 14)}
    e = mp.mpf(8) + mp.fsum(1 - cdf[b] for b in range(8, 14))
    return {
        'p_le7': float(cdf[7]),
        'p8': float(cdf[8]),
        'p9': float(cdf[9] - cdf[8]),
        'log2_p_ge9': float(mp.log(1 - cdf[8], 2)),
        'log2_p_ge10': float(mp.log(1 - cdf[9], 2)),
        'e_blocks_fips': float(e),
        'e_draws_low_b': float(1 / cdf[8]),
    }


def main():
    ex = exact()
    log('exact ' + json.dumps(ex))
    rng = random.Random(SEED)
    signer = oqs.Signature(ALG)
    pk = signer.generate_keypair()
    ver = oqs.Signature(ALG)

    def lib_ok(m, s):
        return bool(ver.verify(m, s, pk))

    def capped_ok(m, s):
        if len(s) != SIG_LEN or s[0] != HDR:
            return False
        b, _ = h2p(bytes(s[1:1 + NB]), m, B_CAP)
        return b == B_CAP and lib_ok(m, s)

    # 1. stock liboqs signatures
    n_stock = 256
    stock, stock_blocks, t_sign = [], {}, []
    for _ in range(n_stock):
        m = rng.randbytes(32)
        t = time.perf_counter()
        s = signer.sign(m)
        t_sign.append(time.perf_counter() - t)
        b, _ = h2p(bytes(s[1:1 + NB]), m, 11)
        stock_blocks[b] = stock_blocks.get(b, 0) + 1
        stock.append((m, s, b))
    p8 = ex['p8']
    k8 = stock_blocks.get(8, 0)
    z8 = (k8 - n_stock * p8) / (n_stock * p8 * (1 - p8)) ** 0.5
    lib_all = all(lib_ok(m, s) for m, s, _ in stock)
    cap_acc = [capped_ok(m, s) for m, s, _ in stock]
    cap_match_b8 = all(a == (b == 8) for a, (_, _, b) in zip(cap_acc, stock))
    rule_pass = [h2p(bytes(s[1:1 + NB]), m, B_CAP)[0] == B_CAP for m, s, _ in stock]
    rule_subset = all(lib_ok(m, s) for (m, s, _), r in zip(stock, rule_pass) if r)
    n_rej_b9_lib_ok = sum(1 for a, (m, s, b) in zip(cap_acc, stock) if (not a) and b == 9 and lib_ok(m, s))
    log('stock blocks %s z8 %.2f lib_all %s cap_match_b8 %s rejected-by-rule-but-FIPS-valid %d' % (stock_blocks, z8, lib_all, cap_match_b8, n_rej_b9_lib_ok))

    # 2. low-B signer (stock API: retry full signing)
    n_low = 48
    attempts, low = [], []
    t0 = time.perf_counter()
    for _ in range(n_low):
        m = rng.randbytes(32)
        a = 0
        while True:
            a += 1
            if a > 64:
                print('FAIL: low-B signer exceeded 64 attempts')
                sys.exit(1)
            s = signer.sign(m)
            b, _ = h2p(bytes(s[1:1 + NB]), m, 11)
            if b == B_CAP:
                break
        attempts.append(a)
        low.append((m, s))
    t_low_ms = (time.perf_counter() - t0) / n_low * 1e3
    low_ok = all(capped_ok(m, s) for m, s in low)
    low_lib = all(lib_ok(m, s) for m, s in low)
    mean_att = statistics.fmean(attempts)
    log('low-B signer: %d sigs mean draws %.3f (exact %.3f) %.3f ms/sig all accepted %s' % (n_low, mean_att, ex['e_draws_low_b'], t_low_ms, low_ok and low_lib))

    # 3. pre-sign nonce draw cost (hash only)
    mh = rng.randbytes(32)
    nonces = [rng.randbytes(NB) for _ in range(5000)]
    t = time.perf_counter()
    for nn in nonces:
        hashlib.shake_256(nn + mh).digest(RATE * B_CAP)
    t_hash_us = (time.perf_counter() - t) / len(nonces) * 1e6

    # 4. challenge uniformity mod q conditional on B
    sizes = [0] * 64
    for v in range(Q):
        sizes[v * 64 // Q] += 1
    obs = {8: [0] * 64, 9: [0] * 64}
    cnt = {8: 0, 9: 0}
    other_b = 0
    cap_reads_ok = True
    hashes = 0
    TARGET = 2000
    um = rng.randbytes(32)
    while min(cnt.values()) < TARGET:
        nonce = rng.randbytes(NB)
        hashes += 1
        b, c = h2p(nonce, um, 11)
        bc, _ = h2p(nonce, um, B_CAP)
        if (bc is not None) != (b == 8):
            cap_reads_ok = False
        if b not in obs:
            other_b += 1
            continue
        if cnt[b] < TARGET:
            cnt[b] += 1
            o = obs[b]
            for v in c:
                o[v * 64 // Q] += 1

    def gof(o):
        tot = sum(o)
        fe = [tot * sz / Q for sz in sizes]
        return float(chisquare(o, fe).pvalue)

    p_gof8 = gof(obs[8])
    p_gof9 = gof(obs[9])
    p_two = float(chi2_contingency([obs[8], obs[9]])[1])
    log('uniformity: %d hashes, p_gof B8 %.4g B9 %.4g two-sample %.4g cap_reads_ok %s' % (hashes, p_gof8, p_gof9, p_two, cap_reads_ok))

    # 5. Z3 lemmas
    z = {}

    def chk(name, cons):
        s = Solver()
        s.add(*cons)
        z[name] = str(s.check())

    B = Int('B')
    Bh = Int('Bh')
    chk('Z1_valid_B_not_8_under_cap', [B >= 1, SPB * B >= N, B <= B_CAP, B != 8])
    chk('Z2_valid_B_not_8_fips', [B >= 1, SPB * B >= N, B <= 10, B != 8])
    chk('Z3_attacker_exceeds_honest_under_cap', [B >= 1, Bh >= 1, SPB * B >= N, SPB * Bh >= N, B <= B_CAP, Bh <= B_CAP, B > Bh])
    d = Real('d')
    chk('Z4_breach_at_1468_delta0', [d == 0, (4000000 // C_FROZEN) * 10 * (1 + d) > LIMIT_TENTHS])
    chk('Z5_breach_at_1446_delta0', [d == 0, (4000000 // 1446) * 10 * (1 + d) > LIMIT_TENTHS])
    chk('Z6_breach_at_1445_delta0', [d == 0, (4000000 // 1445) * 10 * (1 + d) > LIMIT_TENTHS])
    ef = Fraction(ex['e_blocks_fips']).limit_denominator(10 ** 9)
    E = RealVal('%d/%d' % (ef.numerator, ef.denominator))
    g = RealVal(10) - E
    tr = Real('tr')
    tb = Real('tb')
    chk('Z7_fips_delta_reaches_ceiling', [tr > 0, tb > 0, g * tb >= (g / E) * (tr + E * tb)])
    z_exp = {
        'Z1_valid_B_not_8_under_cap': 'unsat',
        'Z2_valid_B_not_8_fips': 'sat',
        'Z3_attacker_exceeds_honest_under_cap': 'unsat',
        'Z4_breach_at_1468_delta0': 'unsat',
        'Z5_breach_at_1446_delta0': 'unsat',
        'Z6_breach_at_1445_delta0': 'sat',
        'Z7_fips_delta_reaches_ceiling': 'unsat',
    }
    log('z3 ' + json.dumps(z))

    # 6. informational: self-consistent delta from H2's published log
    eb = ex['e_blocks_fips']
    tv = H2_LOG['t_v_ns']
    tref = H2_LOG['t_blk_ref_ns']
    sc = {}
    for tlib in (0.0, 271.0, 1719.0):
        trest = tv - eb * tlib
        den = trest + eb * tref
        sc['t_lib_%d_ns' % int(tlib)] = {
            'fips_b10_pct': round(100 * (10 - eb) * tref / den, 4),
            'fips_b9_pct': round(100 * (9 - eb) * tref / den, 4),
            'rule_b8_pct': 0.0,
        }
    slack1468_pct = 100 * (2767.2 / (4000000 // C_FROZEN) - 1)

    checks = {
        'C1_exact_matches_h1': abs(ex['p8'] - H1_P8) < 1e-12 and ex['p_le7'] == 0.0,
        'C2_stock_blocks_8_or_9_z_ok': set(stock_blocks) <= {8, 9} and abs(z8) < 4 and lib_all,
        'C3_low_b_signer_all_8_accepted': low_ok and low_lib and 1.5 <= mean_att <= 4.0,
        'C4_rule_is_strict_subset': rule_subset and cap_match_b8 and n_rej_b9_lib_ok > 0,
        'C5_challenge_uniform_given_B': p_gof8 > 1e-4 and p_gof9 > 1e-4 and p_two > 1e-4 and cap_reads_ok,
        'C6_z3_as_expected': z == z_exp,
    }
    fails = [k for k, v in checks.items() if not v]
    verdict = 'R65F2_LOW_B_RULE_READY_FOR_REDTEAM_SIGNOFF' if not fails else 'R65F2_HELD'
    out = {
        'spec': 'SIT-BIP-0002 R6.5.F2 low-B Falcon-512 HashToPoint rule',
        'consensus_bytes': 0,
        'c_falcon_wu': C_FROZEN,
        'exact': ex,
        'stock': {'n': n_stock, 'blocks': stock_blocks, 'z8': round(z8, 3), 'rejected_by_rule_fips_valid': n_rej_b9_lib_ok,
                  'sign_ms_mean': round(statistics.fmean(t_sign) * 1e3, 4)},
        'low_b_signer': {'n': n_low, 'mean_draws': round(mean_att, 4), 'max_draws': max(attempts), 'ms_per_sig': round(t_low_ms, 4)},
        'pre_sign_nonce_hash_us': round(t_hash_us, 3),
        'uniformity': {'hashes': hashes, 'per_group': TARGET, 'other_b': other_b, 'p_gof_b8': p_gof8, 'p_gof_b9': p_gof9, 'p_two_sample': p_two},
        'h2_log_recomputed_informational': sc,
        'fips_ceiling_any_keccak_b10_pct': round(100 * (10 - eb) / eb, 4),
        'slack1468_pct': round(slack1468_pct, 4),
        'z3': z,
        'z3_expected': z_exp,
        'rule_text': {
            'R6.5.F2-1': 'A Falcon-512 check fails unless HashToPoint(nonce||m) yields 512 coefficients within the first 8 SHAKE256 blocks (1,088 bytes); verifiers squeeze at most 1,088 bytes.',
            'R6.5.F2-2': 'Every valid check uses exactly 8 blocks (7 blocks give 476 samples); nonce grinding changes verifier work by 0 blocks.',
            'R6.5.F2-3': 'Signers redraw the nonce until the rule holds (E = 1/P8 draws); the count depends only on nonce and message, so draws may precede signing. Precedent: Core low-R grinding.',
            'R6.5.F2-4': 'C_FALCON stays 1,468 WU (R6.5.F1); its slack now covers timing drift only. Applies to the FE-1 (0xc4) embedded check if Red-Team accepts; C_FE unchanged.',
        },
        'scope': [
            'consensus verify CPU only',
            'wallets must self-verify: stock signers fail the rule with probability 1 - P8',
            'per-op soft-float signer timing remains wallet guidance',
        ],
        'checks': checks,
        'fails': fails,
        'verdict': verdict,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    print('%s: FN-DSA-R6.5.F2 | %s | P8 %.6f E[draws] %.3f (meas %.3f) | stock %s rule-rejected FIPS-valid %d | p_gof %.3g/%.3g two %.3g | z3 ok %s | failed %s | %.2f s' % (
        'PASS' if not fails else 'FAIL', verdict, ex['p8'], ex['e_draws_low_b'], mean_att, stock_blocks, n_rej_b9_lib_ok,
        p_gof8, p_gof9, p_two, checks['C6_z3_as_expected'], fails, time.time() - T0))
    sys.exit(0 if not fails else 1)


if __name__ == '__main__':
    main()
