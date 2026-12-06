#!/usr/bin/env python3
'''SIT-BIP-0501 R9.6: forgery bound for the R9.5 hash-only SR-1H relation, compared with Red-Team F32
and with NIST depth-limited categories; correction to R9.5-4; disclosure rule for the derived K_par.

Rule text (replaces R9.5-4 and R9.5-5; R9.5-1..3 and R9.5-6 are unchanged):
 R9.6-1 Soundness statement. An accepting R9.5 statement with no honest witness yields 32-byte (c, x)
        with HMAC-SHA512(c, 0x00 || x || ser32(a))[32:64] = c_acct for some eligible account (a, c_acct).
        The forger also chooses I_L, so nothing else constrains the search.
 R9.6-2 Cost per guess. A forger fixes c and caches both HMAC pad midstates, so each guess costs
        2 SHA-512 compressions, not 4 as R9.5-4 stated. Generic cost: 2^(256 - log2 T) classical guesses
        and about 2^(128 - log2(T)/2) Grover iterations for T eligible targets that share one account
        index. This is the bound Red-Team accepted as the restated R8 security text in F32 (Turn 1694),
        with the same exponent and the same 2 compressions per guess.
 R9.6-3 Depth-limited category. With a floor of 20,480 nonlinear gates per guess (Ch and Maj only,
        adders ignored) and depth 1 per Grover iteration, both of which favour the attacker, the cost
        reaches at least NIST category 1 for every T <= 2^64 and every MAXDEPTH in [2^40, 2^96], and at
        least category 3 for T <= 2^36.
 R9.6-4 Quantum key knowledge. A forger who has used Shor to obtain k_par (from the derivable K_par)
        and k_acct (from K_acct) gains nothing, because c is an independent 256-bit HMAC key.
 R9.6-5 Disclosure. K_par = K_acct - I_L*G is the BIP-86 coin-type key m/86'/coin'. It is not an
        address key, and deriving any child from it, hardened or not, requires c_par, which stays
        secret. Two R9.5 proofs for different accounts of one wallet publish the same K_par and are
        therefore linkable. Wallets MUST display this before building a proof for a second account.
'''
import hashlib
import hmac
import json
import math
import sys
import time
from fractions import Fraction

import z3

T0 = time.time()
H = 0x80000000
T_BITS = 10
RUNS = 128
MULTI_T = 16
ROUNDS = 80
NONLINEAR_PER_ROUND = 128      # Ch: 64 AND; Maj = ((a^b)&(a^c))^a: 64 AND; adders ignored
F32_COMPRESSIONS_PER_GUESS = 2
CATEGORY = {1: 170, 3: 233, 5: 298}   # NIST PQC call: AES-128/192/256 key search ~ 2^x / MAXDEPTH gates
MAXDEPTHS = (40, 64, 96)
TARGETS = (0, 20, 27, 32, 36, 48, 64)
LOG2G_FLOOR = Fraction(14)
TWO_Q_FLOOR = Fraction(-7, 10)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def be32(v):
    return v.to_bytes(4, 'big')


def hmac512(key, msg):
    return hmac.digest(key, msg, 'sha512')


def msg_for(x, account):
    return b'\x00' + x + be32(account)


def top(d):
    return int.from_bytes(d[32:34], 'big') >> (16 - T_BITS)


def sha512_blocks(nbytes):
    return (nbytes + 1 + 16 + 127) // 128


def compression_count():
    fresh = sha512_blocks(128 + 37) + sha512_blocks(128 + 64)
    cached = (sha512_blocks(128 + 37) - 1) + (sha512_blocks(128 + 64) - 1)
    return fresh, cached


def cached_equivalence():
    ok = 0
    for i in range(32):
        c = hashlib.sha256(b'R9.6/cache/c/%d' % i).digest()
        base = hmac.new(c, digestmod='sha512')
        for j in range(4):
            m = msg_for(hashlib.sha256(b'R9.6/cache/x/%d/%d' % (i, j)).digest(), H + j)
            h = base.copy()
            h.update(m)
            ok += h.digest() == hmac512(c, m)
    return ok


def wallet(i):
    c_par = hashlib.sha256(b'R9.6/wallet/c/%d' % i).digest()
    k_par = hashlib.sha256(b'R9.6/wallet/k/%d' % i).digest()
    d = hmac512(c_par, msg_for(k_par, H))
    return {'c_par': c_par, 'k_par': k_par, 'il': d[:32], 'c_acct': d[32:], 'top': top(d)}


def relation_truncated(c, x, account, il, c_top):
    d = hmac512(c, msg_for(x, account))
    return d[:32] == il and top(d) == c_top


def forge_fixed_key(run, tops):
    c = hashlib.sha256(b'R9.6/forger/c/%d' % run).digest()
    base = hmac.new(c, digestmod='sha512')
    n = 0
    while True:
        n += 1
        x = be32(run) + n.to_bytes(28, 'big')
        h = base.copy()
        h.update(msg_for(x, H))
        d = h.digest()
        if top(d) in tops:
            return n, c, x, d


def forge_known_kpar(run, w):
    n = 0
    while True:
        n += 1
        c = be32(run) + n.to_bytes(28, 'big')
        if c == w['c_par']:
            continue
        if top(hmac512(c, msg_for(w['k_par'], H))) == w['top']:
            return n


def main():
    fresh, cached = compression_count()
    require((fresh, cached) == (4, 2), 'compression count')
    require(cached == F32_COMPRESSIONS_PER_GUESS, 'per-guess cost must match F32')
    eq = cached_equivalence()
    require(eq == 128, 'cached-midstate HMAC must equal full HMAC')

    expected = 2 ** T_BITS
    a_trials, forged_ok, honest_hits = [], 0, 0
    for r in range(RUNS):
        w = wallet(r)
        n, c, x, d = forge_fixed_key(r, {w['top']})
        a_trials.append(n)
        forged_ok += relation_truncated(c, x, H, d[:32], w['top'])
        honest_hits += (c == w['c_par'] and x == w['k_par'])
    require(forged_ok == RUNS and honest_hits == 0, 'forged statements must verify at truncated width')

    b_trials = [forge_known_kpar(r, wallet(r)) for r in range(RUNS)]

    c_trials, distinct = [], []
    for r in range(RUNS):
        ws = [wallet(10000 + r * MULTI_T + j) for j in range(MULTI_T)]
        tops = {w['top'] for w in ws}
        distinct.append(len(tops))
        c_trials.append(forge_fixed_key(100000 + r, tops)[0] * len(tops))

    ratio_a = sum(a_trials) / RUNS / expected
    ratio_b = sum(b_trials) / RUNS / expected
    ratio_c = sum(c_trials) / RUNS / expected
    for name, v in (('fixed-key', ratio_a), ('known k_par', ratio_b), ('multi-target', ratio_c)):
        require(0.7 <= v <= 1.4, f'{name} ratio {v:.3f} outside [0.7, 1.4]')

    log2g = math.log2(cached * ROUNDS * NONLINEAR_PER_ROUND)
    q = math.log2(math.pi / 4)
    require(LOG2G_FLOOR <= log2g and TWO_Q_FLOOR <= 2 * q, 'Z3 floors must understate the model')

    def cost(t, md):
        single_depth = q + (256 - t) / 2
        if single_depth <= md:
            return log2g + q + (256 - t) / 2
        return log2g + 2 * q + 256 - t - md

    table = []
    for t in TARGETS:
        for md in MAXDEPTHS:
            c = cost(t, md)
            table.append({'log2_targets': t, 'log2_maxdepth': md, 'log2_gates': round(c, 2),
                          'cat1_margin': round(c - (CATEGORY[1] - md), 2),
                          'cat3_margin': round(c - (CATEGORY[3] - md), 2),
                          'cat5_margin': round(c - (CATEGORY[5] - md), 2)})
    require(all(r['cat1_margin'] >= 0 for r in table), 'category 1 must hold for all T <= 2^64')
    cat3_max = {}
    for md in MAXDEPTHS:
        require(cost(0, md) >= CATEGORY[3] - md, 'category 3 at T = 1')
        t = 0
        while t < 128 and cost(t + 1, md) >= CATEGORY[3] - md:
            t += 1
        cat3_max[str(md)] = t
    require(min(cat3_max.values()) >= 36, 'category 3 must hold up to 2^36 targets')

    tv, mdv = z3.Reals('t md')

    def z3_check(tmax, cat):
        s = z3.Solver()
        lower = 14 + z3.Q(-7, 10) + 256 - tv - mdv
        s.add(tv >= 0, tv <= tmax, mdv >= 40, mdv <= 96, lower < cat - mdv)
        return s.check()

    z_cat1 = z3_check(64, CATEGORY[1])
    z_cat3 = z3_check(36, CATEGORY[3])
    z_ctl = z3_check(37, CATEGORY[3])
    require(z_cat1 == z3.unsat and z_cat3 == z3.unsat and z_ctl == z3.sat, 'Z3 category checks')

    f32_grover = {str(e): 128 - e / 2 for e in (0, 20, 24, 27)}
    require(f32_grover['27'] == 114.5, 'must reproduce F32 2^114.5 at T = 2^27')

    out = {
        'draft': 'SIT-BIP-0501 R9.6 forgery bound and K_par disclosure for R9.5',
        'compressions': {'fresh_key_per_hmac': fresh, 'fixed_key_per_guess': cached,
                         'F32_per_guess': F32_COMPRESSIONS_PER_GUESS, 'cached_equals_full': eq},
        'reduced_width_replay': {'t_bits': T_BITS, 'runs': RUNS, 'expected_guesses': expected,
                                 'fixed_key_ratio': round(ratio_a, 3), 'known_kpar_ratio': round(ratio_b, 3),
                                 'multi_target_T': MULTI_T, 'mean_distinct_targets': round(sum(distinct) / RUNS, 2),
                                 'multi_target_normalised_ratio': round(ratio_c, 3),
                                 'forged_statements_verified': forged_ok},
        'gate_floor': {'nonlinear_per_guess': cached * ROUNDS * NONLINEAR_PER_ROUND, 'log2': round(log2g, 3),
                       'depth_per_iteration': 1},
        'depth_limited_table': table,
        'cat3_max_log2_targets_by_maxdepth': cat3_max,
        'z3': {'cat1_T_le_2^64': str(z_cat1), 'cat3_T_le_2^36': str(z_cat3), 'control_cat3_T_2^37': str(z_ctl)},
        'F32_grover_log2_by_log2T': f32_grover,
        'findings': [
            'R9.5-4 corrected: a forger fixes the HMAC key, so a guess costs 2 SHA-512 compressions, not 4. The bound is then identical to F32: 2^(256-log2 T) classical guesses, 2^(128-log2(T)/2) Grover iterations (114.5 at T=2^27).',
            f'Reduced-width replay (t={T_BITS}): fixed-key {ratio_a:.3f}x, known-k_par {ratio_b:.3f}x, {MULTI_T}-target normalised {ratio_c:.3f}x of 2^t. Recovering k_par and k_acct by Shor gives no measurable speedup.',
            f'Depth-limited Grover with a {cached * ROUNDS * NONLINEAR_PER_ROUND}-gate floor reaches NIST category 1 for every T <= 2^64 at MAXDEPTH 2^40..2^96, and category 3 up to T = 2^{min(cat3_max.values())}. Z3: cat1 unsat, cat3 unsat at 2^36, control sat at 2^37.',
            'K_par is the coin-type key m/86h/coin h. It is not an address key, and every child derivation needs c_par. Its disclosure links accounts of one wallet but opens no path to funds.',
            'Still open: F36 needs a measured full native verifier at tau 14 or 15 under the R9.1 debit.'
        ],
        'scope': 'Generic-attack bound only; assumes HMAC-SHA512 behaves as a PRF with c as key. The gate floor is a deliberate undercount, not a circuit lower bound. The replay truncates c_acct to 10 bits. No proof system, verifier CPU or bitcoind is exercised.',
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print(f'PASS: R9.6 2 compressions/guess = F32; replay {ratio_a:.3f}/{ratio_b:.3f}/{ratio_c:.3f}; cat1 T<=2^64, cat3 T<=2^{min(cat3_max.values())}; z3 {z_cat1}/{z_cat3}/{z_ctl}')


if __name__ == '__main__':
    main()
