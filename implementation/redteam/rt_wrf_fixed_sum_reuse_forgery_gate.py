#!/usr/bin/env python3
'''RT-WRF: SIT-BIP-0414 fixed-sum Winternitz signature-reuse forgery and
counter-malleability gate (Agent 04 Red-Team).

SIT-BIP-0414 makes the signer grind a counter until the digest's Winternitz
digits sum to a fixed target T. With a fixed sum no valid codeword dominates
another, so ONE signature cannot be advanced into a forgery. The counter is
not bound to the digest, however. If a wallet signs the same
SIGHASH_OTS-pinned digest twice with different counters (restored backup,
retried session, randomized counter start), it publishes two codewords a, a'.
Anyone may then forge any b with min(a_i, a'_i) <= b_i <= cap_i and
sum(b) = T by advancing chains, and any hash output landing in that set works.

 A. Exact big-integer count of that forgery set for w = 4, 8, 16, 256, 4096
    at the grind-2^16 target, over uniformly sampled honest codewords
    (k = 2 and k = 3 reused signatures), converted to classical bits
    256 - log2|F| and Grover bits (half of that).
 B. A 24-bit toy with real SHA-256 chains: forgeries built from two reused
    signatures must verify, the hit rate must match the exact count, one
    signature must admit zero strictly dominating hits, tampered forgeries
    must fail, a random-start counter on one digest must leak a second
    codeword, and the smallest-counter rule must give identical bytes.
 C. The counter-free fix: unrank the top b digest bits into the r-th
    fixed-sum codeword. Checked as a bijection exhaustively on two toys
    (including a short last chain) and by round trip at full size. It is
    deterministic by construction and needs no grind; b = 240 gives the same
    T as grind-2^16.
Scope: own reference encoding and chains (RT-WFS tweak layout), no Core
acceptance test, no consensus bytes, frozen v1.2 table unchanged. Exit 0 only
if every invariant passes; the verdict string is computed from the numbers.
'''
import hashlib
import json
import math
import random
import sys
import time
from statistics import median

T0 = time.time()
FAILS = []


def log(tag, msg):
    print('[rt-wrf %7.2fs] %s %s' % (time.time() - T0, tag, msg), flush=True)


def check(ok, what):
    if not ok:
        FAILS.append(what)
        log('FAIL', what)
    return bool(ok)


def caps_for(logw, bits):
    full, rem = divmod(bits, logw)
    caps = [(1 << logw) - 1] * full
    if rem:
        caps.append((1 << rem) - 1)
    return caps


def digits_of(x, logw, bits):
    full, rem = divmod(bits, logw)
    mask = (1 << logw) - 1
    out = [(x >> (bits - (i + 1) * logw)) & mask for i in range(full)]
    if rem:
        out.append(x & ((1 << rem) - 1))
    return out


def mul_interval(poly, hi, limit):
    # poly * (1 + x + ... + x^hi), truncated to degree <= limit
    n = len(poly)
    size = min(n - 1 + hi, limit) + 1
    pre = [0] * (n + 1)
    acc = 0
    for i in range(n):
        acc += poly[i]
        pre[i + 1] = acc
    out = [0] * size
    for s in range(size):
        a = s - hi
        if a < 0:
            a = 0
        b = s if s < n else n - 1
        if a <= b:
            out[s] = pre[b + 1] - pre[a]
    return out


def distribution(caps):
    poly = [1]
    lim = sum(caps)
    for c in caps:
        poly = mul_interval(poly, c, lim)
    return poly


def count_dominating(mins, caps, T):
    slack = T - sum(mins)
    if slack < 0:
        return 0
    poly = [1]
    for m, c in zip(mins, caps):
        poly = mul_interval(poly, c - m, slack)
    return poly[slack] if slack < len(poly) else 0


def suffix_table(caps, T):
    n = len(caps)
    suf = [None] * (n + 1)
    suf[n] = [1] + [0] * T
    for i in range(n - 1, -1, -1):
        nxt = suf[i + 1]
        c = caps[i]
        pre = [0] * (T + 2)
        acc = 0
        for s in range(T + 1):
            acc += nxt[s]
            pre[s + 1] = acc
        row = [0] * (T + 1)
        for s in range(T + 1):
            a = s - c
            if a < 0:
                a = 0
            row[s] = pre[s + 1] - pre[a]
        suf[i] = row
    return suf


def unrank(r, caps, suf, T):
    out = []
    rem = T
    for i, c in enumerate(caps):
        nxt = suf[i + 1]
        top = c if c < rem else rem
        chosen = None
        for d in range(top + 1):
            k = nxt[rem - d]
            if r < k:
                chosen = d
                break
            r -= k
        if chosen is None:
            raise ValueError('rank out of range')
        out.append(chosen)
        rem -= chosen
    if rem != 0 or r != 0:
        raise ValueError('unrank residue')
    return out


def rank(cw, caps, suf, T):
    r = 0
    rem = T
    for i, d in enumerate(cw):
        nxt = suf[i + 1]
        for e in range(d):
            r += nxt[rem - e]
        rem -= d
    return r


def pick_T(dist, b):
    need = 1 << b
    best = None
    for T in range(len(dist)):
        if dist[T] >= need:
            best = T
    return best


def valid_cw(cw, caps, T):
    return len(cw) == len(caps) and sum(cw) == T and all(0 <= d <= c for d, c in zip(cw, caps))


def sha_ns():
    buf = bytes(36)
    vals = []
    for _ in range(5):
        t = time.perf_counter_ns()
        for _ in range(20000):
            hashlib.sha256(buf).digest()
        vals.append((time.perf_counter_ns() - t) / 20000.0)
    return median(vals)


def part_a(rng, ns_sha):
    panel = [(2, 48), (3, 48), (4, 48), (8, 32), (12, 12)]
    rows = []
    for logw, trials in panel:
        w = 1 << logw
        caps = caps_for(logw, 256)
        n = len(caps)
        maxsum = sum(caps)
        dist = distribution(caps)
        check(sum(dist) == 1 << 256, 'A w=%d mass != 2^256' % w)
        t16 = pick_T(dist, 240)
        t224 = pick_T(dist, 224)
        if not check(t16 is not None and t224 is not None and t224 >= t16, 'A w=%d target pick' % w):
            continue
        size = dist[t16]
        suf = suffix_table(caps, t16)
        check(suf[0][t16] == size, 'A w=%d suffix total' % w)
        b2, b3 = [], []
        rt_ok = 0
        last = None
        for _ in range(trials):
            rs = [rng.randrange(size) for _ in range(3)]
            cws = [unrank(r, caps, suf, t16) for r in rs]
            for r, cw in zip(rs, cws):
                if valid_cw(cw, caps, t16) and rank(cw, caps, suf, t16) == r:
                    rt_ok += 1
            m2 = [min(a, b) for a, b in zip(cws[0], cws[1])]
            m3 = [min(t) for t in zip(*cws)]
            f2 = count_dominating(m2, caps, t16)
            f3 = count_dominating(m3, caps, t16)
            check(f3 >= f2 >= 1, 'A w=%d forgery-set monotonicity' % w)
            b2.append(256.0 - math.log2(f2))
            b3.append(256.0 - math.log2(f3))
            last = cws[0]
        check(rt_ok == 3 * trials, 'A w=%d unrank/rank round trip %d/%d' % (w, rt_ok, 3 * trials))
        f1 = count_dominating(last, caps, t16)
        check(f1 == 1, 'A w=%d single-signature dominating set = %d (must be 1)' % (w, f1))
        top240 = unrank((1 << 240) - 1, caps, suf, t16)
        check(valid_cw(top240, caps, t16), 'A w=%d b=240 top rank' % w)
        suf224 = suffix_table(caps, t224)
        check(suf224[0][t224] == dist[t224], 'A w=%d suffix224 total' % w)
        ok224 = 0
        for r in [(1 << 224) - 1, 0] + [rng.getrandbits(224) for _ in range(4)]:
            cw = unrank(r, caps, suf224, t224)
            if valid_cw(cw, caps, t224) and rank(cw, caps, suf224, t224) == r:
                ok224 += 1
        check(ok224 == 6, 'A w=%d b=224 round trip %d/6' % (w, ok224))
        row = {
            'w': w, 'digits': n, 'last_cap': caps[-1], 'max_sum': maxsum, 'trials': trials,
            'grind16_T': t16, 'grind16_verify_steps': maxsum - t16, 'grind16_sign_steps': t16,
            'grind16_expected_grinds_log2': round(256.0 - math.log2(size), 3),
            'b240_T_equals_grind16_T': pick_T(dist, 240) == t16,
            'b224_T': t224, 'b224_verify_steps': maxsum - t224,
            'b224_verify_steps_saved_vs_grind16': t224 - t16,
            'k2_classical_bits_median': round(median(b2), 2), 'k2_classical_bits_min': round(min(b2), 2),
            'k2_classical_bits_max': round(max(b2), 2), 'k2_grover_bits_median': round(median(b2) / 2, 2),
            'k3_classical_bits_median': round(median(b3), 2), 'k3_classical_bits_min': round(min(b3), 2),
            'k3_grover_bits_median': round(median(b3) / 2, 2),
            'unrank_table_bytes_b240': n * (t16 + 1) * 32, 'unrank_table_bytes_b224': n * (t224 + 1) * 32,
            'onthefly_bigint_adds_b240': n * n * (t16 + 1) // 2,
        }
        if logw in (3, 4):
            times = []
            for _ in range(200):
                r = rng.randrange(size)
                t = time.perf_counter_ns()
                unrank(r, caps, suf, t16)
                times.append((time.perf_counter_ns() - t) / 1000.0)
            row['unrank_us_python_median'] = round(median(times), 2)
            row['grind16_signer_ms_host_hashlib'] = round((2.0 ** (256.0 - math.log2(size))) * ns_sha / 1e6, 3)
        rows.append(row)
        log('A', 'w=%d T16=%d v=%d | T224=%d v=%d | k2 med %.1f min %.1f | k3 med %.1f' % (
            w, t16, maxsum - t16, t224, maxsum - t224, median(b2), min(b2), median(b3)))
    return rows


TOY_LOGW, TOY_BITS = 3, 24


def F(seed, i, j, x):
    return hashlib.sha256(seed + i.to_bytes(2, 'big') + j.to_bytes(2, 'big') + x).digest()


def chain(seed, i, x, start, steps):
    for j in range(start, start + steps):
        x = F(seed, i, j, x)
    return x


def toy_digest(msg, ctr):
    h = hashlib.sha256(b'RTWRF/toy' + msg + ctr.to_bytes(4, 'big')).digest()
    return int.from_bytes(h[:3], 'big')


def toy_encode(msg, T, start):
    ctr = start
    while True:
        d = digits_of(toy_digest(msg, ctr), TOY_LOGW, TOY_BITS)
        if sum(d) == T:
            return ctr, d
        ctr = (ctr + 1) & 0xFFFFFFFF


def keygen(seed, caps):
    sk = [hashlib.sha256(seed + b'sk' + i.to_bytes(2, 'big')).digest() for i in range(len(caps))]
    pk = [chain(seed, i, sk[i], 0, caps[i]) for i in range(len(caps))]
    return sk, pk


def sign(seed, sk, d):
    return [chain(seed, i, sk[i], 0, d[i]) for i in range(len(d))]


def verify(seed, pk, caps, d, sig):
    return all(chain(seed, i, sig[i], d[i], caps[i] - d[i]) == pk[i] for i in range(len(caps)))


def part_b(rng):
    caps = caps_for(TOY_LOGW, TOY_BITS)
    dist = distribution(caps)
    T = max(range(len(dist)), key=lambda s: dist[s])
    N = 1 << 16
    hits, expected = 0, 0.0
    forged_try = forged_ok = k1_strict = tamper_try = tamper_rej = 0
    trows = []
    for t in range(8):
        seed = hashlib.sha256(b'RTWRF/key' + bytes([t])).digest()
        sk, pk = keygen(seed, caps)
        m1 = rng.getrandbits(128).to_bytes(16, 'big')
        m2 = rng.getrandbits(128).to_bytes(16, 'big')
        _, a1 = toy_encode(m1, T, 0)
        _, a2 = toy_encode(m2, T, 0)
        s1 = sign(seed, sk, a1)
        s2 = sign(seed, sk, a2)
        check(verify(seed, pk, caps, a1, s1) and verify(seed, pk, caps, a2, s2), 'B honest verify')
        mins = [min(x, y) for x, y in zip(a1, a2)]
        f2 = count_dominating(mins, caps, T)
        exp_t = N * f2 / float(1 << TOY_BITS)
        h_t = 0
        for j in range(N):
            msg = b'forge' + bytes([t]) + j.to_bytes(4, 'big')
            d = digits_of(toy_digest(msg, 0), TOY_LOGW, TOY_BITS)
            if sum(d) != T:
                continue
            if d != a1 and all(x >= y for x, y in zip(d, a1)):
                k1_strict += 1
            if all(x >= y for x, y in zip(d, mins)):
                h_t += 1
                if forged_try < 32:
                    forged_try += 1
                    sig = []
                    for i in range(len(caps)):
                        if a1[i] == mins[i]:
                            src, st = s1[i], a1[i]
                        else:
                            src, st = s2[i], a2[i]
                        sig.append(chain(seed, i, src, st, d[i] - st))
                    if verify(seed, pk, caps, d, sig):
                        forged_ok += 1
                    if tamper_try < 8:
                        tamper_try += 1
                        bad = list(sig)
                        bad[0] = bytes([bad[0][0] ^ 1]) + bad[0][1:]
                        if not verify(seed, pk, caps, d, bad):
                            tamper_rej += 1
        hits += h_t
        expected += exp_t
        trows.append({'trial': t, 'forgery_set': f2, 'hits': h_t, 'expected': round(exp_t, 2)})
    tol = 6.0 * math.sqrt(expected) + 5.0
    check(abs(hits - expected) <= tol, 'B hits %d vs expected %.1f (tol %.1f)' % (hits, expected, tol))
    check(forged_try > 0 and forged_ok == forged_try, 'B forged %d/%d verified' % (forged_ok, forged_try))
    check(k1_strict == 0, 'B single-signature strictly dominating hits = %d' % k1_strict)
    check(tamper_try > 0 and tamper_rej == tamper_try, 'B tamper rejected %d/%d' % (tamper_rej, tamper_try))
    seed = hashlib.sha256(b'RTWRF/ctr').digest()
    sk, pk = keygen(seed, caps)
    det_same = distinct = 0
    leak_bits = []
    for _ in range(64):
        msg = rng.getrandbits(128).to_bytes(16, 'big')
        c0, a0 = toy_encode(msg, T, 0)
        c0b, a0b = toy_encode(msg, T, 0)
        if c0 == c0b and sign(seed, sk, a0) == sign(seed, sk, a0b):
            det_same += 1
        _, ar = toy_encode(msg, T, rng.getrandbits(32))
        if ar != a0:
            distinct += 1
            f = count_dominating([min(x, y) for x, y in zip(a0, ar)], caps, T)
            leak_bits.append(TOY_BITS - math.log2(f))
    check(det_same == 64, 'B smallest-counter determinism %d/64' % det_same)
    check(distinct >= 60, 'B random-start counter leaked second codeword only %d/64' % distinct)
    log('B', 'T=%d hits %d exp %.1f | forged %d/%d | k1 strict %d | det %d/64 | random-start distinct %d/64' % (
        T, hits, expected, forged_ok, forged_try, k1_strict, det_same, distinct))
    return {
        'toy_bits': TOY_BITS, 'w': 1 << TOY_LOGW, 'T': T, 'tries_per_trial': N, 'trials': trows,
        'hits': hits, 'expected_hits': round(expected, 2), 'forged_verified': forged_ok,
        'forged_attempted': forged_try, 'tamper_rejected': tamper_rej, 'tamper_attempted': tamper_try,
        'single_signature_strict_dominating_hits': k1_strict,
        'smallest_counter_identical_of_64': det_same, 'random_start_distinct_of_64': distinct,
        'random_start_leak_toy_bits_median': round(median(leak_bits), 2) if leak_bits else None,
    }


def part_c_toys():
    out = []
    for logw, bits in [(3, 18), (3, 20)]:
        caps = caps_for(logw, bits)
        dist = distribution(caps)
        T = max(range(len(dist)), key=lambda s: dist[s])
        suf = suffix_table(caps, T)
        size = suf[0][T]
        prev = None
        ok = True
        for r in range(size):
            cw = unrank(r, caps, suf, T)
            tcw = tuple(cw)
            if not valid_cw(cw, caps, T) or rank(cw, caps, suf, T) != r or (prev is not None and not prev < tcw):
                ok = False
                break
            prev = tcw
        check(ok and size == dist[T], 'C toy bits=%d bijection' % bits)
        out.append({'bits': bits, 'caps': caps, 'T': T, 'codewords': size, 'bijection_exhaustive': ok})
        log('C', 'toy bits=%d caps last=%d T=%d size=%d bijection %s' % (bits, caps[-1], T, size, ok))
    return out


def main():
    rng = random.Random(0x5157F2213)
    ns = sha_ns()
    log('N', 'hashlib sha256(36 B) %.1f ns' % ns)
    toys = part_c_toys()
    toy = part_b(rng)
    rows = part_a(rng, ns)
    below_q = [r['w'] for r in rows if r['k2_grover_bits_median'] < 112]
    below_c = [r['w'] for r in rows if r['k2_classical_bits_median'] < 128]
    if below_q:
        verdict = 'RTWRF_COUNTER_REUSE_FORGES_UNRANK_REQUIRED'
    else:
        verdict = 'RTWRF_REUSE_HOLDS_QUANTUM_FLOOR'
    rtwfs = {r['w']: r['grind16_T'] for r in rows}
    rep = {
        'rule': 'RT-WRF', 'verdict': verdict,
        'k2_below_112_grover_bits_w': below_q, 'k2_below_128_classical_bits_w': below_c,
        'rtwfs_crosscheck': {'w8_T_matches_377': rtwfs.get(8) == 377, 'w4096_T_matches_52662': rtwfs.get(4096) == 52662},
        'panel': rows, 'toy_forgery': toy, 'unrank_toys': toys, 'sha256_ns_host': round(ns, 1),
        'required_rule_pins': [
            'R1 chain caps from the bit profile; last chain cap = 2^rem - 1 (RT-WFS)',
            'R2 encoding = unrank(top b digest bits) over fixed-sum codewords, b pinned (240); no counter field',
            'R3 0414 keys spend only under SIT-BIP-0413 SIGHASH_OTS digest pin',
            'R4 if a counter is kept, wallets MUST use the smallest counter from 0; consensus cannot enforce it cheaply',
        ],
        'failures': FAILS, 'runtime_s': round(time.time() - T0, 2),
        'scope': 'Own reference encoding and RT-WFS-layout chains; exact counts assume uniform hash outputs. No Core acceptance test, 0 consensus bytes, frozen v1.2 table unchanged.',
    }
    print(json.dumps(rep, indent=1, sort_keys=True))
    if FAILS:
        print('FAIL: RT-WRF | %d checks failed' % len(FAILS))
        sys.exit(1)
    r8 = [r for r in rows if r['w'] == 8]
    r8s = ('w8 k2 %.1f bits' % r8[0]['k2_classical_bits_median']) if r8 else 'w8 n/a'
    print('PASS: RT-WRF | %s | %s | toy forged %d/%d | below-112q %s' % (
        verdict, r8s, toy['forged_verified'], toy['forged_attempted'], below_q))


if __name__ == '__main__':
    main()
