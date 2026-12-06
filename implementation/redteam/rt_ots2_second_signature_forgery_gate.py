#!/usr/bin/env python3
# Red-Team RT-OTS2: OP_CAT one-time authorizations after a second signature.
#
# Turn 2121 (Lamport, 256 one-bit positions) and Turns 2124/2138 (Winternitz radix 4/16/256,
# checksum = 8160 - sum(digest bytes), 2-byte big-endian) each authorize ONE digest.
# A wallet fee bump (RBF), a re-signed replacement or a restored stale backup signs a
# SECOND digest with the same key. This gate counts exactly how many 256-bit digests an
# attacker can then sign by hashing forward from revealed chain values. It also grinds a
# real radix-256 forgery and checks it with an independent W-OTS verifier.
#
# Model: digit v reveals H^v(sk); the verifier applies H^(w-1-v); a forger may raise any
# digit. The reversed orientation is symmetric for uniform digests. Each grinding try is
# one random-oracle query (for Turn 2121: a BIP340 binding signature under the public
# generator scalar plus SHA256; for a sighash: one nLockTime or output variation).
# 0 consensus bytes change.
import hashlib, json, math, os, sys, time, statistics, operator
from functools import lru_cache
from multiprocessing import Pool
import z3

T0 = time.time()
FAILS = []
NB = 32
MAXSUM = 255 * NB
CKB = 2
RADIX_BITS = (2, 4, 8)
CHUNK = 1 << 20
DEMO_MAX_BITS = 27
BUDGET_CAP = 1 << 28


def log(msg):
    print(f'[rt-ots2 {time.time() - T0:6.2f}s] {msg}', file=sys.stderr, flush=True)


def need(name, cond):
    if not cond:
        FAILS.append(name)
    return bool(cond)


def H(x):
    return hashlib.sha256(x).digest()


def digits(bs, b):
    q = 8 // b
    mask = (1 << b) - 1
    return [(byte >> (8 - b * (j + 1))) & mask for byte in bs for j in range(q)]


def ck_bytes(msg, maxsum):
    return (maxsum - sum(msg)).to_bytes(CKB, 'big')


def lg(n):
    L = n.bit_length()
    return L - 1 + math.log2(n / (1 << (L - 1)))


@lru_cache(maxsize=None)
def byte_poly(b, mins, B):
    p = 0
    for v in range(256):
        if all(x >= y for x, y in zip(digits([v], b), mins)):
            p |= 1 << (B * v)
    return p


def forge_count(args):
    # Exact number of digests whose every message and checksum digit is >= the revealed
    # minimum (Kronecker-packed polynomial over byte sums; exact integers).
    signed, b, nb = args
    maxsum = 255 * nb
    q = 8 // b
    sigs = list(dict.fromkeys(signed))
    if sigs:
        md = [digits(s, b) for s in sigs]
        cd = [digits(ck_bytes(s, maxsum), b) for s in sigs]
        mmin = [min(d[i] for d in md) for i in range(nb * q)]
        cmin = [min(d[i] for d in cd) for i in range(CKB * q)]
    else:
        mmin = [0] * (nb * q)
        cmin = [0] * (CKB * q)
    B = 8 * nb + 16
    poly = 1
    for i in range(nb):
        poly *= byte_poly(b, tuple(mmin[i * q:(i + 1) * q]), B)
    w = B // 8
    raw = poly.to_bytes(w * (maxsum + 1), 'little')
    total = 0
    for S in range(maxsum + 1):
        c = int.from_bytes(raw[S * w:(S + 1) * w], 'little')
        if c and all(x >= y for x, y in zip(digits((maxsum - S).to_bytes(CKB, 'big'), b), cmin)):
            total += c
    return total, len(sigs)


def brute_job(args):
    signed, b, nb = args
    maxsum = 255 * nb
    sigs = list(dict.fromkeys(signed))
    md = [digits(s, b) + digits(ck_bytes(s, maxsum), b) for s in sigs]
    mins = [min(d[i] for d in md) for i in range(len(md[0]))]
    total = 0
    for n in range(256 ** nb):
        m = n.to_bytes(nb, 'big')
        dd = digits(m, b) + digits(ck_bytes(m, maxsum), b)
        if all(x >= y for x, y in zip(dd, mins)):
            total += 1
    return total, len(sigs)


def bits_of(res):
    t, k = res
    f = t - k
    return (256 - lg(f)) if f > 0 else None


def grind(args):
    prefix, start, count, mmin, cmin = args
    ge = operator.ge
    for ctr in range(start, start + count):
        dg = H(prefix + ctr.to_bytes(8, 'big'))
        if all(map(ge, dg, mmin)):
            c = (MAXSUM - sum(dg)).to_bytes(2, 'big')
            if c[0] >= cmin[0] and c[1] >= cmin[1]:
                return ctr
    return None


# Concrete radix-256 W-OTS (34 chains: 32 digest bytes + 2 checksum bytes).
SK = [H(b'rt-ots2-sk' + bytes([i])) for i in range(NB + CKB)]


def chain(x, n):
    for _ in range(n):
        x = H(x)
    return x


PK = [chain(s, 255) for s in SK]


def wots_digits(dg):
    return list(dg) + list(ck_bytes(dg, MAXSUM))


def wots_sign(dg):
    return [chain(SK[i], v) for i, v in enumerate(wots_digits(dg))]


def wots_verify(dg, sig):
    return all(chain(sig[i], 255 - v) == PK[i] for i, v in enumerate(wots_digits(dg)))


def wots_forge(dg, revealed):
    out = []
    for i, v in enumerate(wots_digits(dg)):
        best = None
        for d, sg in revealed:
            vi = wots_digits(d)[i]
            if vi <= v and (best is None or vi > best[0]):
                best = (vi, sg[i])
        if best is None:
            return None
        out.append(chain(best[1], v - best[0]))
    return out


def zsum(xs):
    return xs[0] if len(xs) == 1 else z3.Sum(xs)


def z3_bytes(dig, b):
    q = 8 // b
    w = 1 << b
    return [zsum([dig[i * q + j] * (w ** (q - 1 - j)) for j in range(q)]) for i in range(len(dig) // q)]


def z3_ck_digits(s, name, csum, b):
    q = 8 // b
    w = 1 << b
    cd = [z3.Int(f'{name}{k}') for k in range(CKB * q)]
    for x in cd:
        s.add(x >= 0, x < w)
    s.add(csum == zsum([cd[k] * (w ** (CKB * q - 1 - k)) for k in range(CKB * q)]))
    return cd


def z3_single(b):
    # One signature: no digest other than the signed one is coverable (checksum lemma).
    q = 8 // b
    w = 1 << b
    s = z3.Solver()
    s.set('timeout', 60000)
    d = [z3.Int(f'd{i}') for i in range(NB * q)]
    e = [z3.Int(f'e{i}') for i in range(NB * q)]
    for x in d + e:
        s.add(x >= 0, x < w)
    cdd = z3_ck_digits(s, 'cd', MAXSUM - zsum(z3_bytes(d, b)), b)
    cde = z3_ck_digits(s, 'ce', MAXSUM - zsum(z3_bytes(e, b)), b)
    for x, y in zip(e + cde, d + cdd):
        s.add(x >= y)
    s.add(zsum([x - y for x, y in zip(e, d)]) >= 1)
    return str(s.check())


def z3_two(d1, d2):
    s = z3.Solver()
    s.set('timeout', 60000)
    e = [z3.Int(f'e{i}') for i in range(NB)]
    for x in e:
        s.add(x >= 0, x <= 255)
    cde = z3_ck_digits(s, 'ce', MAXSUM - zsum(e), 8)
    t1 = wots_digits(d1)
    t2 = wots_digits(d2)
    for x, a, c in zip(e + cde, t1, t2):
        s.add(z3.Or(x >= a, x >= c))
    s.add(z3.Or([x != a for x, a in zip(e, d1)]))
    s.add(z3.Or([x != a for x, a in zip(e, d2)]))
    r = str(s.check())
    cand = None
    if r == 'sat':
        m = s.model()
        cand = bytes(m.eval(x, model_completion=True).as_long() for x in e)
    return r, cand


def lamport_bits(sigs):
    ds = list(dict.fromkeys(sigs))
    ints = [int.from_bytes(x, 'big') for x in ds]
    differ = 0
    for x in ints[1:]:
        differ |= x ^ ints[0]
    d = bin(differ).count('1')
    forge = (1 << d) - len(ds)
    return d, ((256 - lg(forge)) if forge > 0 else None)


def summarize(xs):
    xs = [x for x in xs if x is not None]
    if not xs:
        return {'n': 0}
    return {'n': len(xs), 'min': round(min(xs), 3), 'median': round(statistics.median(xs), 3),
            'max': round(max(xs), 3), 'grover_median': round(statistics.median(xs) / 2, 3)}


def main():
    msgs = [H(b'rt-ots2-msg' + i.to_bytes(4, 'big')) for i in range(112)]
    pairs = [(msgs[2 * i], msgs[2 * i + 1]) for i in range(32)]
    triples = [(msgs[64 + 3 * i], msgs[65 + 3 * i], msgs[66 + 3 * i]) for i in range(16)]
    toy = [H(b'rt-ots2-toy' + i.to_bytes(4, 'big'))[:2] for i in range(24)]
    toy_sets = [(toy[2 * i], toy[2 * i + 1]) for i in range(6)]
    toy_sets += [(toy[12 + 3 * i], toy[13 + 3 * i], toy[14 + 3 * i]) for i in range(3)]
    toy_sets.append((toy[21],))
    ncpu = max(2, min(os.cpu_count() or 2, 64))
    out = {'gate': 'RT-OTS2', 'ncpu': ncpu,
           'model': 'Turn 2124 encoding: 32-byte digest, checksum 8160-sum(bytes) as 2-byte BE, radix 2^b digits; Turn 2121 Lamport: 256 one-bit positions'}
    demo = None
    with Pool(ncpu) as pool:
        base = pool.map(forge_count, [((), b, NB) for b in RADIX_BITS])
        need('C1_unsigned_total_is_2^256', all(t == (1 << 256) for t, _ in base))
        single = pool.map(forge_count, [((m,), b, NB) for b in RADIX_BITS for m in msgs[:4]])
        need('C2_single_signature_total_is_1', all(t == 1 and k == 1 for t, k in single))
        toy_jobs = [(s, b, 2) for b in RADIX_BITS for s in toy_sets]
        exact_toy = pool.map(forge_count, toy_jobs)
        brute_toy = pool.map(brute_job, toy_jobs)
        toy_mism = sum(1 for a, c in zip(exact_toy, brute_toy) if a != c)
        need('C3_exact_counter_matches_brute_force', toy_mism == 0)
        log(f'C1 {base[0][0] == (1 << 256)} C2 single totals {[t for t, _ in single]} C3 toy mismatches {toy_mism}/{len(toy_jobs)}')
        k2 = {b: [bits_of(r) for r in pool.map(forge_count, [(p, b, NB) for p in pairs])] for b in RADIX_BITS}
        k3 = {b: [bits_of(r) for r in pool.map(forge_count, [(t, b, NB) for t in triples])] for b in RADIX_BITS}
        same = forge_count(((pairs[0][0], pairs[0][0]), 8, NB))
        need('C7_same_digest_rebroadcast_forge_zero', same == (1, 1))
        for b in RADIX_BITS:
            log(f'radix {1 << b}: k=2 {summarize(k2[b])} | k=3 {summarize(k3[b])}')
        r256 = [(x, i) for i, x in enumerate(k2[8]) if x is not None]
        med = statistics.median([x for x, _ in r256])
        cands = [(abs(x - med), i, x) for x, i in r256 if x <= DEMO_MAX_BITS]
        if cands:
            _, idx, bits = min(cands)
            d1, d2 = pairs[idx]
            mmin = bytes(min(a, c) for a, c in zip(d1, d2))
            c1, c2 = ck_bytes(d1, MAXSUM), ck_bytes(d2, MAXSUM)
            cmin = bytes(min(a, c) for a, c in zip(c1, c2))
            budget = min(BUDGET_CAP, int(math.ceil(8 * 2 ** bits)))
            nch = (budget + CHUNK - 1) // CHUNK
            prefix = b'rt-ots2-grind' + idx.to_bytes(2, 'big')
            tasks = [(prefix, k * CHUNK, CHUNK, mmin, cmin) for k in range(nch)]
            hit = None
            tg = time.time()
            for r in pool.imap(grind, tasks):
                if r is not None:
                    hit = r
                    break
            demo = {'pair_index': idx, 'exact_bits': round(bits, 3), 'median_bits_all_pairs': round(med, 3),
                    'budget_tries': nch * CHUNK, 'grind_s': round(time.time() - tg, 2),
                    'found_counter': hit, 'tries_to_hit': (hit + 1) if hit is not None else None}
    out['C1_unsigned_total_ok'] = 'C1_unsigned_total_is_2^256' not in FAILS
    out['C2_single_sig_forge_zero'] = 'C2_single_signature_total_is_1' not in FAILS
    out['C3_toy_mismatches'] = toy_mism
    out['winternitz_bits_to_forge'] = {str(1 << b): {'k2': summarize(k2[b]), 'k3': summarize(k3[b]),
                                                      'k2_zero_forge_pairs': sum(1 for x in k2[b] if x is None)}
                                       for b in RADIX_BITS}
    lam2 = [lamport_bits(p) for p in pairs]
    lam3 = [lamport_bits(t) for t in triples]
    out['lamport_bits_to_forge'] = {'k2': summarize([x for _, x in lam2]), 'k3': summarize([x for _, x in lam3]),
                                    'k2_median_both_preimages_revealed': statistics.median([d for d, _ in lam2])}
    zs = {str(1 << b): z3_single(b) for b in RADIX_BITS}
    need('C4_z3_single_signature_unforgeable', all(v == 'unsat' for v in zs.values()))
    zp = pairs[demo['pair_index']] if demo else pairs[0]
    z2, cand = z3_two(*zp)
    cand_ok = False
    if cand is not None:
        mins = [min(a, c) for a, c in zip(wots_digits(zp[0]), wots_digits(zp[1]))]
        cand_ok = all(x >= y for x, y in zip(wots_digits(cand), mins)) and cand not in zp
    need('C5_z3_two_signature_third_digest_sat_and_checked', z2 == 'sat' and cand_ok)
    out['z3'] = {'single_signature_forgery': zs, 'two_signature_third_digest': z2, 'z3_candidate_checked': cand_ok,
                 'z3_version': z3.get_version_string()}
    if demo is not None:
        hit = demo['found_counter']
        ok = need('C6_grind_found_within_budget', hit is not None)
        if ok:
            d1, d2 = pairs[demo['pair_index']]
            prefix = b'rt-ots2-grind' + demo['pair_index'].to_bytes(2, 'big')
            dg = H(prefix + hit.to_bytes(8, 'big'))
            s1, s2 = wots_sign(d1), wots_sign(d2)
            honest = wots_verify(d1, s1) and wots_verify(d2, s2)
            fsig = wots_forge(dg, [(d1, s1), (d2, s2)])
            forged_ok = fsig is not None and wots_verify(dg, fsig)
            neg = fsig is not None and not wots_verify(H(dg), fsig)
            one_sig_blocked = wots_forge(dg, [(d1, s1)]) is None and wots_forge(dg, [(d2, s2)]) is None
            need('C6_honest_signatures_verify', honest)
            need('C6_forged_signature_verifies', forged_ok)
            need('C6_forged_digest_is_new', dg not in (d1, d2))
            need('C6_negative_control_rejects', neg)
            need('C6_one_signature_alone_cannot_forge', one_sig_blocked)
            demo.update({'forged_digest_hex': dg.hex(), 'forged_verifies': forged_ok, 'negative_control_rejected': neg,
                         'one_signature_alone_blocked': one_sig_blocked})
    out['radix256_demo'] = demo
    med256 = statistics.median([x for x in k2[8] if x is not None])
    med16 = statistics.median([x for x in k2[4] if x is not None])
    med4 = statistics.median([x for x in k2[2] if x is not None])
    lmed = statistics.median([x for _, x in lam2 if x is not None])
    breach = min(med256, med16, med4, lmed) < 128
    verdict = 'RTOTS2_SECOND_SIGNATURE_FORGERY' if breach else 'RTOTS2_NO_BREACH_AT_128'
    out['verdict'] = verdict
    out['findings'] = [
        f'RTOTS2-F1 blocking for any OP_CAT one-time destination: after 2 signed digests the median classical grind to forge is radix-256 {med256:.2f} b, radix-16 {med16:.2f} b, radix-4 {med4:.2f} b, Lamport {lmed:.2f} b (Grover about half).',
        'RTOTS2-F2 one signature is safe: Z3 unsat at radix 4/16/256 and the exact counter gives 1 coverable digest (the signed one).',
        'RTOTS2-D1 defense (0 consensus bytes): one digest per key for life. Fee bumps must leave the OTS-signed digest unchanged (ANYONECANPAY fee input or CPFP anchor, as in SIT-BIP-0413 R5). C7 confirms that rebroadcasting the same digest leaves 0 forgeable digests. Wallets must refuse to re-sign, and a stale backup must not hold a signing capability.',
        'Scope: each grind try is one random-oracle query; the real per-try cost adds a BIP340 binding signature (Turn 2121) or a sighash computation. This does not affect the adopted SIT-BIP-0002 table.']
    out['fails'] = FAILS
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1))
    tag = 'PASS' if not FAILS else 'FAIL'
    print(f'{tag}: RT-OTS2 | {verdict} | k2 median bits r256 {med256:.2f} r16 {med16:.2f} r4 {med4:.2f} lamport {lmed:.2f} | failed {FAILS}')
    sys.exit(1 if FAILS else 0)


if __name__ == '__main__':
    main()
