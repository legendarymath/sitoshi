#!/usr/bin/env python3
# SIT-BIP-0501 R2: witness-dependent AND count of the BIP-32 master HMAC-SHA512 and the
# proof-size floor it implies for linear-size (MPC-in-the-head / VOLE-in-the-head) backends.
#
# Builds the two seed-dependent SHA-512 compressions as a gate-level circuit (bit-serial
# ripple adders with one AND per carry bit, 64-AND Ch and Maj), checks 32 seeds against
# Python's hmac/hashlib, counts AND gates whose inputs touch secret data, and derives
# serialized-size floors. No proof is generated here; FRI sizes are left to measurement.
import hashlib, hmac, json, math, random, sys, time

M = (1 << 64) - 1
T1398_NEIGHBOR_VIEWS_B = 3020667
TARGET_B = 30000
LAMBDA = 128


def primes(n):
    out, k = [], 2
    while len(out) < n:
        if all(k % p for p in out if p * p <= k):
            out.append(k)
        k += 1
    return out


def icbrt(n):
    x = int(round(n ** (1.0 / 3)))
    for _ in range(8):
        x = (2 * x + n // (x * x)) // 3
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x


K = [icbrt(p << 192) & M for p in primes(80)]
IV = [math.isqrt(p << 128) & M for p in primes(8)]


class Ctx:
    def __init__(self):
        self.total = 0
        self.secret = 0

    def tick(self, n, sec):
        self.total += n
        if sec:
            self.secret += n


def rotr(x, n):
    return ((x >> n) | (x << (64 - n))) & M


def lin(f, w):
    return (f(w[0]), w[1])


S0 = lambda x: rotr(x, 28) ^ rotr(x, 34) ^ rotr(x, 39)
S1 = lambda x: rotr(x, 14) ^ rotr(x, 18) ^ rotr(x, 41)
s0 = lambda x: rotr(x, 1) ^ rotr(x, 8) ^ (x >> 7)
s1 = lambda x: rotr(x, 19) ^ rotr(x, 61) ^ (x >> 6)


def add(ctx, a, b):
    av, asec = a
    bv, bsec = b
    c = s = 0
    for i in range(64):
        ai = (av >> i) & 1
        bi = (bv >> i) & 1
        s |= (ai ^ bi ^ c) << i
        if i < 63:
            c ^= (ai ^ c) & (bi ^ c)  # carry = maj(a,b,c): one AND
    ctx.tick(63, asec or bsec)
    if s != (av + bv) & M:
        raise AssertionError('ripple adder mismatch')
    return (s, asec or bsec)


def addmany(ctx, terms):
    terms = sorted(terms, key=lambda w: w[1])  # public terms first
    acc = terms[0]
    for t in terms[1:]:
        acc = add(ctx, acc, t)
    return acc


def ch(ctx, e, f, g):
    sec = e[1] or f[1] or g[1]
    ctx.tick(64, sec)
    return ((e[0] & (f[0] ^ g[0])) ^ g[0], sec)


def maj(ctx, a, b, c):
    sec = a[1] or b[1] or c[1]
    ctx.tick(64, sec)
    return (((a[0] ^ b[0]) & (b[0] ^ c[0])) ^ b[0], sec)


def compress(ctx, H, blk):
    W = list(blk)
    for t in range(16, 80):
        W.append(addmany(ctx, [lin(s1, W[t - 2]), W[t - 7], lin(s0, W[t - 15]), W[t - 16]]))
    a, b, c, d, e, f, g, h = H
    for t in range(80):
        T1 = addmany(ctx, [h, lin(S1, e), ch(ctx, e, f, g), (K[t], False), W[t]])
        T2 = add(ctx, lin(S0, a), maj(ctx, a, b, c))
        h, g, f = g, f, e
        e = add(ctx, d, T1)
        d, c, b = c, b, a
        a = add(ctx, T1, T2)
    return [add(ctx, x, y) for x, y in zip(H, [a, b, c, d, e, f, g, h])]


def words(bs, mask):
    return [(int.from_bytes(bs[8 * i:8 * i + 8], 'big'), mask[i]) for i in range(16)]


KEY = b'Bitcoin seed'.ljust(128, b'\x00')
PAD = b'\x80' + b'\x00' * 47 + (1536).to_bytes(16, 'big')
MASK = [True] * 8 + [False] * 8


def master_hmac(ctx, seed):
    scratch = Ctx()
    ivw = [(v, False) for v in IV]
    cvi = compress(scratch, ivw, words(bytes(k ^ 0x36 for k in KEY), [False] * 16))
    cvo = compress(scratch, ivw, words(bytes(k ^ 0x5c for k in KEY), [False] * 16))
    assert scratch.secret == 0, 'key-pad compressions must be public'
    inner = compress(ctx, cvi, words(seed + PAD, MASK))
    ib = b''.join(v.to_bytes(8, 'big') for v, _ in inner)
    blk2 = [(v, inner[i][1]) if i < 8 else (v, False) for i, (v, _) in enumerate(words(ib + PAD, MASK))]
    out = compress(ctx, cvo, blk2)
    return b''.join(v.to_bytes(8, 'big') for v, _ in out)


def main():
    t0 = time.time()
    assert len(PAD) == 64
    consts_ok = IV[0] == 0x6a09e667f3bcc908 and K[0] == 0x428a2f98d728ae22 and K[79] == 0x6c44198c4a475817
    rng = random.Random(0x0501)
    counts, ok, neg_ok = None, 0, 0
    for _ in range(32):
        seed = bytes(rng.getrandbits(8) for _ in range(64))
        ctx = Ctx()
        out = master_hmac(ctx, seed)
        ref = hmac.new(b'Bitcoin seed', seed, hashlib.sha512).digest()
        ok += out == ref
        bad = bytes([seed[0] ^ 1]) + seed[1:]
        neg_ok += hmac.new(b'Bitcoin seed', bad, hashlib.sha512).digest() != out
        if counts is None:
            counts = (ctx.total, ctx.secret)
        elif counts != (ctx.total, ctx.secret):
            raise AssertionError('gate count depends on seed')
    A_total, A = counts
    expected_total = 2 * (80 * (7 * 63 + 2 * 64) + 64 * 3 * 63 + 8 * 63)
    zk_r = math.ceil(LAMBDA / math.log2(1.5))
    zkbpp_B = math.ceil(zk_r * A / 8)
    kkw_B = math.ceil(36 * 2 * A / 8)  # Picnic3-L1 shape: N=16, M=252, tau=36, 2 bits/AND/rep
    vole = [{'tau': t, 'field_bits_per_instance': math.ceil(LAMBDA / t), 'floor_B': math.ceil(t * A / 8)}
            for t in (1, 2, 3, 4, 8, 11, 16)]
    tau_max = (TARGET_B * 8) // A
    checks = {
        'sha512_constants': consts_ok,
        'hmac_32_of_32': ok == 32,
        'negative_control_32_of_32': neg_ok == 32,
        'circuit_total_ands': A_total == expected_total,
        'secret_le_total': 0 < A <= A_total,
        'tau_max_le_2': tau_max <= 2,
        'tau3_floor_over_target': math.ceil(3 * A / 8) > TARGET_B,
    }
    res = {
        'spec': 'SIT-BIP-0501 R2: linear-backend proof floor for the BIP-32 master HMAC-SHA512',
        'and_gates_total': A_total,
        'and_gates_secret': A,
        'and_gates_pruned_public': A_total - A,
        'witness_floor_B': math.ceil(A / 8),
        'zkbpp_reps': zk_r,
        'zkbpp_est_B': zkbpp_B,
        'zkbpp_over_T1398': round(zkbpp_B / T1398_NEIGHBOR_VIEWS_B, 4),
        'kkw_picnic3_shape_est_B': kkw_B,
        'voleith_floor': vole,
        'tau_max_for_30000_B': tau_max,
        'checks': checks,
        'scope': 'Floor applies to backends committing >= 1 bit per secret AND output per repetition, '
                 'for this adder-based Boolean circuit. Multi-operand adders or field-native encodings may '
                 'lower A; succinct FRI/STARK backends are not bounded by this floor and are unmeasured here.',
        'runtime_s': round(time.time() - t0, 3),
        'status': 'PASS' if all(checks.values()) else 'FAIL',
    }
    print(json.dumps(res, indent=1))
    if res['status'] != 'PASS':
        print('FAIL: ' + ', '.join(k for k, v in checks.items() if not v))
        sys.exit(1)
    print('PASS: HMAC 32/32; secret ANDs %d of %d; witness floor %d B; tau_max(30 KB)=%d; '
          'ZKB++ %d reps est %d B (%.3fx Turn 1398); VOLE tau=11 floor %d B.'
          % (A, A_total, math.ceil(A / 8), tau_max, zk_r, zkbpp_B, zkbpp_B / T1398_NEIGHBOR_VIEWS_B,
             math.ceil(11 * A / 8)))


if __name__ == '__main__':
    main()
