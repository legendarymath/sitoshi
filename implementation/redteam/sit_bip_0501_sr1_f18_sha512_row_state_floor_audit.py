#!/usr/bin/env python3
"""Red-Team SR1-F18: SHA-512 row-state floor for SR-1 (SIT-BIP-0501).

Claim
-----
SR-1 proves knowledge of a 64-byte BIP-32 seed through
HMAC-SHA512("Bitcoin seed", seed). In the inner seed compression the chaining
value CV = compress(IV, key ^ ipad) is public, the message words W0..W7 are the
seed, and W8..W15 are public padding.

1. Bijection. The working state after round 8 is an explicit bijection of
   (W0..W7), i.e. of the seed. We verify this with an exact inverse map
   state_8 -> W0..W7. The inverse round-trips 2,048 HMACs matched against
   hashlib, and forward(inverse(s)) == s for 512 uniformly random 512-bit
   states, so every 512-bit state is reachable.

2. Separator lemma (assumption A1, satisfied by every layout on the board).
   R7.10 constraints read only rows x and g*x. Row r therefore separates rows
   < r from rows > r: two accepting traces that agree on row r can be spliced,
   and the splice still satisfies every local constraint. For a sound
   round-by-round arithmetization, the row at the round-8 boundary must
   therefore decode to state_8. Because 2^512 states are reachable, that row
   takes >= 2^512 distinct secret values, which needs >= 17 BabyBear cells
   (p^16 < 2^512 <= p^17).

3. Opening floor. Each queried point opens every private column, so it
   reveals >= 512 bits in any field and any encoding. With O openings per
   column, trace-opening bytes are >= O*512/8 before Merkle paths, FRI layers,
   OOD values or mask-oracle openings.

The floor is far above 30 KiB under R7.10a (O = 968) and exceeds it under DEEP
with radix-4 cosets at 121 queries (O = 484). Opening the trace at a single
point per query (a committed DEEP oracle) or using at most 120 radix-4 queries
fits. Z3 certifies the budget arithmetic.
"""
import hashlib
import hmac
import json
import math
import random
import struct
import sys

import z3

M = (1 << 64) - 1
P = 2**31 - 2**27 + 1  # BabyBear
BUDGET = 30 * 1024
STATE_BITS = 512
QUERIES = 121


def first_primes(n):
    out, k = [], 2
    while len(out) < n:
        if all(k % q for q in out if q * q <= k):
            out.append(k)
        k += 1
    return out


def icbrt(n):
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x


PR = first_primes(80)
K = [icbrt(q << 192) & M for q in PR]
IV = [math.isqrt(q << 128) & M for q in PR[:8]]


def rotr(x, n):
    return ((x >> n) | (x << (64 - n))) & M


def S0(a):
    return rotr(a, 28) ^ rotr(a, 34) ^ rotr(a, 39)


def S1(e):
    return rotr(e, 14) ^ rotr(e, 18) ^ rotr(e, 41)


def s0(w):
    return rotr(w, 1) ^ rotr(w, 8) ^ (w >> 7)


def s1(w):
    return rotr(w, 19) ^ rotr(w, 61) ^ (w >> 6)


def ch(e, f, g):
    return (e & f) ^ ((~e & M) & g)


def T2(a, b, c):
    return (S0(a) + ((a & b) ^ (a & c) ^ (b & c))) & M


def schedule(block):
    W = list(struct.unpack('>16Q', block))
    for t in range(16, 80):
        W.append((s1(W[t - 2]) + W[t - 7] + s0(W[t - 15]) + W[t - 16]) & M)
    return W


def rounds(H, W, n, start=0):
    a, b, c, d, e, f, g, h = H
    for t in range(start, start + n):
        t1 = (h + S1(e) + ch(e, f, g) + K[t] + W[t]) & M
        t2 = T2(a, b, c)
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M, c, b, a, (t1 + t2) & M
    return [a, b, c, d, e, f, g, h]


def compress(H, block):
    s = rounds(H, schedule(block), 80)
    return [(x + y) & M for x, y in zip(H, s)]


def sha512(msg):
    ml = len(msg)
    msg = msg + b'\x80' + b'\0' * ((112 - (ml + 1) % 128) % 128) + (8 * ml).to_bytes(16, 'big')
    H = IV[:]
    for i in range(0, len(msg), 128):
        H = compress(H, msg[i:i + 128])
    return struct.pack('>8Q', *H)


def invert8(H, s):
    """Exact inverse: public CV H and state after round 8 -> W0..W7."""
    a, e = {}, {}
    a[0], a[-1], a[-2], a[-3], e[0], e[-1], e[-2], e[-3] = H
    a[8], a[7], a[6], a[5], e[8], e[7], e[6], e[5] = s
    for t in (7, 6, 5, 4):  # e_{t+1} = a_{t-3} + a_{t+1} - T2(a_t, a_{t-1}, a_{t-2})
        a[t - 3] = (e[t + 1] - a[t + 1] + T2(a[t], a[t - 1], a[t - 2])) & M
    for t in range(1, 5):
        e[t] = (a[t - 4] + a[t] - T2(a[t - 1], a[t - 2], a[t - 3])) & M
    for t in range(5, 9):
        assert e[t] == (a[t - 4] + a[t] - T2(a[t - 1], a[t - 2], a[t - 3])) & M
    W = []
    for t in range(8):
        t1 = (a[t + 1] - T2(a[t], a[t - 1], a[t - 2])) & M
        W.append((t1 - e[t - 3] - S1(e[t]) - ch(e[t], e[t - 1], e[t - 2]) - K[t]) & M)
    return W


def pad_block(m64):
    assert len(m64) == 64
    return m64 + b'\x80' + b'\0' * 47 + (1536).to_bytes(16, 'big')


def min_bytes(n_elems):
    return ((P ** n_elems - 1).bit_length() + 7) // 8


def main():
    rng = random.Random(0x5F18)
    # 0. SHA-512 implementation vs hashlib
    sha_checks = 0
    for m in [b'', b'abc'] + [rng.randbytes(rng.randrange(0, 400)) for _ in range(40)]:
        assert sha512(m) == hashlib.sha512(m).digest()
        sha_checks += 1

    key = b'Bitcoin seed'.ljust(128, b'\0')
    ipad = bytes(x ^ 0x36 for x in key)
    opad = bytes(x ^ 0x5C for x in key)
    cv_in, cv_out = compress(IV, ipad), compress(IV, opad)

    # 1a. seed -> state_8 -> seed on real HMACs
    n_seeds = 2048
    for _ in range(n_seeds):
        seed = rng.randbytes(64)
        blk = pad_block(seed)
        W = schedule(blk)
        st8 = rounds(cv_in, W, 8)
        inner = struct.pack('>8Q', *compress(cv_in, blk))
        assert inner == hashlib.sha512(ipad + seed).digest()
        outer = struct.pack('>8Q', *compress(cv_out, pad_block(inner)))
        assert outer == hmac.new(b'Bitcoin seed', seed, hashlib.sha512).digest()
        Wr = invert8(cv_in, st8)
        assert Wr == W[:8] and struct.pack('>8Q', *Wr) == seed
    # 1b. every 512-bit state is reachable: forward(inverse(s)) == s
    n_states = 512
    for _ in range(n_states):
        s = [rng.getrandbits(64) for _ in range(8)]
        seed = struct.pack('>8Q', *invert8(cv_in, s))
        assert rounds(cv_in, schedule(pad_block(seed)), 8) == s
    # control: one flipped state bit gives a different seed
    s = [rng.getrandbits(64) for _ in range(8)]
    s2 = s[:]
    s2[3] ^= 1
    assert invert8(cv_in, s) != invert8(cv_in, s2)

    # 2. pigeonhole: BabyBear cells per row
    c_min = next(c for c in range(1, 64) if P ** c >= 2 ** STATE_BITS)
    assert c_min == 17 and P ** 16 < 2 ** STATE_BITS
    assert P ** 8 < 2 ** STATE_BITS  # Turn 1289's 8-column target cannot hold state_8
    log2p = math.log2(P)

    # 3. opening floors
    profiles = {
        'R7.10a_two_offsets_radix4': 2 * 4 * QUERIES,
        'DEEP_x_only_radix4': 4 * QUERIES,
        'DEEP_single_point_trace_opening': QUERIES,
    }
    rows = {}
    for name, O in profiles.items():
        info_B = O * STATE_BITS // 8
        bb_B = min_bytes(c_min * O)
        p31_B = (c_min * O * 31 + 7) // 8
        rows[name] = {'openings_per_column': O, 'info_floor_bytes': info_B,
                      'babybear17_entropy_bytes': bb_B, 'babybear17_31bit_packed_bytes': p31_B,
                      'info_floor_exceeds_30KiB': info_B > BUDGET}
    assert rows['R7.10a_two_offsets_radix4']['info_floor_bytes'] == 61952
    assert rows['DEEP_x_only_radix4']['info_floor_bytes'] == 30976 > BUDGET
    assert rows['DEEP_single_point_trace_opening']['info_floor_bytes'] == 7744 < BUDGET
    assert all(r['babybear17_entropy_bytes'] > BUDGET for k, r in rows.items() if k != 'DEEP_single_point_trace_opening')
    q_max_info = BUDGET * 8 // (4 * STATE_BITS)
    q_max_bb31 = BUDGET * 8 // (c_min * 4 * 31)
    assert q_max_info == 120 and q_max_bb31 == 116

    # 4. Z3 budget certificates
    def chk(*cons):
        s = z3.Solver()
        s.add(*cons)
        return str(s.check())
    c, O, q = z3.Ints('c O q')
    zz = {
        'cols_ge17_O968_31bit_fits': chk(c >= 17, O == 968, c * O * 31 <= BUDGET * 8),
        'cols_ge17_O484_31bit_fits': chk(c >= 17, O == 484, c * O * 31 <= BUDGET * 8),
        'cols17_O121_31bit_fits': chk(c == 17, O == 121, c * O * 31 <= BUDGET * 8),
        'info_O484_fits': chk(O == 484, O * STATE_BITS <= BUDGET * 8),
        'info_q120_radix4_fits': chk(q == 120, 4 * q * STATE_BITS <= BUDGET * 8),
        'info_q121_radix4_fits': chk(q == 121, 4 * q * STATE_BITS <= BUDGET * 8),
    }
    assert zz == {'cols_ge17_O968_31bit_fits': 'unsat', 'cols_ge17_O484_31bit_fits': 'unsat',
                  'cols17_O121_31bit_fits': 'sat', 'info_O484_fits': 'unsat',
                  'info_q120_radix4_fits': 'sat', 'info_q121_radix4_fits': 'unsat'}

    out = {
        'finding': 'SR1-F18',
        'target': 'SIT-BIP-0501 SR-1 R7.10 / Turn 1289 30 KiB eight-column target',
        'sha512_selftests': sha_checks,
        'hmac_seed_inversions': n_seeds,
        'random_state_reachability_checks': n_states,
        'state_bits_at_round8': STATE_BITS,
        'babybear_log2p': round(log2p, 6),
        'min_private_babybear_cells_per_row': c_min,
        'eight_column_capacity_bits': round(8 * log2p, 2),
        'budget_bytes': BUDGET,
        'profiles': rows,
        'max_radix4_queries_info_floor': q_max_info,
        'max_radix4_queries_17col_31bit': q_max_bb31,
        'z3': zz,
        'z3_version': z3.get_version_string(),
        'assumption_A1': 'round-by-round SHA-512 arithmetization with offsets {0,1}: row at the round-8 boundary decodes to state_8',
        'excluded': 'Merkle paths, FRI layers, OOD values, mask-oracle openings (floor is a lower bound)',
        'sr1_f17': 'still open: R7.10b DEEP gate accepts 970 masks, needs 988',
        'status': 'PASS',
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS: round-8 SHA-512 state is a bijection of the seed; >=17 BabyBear cells per row; '
          '121 radix-4 queries need >=30,976 B of trace openings (>30,720); single-point opening floor 7,744 B')


if __name__ == '__main__':
    try:
        main()
    except AssertionError as exc:
        print('FAIL', repr(exc))
        sys.exit(1)
