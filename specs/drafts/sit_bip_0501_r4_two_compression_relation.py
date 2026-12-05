#!/usr/bin/env python3
"""SIT-BIP-0501 R4: the minimal SR-1 relation and its proof-size floor.

With the master scalar and chain code public (SR-1), the only secret work is
HMAC-SHA512("Bitcoin seed", seed). Both HMAC key-pad blocks are constant, so
their midstates are public, and the statement is two SHA-512 compressions:
  inner = F(INNER_MID, seed || pad)            (seed <= 111 bytes; R4 fixes 64)
  F_state(OUTER_MID, inner || pad) == H - OUTER_MID   (no in-circuit feed-forward)
This script:
 1. derives SHA-512 K/IV from primes and checks SHA-512 against hashlib;
 2. checks the two-compression form against hmac on 64 seeds;
 3. builds the Boolean circuit bit by bit, evaluated on a real seed, counting
    AND gates in Turn 1074's word schedule (control: must equal 116,240) and
    under R4 constant folding;
 4. prices both in Turn 1074's proof layout (219 reps, 224 B per rep + views);
 5. derives the largest repetition count tau for any argument that ships
    >= 1 bit per AND per repetition with a proof < 30,000 bytes, and checks
    with Z3 that 128-bit soundness then needs > 2^20 parties per repetition.
"""
import hashlib, hmac, json, math, sys, time

T0 = time.time()
M64 = (1 << 64) - 1


def require(cond, msg):
    if not cond:
        print(json.dumps({"status": "FAIL", "error": msg}))
        sys.exit(1)


def primes(n):
    out, k = [], 2
    while len(out) < n:
        if all(k % p for p in out if p * p <= k):
            out.append(k)
        k += 1
    return out


def iroot(n, k):
    lo, hi = 0, 1 << ((n.bit_length() + k - 1) // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


P = primes(80)
K = [iroot(p << 192, 3) & M64 for p in P]
IV = [iroot(p << 128, 2) & M64 for p in P[:8]]
require(K[0] == 0x428a2f98d728ae22 and K[79] == 0x6c44198c4a475817, "K derivation")
require(IV[0] == 0x6a09e667f3bcc908, "IV derivation")


def rotr(x, n):
    return ((x >> n) | (x << (64 - n))) & M64


def compress(state, block, ff=True):
    w = [int.from_bytes(block[8 * i:8 * i + 8], 'big') for i in range(16)]
    for i in range(16, 80):
        s0 = rotr(w[i - 15], 1) ^ rotr(w[i - 15], 8) ^ (w[i - 15] >> 7)
        s1 = rotr(w[i - 2], 19) ^ rotr(w[i - 2], 61) ^ (w[i - 2] >> 6)
        w.append((w[i - 16] + s0 + w[i - 7] + s1) & M64)
    a, b, c, d, e, f, g, h = state
    for i in range(80):
        S1 = rotr(e, 14) ^ rotr(e, 18) ^ rotr(e, 41)
        ch = (e & f) ^ ((~e) & g)
        t1 = (h + S1 + ch + K[i] + w[i]) & M64
        S0 = rotr(a, 28) ^ rotr(a, 34) ^ rotr(a, 39)
        mj = (a & b) ^ (a & c) ^ (b & c)
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M64, c, b, a, (t1 + S0 + mj) & M64
    st = [a, b, c, d, e, f, g, h]
    return [(x + y) & M64 for x, y in zip(state, st)] if ff else st


def sha512(msg):
    m = msg + bytes([0x80])
    m += bytes((112 - len(m) % 128) % 128)
    m += (len(msg) * 8).to_bytes(16, 'big')
    st = IV
    for j in range(0, len(m), 128):
        st = compress(st, m[j:j + 128])
    return b''.join(x.to_bytes(8, 'big') for x in st)


for n in (0, 1, 64, 111, 112, 127, 128, 200, 300):
    msg = bytes((7 * i + n) & 255 for i in range(n))
    require(sha512(msg) == hashlib.sha512(msg).digest(), "sha512 len %d" % n)

KEY = b'Bitcoin seed'
KPAD = KEY.ljust(128, bytes(1))
INNER_MID = compress(IV, bytes(b ^ 0x36 for b in KPAD))
OUTER_MID = compress(IV, bytes(b ^ 0x5c for b in KPAD))


def padded_block(data):
    require(len(data) <= 111, "single-block data")
    return data + bytes([0x80]) + bytes(128 - len(data) - 17) + ((128 + len(data)) * 8).to_bytes(16, 'big')


def words(ws):
    return b''.join(x.to_bytes(8, 'big') for x in ws)


def two_compression_master(seed):
    inner = words(compress(INNER_MID, padded_block(seed)))
    return words(compress(OUTER_MID, padded_block(inner)))


def det_seed(i, n):
    h = hashlib.sha512(b'sit-bip-0501-r4/seed' + i.to_bytes(4, 'big')).digest()
    h += hashlib.sha512(b'sit-bip-0501-r4/ext' + i.to_bytes(4, 'big')).digest()
    return h[:n]


LENGTHS = [16, 32, 33, 64, 100, 111, 64, 64]
hmac_checks = 0
for i in range(64):
    s = det_seed(i, LENGTHS[i % len(LENGTHS)])
    require(two_compression_master(s) == hmac.digest(KEY, s, 'sha512'), "hmac form seed %d" % i)
    hmac_checks += 1


# ---------------- bit-level circuit with optional constant folding ----------
class V:
    __slots__ = ("v",)

    def __init__(self, v):
        self.v = v


def val(b):
    return b if isinstance(b, int) else b.v


def cw(n):
    return [(n >> i) & 1 for i in range(64)]


def wval(w):
    return sum(val(b) << i for i, b in enumerate(w))


def rot(w, n):
    return [w[(i + n) % 64] for i in range(64)]


def shr(w, n):
    return [w[i + n] if i + n < 64 else 0 for i in range(64)]


def isconst(w):
    return all(isinstance(b, int) for b in w)


class Circ:
    def __init__(self, fold):
        self.fold = fold
        self.ands = 0

    def x(self, a, b):
        if isinstance(a, int) and isinstance(b, int):
            return a ^ b
        if self.fold:
            if isinstance(a, int) and a == 0:
                return b
            if isinstance(b, int) and b == 0:
                return a
        return V(val(a) ^ val(b))

    def a(self, p, q):
        if self.fold:
            if isinstance(p, int):
                return q if p else 0
            if isinstance(q, int):
                return p if q else 0
            if p is q:
                return p
            self.ands += 1
            return V(p.v & q.v)
        self.ands += 1
        r = val(p) & val(q)
        return r if (isinstance(p, int) and isinstance(q, int)) else V(r)

    def xw(self, *ws):
        r = ws[0]
        for w in ws[1:]:
            r = [self.x(p, q) for p, q in zip(r, w)]
        return r

    def add(self, p, q):
        out, c = [], 0
        for i in range(64):
            out.append(self.x(self.x(p[i], q[i]), c))
            if i < 63:
                c = self.x(c, self.a(self.x(p[i], c), self.x(q[i], c)))
        return out

    def addn(self, ws):
        if self.fold:
            k, rest = 0, []
            for w in ws:
                if isconst(w):
                    k = (k + wval(w)) & M64
                else:
                    rest.append(w)
            if not rest:
                return cw(k)
            acc = rest[0]
            for w in rest[1:]:
                acc = self.add(acc, w)
            return self.add(acc, cw(k)) if k else acc
        acc = ws[0]
        for w in ws[1:]:
            acc = self.add(acc, w)
        return acc

    def compress(self, init, blk, ff):
        w = list(blk)
        for i in range(16, 80):
            s0 = self.xw(rot(w[i - 15], 1), rot(w[i - 15], 8), shr(w[i - 15], 7))
            s1 = self.xw(rot(w[i - 2], 19), rot(w[i - 2], 61), shr(w[i - 2], 6))
            w.append(self.addn([w[i - 16], s0, w[i - 7], s1]))
        st = [cw(v) for v in init]
        for i in range(80):
            a, b, c, d, e, f, g, h = st
            S1 = self.xw(rot(e, 14), rot(e, 18), rot(e, 41))
            S0 = self.xw(rot(a, 28), rot(a, 34), rot(a, 39))
            ch = self.xw(g, [self.a(p, q) for p, q in zip(e, self.xw(f, g))])
            mj = self.xw(a, [self.a(p, q) for p, q in zip(self.xw(a, b), self.xw(a, c))])
            t = self.addn([h, S1, ch, cw(K[i]), w[i]])
            u = self.addn([S0, mj])
            st = [self.addn([t, u]), a, b, c, self.addn([d, t]), e, f, g]
        if ff:
            return [self.addn([s, cw(v)]) for s, v in zip(st, init)]
        return st


def circuit(seed, fold):
    L = len(seed)
    require(L % 8 == 0 and L <= 104, "word-aligned seed")
    c = Circ(fold)
    blk = padded_block(seed)
    bw = []
    for j in range(16):
        v = int.from_bytes(blk[8 * j:8 * j + 8], 'big')
        bw.append([V((v >> i) & 1) for i in range(64)] if j < L // 8 else cw(v))
    inner = c.compress(INNER_MID, bw, True)
    inner_ands = c.ands
    require([wval(w) for w in inner] == compress(INNER_MID, blk), "inner circuit value")
    tail = padded_block(bytes(64))
    ow = inner + [cw(int.from_bytes(tail[8 * j:8 * j + 8], 'big')) for j in range(8, 16)]
    out = c.compress(OUTER_MID, ow, not fold)
    H = hmac.digest(KEY, seed, 'sha512')
    Hw = [int.from_bytes(H[8 * j:8 * j + 8], 'big') for j in range(8)]
    vals = [wval(w) for w in out]
    if fold:
        require(vals == [(h - m) & M64 for h, m in zip(Hw, OUTER_MID)], "R4 public-subtraction check")
    else:
        require(vals == Hw, "control output")
    return {"inner_ands": inner_ands, "outer_ands": c.ands - inner_ands, "total_ands": c.ands}


seed64 = det_seed(9, 64)
ctrl = circuit(seed64, False)
T1074_GATES = 2 * (64 * 3 + 80 * 9 + 8)
T1074_BIT_ANDS = 2 * (64 * 3 * 63 + 80 * (7 * 63 + 2 * 64) + 8 * 63)
require(T1074_GATES == 1840, "T1074 GATES formula")
require(ctrl["total_ands"] == T1074_BIT_ANDS == 116240, "control count %d" % ctrl["total_ands"])

r4 = {}
for L in (16, 32, 64):
    r4[str(L)] = circuit(det_seed(100 + L, L), True)
A = r4["64"]["total_ands"]
require(A < ctrl["total_ands"] - 8 * 63 + 1, "R4 must remove at least the outer feed-forward")
require(r4["16"]["total_ands"] <= r4["32"]["total_ands"] <= A, "monotone in secret words")

# ---------------- Turn 1074 layout pricing --------------------------------
REPS = 219
PER_REP_FIXED = 32 + 2 * (32 + 64)
t1074_bytes = 40 + REPS * (PER_REP_FIXED + 8 * T1074_GATES)
require(t1074_bytes == 3272776, "T1074 layout reproduces 3,272,776 B")
r4_same_system = 40 + REPS * (PER_REP_FIXED + math.ceil(A / 8))

# ---------------- linear-communication floor ------------------------------
BUDGET_BITS = 29999 * 8
tau_max = BUDGET_BITS // A
require(tau_max >= 1, "at least one repetition fits")
lg_needed = math.ceil(128 / tau_max)
families = {"T1074_ZKBoo": 219, "Picnic3_L1_KKW": 36, "FAEST_128f": 16, "FAEST_128s": 11}
floors = {k: {"tau": t, "floor_bytes": math.ceil(t * A / 8), "below_30000": math.ceil(t * A / 8) < 30000}
          for k, t in families.items()}

from z3 import Int, Solver, sat, unsat


def z3q(lg_cap):
    tau, lg = Int('tau'), Int('lg')
    s = Solver()
    s.add(tau >= 1, tau <= 4096, lg >= 1, lg <= lg_cap, tau * A <= BUDGET_BITS, tau * lg >= 128)
    return s.check()


q_main = z3q(20)
q_ctrl = z3q(lg_needed)
require(q_main == unsat, "<=2^20 parties cannot reach 128-bit soundness in budget")
require(q_ctrl == sat, "control: lg = ceil(128/tau_max) is satisfiable")

relation = {
    "inner_mid": ["%016x" % v for v in INNER_MID],
    "outer_mid": ["%016x" % v for v in OUTER_MID],
    "seed_bytes": 64,
    "inner_block": "seed||0x80||zero*47||u128be(1536)",
    "outer_block": "inner||0x80||zero*47||u128be(1536)",
    "public_check": "state80(outer) == H - OUTER_MID mod 2^64, word-wise",
}
relation_sha256 = hashlib.sha256(json.dumps(relation, sort_keys=True).encode()).hexdigest()

print(json.dumps({
    "status": "PASS",
    "rule": "SIT-BIP-0501 R4: SR-1 relation = two SHA-512 compressions over secret data with public HMAC midstates and public outer subtraction; size target requires a sublinear argument",
    "checks": {"sha512_vectors": 9, "hmac_two_compression_seeds": hmac_checks},
    "relation": relation,
    "relation_sha256": relation_sha256,
    "control_t1074_schedule": {"word_gates": T1074_GATES, "bit_ands": ctrl},
    "r4_constant_folded": r4,
    "r4_ands_64_byte_seed": A,
    "ands_removed_vs_t1074": T1074_BIT_ANDS - A,
    "proof_bytes_t1074_layout": {"t1074": t1074_bytes, "r4_bitpacked_same_219_reps": r4_same_system,
                                  "saving_bytes": t1074_bytes - r4_same_system},
    "linear_floor": {"budget_bits_strict_30000": BUDGET_BITS, "tau_max": tau_max,
                     "bits_per_and_allowed": round(BUDGET_BITS / A, 4),
                     "log2_parties_needed_at_tau_max": lg_needed, "families": floors},
    "z3": {"le_2p20_parties_reach_128_in_budget": str(q_main),
           "control_lg_ceil_128_over_tau_max": str(q_ctrl)},
    "scope": "Exact Boolean AND counts (XOR/NOT free) on real seeds; per-family floors are linear-communication lower bounds tau*A bits that omit commitments, seeds and openings. No new proof, timing or regtest run. Spend binding is unchanged from R3.",
    "elapsed_s": round(time.time() - T0, 2),
}, indent=1))
