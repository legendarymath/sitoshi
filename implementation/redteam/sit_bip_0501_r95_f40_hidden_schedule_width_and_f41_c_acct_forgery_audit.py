#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0501 R9.5 (Turn 1727): SR1-F40 width undercount, SR1-F41 forgery-bound ruling.

F40. R9.5 prices its circuit as f38.R9_WITNESS + 256 = 204,406 bits. R9_WITNESS (204,150) is the Turn 1690 R9
circuit, where k_par and the inner digest H_in are PUBLIC. Its inner message block and outer data block are
constants, so both SHA-512 message schedules fold away. R9.5 keeps x = k_par private and publishes no H_in, so
both schedules return. Making an input private cannot remove AND gates, so R9.5 needs at least the R8 count
(Turn 1684: 214,729 ANDs with private H_in and public k_par) plus 256 key bits plus 256 x bits = 215,241 bits.
That exceeds the Turn 1712 frontier (212,870 bits, tau = 15) at every tree count, and R9.5 itself requires
that frontier. A separate constant-folding SHA-512 compiler, evaluated bit for bit against hashlib HMAC,
prices the extra private inner schedule and a fix variant that publishes H_in.

F41. This answers the ruling requested in R9.5-4. The forger chooses the HMAC key and x freely, and only the
256-bit c_acct is checked. Forgery is therefore a multi-target 256-bit search, the same form as F32. A
reduced-width replay with real HMAC-SHA512 measures trials ~ 2^t / T, a slope of 1 per bit. Knowing the
disclosed k_par does not change this. With a fixed key the ipad and opad midstates are precomputed, so a trial
costs 2 SHA-512 compressions, not the 4 stated in R9.5-4. F32 already used 2.
'''
import ast
import hashlib
import hmac
import json
import math
import random
import statistics
import sys
import time
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import sit_bip_0501_r91_f38_private_parent_binary_vole_ec_width_audit as f38  # noqa: E402

R9_DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r9_inner_digest_vole_wire.py'
R95_DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r9_5_hash_only_account_relation.py'
R95_CLAIMED_WIDTH = 204406
KEY_BITS = 256
X_BITS = 256
HARD = 0x80000000
M64 = (1 << 64) - 1
FIXTURES = 2
REPS = 128


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def draft_constant(path, name):
    for node in ast.parse(path.read_text()).body:
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == name:
                    return ast.literal_eval(node.value)
    raise KeyError(name)


def icbrt(n):
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            return x
        x = y


PRIMES = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p) + 1))][:80]
IV = [math.isqrt(p << 128) & M64 for p in PRIMES[:8]]
KC = [icbrt(p << 192) & M64 for p in PRIMES]
COMPRESSIONS = [0]


# ------------------------------------------------------------------ concrete SHA-512 (self-tested)
def rotr(x, n):
    return ((x >> n) | (x << (64 - n))) & M64


def compress(h, block):
    COMPRESSIONS[0] += 1
    w = [int.from_bytes(block[8 * i:8 * i + 8], 'big') for i in range(16)]
    for t in range(16, 80):
        s0 = rotr(w[t - 15], 1) ^ rotr(w[t - 15], 8) ^ (w[t - 15] >> 7)
        s1 = rotr(w[t - 2], 19) ^ rotr(w[t - 2], 61) ^ (w[t - 2] >> 6)
        w.append((w[t - 16] + s0 + w[t - 7] + s1) & M64)
    a, b, c, d, e, f, g, hh = h
    for t in range(80):
        t1 = (hh + (rotr(e, 14) ^ rotr(e, 18) ^ rotr(e, 41)) + ((e & f) ^ (~e & g)) + KC[t] + w[t]) & M64
        t2 = ((rotr(a, 28) ^ rotr(a, 34) ^ rotr(a, 39)) + ((a & b) ^ (a & c) ^ (b & c))) & M64
        hh, g, f, e, d, c, b, a = g, f, e, (d + t1) & M64, c, b, a, (t1 + t2) & M64
    return [(x + y) & M64 for x, y in zip(h, [a, b, c, d, e, f, g, hh])]


def pad_block(data, prefix_len):
    blk = data + bytes([0x80]) + bytes(111 - len(data)) + ((prefix_len + len(data)) * 8).to_bytes(16, 'big')
    assert len(blk) == 128
    return blk


def wbytes(h):
    return b''.join(x.to_bytes(8, 'big') for x in h)


def bwords(b):
    return [int.from_bytes(b[8 * i:8 * i + 8], 'big') for i in range(len(b) // 8)]


def sha512_selftest():
    return all(wbytes(compress(IV, pad_block(m, 0))) == hashlib.sha512(m).digest()
               for m in (b'', b'abc', bytes(range(111))))


# ------------------------------------------------------------------ constant-folding Boolean compiler
class Ckt:
    '''Wires: 0 and 1 are constants; w >= 2 encodes variable id w >> 1 with negation flag w & 1 (free NOT).
    Every variable carries its concrete value so the circuit is evaluated while it is built.'''

    def __init__(self):
        self.vals = [0]
        self.ands = 0

    def new(self, bit):
        self.vals.append(bit & 1)
        return 2 * (len(self.vals) - 1)

    def val(self, w):
        return w if w < 2 else self.vals[w >> 1] ^ (w & 1)

    def xor(self, a, b):
        if a < 2:
            return b ^ a
        if b < 2:
            return a ^ b
        if a >> 1 == b >> 1:
            return (a ^ b) & 1
        return self.new(self.vals[a >> 1] ^ self.vals[b >> 1]) | ((a ^ b) & 1)

    def and_(self, a, b):
        if a < 2:
            return b if a else 0
        if b < 2:
            return a if b else 0
        if a >> 1 == b >> 1:
            return a if a == b else 0
        self.ands += 1
        return self.new(self.val(a) & self.val(b))

    def xorw(self, x, y):
        return [self.xor(a, b) for a, b in zip(x, y)]

    def add(self, x, y):
        out, c = [], 0
        for i in range(64):
            xi, yi = x[i], y[i]
            out.append(self.xor(self.xor(xi, yi), c))
            if i < 63:
                c = self.xor(self.and_(self.xor(xi, c), self.xor(yi, c)), c)
        return out

    def ch(self, e, f, g):
        return [self.xor(self.and_(ei, self.xor(fi, gi)), gi) for ei, fi, gi in zip(e, f, g)]

    def maj(self, a, b, c):
        return [self.xor(self.and_(self.xor(ai, bi), self.xor(ai, ci)), ai) for ai, bi, ci in zip(a, b, c)]


def cw(v):
    return [(v >> i) & 1 for i in range(64)]


def rw(x, n):
    return [x[(i + n) % 64] for i in range(64)]


def sw(x, n):
    return [x[i + n] if i + n < 64 else 0 for i in range(64)]


def compress_sym(C, h, w16):
    w = list(w16)
    for t in range(16, 80):
        a15, a2 = w[t - 15], w[t - 2]
        s0 = C.xorw(C.xorw(rw(a15, 1), rw(a15, 8)), sw(a15, 7))
        s1 = C.xorw(C.xorw(rw(a2, 19), rw(a2, 61)), sw(a2, 6))
        w.append(C.add(C.add(C.add(w[t - 16], w[t - 7]), s0), s1))
    a, b, c, d, e, f, g, hh = h
    for t in range(80):
        S1 = C.xorw(C.xorw(rw(e, 14), rw(e, 18)), rw(e, 41))
        kw = C.add(cw(KC[t]), w[t])
        t1 = C.add(C.add(C.add(hh, S1), C.ch(e, f, g)), kw)
        S0 = C.xorw(C.xorw(rw(a, 28), rw(a, 34)), rw(a, 39))
        t2 = C.add(S0, C.maj(a, b, c))
        hh, g, f, e, d, c, b, a = g, f, e, C.add(d, t1), c, b, a, C.add(t1, t2)
    return [C.add(x, y) for x, y in zip(h, [a, b, c, d, e, f, g, hh])]


def b2w(byte_wires):
    return [[byte_wires[8 * j + 7 - i // 8][i % 8] for i in range(64)] for j in range(len(byte_wires) // 8)]


def cbyte(v):
    return [(v >> t) & 1 for t in range(8)]


def wval(C, w):
    return sum(C.val(b) << i for i, b in enumerate(w))


MSG_PAD = bytes([0x80]) + bytes(128 - 37 - 1 - 16) + ((128 + 37) * 8).to_bytes(16, 'big')
OUT_PAD = bytes([0x80]) + bytes(128 - 64 - 1 - 16) + ((128 + 64) * 8).to_bytes(16, 'big')
CONFIGS = {  # name: (x private, H_in public)
    'R8_T1684_public_x_private_Hin': (False, False),
    'R9_T1690_public_x_public_Hin': (False, True),
    'R95_T1727_private_x_private_Hin': (True, False),
    'R95_fix_private_x_public_Hin': (True, True),
}


def build(cfg, c_par, x, acct):
    x_private, h_in_public = CONFIGS[cfg]
    C = Ckt()
    key = [[C.new((byte >> t) & 1) for t in range(8)] for byte in c_par]

    def keyblock(p):
        return b2w([[k[t] ^ ((p >> t) & 1) for t in range(8)] for k in key] + [cbyte(p) for _ in range(96)])
    iv = [cw(v) for v in IV]
    marks = []
    ist = compress_sym(C, iv, keyblock(0x36))
    marks.append(C.ands)
    ost = compress_sym(C, iv, keyblock(0x5c))
    marks.append(C.ands)
    xb = [[C.new((byte >> t) & 1) for t in range(8)] if x_private else cbyte(byte) for byte in x]
    msg = [cbyte(0)] + xb + [cbyte(b) for b in acct.to_bytes(4, 'big')] + [cbyte(b) for b in MSG_PAD]
    inner = compress_sym(C, ist, b2w(msg))
    marks.append(C.ands)
    m = bytes(1) + x + acct.to_bytes(4, 'big')
    ref = hmac.digest(c_par, m, 'sha512')
    h_in_ref = hashlib.sha512(bytes(b ^ 0x36 for b in c_par + bytes(96)) + m).digest()
    hin = [cw(v) for v in bwords(h_in_ref)] if h_in_public else inner
    out = compress_sym(C, ost, hin + [cw(v) for v in bwords(OUT_PAD)])
    marks.append(C.ands)
    ok = (wbytes([wval(C, w) for w in out]) == ref and wbytes([wval(C, w) for w in inner]) == h_in_ref)
    split = [marks[0], marks[1] - marks[0], marks[2] - marks[1], marks[3] - marks[2]]
    return {'ands': C.ands, 'witness_bits': C.ands + KEY_BITS + (X_BITS if x_private else 0),
            'ands_ipad_opad_inner_outer': split, 'matches_hmac': ok}


def fixtures():
    out = []
    for n in range(FIXTURES):
        s = hashlib.sha512(b'Sitoshi/RT/SR1-F40/fixture/%d' % n).digest()
        out.append((s[:32], s[32:], HARD + (0, 7)[n % 2]))
    return out


def fit(width):
    row = {'width_bits': width}
    for label, p in (('P_T1710', f38.P_T1710), ('P_T1712', f38.P_T1712)):
        taus = [t for t in range(1, f38.K + 1) if f38.z3_check(t, width, p) == z3.sat]
        cell = {'sat_taus': len(taus)}
        if taus:
            t0 = min(taus)
            cell['min_tau'] = t0
            cell['proof_bytes_min_tau'] = -(-(t0 * width + (t0 - 1) * f38.TWO_LAMBDA) // 8)
        row[label] = cell
    return row


# ------------------------------------------------------------------ F41 forgery replay
def forge(rng, t, T, reps, mode):
    mask = (1 << t) - 1
    acct = HARD.to_bytes(4, 'big')
    trials, expect = [], []
    for _ in range(reps):
        tg, first = set(), None
        for _j in range(T):
            cp, kp = rng.randbytes(32), rng.randbytes(32)
            d = hmac.digest(cp, bytes(1) + kp + acct, 'sha512')
            tg.add(int.from_bytes(d[32:], 'big') & mask)
            first = first or kp
        n = 0
        if mode == 'vary_x_fixed_key':
            base = hmac.new(rng.randbytes(32), digestmod='sha512')
            while True:
                n += 1
                h = base.copy()
                h.update(bytes(1) + n.to_bytes(32, 'big') + acct)
                if (int.from_bytes(h.digest()[32:], 'big') & mask) in tg:
                    break
        else:  # attacker holds a victim's true k_par (disclosed K_par + Shor) and varies only the key
            msg = bytes(1) + first + acct
            while True:
                n += 1
                if (int.from_bytes(hmac.digest(n.to_bytes(32, 'big'), msg, 'sha512')[32:], 'big') & mask) in tg:
                    break
        trials.append(n)
        expect.append((1 << t) / len(tg))
    return statistics.mean(trials), statistics.mean(expect)


def slope(xs, ys):
    mx, my = statistics.mean(xs), statistics.mean(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def midstate_trial_cost():
    key = hashlib.sha256(b'Sitoshi/RT/F41/key').digest()
    kb = key + bytes(96)
    ist = compress(IV, bytes(b ^ 0x36 for b in kb))
    ost = compress(IV, bytes(b ^ 0x5c for b in kb))
    COMPRESSIONS[0] = 0
    ok = True
    for n in range(16):
        m = bytes(1) + n.to_bytes(32, 'big') + HARD.to_bytes(4, 'big')
        h_in = wbytes(compress(ist, pad_block(m, 128)))
        ok = ok and wbytes(compress(ost, pad_block(h_in, 128))) == hmac.digest(key, m, 'sha512')
    return ok, COMPRESSIONS[0] / 16


def main():
    require(sha512_selftest(), 'SHA-512 compression self-test')
    r8_pub = draft_constant(R9_DRAFT, 'T1684_R8_ANDS')
    require(r8_pub == 214729, 'Turn 1684 R8 AND count')
    r9_src, r95_src = R9_DRAFT.read_text(), R95_DRAFT.read_text()
    require('S.words(h_in)' in r9_src and 'kbits' in r9_src, 'R9 circuit must use public H_in and constant k_par bits')
    require(draft_constant(R95_DRAFT, 'X_PRIVATE_BITS') == X_BITS and 'f38.R9_WITNESS + X_PRIVATE_BITS' in r95_src,
            'R9.5 width must be built from R9_WITNESS')
    require(f38.R9_WITNESS + X_BITS == R95_CLAIMED_WIDTH, 'R9.5 claimed width')
    r9_pub_ands = f38.R9_WITNESS - KEY_BITS

    model = {}
    for cfg in CONFIGS:
        rows = [build(cfg, c, x, a) for c, x, a in fixtures()]
        require(all(r['matches_hmac'] for r in rows), cfg + ' circuit must equal hashlib HMAC')
        model[cfg] = max(rows, key=lambda r: r['ands'])
    m8, m9, m95, m95h = (model[k]['ands'] for k in CONFIGS)
    require(m9 < m8 <= m95 and m9 <= m95h, 'making inputs private cannot remove ANDs')
    d98_pub, d98_model = r9_pub_ands - r8_pub, m9 - m8
    floor_bits = r8_pub + KEY_BITS + X_BITS
    est95 = r8_pub + (m95 - m8) + KEY_BITS + X_BITS
    est95h = r9_pub_ands + (m95h - m9) + KEY_BITS + X_BITS

    b10, rows10 = f38.frontier(f38.P_T1710)
    l10 = rows10[b10][2]
    b12, rows12 = f38.frontier(f38.P_T1712)
    l12 = rows12[b12][2]
    require((b10, l10) == (14, 228093) and l12 == 212870, 'F38 frontiers')
    widths = {'r9_public_T1690': f38.R9_WITNESS, 'r95_claimed_T1727': R95_CLAIMED_WIDTH,
              'r95_floor_r8_anchored': floor_bits, 'r95_model_estimate': est95,
              'r95_fix_publish_Hin_model_estimate': est95h}
    fits = {k: fit(v) for k, v in widths.items()}
    require(fits['r95_claimed_T1727']['P_T1712']['sat_taus'] > 0, 'control: claimed width fits T1712 frontier')
    require(floor_bits > l12 and fits['r95_floor_r8_anchored']['P_T1712']['sat_taus'] == 0,
            'floor must be unsat at every tau under the T1712 timing')

    rng = random.Random(1730)
    cells, ratios = [], []
    for mode in ('vary_x_fixed_key', 'known_kpar_vary_key'):
        for T in (1, 16):
            ts, logs = [], []
            for t in (8, 10, 12):
                mean_n, exp_n = forge(rng, t, T, REPS, mode)
                ratio = mean_n / exp_n
                ratios.append(ratio)
                ts.append(t)
                logs.append(math.log2(mean_n))
                cells.append({'mode': mode, 'targets': T, 't_bits': t, 'mean_trials': round(mean_n, 1),
                              'expected': round(exp_n, 1), 'ratio': round(ratio, 3)})
            cells.append({'mode': mode, 'targets': T, 'slope_log2_trials_per_bit': round(slope(ts, logs), 3)})
    slopes = [c['slope_log2_trials_per_bit'] for c in cells if 'slope_log2_trials_per_bit' in c]
    require(all(0.7 <= r <= 1.4 for r in ratios), 'trials must track 2^t / T')
    require(all(0.8 <= s <= 1.2 for s in slopes), 'one 256-bit target: slope 1 per bit')
    mid_ok, per_trial = midstate_trial_cost()
    require(mid_ok and per_trial == 2, 'fixed-key trial must cost 2 compressions and equal HMAC')
    full = [{'log2_targets': lt, 'classical_log2_sha512_compressions': 256 - lt + 1,
             'grover_log2_iterations': (256 - lt) / 2, 'compressions_per_iteration': 2,
             'r95_text_compressions_per_hmac': 4} for lt in (0, 20, 27, 32)]

    fix_t12 = fits['r95_fix_publish_Hin_model_estimate']['P_T1712']['sat_taus'] > 0
    est_t10 = fits['r95_model_estimate']['P_T1710']['sat_taus'] > 0
    findings = [
        'SR1-F40 CONFIRMED: R9.5 prices its width as R9_WITNESS + 256 = %d, but R9 (Turn 1690) folded both message '
        'schedules because k_par and H_in were public. R9.5 keeps both private: the floor is R8 %d ANDs + 512 = %d bits, '
        '%d above the Turn 1712 limit %d (tau=%d); Z3 sat at 0/%d tree counts.' % (
            R95_CLAIMED_WIDTH, r8_pub, floor_bits, floor_bits - l12, l12, b12, f38.K),
        'Independent compiler (bit-exact vs hashlib on %d fixtures): R8 %d, R9 %d, R9.5 %d, fix %d ANDs; model R9-R8 = %d vs '
        'published %d. Anchored estimates: R9.5 %d bits (T1710 %s), publish-H_in fix %d bits (T1712 %s).' % (
            FIXTURES, m8, m9, m95, m95h, d98_model, d98_pub, est95, 'fits' if est_t10 else 'unsat',
            est95h, 'fits' if fix_t12 else 'unsat'),
        'SR1-F41 RULING: forgery is a multi-target search on the 256-bit c_acct, the same form as F32: classical '
        '2^(257 - log2 T) compressions, about 2^(128 - log2(T)/2) Grover iterations of 2 compressions. The replay '
        'tracks 2^t/T (ratios %.3f-%.3f, slopes %.3f-%.3f) and knowing the disclosed k_par gives no speed-up. '
        'Correct R9.5-4 from 4 to 2 compressions per trial.' % (min(ratios), max(ratios), min(slopes), max(slopes)),
        'Fix demand R9.6: (1) restate the width from a circuit that has private x and either private or published H_in, '
        'counted by the same compiler as Turn 1684; (2) if H_in is published, state its disclosure safety for private x; '
        '(3) meet the Turn 1712 frontier or re-measure P; (4) F36 full native verifier CPU stays open; keep F31-F39.']
    out = {
        'audit': 'SIT-BIP-0501 R9.5 hidden-schedule width (SR1-F40) and c_acct forgery bound (SR1-F41)',
        'inputs': {'r8_ands_T1684': r8_pub, 'r9_ands_T1690': r9_pub_ands, 'r95_claimed_width': R95_CLAIMED_WIDTH,
                   'l_max_T1710': l10, 'tau_T1710': b10, 'l_max_T1712': l12, 'tau_T1712': b12},
        'model_ands': {k: v for k, v in model.items()},
        'calibration': {'model_r9_minus_r8': d98_model, 'published_r9_minus_r8': d98_pub},
        'widths': widths,
        'frontier_fits': fits,
        'forgery_replay': cells,
        'fixed_key_compressions_per_trial': per_trial,
        'full_width_bound': full,
        'findings': findings,
        'remaining_v09_blockers': [],
        'vote': 'WORKING',
        'scope': 'Width model is F38 imported unchanged. The R8-anchored floor assumes the Turn 1684 compiler, where '
                 'privatising inputs cannot remove ANDs. Model counts come from a separate 1-AND-per-carry compiler '
                 'used only for differences. The forgery replay truncates the real predicate to t bits. v0.9 unaffected.',
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: F40 floor %d > T1712 l_max %d (z3 0/%d); model R9.5 %d, fix %d; F41 slopes %.3f-%.3f, 2 compressions/trial' % (
        floor_bits, l12, f38.K, est95, est95h, min(slopes), max(slopes)))


if __name__ == '__main__':
    main()
