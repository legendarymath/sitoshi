#!/usr/bin/env python3
'''Red-Team SR1-F48 (SIT-BIP-0501 R9.12/R9.13): replace the 1.0 ms RESERVE with measured XOR key propagation.

R9.12 prices one SR-1H proof as prefix (T1768 opening->field keys, worst-trial scaled) + 7.721 ms homogenized
checks (R9.8 58,464-column bound at F43 rates) + envelope transcript hash + RESERVE_MS = 1.0 ms for 'XOR key
propagation, chi, BIP-341 sighash'. R9.13 froze D = 480,000 WU on that total (29.4401 ms vs 30.2069 ms allowed).

F43's check kernel reads each check's operand keys from a contiguous row buffer. In the R9.7 circuit the sum bits
of fused adds and all Sigma/sigma outputs are NOT committed; their keys are XORs of other keys. Before any check
runs, the verifier must (a) compute those keys and (b) bring each check's operands together. Neither is timed in
any R9.x budget. chi: F43 folds checks with Horner powers of one chi, so chi derivation is a single hash already
inside the per-check rate. Sighash: F47 measured 0.016284 ms at 24 inputs (cited).

This gate builds the R9.7 private-H_in HMAC circuit at bit level (wire indices, not word flags), requires its
committed carry/Ch/Maj counts to equal R9.7's own accounting, checks the plaintext digest against hmac/hashlib, and
checks every derived key against K = M xor b*Delta. A native C kernel then runs the same XOR program and the
operand gather on one pinned core; its key buffer must equal the Python keys byte for byte. The measured terms
replace RESERVE_MS, and the R9.13 formula D(t) decides whether 480,000 WU still covers one proof.
verify_cmd alone decides. v0.9 is unaffected.
'''
import array
import ctypes
import hashlib
import hmac
import importlib.util
import json
import math
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
M64 = (1 << 64) - 1
C0, C1 = -1, -2
TRIALS = 15
FIXTURES = 2
WU_BLOCK = 4000000
P_MS = Fr(20977, 100)
D_R912 = 480000
ENVELOPE = 393859
STEP = 40000
RESERVE_MS = Fr(1)
T1768_WORST_MED_NS = Fr('20444777.5')
T1759_MAX_NS, T1759_MED_NS = 16274391, 16228733
CHECKS_MS = Fr(40960) * Fr('11.51') / 10 ** 6 + Fr(58464) * Fr('124.0') / 10 ** 6
SIGHASH_MS = Fr('0.016284')
T_R912 = Fr('29.4401')


def log(msg):
    print('[rt-sr1-f48 %6.2fs] %s' % (time.time() - T0, msg), flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


r97 = load('r97_draft', 'specs/drafts/sit_bip_0501_r9_7_fused_carry_hmac_width.py')
IV, KC = r97.IV, r97.KC


def allow(w):
    return Fr(12, 10) * P_MS * w / WU_BLOCK


def debit(t):
    need = Fr(WU_BLOCK) * t / (Fr(12, 10) * P_MS)
    return max(ENVELOPE, STEP * math.ceil(need / STEP))


def constword(v):
    return [C1 if (v >> i) & 1 else C0 for i in range(64)]


def cbyte(v):
    return [C1 if (v >> j) & 1 else C0 for j in range(8)]


def rotr(w, n):
    return [w[(i + n) % 64] for i in range(64)]


def shr(w, n):
    return [w[i + n] if i + n < 64 else C0 for i in range(64)]


def words_from(bb):
    return [[bb[8 * wi + 7 - i // 8][i % 8] for i in range(64)] for wi in range(len(bb) // 8)]


class Circ:
    def __init__(self, rng, delta):
        self.rng = rng
        self.delta = delta
        self.bit, self.mac, self.prog, self.derived, self.gather = [], [], [], [], []
        self.carry_bits = self.ch_bits = self.maj_bits = self.xors = self.columns = 0

    def val(self, b):
        if b < 0:
            return 1 if b == C1 else 0
        return self.bit[b]

    def priv(self, w):
        return any(b >= 0 for b in w)

    def wordval(self, w):
        return sum(self.val(b) << i for i, b in enumerate(w))

    def commit(self, v):
        i = len(self.bit)
        self.bit.append(v)
        self.mac.append(self.rng.getrandbits(128))
        return i

    def xor(self, bits):
        c, odd = 0, set()
        for b in bits:
            if b < 0:
                c ^= (1 if b == C1 else 0)
            elif b in odd:
                odd.remove(b)
            else:
                odd.add(b)
        if not odd:
            return C1 if c else C0
        if len(odd) == 1 and not c:
            return next(iter(odd))
        srcs = tuple(sorted(odd))
        v, m = c, 0
        for s in srcs:
            v ^= self.bit[s]
            m ^= self.mac[s]
        i = len(self.bit)
        self.bit.append(v)
        self.mac.append(m)
        self.prog.append((i, srcs, c))
        self.derived.append(i)
        self.xors += len(srcs) - 1 + c
        return i

    def lin3(self, x, y, z):
        return [self.xor([x[i], y[i], z[i]]) for i in range(64)]

    def add(self, words):
        pw = [w for w in words if self.priv(w)]
        cs = sum(self.wordval(w) for w in words if not self.priv(w)) & M64
        total = sum(self.wordval(w) for w in words) & M64
        if not pw:
            return constword(total)
        ops = pw + ([constword(cs)] if cs else [])
        k = len(ops)
        if k == 1:
            return pw[0]
        nb = (k - 1).bit_length()
        out, cin, cv = [], [], 0
        for i in range(64):
            col = [o[i] for o in ops]
            s = sum(self.val(b) for b in col) + cv
            out.append(self.xor(col + ([cin[0]] if i else [])))
            if i < 63:
                c = s >> 1
                require(c < (1 << nb), 'carry range')
                cur = [self.commit((c >> j) & 1) for j in range(nb)]
                self.gather.extend(b for b in col + cin + cur if b >= 0)
                self.columns += 1
                cin, cv = cur, c
        self.carry_bits += 63 * nb
        require(self.wordval(out) == total, 'bit-level fused add must equal native sum')
        return out

    def ch(self, e, f, g):
        if self.priv(e) and (self.priv(f) or self.priv(g)):
            out = []
            for i in range(64):
                ve = self.val(e[i])
                o = self.commit((ve & self.val(f[i])) ^ ((1 ^ ve) & self.val(g[i])))
                out.append(o)
                self.gather.extend(b for b in (e[i], f[i], g[i], o) if b >= 0)
            self.ch_bits += 64
            return out
        if not self.priv(e):
            return [f[i] if self.val(e[i]) else g[i] for i in range(64)]
        out = []
        for i in range(64):
            vf, vg = self.val(f[i]), self.val(g[i])
            if vf == vg:
                out.append(C1 if vf else C0)
            else:
                out.append(self.xor([e[i], C1 if vg else C0]))
        return out

    def maj(self, a, b, c):
        ws = [a, b, c]
        pi = [j for j in range(3) if self.priv(ws[j])]
        if len(pi) >= 2:
            out = []
            for i in range(64):
                va, vb, vc = self.val(a[i]), self.val(b[i]), self.val(c[i])
                o = self.commit((va & vb) ^ (va & vc) ^ (vb & vc))
                out.append(o)
                self.gather.extend(x for x in (a[i], b[i], c[i], o) if x >= 0)
            self.maj_bits += 64
            return out
        if len(pi) == 1:
            p = ws[pi[0]]
            q, r = [ws[j] for j in range(3) if j != pi[0]]
            out = []
            for i in range(64):
                vq, vr = self.val(q[i]), self.val(r[i])
                out.append((C1 if vq else C0) if vq == vr else p[i])
            return out
        return constword(r97.Acc(True, None).maj((self.wordval(a), False), (self.wordval(b), False), (self.wordval(c), False))[0])


def compress(C, h, w16):
    w = list(w16)
    for t in range(16, 80):
        x, y = w[t - 15], w[t - 2]
        s0 = C.lin3(rotr(x, 1), rotr(x, 8), shr(x, 7))
        s1 = C.lin3(rotr(y, 19), rotr(y, 61), shr(y, 6))
        w.append(C.add([w[t - 16], s0, w[t - 7], s1]))
    a, b, c, d, e, f, g, hh = h
    for t in range(80):
        S1 = C.lin3(rotr(e, 14), rotr(e, 18), rotr(e, 41))
        S0 = C.lin3(rotr(a, 28), rotr(a, 34), rotr(a, 39))
        ch = C.ch(e, f, g)
        mj = C.maj(a, b, c)
        K = constword(KC[t])
        e2 = C.add([d, hh, S1, ch, K, w[t]])
        a2 = C.add([hh, S1, ch, K, w[t], S0, mj])
        hh, g, f, e, d, c, b, a = g, f, e, e2, c, b, a, a2
    return [C.add([x, y]) for x, y in zip(h, [a, b, c, d, e, f, g, hh])]


def build(key, x, acct, seed):
    rng = random.Random(seed)
    C = Circ(rng, rng.getrandbits(128) | 1)
    kbits = [[C.commit((key[j] >> b) & 1) for b in range(8)] for j in range(32)]
    xbits = [[C.commit((x[j] >> b) & 1) for b in range(8)] for j in range(32)]

    def padded(p):
        return [[C.xor([kbits[j][b], C1 if (p >> b) & 1 else C0]) for b in range(8)] if j < 32 else cbyte(p)
                for j in range(128)]
    ipw, opw = words_from(padded(0x36)), words_from(padded(0x5c))
    iv = [constword(v) for v in IV]
    IS = compress(C, iv, ipw)
    OS = compress(C, iv, opw)
    m = bytes(1) + x + acct.to_bytes(4, 'big')
    blk = m + bytes([0x80]) + bytes(111 - len(m)) + ((128 + len(m)) * 8).to_bytes(16, 'big')
    bb = [xbits[j - 1] if 1 <= j <= 32 else cbyte(blk[j]) for j in range(128)]
    H = compress(C, IS, words_from(bb))
    tail = bytes([0x80]) + bytes(111 - 64) + ((128 + 64) * 8).to_bytes(16, 'big')
    out = compress(C, OS, H + words_from([cbyte(v) for v in tail]))
    dig = b''.join(C.wordval(wd).to_bytes(8, 'big') for wd in out)
    hin = b''.join(C.wordval(wd).to_bytes(8, 'big') for wd in H)
    ok = (dig == hmac.digest(key, m, 'sha512')
          and hin == hashlib.sha512(bytes(b ^ 0x36 for b in key + bytes(96)) + m).digest())
    return C, ok


CSRC = '''#define _GNU_SOURCE
#include <stdint.h>
#include <time.h>
typedef struct { uint64_t lo, hi; } K;
static long long tns(void) { struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); return (long long)t.tv_sec * 1000000000LL + t.tv_nsec; }
long long propagate(K *w, const int32_t *p, long long plen, const K *d) {
    long long t0 = tns(), i = 0;
    const uint64_t dl = d->lo, dh = d->hi;
    while (i < plen) {
        int32_t o = p[i], n = p[i + 1], c = p[i + 2];
        const int32_t *s = p + i + 3;
        uint64_t lo = c ? dl : 0, hi = c ? dh : 0;
        for (int32_t j = 0; j < n; ++j) { lo ^= w[s[j]].lo; hi ^= w[s[j]].hi; }
        w[o].lo = lo; w[o].hi = hi;
        i += 3 + n;
    }
    return tns() - t0;
}
long long gather(const K *w, const int32_t *g, long long glen, K *out) {
    long long t0 = tns();
    for (long long i = 0; i < glen; ++i) out[i] = w[g[i]];
    return tns() - t0;
}
void fold(const K *w, long long n, K *r) {
    uint64_t a = 0, b = 0;
    for (long long i = 0; i < n; ++i) { a ^= w[i].lo; b ^= w[i].hi; }
    r->lo = a; r->hi = b;
}
'''


def z3_exceed(w, t):
    q = lambda x: z3.Q(x.numerator, x.denominator)
    k, o = z3.Int('k'), z3.Int('o')
    s = z3.Solver()
    s.add(k >= 0, o >= 0, k * w + o <= WU_BLOCK)
    s.add(z3.ToReal(k) * q(t) + z3.ToReal(o) * q(P_MS / WU_BLOCK) > q(Fr(12, 10) * P_MS))
    return str(s.check())


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(debit(T_R912) == D_R912, 'R9.13 formula must reproduce 480,000 WU at 29.4401 ms')
    require(abs(CHECKS_MS - Fr('7.7209856')) < Fr(1, 10 ** 6), 'check debit anchor')

    d = tempfile.mkdtemp()
    src, so = Path(d) / 'f48.c', Path(d) / 'f48.so'
    src.write_text(CSRC)
    subprocess.run(['gcc', '-O3', '-std=gnu99', '-msse2', '-shared', '-fPIC', str(src), '-o', str(so)], check=True)
    lib = ctypes.CDLL(str(so))
    lib.propagate.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_longlong, ctypes.c_void_p]
    lib.propagate.restype = ctypes.c_longlong
    lib.gather.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_longlong, ctypes.c_void_p]
    lib.gather.restype = ctypes.c_longlong
    lib.fold.argtypes = [ctypes.c_void_p, ctypes.c_longlong, ctypes.c_void_p]
    lib.fold.restype = None

    fx = []
    for n in range(FIXTURES):
        s = hashlib.sha512(b'Sitoshi/R9.7/fixture/%d' % n).digest()
        key, x, acct = s[:32], s[32:], 0x80000000 + n
        C, ok = build(key, x, acct, 0xF48 + n)
        require(ok, 'fixture %d: bit-level circuit digest must equal hmac/hashlib' % n)
        acc, ok97 = r97.hmac_circuit(True, False, key, x, acct, random.Random(n))
        require(ok97, 'R9.7 reference fixture')
        same = (acc.bits['add'] == C.carry_bits and acc.bits['ch'] == C.ch_bits and acc.bits['maj'] == C.maj_bits)
        require(same, 'fixture %d: commitment counts differ from R9.7 (%s vs %d/%d/%d)' % (
            n, acc.bits, C.carry_bits, C.ch_bits, C.maj_bits))
        nw = len(C.bit)
        isd = bytearray(nw)
        for o in C.derived:
            isd[o] = 1
        Kv = [0] * nw
        for i in range(nw):
            if not isd[i]:
                Kv[i] = C.mac[i] ^ (C.delta if C.bit[i] else 0)
        for o, srcs, c in C.prog:
            v = C.delta if c else 0
            for q in srcs:
                v ^= Kv[q]
            Kv[o] = v
        bad = sum(1 for i in range(nw) if Kv[i] != C.mac[i] ^ (C.delta if C.bit[i] else 0))
        require(bad == 0, 'fixture %d: %d derived keys violate K = M xor b*Delta' % (n, bad))
        log('fixture %d: %d wires (%d committed, %d derived), %d XORs, %d gathered operands' % (
            n, nw, nw - len(C.derived), len(C.derived), C.xors, len(C.gather)))

        exp = b''.join(k.to_bytes(16, 'little') for k in Kv)
        buf = bytearray(exp)
        for o in C.derived:
            buf[16 * o:16 * o + 16] = bytes(16)
        P = array.array('i')
        for o, srcs, c in C.prog:
            P.extend((o, len(srcs), c))
            P.extend(srcs)
        G = array.array('i', C.gather)
        pb = (ctypes.c_int32 * len(P)).from_buffer(P)
        gb = (ctypes.c_int32 * len(G)).from_buffer(G)
        kb = (ctypes.c_char * len(buf)).from_buffer(buf)
        ob = bytearray(16 * len(G))
        obb = (ctypes.c_char * len(ob)).from_buffer(ob)
        db = ctypes.create_string_buffer(C.delta.to_bytes(16, 'little'), 16)
        lib.propagate(kb, pb, len(P), db)
        require(bytes(buf) == exp, 'fixture %d: native propagated keys must equal Python byte for byte' % n)
        lib.gather(kb, gb, len(G), obb)
        gfold = 0
        for q in G:
            gfold ^= Kv[q]
        fb = ctypes.create_string_buffer(16)
        lib.fold(obb, len(G), fb)
        require(int.from_bytes(fb.raw, 'little') == gfold, 'fixture %d: gathered operand fold' % n)
        tp, tg = [], []
        for _ in range(TRIALS):
            tp.append(lib.propagate(kb, pb, len(P), db))
            tg.append(lib.gather(kb, gb, len(G), obb))
        require(bytes(buf) == exp, 'fixture %d: keys changed during timing' % n)
        fx.append({'fixture': n, 'wires': nw, 'committed': nw - len(C.derived), 'derived': len(C.derived),
                   'xor_ops': C.xors, 'gather_operands': len(G), 'carry_bits': C.carry_bits,
                   'ch_bits': C.ch_bits, 'maj_bits': C.maj_bits, 'carry_columns': C.columns,
                   'propagate_ns': tp, 'gather_ns': tg,
                   'propagate_median_ns': statistics.median(tp), 'gather_median_ns': statistics.median(tg),
                   'ns_per_xor': round(statistics.median(tp) / max(1, C.xors), 3)})
        del pb, gb, kb, obb

    buf = os.urandom(ENVELOPE)
    meds = []
    for _ in range(7):
        xs = []
        for _ in range(60):
            a = time.thread_time_ns()
            hashlib.sha256(buf).digest()
            xs.append(time.thread_time_ns() - a)
        meds.append(statistics.median(xs))
    transcript = Fr(int(max(meds)), 10 ** 6)

    prefix = T1768_WORST_MED_NS / 10 ** 6 * Fr(T1759_MAX_NS, T1759_MED_NS)
    xor_ms = Fr(int(max(f['propagate_median_ns'] for f in fx)), 10 ** 6)
    gat_ms = Fr(int(max(f['gather_median_ns'] for f in fx)), 10 ** 6)
    measured_reserve = xor_ms + gat_ms + SIGHASH_MS
    t_r912_here = prefix + CHECKS_MS + transcript + RESERVE_MS
    t48 = prefix + CHECKS_MS + transcript + measured_reserve
    t48_ng = t48 - gat_ms
    A = allow(D_R912)
    D48, D48ng = debit(t48), debit(t48_ng)
    zr = {'r913_480k_mix_exceeds_1p2_at_t48': z3_exceed(D_R912, t48),
          'd_t48_mix_exceeds_1p2': z3_exceed(D48, t48)}
    require(zr['d_t48_mix_exceeds_1p2'] == 'unsat', 'z3: D(t48) must keep every block mix within 1.2P')
    exact_fit = t48 <= A
    require((zr['r913_480k_mix_exceeds_1p2_at_t48'] == 'unsat') == exact_fit, 'z3 / exact arithmetic disagree')

    reserve_holds = measured_reserve <= RESERVE_MS
    if reserve_holds:
        verdict = 'F48 REFUTED: measured XOR propagation + gather + sighash fit inside the 1.0 ms reserve; 480,000 WU stands.'
        demands = ['Record the measured terms in R9.13 in place of RESERVE_MS (G1).']
    elif exact_fit:
        verdict = 'F48 PARTIAL: the reserve is exceeded, but R9.12 headroom absorbs it; 480,000 WU still covers one proof.'
        demands = ['Replace RESERVE_MS with the measured XOR propagation and gather terms; headroom before D rises is now %.4f ms.' % float(A - t48)]
    else:
        verdict = 'F48 CONFIRMED: with the reserve replaced by measured work, one proof costs %.4f ms > %.4f ms at 480,000 WU; R9.13 D(t) gives %d WU.' % (float(t48), float(A), D48)
        demands = ['Apply R9.13 D(t) to the measured total: D = %d WU (or %d WU if a column-major evaluator removes the gather, once timed).' % (D48, D48ng),
                   'Specify the XOR-propagation and operand layout normatively so the debit covers it, or time an in-place evaluator.',
                   'Keep F36 open until an independent native verifier times the whole envelope end to end.']
    f = lambda v: round(float(v), 4)
    out = {'finding': 'SR1-F48', 'target': 'SIT-BIP-0501 R9.12 RESERVE_MS / R9.13 frozen D = 480,000 WU',
           'fixtures': [{k: v for k, v in r.items() if k not in ('propagate_ns', 'gather_ns')} for r in fx],
           'raw_trials_ns': {str(r['fixture']): {'propagate': r['propagate_ns'], 'gather': r['gather_ns']} for r in fx},
           'pinned_cpu': cpu,
           'ms': {'prefix_t1768_scaled': f(prefix), 'checks_r98_f43': f(CHECKS_MS), 'transcript_this_host': f(transcript),
                  'xor_propagation': f(xor_ms), 'operand_gather': f(gat_ms), 'sighash_f47': f(SIGHASH_MS),
                  'measured_reserve': f(measured_reserve), 'r912_reserve': f(RESERVE_MS),
                  't_r912_this_host': f(t_r912_here), 't_f48': f(t48), 't_f48_no_gather': f(t48_ng),
                  'allowance_480k': f(A), 'slack_480k': f(A - t48)},
           'debit_wu': {'r913_frozen': D_R912, 'd_of_t_f48': D48, 'd_of_t_f48_no_gather': D48ng,
                        'proofs_per_block_at_d': WU_BLOCK // D48},
           'reserve_holds': reserve_holds, 'fits_480k': exact_fit, 'z3': zr,
           'verdict': verdict, 'demands': demands,
           'remaining_v09_blockers': [], 'vote': 'WORKING',
           'scope': ('Bit-level R9.7 private-H_in circuit; counts cross-checked against R9.7 accounting. XOR program uses '
                     'sorted sources and creation (topological) order; gather copies every carry-column and Ch/Maj check '
                     'operand into one contiguous buffer as F43 rows assume. Keys warm, one pinned core, gcc -O3 -msse2. '
                     'Prefix and check debits are cited from T1768/R9.12 (other runs). A column-major evaluator could '
                     'avoid the gather but not the XOR propagation; the no-gather total is reported. chi is already in '
                     'F43 per-check Horner rates. Sighash cited from F47. v0.9 unaffected.'),
           'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1))
    print('PASS: %s xor %.4f ms gather %.4f ms reserve %.4f vs 1.0; t %.4f vs %.4f ms; D(t)=%d WU; z3 %s' % (
        verdict.split(':')[0], float(xor_ms), float(gat_ms), float(measured_reserve), float(t48), float(A), D48, zr))


if __name__ == '__main__':
    main()
