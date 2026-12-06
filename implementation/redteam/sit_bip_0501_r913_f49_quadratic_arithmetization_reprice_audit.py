#!/usr/bin/env python3
'''Red-Team SR1-F49: price the quadratic-check alternative that R9.13 froze without comparing.

R9.13 froze SR-1H at tau=16, AES-128-CTR, a 393,859-byte envelope and D=480,000 WU. The width
is 195,590 bits, which only holds for the R9.7 fused-carry arithmetization with degree-d checks.
Turn 1767 built a quadratic HMAC circuit at 225,601 bits, and Turn 1780 timed the receiver prefix
at both widths on one core. The two numbers were never put through D(t) together.

This gate:
  A. builds the frozen R9.7 circuit (the F48 builder) and checks its carry/Ch/Maj counts against
     R9.7's own accounting, then works out which degree-d mask term reproduces 195,590.
  B. builds a quadratic ripple-carry HMAC (private H_in, the same hardened message). Every carry
     is committed once and checked as a single product, o^z = (x^z)(y^z). Both digests must
     equal hmac. Every derived key must satisfy K = M ^ b*Delta, and the native XOR program and
     gather must match Python byte for byte.
  C. times XOR propagation and gather for both circuits in paired, interleaved one-core trials,
     using the F48 C kernel.
  D. uses Turn 1780's dataset (or its printed medians) for the same-core prefix ratio, F43's
     11.51 ns homogenized degree-2 check rate and R9.13's D(t) to price each variant. It also
     reports a sensitivity at Turn 1767's 225,601 bits, the 14- and 15-tree layouts, and the
     T1768/T1780 cross-implementation gap.
Cited, not re-measured: the T1768 prefix, the F43 rates, the F48 terms and the T1780 medians.
v0.9 unaffected.
'''
import array
import ctypes
import hmac
import hashlib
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

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
WU_BLOCK = 4000000
P_MS = Fr(20977, 100)
STEP = 40000
ENV = 393859
W_FROZEN = 195590
W_1767 = 225601
TAU = 16
D_FROZEN = 480000
R97_ADMISSION_LIMIT = 212870
PREFIX = Fr('20.5023')
CHECKS = Fr('7.721')
TRANSCRIPT = Fr('0.2165')
XOR_F48 = Fr('0.5796')
GATHER_F48 = Fr('0.4904')
SIGHASH = Fr('0.0163')
T_F48 = Fr('29.5261')
AND_NS = Fr('11.51')
T1768_WORST_MED_NS = Fr('20444777.5')
TRIALS = 15
FIXTURES = 2
FALLBACK = {(1, 195590, 16): 111852243.5, (1, 225601, 14): 252695198.0, (1, 225601, 15): 183775543.0,
            (1, 225601, 16): 129157557.0, (2, 195590, 16): 111174386.5, (2, 225601, 14): 251363546.5,
            (2, 225601, 15): 182014587.0, (2, 225601, 16): 128195603.5, (0, 225601, 16): 133001762.5}


def log(msg):
    print('[rt-sr1-f49 %6.2fs] %s' % (time.time() - T0, msg), flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


f48 = load('f48_mod', 'implementation/redteam/sit_bip_0501_r912_f48_reserve_xor_propagation_audit.py')
C0, C1, M64 = f48.C0, f48.C1, f48.M64


def stride(w):
    return (w + 7) // 8


def env_bytes(w):
    return ENV + TAU * (stride(w) - stride(W_FROZEN))


def allow(d):
    return Fr(6, 5) * P_MS * d / WU_BLOCK


def debit(t, bytes_wu):
    need = Fr(WU_BLOCK) * t / (Fr(6, 5) * P_MS)
    d = max(bytes_wu, STEP * math.ceil(need / STEP))
    return d if d <= WU_BLOCK else None


class QCirc(f48.Circ):
    '''Quadratic arithmetization: 2-input ripple adders, one committed carry per bit position.'''

    def maj3(self, x, y, z):
        if x == y or x == z:
            return x
        if y == z:
            return y
        bits = (x, y, z)
        pv = [q for q in bits if q >= 0]
        if len(pv) >= 2:
            vx, vy, vz = self.val(x), self.val(y), self.val(z)
            v = 1 if vx + vy + vz >= 2 else 0
            require(v == vz ^ ((vx ^ vz) & (vy ^ vz)), 'maj single-product identity')
            o = self.commit(v)
            u = self.xor([x, z])
            w = self.xor([y, z])
            self.gather.extend(q for q in (u, w, z, o) if q >= 0)
            self.carry_bits += 1
            return o
        if len(pv) == 1:
            c1, c2 = [q for q in bits if q < 0]
            return c1 if c1 == c2 else pv[0]
        return C1 if sum(self.val(q) for q in bits) >= 2 else C0

    def add(self, words):
        pw = [w for w in words if self.priv(w)]
        cs = sum(self.wordval(w) for w in words if not self.priv(w)) & M64
        total = sum(self.wordval(w) for w in words) & M64
        if not pw:
            return f48.constword(total)
        ops = pw + ([f48.constword(cs)] if cs else [])
        acc = ops[0]
        for o in ops[1:]:
            out, c = [], C0
            for i in range(64):
                out.append(self.xor([acc[i], o[i], c]))
                if i < 63:
                    c = self.maj3(acc[i], o[i], c)
            acc = out
        require(self.wordval(acc) == total, 'ripple add must equal native sum')
        self.columns += 1
        return acc


def qbuild(key, x, acct, seed):
    rng = random.Random(seed)
    C = QCirc(rng, rng.getrandbits(128) | 1)
    kbits = [[C.commit((key[j] >> b) & 1) for b in range(8)] for j in range(32)]
    xbits = [[C.commit((x[j] >> b) & 1) for b in range(8)] for j in range(32)]

    def padded(p):
        return [[C.xor([kbits[j][b], C1 if (p >> b) & 1 else C0]) for b in range(8)] if j < 32 else f48.cbyte(p)
                for j in range(128)]
    ipw, opw = f48.words_from(padded(0x36)), f48.words_from(padded(0x5c))
    iv = [f48.constword(v) for v in f48.IV]
    IS = f48.compress(C, iv, ipw)
    OS = f48.compress(C, iv, opw)
    m = bytes(1) + x + acct.to_bytes(4, 'big')
    blk = m + bytes([0x80]) + bytes(111 - len(m)) + ((128 + len(m)) * 8).to_bytes(16, 'big')
    bb = [xbits[j - 1] if 1 <= j <= 32 else f48.cbyte(blk[j]) for j in range(128)]
    H = f48.compress(C, IS, f48.words_from(bb))
    tail = bytes([0x80]) + bytes(111 - 64) + ((128 + 64) * 8).to_bytes(16, 'big')
    out = f48.compress(C, OS, H + f48.words_from([f48.cbyte(v) for v in tail]))
    dig = b''.join(C.wordval(wd).to_bytes(8, 'big') for wd in out)
    hin = b''.join(C.wordval(wd).to_bytes(8, 'big') for wd in H)
    ok = (dig == hmac.digest(key, m, 'sha512')
          and hin == hashlib.sha512(bytes(b ^ 0x36 for b in key + bytes(96)) + m).digest())
    return C, ok


def prepare(lib, C, tag):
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
    require(bad == 0, '%s: %d derived keys violate K = M xor b*Delta' % (tag, bad))
    exp = b''.join(k.to_bytes(16, 'little') for k in Kv)
    buf = bytearray(exp)
    for o in C.derived:
        buf[16 * o:16 * o + 16] = bytes(16)
    P = array.array('i')
    for o, srcs, c in C.prog:
        P.extend((o, len(srcs), c))
        P.extend(srcs)
    G = array.array('i', C.gather)
    st = {'P': P, 'G': G, 'buf': buf, 'exp': exp}
    st['pb'] = (ctypes.c_int32 * len(P)).from_buffer(P)
    st['gb'] = (ctypes.c_int32 * len(G)).from_buffer(G)
    st['kb'] = (ctypes.c_char * len(buf)).from_buffer(buf)
    st['ob'] = bytearray(16 * len(G))
    st['obb'] = (ctypes.c_char * len(st['ob'])).from_buffer(st['ob'])
    st['db'] = ctypes.create_string_buffer(C.delta.to_bytes(16, 'little'), 16)
    lib.propagate(st['kb'], st['pb'], len(P), st['db'])
    require(bytes(buf) == exp, '%s: native propagated keys must equal Python byte for byte' % tag)
    lib.gather(st['kb'], st['gb'], len(G), st['obb'])
    gf = 0
    for q in G:
        gf ^= Kv[q]
    fb = ctypes.create_string_buffer(16)
    lib.fold(st['obb'], len(G), fb)
    require(int.from_bytes(fb.raw, 'little') == gf, '%s: gathered operand fold' % tag)
    st['tp'], st['tg'] = [], []
    st['info'] = {'wires': nw, 'committed': nw - len(C.derived), 'derived': len(C.derived), 'xor_ops': C.xors,
                  'gather_operands': len(G), 'carry_bits': C.carry_bits, 'ch_bits': C.ch_bits, 'maj_bits': C.maj_bits}
    return st


def t1780():
    path = ROOT / 'benchmarks' / 'sr1h_quadratic_width_tree_frontier.json'
    med, src, mism = {}, 'T1780 printed medians (fallback)', 0
    if path.exists():
        try:
            d = json.loads(path.read_text())
            for pn in d['panels']:
                med[(int(pn['fixture']), int(pn['width_bits']), int(pn['trees']))] = float(pn['median_prefix_cpu_ns'])
            src = 'benchmarks/sr1h_quadratic_width_tree_frontier.json'
        except Exception:
            med = {}
    if not med:
        med = dict(FALLBACK)
    for k, v in FALLBACK.items():
        if k in med and abs(med[k] - v) > 0.5:
            mism += 1

    def ratio(w, t):
        rs = [med[(f, w, t)] / med[(f, W_FROZEN, 16)] for f in range(3)
              if (f, w, t) in med and (f, W_FROZEN, 16) in med]
        require(rs, 'T1780 ratio for %d/%d needs a same-fixture control' % (w, t))
        return Fr(str(round(statistics.median(rs), 6))), len(rs)
    r16, n16 = ratio(W_1767, 16)
    r15, _ = ratio(W_1767, 15)
    r14, _ = ratio(W_1767, 14)
    ctrl = statistics.median([v for (f, w, t), v in med.items() if w == W_FROZEN and t == 16])
    return {'source': src, 'fallback_mismatches': mism, 'r225_16': r16, 'r225_15': r15, 'r225_14': r14,
            'fixtures_paired': n16, 'control_median_ns': ctrl}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(PREFIX + CHECKS + TRANSCRIPT + XOR_F48 + GATHER_F48 + SIGHASH == T_F48, 'F48 total reproduces 29.5261 ms')
    require(debit(T_F48, ENV) == D_FROZEN, 'R9.13 D(t) reproduces 480,000 WU at F48 total')
    require(env_bytes(W_1767) - ENV == 60032, 'T1780 wire delta 60,032 B at 225,601 bits')

    d = tempfile.mkdtemp()
    src, so = Path(d) / 'f49.c', Path(d) / 'f49.so'
    src.write_text(f48.CSRC)
    subprocess.run(['gcc', '-O3', '-std=gnu99', '-msse2', '-shared', '-fPIC', str(src), '-o', str(so)], check=True)
    lib = ctypes.CDLL(str(so))
    lib.propagate.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_longlong, ctypes.c_void_p]
    lib.propagate.restype = ctypes.c_longlong
    lib.gather.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_longlong, ctypes.c_void_p]
    lib.gather.restype = ctypes.c_longlong
    lib.fold.argtypes = [ctypes.c_void_p, ctypes.c_longlong, ctypes.c_void_p]
    lib.fold.restype = None

    rng = random.Random(0xF49)
    fx = []
    for n in range(FIXTURES):
        s = hashlib.sha512(b'Sitoshi/R9.7/fixture/%d' % n).digest()
        key, x, acct = s[:32], s[32:], 0x80000000 + n
        Cf, okf = f48.build(key, x, acct, 0xF48 + n)
        require(okf, 'fixture %d: fused circuit digest' % n)
        acc, ok97 = f48.r97.hmac_circuit(True, False, key, x, acct, random.Random(n))
        require(ok97 and acc.bits['add'] == Cf.carry_bits and acc.bits['ch'] == Cf.ch_bits and acc.bits['maj'] == Cf.maj_bits,
                'fixture %d: fused counts must equal R9.7 accounting' % n)
        Cq, okq = qbuild(key, x, acct, 0xF49 + n)
        require(okq, 'fixture %d: quadratic circuit digest and H_in must equal hmac/hashlib' % n)
        sf, sq = prepare(lib, Cf, 'fused%d' % n), prepare(lib, Cq, 'quad%d' % n)
        log('fixture %d: fused %s | quad %s' % (n, sf['info'], sq['info']))
        for _ in range(TRIALS):
            order = [sf, sq]
            rng.shuffle(order)
            for st in order:
                st['tp'].append(lib.propagate(st['kb'], st['pb'], len(st['P']), st['db']))
                st['tg'].append(lib.gather(st['kb'], st['gb'], len(st['G']), st['obb']))
        for st in (sf, sq):
            require(bytes(st['buf']) == st['exp'], 'keys changed during timing')
        fx.append({'fixture': n, 'fused': dict(sf['info'], propagate_ns=sf['tp'], gather_ns=sf['tg']),
                   'quad': dict(sq['info'], propagate_ns=sq['tp'], gather_ns=sq['tg'])})

    def med(side, k):
        return statistics.median(statistics.median(f[side][k]) for f in fx)
    rp = Fr(str(round(med('quad', 'propagate_ns') / med('fused', 'propagate_ns'), 6)))
    rg = Fr(str(round(med('quad', 'gather_ns') / med('fused', 'gather_ns'), 6)))
    fi, qi = fx[0]['fused'], fx[0]['quad']
    require(all(f['fused']['committed'] == fi['committed'] and f['quad']['committed'] == qi['committed'] for f in fx),
            'committed widths are fixture-independent')
    mask_match = [dd for dd in range(2, 9) if fi['committed'] + (dd - 1) * 256 == W_FROZEN]
    w_quad = qi['committed'] + 256
    checks_q = qi['carry_bits'] + qi['ch_bits'] + qi['maj_bits']

    T = t1780()
    require(T['r225_16'] > 1, 'wider receiver must be slower on the same core')
    s0, s1 = stride(W_FROZEN), stride(W_1767)

    def prefix_ratio(w):
        return 1 + (T['r225_16'] - 1) * Fr(stride(w) - s0, s1 - s0)

    def price(w, checks_ms, xor_ms, gather_ms):
        e = env_bytes(w)
        t = PREFIX * prefix_ratio(w) + checks_ms + TRANSCRIPT * Fr(e, ENV) + xor_ms + gather_ms + SIGHASH
        dd = debit(t, e)
        return {'width_bits': w, 'envelope_bytes': e, 'prefix_ratio': round(float(prefix_ratio(w)), 4),
                'checks_ms': round(float(checks_ms), 4), 'xor_ms': round(float(xor_ms), 4), 'gather_ms': round(float(gather_ms), 4),
                't_ms': round(float(t), 4), 'debit_wu': dd, 'proofs_per_block': (WU_BLOCK // dd) if dd else 0,
                'headroom_ms_at_debit': round(float(allow(dd) - t), 4) if dd else None,
                'r97_4_admissible': w <= R97_ADMISSION_LIMIT, '_t': t}

    quad = price(w_quad, Fr(checks_q) * AND_NS / 10 ** 6, XOR_F48 * rp, GATHER_F48 * rg)
    wr = Fr(W_1767, W_FROZEN)
    s1767 = price(W_1767, Fr(W_1767 - 512) * AND_NS / 10 ** 6, XOR_F48 * wr, GATHER_F48 * wr)
    frozen = {'width_bits': W_FROZEN, 'envelope_bytes': ENV, 't_ms': float(T_F48), 'debit_wu': D_FROZEN,
              'headroom_ms_at_debit': round(float(allow(D_FROZEN) - T_F48), 4)}
    z = {'quad_at_own_debit_exceeds_1p2': f48.z3_exceed(quad['debit_wu'], quad['_t']) if quad['debit_wu'] else 'n/a',
         'quad_at_480k_exceeds_1p2': f48.z3_exceed(D_FROZEN, quad['_t']),
         's1767_at_480k_exceeds_1p2': f48.z3_exceed(D_FROZEN, s1767['_t']),
         'frozen_at_480k_exceeds_1p2': f48.z3_exceed(D_FROZEN, T_F48)}
    require(z['frozen_at_480k_exceeds_1p2'] == 'unsat', 'frozen row must stay within 1.2P')
    if quad['debit_wu']:
        require(z['quad_at_own_debit_exceeds_1p2'] == 'unsat', 'D(t) must cover the quadratic variant')
    for p in (quad, s1767):
        p.pop('_t')

    gap = Fr(str(round(T['control_median_ns'], 1))) / T1768_WORST_MED_NS
    t_gap = PREFIX * gap + (T_F48 - PREFIX)
    d_gap = debit(t_gap, ENV)
    t14 = PREFIX * T['r225_14'] + (T_F48 - PREFIX)

    if quad['debit_wu'] is not None and quad['debit_wu'] < D_FROZEN:
        verdict = 'F49 CONFIRMED (non-blocking): the measured quadratic ripple circuit prices below 480,000 WU; R9.13 froze a dominated arithmetization.'
    elif quad['debit_wu'] == D_FROZEN:
        verdict = 'F49 TIE: the quadratic ripple circuit also prices at 480,000 WU; compare headroom and bytes.'
    else:
        verdict = 'F49 CLOSED for ripple: the R9.7 fused degree-d circuit beats the measured quadratic ripple circuit under D(t).'
    demands = [
        'R9.13 frozen rows must name the arithmetization (R9.7 fused carries, check degree, mask term) and admit only width %d.' % W_FROZEN,
        'Turn 1767 width (225,601) sensitivity: D=%s WU, headroom %s ms vs frozen %s ms; adopting it would require that circuit to be measured natively, not cited.' % (
            s1767['debit_wu'], s1767['headroom_ms_at_debit'], frozen['headroom_ms_at_debit']),
        'G1: D must be set by the published reference receiver; the T1780 receiver of the same layout is %.2fx slower (D would be %s WU).' % (float(gap), d_gap),
        'tau=16 confirmed: T1780 shows 14 and 15 trees %.3fx and %.3fx slower than 16 at 225,601 bits.' % (
            float(T['r225_14'] / T['r225_16']), float(T['r225_15'] / T['r225_16'])),
        'F36 stays open.']
    out = {
        'audit': 'Red-Team SR1-F49: quadratic arithmetization re-price against R9.13',
        'fused_r97': {'committed_incl_inputs': fi['committed'], 'carry_bits': fi['carry_bits'], 'ch_bits': fi['ch_bits'],
                      'maj_bits': fi['maj_bits'], 'mask_degree_reproducing_195590': mask_match},
        'quad_ripple': {'committed_incl_inputs': qi['committed'], 'width_with_deg2_masks': w_quad, 'checks': checks_q,
                        'carry_bits': qi['carry_bits'], 'xor_ratio_vs_fused': float(rp), 'gather_ratio_vs_fused': float(rg)},
        'priced': {'frozen_r913': frozen, 'quad_ripple_measured': quad, 'sensitivity_t1767_width': s1767},
        't1780': {k: (float(v) if isinstance(v, Fr) else v) for k, v in T.items()},
        'cross_impl': {'t1780_control_over_t1768': round(float(gap), 3), 't_ms': round(float(t_gap), 3), 'debit_wu': d_gap},
        'tau14_at_225601_t_ms': round(float(t14), 3),
        'z3': z,
        'fixtures': fx,
        'verdict': verdict,
        'demands': demands,
        'remaining_v09_blockers': [],
        'vote': 'WORKING',
        'scope': ('Both circuits built bit-level from the same hardened message, private H_in, one pinned core, gcc -O3 -msse2 F48 kernel. '
                  'Quadratic checks priced at F43 11.51 ns per single-product check; prefix scaled linearly in stride from T1780 same-core ratio; '
                  'XOR/gather scaled by this run\'s paired ratios onto F48 absolute terms. T1767 width row is a cited sensitivity. No bitcoind; v0.9 unaffected.'),
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: %s quad width %d checks %d t %.4f ms D %s | 1767-width t %.4f D %s | frozen t %.4f D %d | xor x%.3f gather x%.3f | gap %.2fx' % (
        verdict.split(':')[0], w_quad, checks_q, quad['t_ms'], quad['debit_wu'], s1767['t_ms'], s1767['debit_wu'],
        float(T_F48), D_FROZEN, float(rp), float(rg), float(gap)))


if __name__ == '__main__':
    main()
