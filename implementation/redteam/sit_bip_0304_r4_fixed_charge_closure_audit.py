#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0304 R4 (Turn 1161): does one fixed 1,591 WU FE-1 charge close B7,
and what must the R4.3 activation panel measure before the constant is frozen?

Independent of the Architect script (it is read as text, never imported). Checks:
  1. Constants: C_FE = ceil(1.1*K), K = B/(1.2*H), with B, H and W_FE_MIN read from the frozen R3
     file through the Red-Team B7 audit. The B7 split block must be rejected under R4.
  2. Load-bearing grammar: R4.1 charges per *input*. FE-1.8 (R3-A) fixes a 0xc4 witness at exactly
     four items, one check per input. Counterfactual: if one input could carry two disclosures the
     per-input charge falls to 1,366 WU per disclosure and the block passes 1.2x at x86 r_FE.
  3. Reference headroom: FE-1 references keep the 1,446 WU stock floor. They are covered only while
     rho_ref <= 1,446/K per input (1.2H / 2,765 per block). R4.3 gates r_FE alone.
  4. Flat-band operand: the charge is flat at 1,591 WU for operands of 577..685 bytes. A native C
     decoder (bitwise, deliberately unoptimised, so the slope is overstated) is timed against native
     liboqs Falcon-padded-512 verify on the same pinned thread. Gives the band-corrected r_FE gate.
  5. Real operands: 32 liboqs keys, s1 = c - s2*h; each passes the frozen FE-1 fe1_verify, and the
     C decoder agrees with the Python decoder on every honest, synthetic and malformed operand.
  6. Exact enumeration over FE-1 disclosures, FD-1 disclosures and 1,446 WU checks, plus Z3.
Scope: decoder timing only, not a full native FE-1 verifier; one host. ARM64 numbers are pending.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
import warnings
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import z3

ROOT = Path(__file__).resolve().parents[2]
B7_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_b7_platform_fallback_split_audit.py'
FE1_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R3A_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r3a_core_fe1_spend.py'
R3_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r3_insert_or_reject_table.py'
R4_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r4_fixed_network_charge.py'
SCHEME = 'Falcon-padded-512'
C_FE = 1591
R_MAX = F(11, 10)
MIN_OP, BAND_TOP_OP, MAX_VALID_OP, ENC_MAX_OP = 577, 685, 1730, 3585
SIG_ITEM_WU = 3 + 666
SEED, HONEST_KEYS = 1162, 32
LENGTHS = (577, 600, 615, 650, 685, 800, 1000, 1300, 1730)
DEC_ITERS, STOCK_ITERS, REPS = 20000, 4000, 7
R_FD1 = (F('37813.6328125') + F('1570.4453125')) / F('37813.6328125')
T0 = time.monotonic()

C_SRC = r'''
#include <stddef.h>
#include <stdint.h>
#include <time.h>

static long long tns(void) {
  struct timespec t;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
  return (long long)t.tv_sec * 1000000000LL + t.tv_nsec;
}

static int bit(const uint8_t* d, size_t p) { return (d[p >> 3] >> (7 - (p & 7))) & 1; }

static int decode(const uint8_t* d, size_t len, int bound, int16_t* out) {
  size_t pos = 0, nbits = len * 8;
  for (int i = 0; i < 512; i++) {
    if (pos + 8 > nbits) return -1;
    int sign = bit(d, pos++);
    int mag = 0;
    for (int k = 0; k < 7; k++) mag = (mag << 1) | bit(d, pos++);
    for (;;) {
      if (pos >= nbits) return -1;
      if (bit(d, pos++)) break;
      mag += 128;
      if (mag > bound) return -1;
    }
    if (sign && mag == 0) return -1;
    out[i] = (int16_t)(sign ? -mag : mag);
  }
  size_t nb = (pos + 7) / 8;
  for (size_t p = pos; p < nb * 8; p++) if (bit(d, p)) return -1;
  return (int)nb;
}

int decode_len(const uint8_t* d, size_t len, int bound) {
  int16_t out[512];
  return decode(d, len, bound, out);
}

long long bench_decode(const uint8_t* d, size_t len, int bound, int iters, long long* sink) {
  int16_t out[512];
  long long acc = 0, t0 = tns();
  for (int it = 0; it < iters; it++) {
    int r = decode(d, len, bound, out);
    if (r < 0) return -1;
    long long n = 0;
    for (int i = 0; i < 512; i++) n += (long long)out[i] * out[i];
    acc += n + r;
  }
  long long t1 = tns();
  *sink = acc;
  return t1 - t0;
}

typedef int (*verify_fn)(const void*, const uint8_t*, size_t, const uint8_t*, size_t, const uint8_t*);

long long bench_stock(void* fn, void* alg, const uint8_t* m, size_t ml, const uint8_t* s, size_t sl,
                      const uint8_t* pk, int iters, int* bad) {
  verify_fn v = (verify_fn)fn;
  int b = 0;
  long long t0 = tns();
  for (int i = 0; i < iters; i++) if (v(alg, m, ml, s, sl, pk) != 0) b++;
  long long t1 = tns();
  *bad = b;
  return t1 - t0;
}
'''


def log(msg):
    print('[r4a %6.2fs] %s' % (time.monotonic() - T0, msg), file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


def q(x):
    return z3.Q(x.numerator, x.denominator)


def solve(*cs):
    s = z3.Solver()
    s.set('timeout', 60000)
    s.add(*cs)
    return str(s.check())


def disclosure_weight(op_len):
    require(op_len >= 253, 'operand varint model assumes a 3-byte length prefix')
    return 4 * 41 + 1 + SIG_ITEM_WU + (3 + op_len) + 35 + 34


def multi_disclosure_input_weight(op_lens):
    # Counterfactual only: FE-1.8 forbids more than one check per 0xc4 input.
    return 4 * 41 + 1 + sum(SIG_ITEM_WU + 3 + n for n in op_lens) + 35 + 34


def r4_text_checks():
    src = R4_PATH.read_text()
    require('C_FE = 1591' in src, 'R4 draft constant changed')
    lines = src.splitlines()
    start = next(i for i, l in enumerate(lines) if l.strip().startswith('R4.3'))
    end = next(i for i, l in enumerate(lines) if l.strip().startswith('R4.4'))
    r43 = ' '.join(l.strip() for l in lines[start:end])
    low = r43.lower()
    return {'r4_sha256': sha(R4_PATH), 'r43_text': r43,
            'r43_gates_reference_ratio': 'reference' in low or 'rho' in low,
            'r43_gates_worst_case_operand': 'operand' in low or 'worst' in low,
            'r4_cites_fe1_8_single_check_grammar': 'FE-1.8' in src}


def negacyclic(a, b, Q, N):
    full = np.convolve(np.array(a, dtype=np.int64), np.array(b, dtype=np.int64))
    r = full[:N].copy()
    r[:N - 1] -= full[N:]
    return [int(x) % Q for x in r]


def honest_operands(fe1, oqs):
    rng = random.Random(SEED)
    Q, N = fe1.Q, fe1.N
    rows, sample = [], None
    for _ in range(HONEST_KEYS):
        with oqs.Signature(SCHEME) as s:
            pk = s.generate_keypair()
            msg = rng.randbytes(32)
            sig = s.sign(msg)
            require(s.verify(msg, sig, pk), 'stock verify rejected honest signature')
        require(len(sig) == 666 and sig[0] == 0x39, 'padded signature frame')
        h = fe1.key_from_pk(pk)
        E = fe1.evals(h)
        s2 = fe1.parse_sig(sig)
        c = fe1.hash_to_point(sig[1:41], msg)
        s2h = negacyclic(s2, h, Q, N)
        s1 = []
        for ci, x in zip(c, s2h):
            v = (ci - x) % Q
            s1.append(v - Q if v > Q // 2 else v)
        eb = fe1.evals(s2)
        zeros = [j for j in range(N) if eb[j] == 0]
        op = bytes([fe1.OP_TAG]) + fe1.encode_signed(s1) + b''.join(E[j].to_bytes(2, 'big') for j in zeros)
        require(fe1.fe1_verify(fe1.eval_commitment(E), msg, sig, op) == E, 'honest operand rejected by frozen FE-1')
        w = disclosure_weight(len(op))
        rows.append({'op_bytes': len(op), 'weight_wu': w, 'r4_charge_wu': max(w, C_FE), 'zero_slots': len(zeros)})
        if sample is None:
            sample = (msg, sig, pk, op)
    return rows, sample


def synthetic_operand(fe1, L):
    U = 8 * (L - 1) - 9 * 512
    require(0 <= U <= 47 * 512, 'synthetic length outside encodable range')
    vals = []
    for i in range(512):
        k = U // 512 + (1 if i < U % 512 else 0)
        mag = 128 * k + (i % 127) + 1
        vals.append(-mag if i % 2 else mag)
    enc = fe1.encode_signed(vals)
    require(len(enc) == L - 1, 'synthetic encoding length')
    dec, n = fe1.unpack_signed(enc, fe1.S1_BOUND)
    require(dec == vals and n == L - 1, 'synthetic operand round trip')
    return bytes([fe1.OP_TAG]) + enc


def malformed(fe1):
    out = {}
    vals = [0] + [1] * 511
    out['negative_zero'] = fe1.encode_signed(vals, neg_zero_at=0)
    vals = [128] + [1] * 511
    enc = bytearray(fe1.encode_signed(vals))
    enc[-1] |= 1
    out['nonzero_padding'] = bytes(enc)
    out['truncated'] = fe1.encode_signed([1] * 512)[:-1]
    vals = [6144 + 1] + [1] * 511
    out['over_bound'] = fe1.encode_signed(vals)
    return out


def py_decode_len(fe1, enc):
    try:
        return fe1.unpack_signed(enc, fe1.S1_BOUND)[1]
    except fe1.Reject:
        return -1


def liboqs_handle(oqs):
    with oqs.Signature(SCHEME):
        paths = set()
        for line in Path('/proc/self/maps').read_text().splitlines():
            f = line.split(maxsplit=5)
            if len(f) == 6 and Path(f[5]).name.split('.so')[0] == 'liboqs':
                paths.add(f[5])
    require(len(paths) == 1, 'expected exactly one loaded liboqs, found %s' % sorted(paths))
    lib = ct.CDLL(paths.pop())
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    return lib


def build_native(tmp):
    src, so = Path(tmp) / 'fe1_decode_bench.c', Path(tmp) / 'fe1_decode_bench.so'
    src.write_text(C_SRC)
    r = subprocess.run(['gcc', '-O2', '-shared', '-fPIC', '-o', str(so), str(src)], capture_output=True, text=True)
    require(r.returncode == 0, 'gcc failed: ' + r.stderr[-400:])
    lib = ct.CDLL(str(so))
    lib.decode_len.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int]
    lib.decode_len.restype = ct.c_int
    lib.bench_decode.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.POINTER(ct.c_longlong)]
    lib.bench_decode.restype = ct.c_longlong
    lib.bench_stock.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_char_p, ct.c_size_t,
                                ct.c_char_p, ct.c_int, ct.POINTER(ct.c_int)]
    lib.bench_stock.restype = ct.c_longlong
    return lib


def native_timing(fe1, oqs, sample, ops_by_len):
    try:
        os.sched_setaffinity(0, {sorted(os.sched_getaffinity(0))[0]})
        pinned = True
    except (AttributeError, OSError):
        pinned = False
    oqslib = liboqs_handle(oqs)
    alg = oqslib.OQS_SIG_new(SCHEME.encode())
    require(alg, 'native Falcon handle')
    verify_ptr = ct.cast(oqslib.OQS_SIG_verify, ct.c_void_p).value
    msg, sig, pk, op = sample
    stock, dec = [], {L: [] for L in ops_by_len}
    try:
        with tempfile.TemporaryDirectory() as tmp:
            lib = build_native(tmp)
            agree = 0
            for L, o in ops_by_len.items():
                enc = o[1:]
                require(lib.decode_len(enc, len(enc), fe1.S1_BOUND) == py_decode_len(fe1, enc), 'C/Python decode mismatch at %d' % L)
                agree += 1
            enc = op[1:]
            require(lib.decode_len(enc, len(enc), fe1.S1_BOUND) == py_decode_len(fe1, enc), 'C/Python mismatch on honest op')
            agree += 1
            bad_rejected = {}
            for name, b in malformed(fe1).items():
                c_r, p_r = lib.decode_len(b, len(b), fe1.S1_BOUND), py_decode_len(fe1, b)
                require(c_r == -1 and p_r == -1, 'malformed operand %s accepted (C %d, Py %d)' % (name, c_r, p_r))
                bad_rejected[name] = True
            sink, bad = ct.c_longlong(0), ct.c_int(0)
            for _ in range(REPS):
                t = lib.bench_stock(verify_ptr, alg, msg, len(msg), sig, len(sig), pk, STOCK_ITERS, ct.byref(bad))
                require(bad.value == 0, 'native stock verify rejected')
                stock.append(t / STOCK_ITERS)
                for L, o in ops_by_len.items():
                    t = lib.bench_decode(o[1:], len(o) - 1, fe1.S1_BOUND, DEC_ITERS, ct.byref(sink))
                    require(t > 0, 'decode bench failed at %d' % L)
                    dec[L].append(t / DEC_ITERS)
    finally:
        oqslib.OQS_SIG_free(alg)
    return {'pinned': pinned, 'c_python_agreement_cases': agree, 'malformed_rejected': bad_rejected,
            'stock_ns': statistics.median(stock), 'stock_ns_all': [round(x, 1) for x in stock],
            'decode_ns': {L: statistics.median(v) for L, v in dec.items()}}


def enumerate_block(B, ovh, H, fd1_wu, floor_wu):
    cap = B - ovh
    budget = 1.2 * H
    best = None
    for nf in range(1, cap // C_FE + 1):
        rem = cap - C_FE * nf
        nd = np.arange(0, rem // fd1_wu + 1, dtype=np.int64)
        ns = (rem - fd1_wu * nd) // floor_wu
        r = (budget - float(R_FD1) * nd - ns) / nf
        i = int(np.argmin(r))
        if best is None or r[i] < best[0]:
            best = (float(r[i]), nf, int(nd[i]), int(ns[i]))
    _, nf, nd, ns = best
    exact = (F(12, 10) * H - R_FD1 * nd - ns) / nf
    return {'r_star': exact, 'nf': nf, 'nd': nd, 'ns': ns}


def main():
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        import oqs
    b7 = load('b7_audit', B7_PATH)
    p = b7.frozen_constants()
    K, flip, ovh, n_b7, w_b7, r_safe = b7.block_model(p)
    B, H, floor_wu, wmin, fd1_wu, r_x86 = p['block'], p['h'], p['floor'], p['wmin'], p['fd1'], p['r_fe']
    require(ceil_frac(R_MAX * K) == C_FE, 'C_FE != ceil(1.1*K)')
    require(disclosure_weight(MIN_OP) == wmin, 'weight model does not reproduce 1,483 WU')
    require(disclosure_weight(BAND_TOP_OP) == C_FE, 'flat band top is not 685 bytes')
    require('1570.4453125' in R3_PATH.read_text(), 'FD-1 ratio literal moved')
    r3a = R3A_PATH.read_text()
    grammar = ('len(st) != 4' in r3a) and ('FE-1.8' in r3a)
    require(grammar, 'FE-1.8 four-item witness rule not found in R3-A')
    text = r4_text_checks()
    log('constants ok: K=%.6f C_FE=%d ovh=%d' % (float(K), C_FE, ovh))

    b7_charged = ovh + n_b7 * C_FE
    require(b7_charged > B, 'B7 block still fits under R4')
    per_item = {'fe1_disclosure_cover': F(C_FE) / K, 'fe1_reference_cover': F(floor_wu) / K,
                'fd1_cover': F(fd1_wu) / K}
    require(per_item['fd1_cover'] >= R_FD1, 'FD-1 underpriced')
    n_ref = (B - ovh) // floor_wu
    ref_block_limit = F(12, 10) * H / n_ref
    enum = enumerate_block(B, ovh, H, fd1_wu, floor_wu)
    require(enum['r_star'] >= per_item['fe1_disclosure_cover'], 'enumeration below per-item cover')
    log('enumeration r*=%.6f at nf=%d nd=%d ns=%d' % (float(enum['r_star']), enum['nf'], enum['nd'], enum['ns']))

    w2 = multi_disclosure_input_weight([MIN_OP, MIN_OP])
    n2 = (B - ovh) // max(w2, C_FE)
    cf_ratio = 2 * r_x86 * n2 / H
    require(cf_ratio > F(12, 10), 'counterfactual expected to break 1.2x')

    fe1 = load('fe1_frozen', FE1_PATH)
    rows, sample = honest_operands(fe1, oqs)
    lens = [r['op_bytes'] for r in rows]
    log('honest operands: %d keys, op bytes %d..%d' % (len(rows), min(lens), max(lens)))
    ops_by_len = {L: synthetic_operand(fe1, L) for L in LENGTHS}
    nt = native_timing(fe1, oqs, sample, ops_by_len)
    stock_ns, dec = nt['stock_ns'], nt['decode_ns']
    log('native stock verify %.1f ns; decode 577B %.1f ns, 685B %.1f ns, 1730B %.1f ns' % (stock_ns, dec[577], dec[685], dec[1730]))
    alpha_ns = max((dec[L] - dec[MIN_OP]) / (L - MIN_OP) for L in LENGTHS if L > MIN_OP)
    alpha_ns = max(alpha_ns, 0.0)
    alpha = F(str(round(alpha_ns, 6))) / F(str(round(stock_ns, 3)))
    band_delta = alpha * (BAND_TOP_OP - MIN_OP)
    honest_med = int(statistics.median(lens))
    band_delta_from_honest = alpha * max(0, BAND_TOP_OP - honest_med)
    corrected_gate = F(C_FE) / K - band_delta
    x86_band_closed = r_x86 + band_delta <= F(C_FE) / K
    slope_within_weight_allowance = alpha * K <= 1

    Kq = q(K)
    zs = {}
    L = z3.Int('L')
    w = L + 906
    charge = z3.If(w >= C_FE, w, z3.IntVal(C_FE))
    cpu = q(r_x86) + q(alpha) * (z3.ToReal(L) - MIN_OP)
    zs['x86_per_item_violation_any_operand'] = solve(L >= MIN_OP, L <= ENC_MAX_OP, cpu * Kq > z3.ToReal(charge))
    n2v = z3.Int('n2')
    zs['two_disclosures_per_input_breaks_1p2x'] = solve(n2v >= 0, ovh + n2v * max(w2, C_FE) <= B,
                                                        2 * q(r_x86) * z3.ToReal(n2v) > q(F(12, 10) * H))
    nr = z3.Int('nr')
    zs['reference_at_block_limit_breaks'] = solve(nr >= 0, ovh + floor_wu * nr <= B,
                                                  q(ref_block_limit) * z3.ToReal(nr) > q(F(12, 10) * H))
    zs['reference_above_block_limit_breaks'] = solve(nr >= 0, ovh + floor_wu * nr <= B,
                                                     q(ref_block_limit + F(1, 10 ** 5)) * z3.ToReal(nr) > q(F(12, 10) * H))
    nf, nd, ns = z3.Ints('nf nd ns')
    zs['mixed_fe1_fd1_ref_block_exceeds_1p2x'] = solve(
        nf >= 0, nd >= 0, ns >= 0, ovh + C_FE * nf + fd1_wu * nd + floor_wu * ns <= B,
        q(F(C_FE) / K) * z3.ToReal(nf) + q(R_FD1) * z3.ToReal(nd) + z3.ToReal(ns) > q(F(12, 10) * H))
    expect = {'two_disclosures_per_input_breaks_1p2x': 'sat', 'reference_at_block_limit_breaks': 'unsat',
              'reference_above_block_limit_breaks': 'sat', 'mixed_fe1_fd1_ref_block_exceeds_1p2x': 'unsat'}
    for k, v in expect.items():
        require(zs[k] == v, 'Z3 %s expected %s got %s' % (k, v, zs[k]))
    log('z3: ' + json.dumps(zs, sort_keys=True))

    blockers = {
        'B7': 'CLOSED in spec text by R4: B7 block charged %d WU > %d on every node; mixed block unsat' % (b7_charged, B),
        'B8a_reference_gate': ('OPEN' if not text['r43_gates_reference_ratio'] else 'closed') +
            ': R4.3 must also require FE-1 reference cost rho_ref <= %.6f (block) on every panel platform' % float(ref_block_limit),
        'B8b_flat_band_operand': ('OPEN' if not text['r43_gates_worst_case_operand'] else 'closed') +
            ': R4.3 must gate r_FE at a 685-byte operand, or honest r_FE <= %.6f on this host' % float(corrected_gate),
        'B8c_single_check_grammar': ('OPEN' if not text['r4_cites_fe1_8_single_check_grammar'] else 'closed') +
            ': R4.1 per-input charge is sound only with FE-1.8 (exactly one check per 0xc4 input); cite it normatively',
        'B8d_arm64_panel': 'OPEN: T-0304-ARM64-RFE has not reported',
    }
    report = {
        'spec': 'SIT-BIP-0304 R4 fixed FE-1 charge: independent Red-Team closure audit',
        'status': 'PASS',
        'constants': {'B': B, 'H': H, 'K': round(float(K), 6), 'C_FE': C_FE, 'overhead_wu': ovh,
                      'w_fe_min': wmin, 'r_fe_x86': str(r_x86)},
        'b7_under_r4': {'disclosures': n_b7, 'weight_wu': w_b7, 'r4_charged_wu': b7_charged, 'rejected_all_nodes': True},
        'per_item_cover': {k: round(float(v), 6) for k, v in per_item.items()},
        'fd1_ratio': round(float(R_FD1), 6),
        'reference_limits': {'per_input': round(float(per_item['fe1_reference_cover']), 6),
                             'block_level': round(float(ref_block_limit), 6), 'max_references_per_block': n_ref},
        'enumeration': {'r_star_fe1': round(float(enum['r_star']), 6), 'argmin': [enum['nf'], enum['nd'], enum['ns']]},
        'counterfactual_two_disclosures_per_input': {'input_wu': w2, 'per_disclosure_wu': w2 / 2, 'inputs': n2,
                                                     'cpu_ratio_vs_H': round(float(cf_ratio), 4),
                                                     'blocked_by_fe1_8_four_item_rule': grammar},
        'honest_operands': {'keys': len(rows), 'op_bytes_min_median_max': [min(lens), honest_med, max(lens)],
                            'mean_r4_overcharge_wu': round(statistics.mean(r['r4_charge_wu'] - r['weight_wu'] for r in rows), 2),
                            'zero_slot_operands': sum(1 for r in rows if r['zero_slots'])},
        'native': {'pinned': nt['pinned'], 'stock_verify_ns_median': round(stock_ns, 1), 'stock_ns_all': nt['stock_ns_all'],
                   'decode_ns_median': {str(k): round(v, 1) for k, v in dec.items()},
                   'c_python_agreement_cases': nt['c_python_agreement_cases'], 'malformed_rejected': nt['malformed_rejected']},
        'band': {'alpha_ns_per_byte': round(alpha_ns, 4), 'alpha_stock_per_byte': float(alpha),
                 'weight_allowance_stock_per_byte': round(float(1 / K), 8),
                 'slope_within_weight_allowance': bool(slope_within_weight_allowance),
                 'band_delta_from_577': round(float(band_delta), 6),
                 'band_delta_from_honest_median': round(float(band_delta_from_honest), 6),
                 'band_corrected_r_fe_gate': round(float(corrected_gate), 6),
                 'x86_band_closed': bool(x86_band_closed)},
        'r4_text': text,
        'z3': zs, 'z3_version': z3.get_version_string(),
        'blockers': blockers,
        'inputs_sha256': {pp.name: sha(pp) for pp in (B7_PATH, FE1_PATH, R3A_PATH, R3_PATH, R4_PATH)},
        'scope': ('Decoder-only native timing on one host (bitwise decoder overstates the slope). '
                  'Full native FE-1 and reference verifiers and ARM64 are not measured here.'),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS: B7 closed by R4 (B7 block %d WU charged); open: reference gate rho_ref<=%.6f, flat-band gate r_FE<=%.6f, FE-1.8 citation, ARM64 panel'
          % (b7_charged, float(ref_block_limit), float(corrected_gate)))


if __name__ == '__main__':
    main()
