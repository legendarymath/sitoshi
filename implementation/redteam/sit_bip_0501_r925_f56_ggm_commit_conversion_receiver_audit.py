#!/usr/bin/env python3
'''Red-Team SR1-F56: time the four F36 receiver steps that no gate has measured, in the same run as H*.

F55 (Turn 1849) left 10.67 ms (stress) of D = 1,280,000 WU for seed opening, GGM expansion,
leaf commitments and field conversion. R9.25-b says a host passes iff ks_h + np_h <= 0.384.
This audit builds those steps in portable baseline-ISA C (own SHA-256, no SHA-NI, no AES):
  1. GGM seed opening: 16 punctured 256-leaf trees, children SHA256(side||seed)[:16], 247
     expansions per tree from the 8 opened siblings (Benchmarker SH16 layout);
  2. leaf commitments: SHA256(2||seed) for 255 leaves per tree, absorbed into the forest digest
     SHA256(3||4,096 leaf digests), with the hidden leaf digest taken from the opening;
  3. correction: XOR of each tree correction row into every column whose hidden bit is set,
     timed at the worst case (all 8 bits set in all 16 trees);
  4. field conversion: 128 column rows of 225,601 bits into 225,601 16-byte keys by 8x8 bit
     transposes.
The GGM leaf seeds feed the R9.18 ChaCha12 keystream directly. A Python oracle rebuilds every
tree, opening, leaf seed and forest digest; numpy checks conversion, correction and fold byte for
byte. Full receiver time t = X_c12 + fold + GGM/commit + correction + conversion + REST*s, with
REST the cited R9.16 4.0908 ms (quadratic checks, transcript, F48 XOR and gather, sighash)
scaled up by s = max(1, H*/209.77), never down. The verdict is a finding; the script fails only
on broken KATs or oracles. D is block space paid to miners, not a burn. 0 consensus bytes.
v0.9 unaffected.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import os
import platform
import random
import shutil
import subprocess
import sys
import tempfile
import time
import warnings
from fractions import Fraction as Fr
from pathlib import Path

warnings.filterwarnings('ignore')
import numpy as np  # noqa: E402
import z3  # noqa: E402

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
B = 4_000_000
GRID = 40_000
D = 1_280_000
E_BYTES = 453_891
E_R913 = 393_859
W_OLD, W_NEW = 195_590, 225_601
N = (W_NEW + 7) // 8
TREES, PER_TREE = 16, 255
LEAVES = TREES * PER_TREE
WORDS = ((W_NEW + 511) // 512) * 16
HOT_RING = 3
OPEN = 32 + 8 * 16
P_HIST_MS = Fr('209.77')
T_R916_MS = Fr('27.7651')
X_AES_HIST_MS = Fr('12.28')
NONPRG_HIST_MS = T_R916_MS - X_AES_HIST_MS
CHECKS_MS = Fr(W_NEW - 512) * Fr('11.51') / 10 ** 6
TRANSCRIPT_MS = Fr('0.2165') * Fr(E_BYTES, E_R913)
XOR_MS = Fr('0.5796') * Fr(W_NEW, W_OLD)
GATHER_MS = Fr('0.4904') * Fr(W_NEW, W_OLD)
SIGHASH_MS = Fr('0.0163')
REST_MS = CHECKS_MS + TRANSCRIPT_MS + XOR_MS + GATHER_MS + SIGHASH_MS
RESIDUAL_MS = NONPRG_HIST_MS - REST_MS
ENV_MAX = Fr(6, 5) * D / B
H_COUNT = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-SHA2-128s': 496}
SLH_ALIASES = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
ROUNDS = 7

fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def f(x, nd=4):
    return round(float(x), nd)


def sha(b):
    return hashlib.sha256(b).digest()


need(N == 28201 and WORDS == 7056 and LEAVES == 4080, 'fixture geometry changed')
need(RESIDUAL_MS > 0, 'non-PRG residual is not positive')
need(ENV_MAX == Fr(48, 125), 'envelope cap is not 0.384')

# ------------------------------------------------------------ 1. R9.18 reference keystream kernel
spec = importlib.util.spec_from_file_location('r918', str(ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r9_18_hardware_neutral_leaf_prg.py'))
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)
need(R.LEAVES == LEAVES and R.ROW == N, 'R9.18 fixture changed')

cpu = min(os.sched_getaffinity(0))
os.sched_setaffinity(0, {cpu})
need(os.sched_getaffinity(0) == {cpu}, 'affinity not applied')

td = tempfile.TemporaryDirectory()
tmp = Path(td.name)
arch, flags = R.arch_flags()
so = R.build(tmp, flags)
asm = R.asm_scan(tmp, flags)
lib = R.bind(ct.CDLL(so))
kat = R.kats(lib)
need(not asm['aes'] and not asm['pshufb'] and not asm['ymm'] and not asm['zmm'], 'ChaCha kernel uses non-baseline ISA: %s' % asm)

# ------------------------------------------------------------ 2. portable receiver steps (baseline ISA C)
C_SRC = r'''
#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <time.h>
#define W 225601
#define N 28201
#define T 16
#define LEAVES 4080
#define WORDS 7056
#define HOT_RING 3
static long long now(void) { struct timespec ts; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts); return (long long)ts.tv_sec * 1000000000LL + ts.tv_nsec; }
static const uint32_t K[64] = {
0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static const uint32_t IV[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
#define ROR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))
static void compress(uint32_t *h, const uint8_t *p) {
    uint32_t w[64], a, b, c, d, e, f, g, k, t1, t2;
    int i;
    for (i = 0; i < 16; ++i) w[i] = ((uint32_t)p[4*i] << 24) | ((uint32_t)p[4*i+1] << 16) | ((uint32_t)p[4*i+2] << 8) | (uint32_t)p[4*i+3];
    for (i = 16; i < 64; ++i) {
        uint32_t s0 = ROR(w[i-15], 7) ^ ROR(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = ROR(w[i-2], 17) ^ ROR(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    a = h[0]; b = h[1]; c = h[2]; d = h[3]; e = h[4]; f = h[5]; g = h[6]; k = h[7];
    for (i = 0; i < 64; ++i) {
        t1 = k + (ROR(e, 6) ^ ROR(e, 11) ^ ROR(e, 25)) + ((e & f) ^ (~e & g)) + K[i] + w[i];
        t2 = (ROR(a, 2) ^ ROR(a, 13) ^ ROR(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        k = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += k;
}
static void put(const uint32_t *h, uint8_t *out) {
    for (int i = 0; i < 8; ++i) { out[4*i] = (uint8_t)(h[i] >> 24); out[4*i+1] = (uint8_t)(h[i] >> 16); out[4*i+2] = (uint8_t)(h[i] >> 8); out[4*i+3] = (uint8_t)h[i]; }
}
typedef struct { uint32_t h[8]; uint8_t buf[64]; uint64_t len; unsigned fill; } sha_ctx;
static void sha_init(sha_ctx *c) { memcpy(c->h, IV, sizeof IV); c->len = 0; c->fill = 0; }
static void sha_update(sha_ctx *c, const uint8_t *p, size_t n) {
    c->len += n;
    while (n) {
        size_t take = 64 - c->fill;
        if (take > n) take = n;
        memcpy(c->buf + c->fill, p, take);
        c->fill += (unsigned)take; p += take; n -= take;
        if (c->fill == 64) { compress(c->h, c->buf); c->fill = 0; }
    }
}
static void sha_final(sha_ctx *c, uint8_t *out) {
    uint64_t bits = c->len * 8;
    c->buf[c->fill++] = 0x80;
    if (c->fill > 56) { memset(c->buf + c->fill, 0, 64 - c->fill); compress(c->h, c->buf); c->fill = 0; }
    memset(c->buf + c->fill, 0, 56 - c->fill);
    for (int i = 0; i < 8; ++i) c->buf[56 + i] = (uint8_t)(bits >> (56 - 8 * i));
    compress(c->h, c->buf);
    put(c->h, out);
}
static void tagged(uint8_t tag, const uint8_t *seed, uint8_t *out) {
    uint8_t blk[64];
    uint32_t h[8];
    memset(blk, 0, sizeof blk);
    blk[0] = tag; memcpy(blk + 1, seed, 16); blk[17] = 0x80; blk[63] = 0x88;
    memcpy(h, IV, sizeof IV);
    compress(h, blk);
    put(h, out);
}
void sha256_portable(const uint8_t *p, size_t n, uint8_t *out) { sha_ctx c; sha_init(&c); sha_update(&c, p, n); sha_final(&c, out); }
void tagged17(int tag, const uint8_t *seed, uint8_t *out) { tagged((uint8_t)tag, seed, out); }
typedef struct { sha_ctx forest; const uint8_t *open; int hidden; uint8_t *leaf; int nout; } rx_t;
static void visit(rx_t *r, int depth, const uint8_t *seed) {
    if (depth == 8) {
        uint8_t dg[32];
        if (!seed) { sha_update(&r->forest, r->open, 32); return; }
        tagged(2, seed, dg);
        sha_update(&r->forest, dg, 32);
        memcpy(r->leaf + 16 * (size_t)r->nout, seed, 16);
        r->nout++;
        return;
    }
    int hs = (r->hidden >> (7 - depth)) & 1;
    uint8_t kids[2][32];
    const uint8_t *ch[2] = {0, 0};
    if (seed) { tagged(0, seed, kids[0]); tagged(1, seed, kids[1]); ch[0] = kids[0]; ch[1] = kids[1]; }
    else ch[1 - hs] = r->open + 32 + 16 * depth;
    visit(r, depth + 1, ch[0]);
    visit(r, depth + 1, ch[1]);
}
long long ggm_commit(const uint8_t *openings, const uint8_t *hidden, uint8_t *leaf, uint8_t *forest) {
    long long t0 = now();
    rx_t r;
    const uint8_t tag = 3;
    sha_init(&r.forest); sha_update(&r.forest, &tag, 1);
    r.leaf = leaf; r.nout = 0;
    for (int t = 0; t < T; ++t) { r.open = openings + (size_t)t * (32 + 128); r.hidden = hidden[t]; visit(&r, 0, 0); }
    sha_final(&r.forest, forest);
    long long dt = now() - t0;
    return r.nout == LEAVES ? dt : -1;
}
long long correct(uint8_t *cols, const uint8_t *corr, const uint8_t *mask) {
    long long t0 = now();
    for (int t = 0; t < T; ++t)
        for (int bit = 0; bit < 8; ++bit)
            if ((mask[t] >> bit) & 1) {
                uint8_t *dst = cols + (size_t)(8 * t + bit) * N;
                const uint8_t *src = corr + (size_t)t * N;
                for (size_t i = 0; i < N; ++i) dst[i] ^= src[i];
            }
    return now() - t0;
}
long long convert(const uint8_t *cols, uint8_t *keys) {
    long long t0 = now();
    for (size_t o = 0; o < N; ++o) {
        for (int g = 0; g < 16; ++g) {
            uint64_t x = 0, y;
            for (int l = 0; l < 8; ++l) x |= (uint64_t)cols[(size_t)(8 * g + l) * N + o] << (8 * l);
            y = (x ^ (x >> 7)) & 0x00AA00AA00AA00AAULL; x = x ^ y ^ (y << 7);
            y = (x ^ (x >> 14)) & 0x0000CCCC0000CCCCULL; x = x ^ y ^ (y << 14);
            y = (x ^ (x >> 28)) & 0x00000000F0F0F0F0ULL; x = x ^ y ^ (y << 28);
            for (int c = 0; c < 8; ++c) { size_t row = 8 * o + c; if (row < W) keys[16 * row + g] = (uint8_t)(x >> (8 * c)); }
        }
    }
    return now() - t0;
}
static void fold_row(const uint32_t *restrict row, uint32_t *restrict suffix, uint32_t *restrict column) {
    for (unsigned j = 0; j < WORDS; ++j) { suffix[j] ^= row[j]; column[j] ^= suffix[j]; }
}
long long fold_run(const uint32_t *rows, int staged, uint32_t *suffix, uint32_t *columns) {
    long long t0 = now();
    for (unsigned tree = 0; tree < T; ++tree) {
        uint32_t *out = columns + (size_t)tree * 8 * WORDS;
        memset(out, 0, sizeof(uint32_t) * 8 * WORDS);
        memset(suffix, 0, sizeof(uint32_t) * WORDS);
        for (unsigned i = 255; i > 0; --i) {
            unsigned idx = staged ? (255 - i) : ((255 - i) % HOT_RING);
            fold_row(rows + (size_t)idx * WORDS, suffix, out + (size_t)__builtin_ctz(i) * WORDS);
        }
    }
    return now() - t0;
}
'''
cc = shutil.which('gcc') or shutil.which('cc')
if cc is None:
    print('FAIL: no C compiler')
    sys.exit(1)
csrc, cso, casm = tmp / 'f56.c', tmp / 'f56.so', tmp / 'f56.s'
csrc.write_text(C_SRC)
cflags = ['-O3', '-std=c11', '-fPIC']
if platform.machine() in ('x86_64', 'AMD64'):
    cflags.append('-march=x86-64')
bres = subprocess.run([cc, *cflags, '-shared', str(csrc), '-o', str(cso)], capture_output=True, text=True)
if bres.returncode != 0:
    print('FAIL: receiver build failed: ' + bres.stderr[-800:])
    sys.exit(1)
ares = subprocess.run([cc, *cflags, '-S', str(csrc), '-o', str(casm)], capture_output=True, text=True)
asm_txt = casm.read_text() if ares.returncode == 0 else ''
rx_asm = {'ymm': '%ymm' in asm_txt, 'zmm': '%zmm' in asm_txt, 'sha_ni': 'sha256rnds2' in asm_txt, 'aesenc': 'aesenc' in asm_txt}
need(ares.returncode == 0, 'receiver asm build failed')
need(not any(rx_asm.values()), 'receiver kernel uses non-baseline ISA: %s' % rx_asm)

X = ct.CDLL(str(cso))
VP, LL = ct.c_void_p, ct.c_longlong
X.sha256_portable.argtypes = [ct.c_char_p, ct.c_size_t, VP]
X.sha256_portable.restype = None
X.tagged17.argtypes = [ct.c_int, ct.c_char_p, VP]
X.tagged17.restype = None
X.ggm_commit.argtypes = [ct.c_char_p, ct.c_char_p, VP, VP]
X.ggm_commit.restype = LL
X.correct.argtypes = [VP, VP, ct.c_char_p]
X.correct.restype = LL
X.convert.argtypes = [VP, VP]
X.convert.restype = LL
X.fold_run.argtypes = [VP, ct.c_int, VP, VP]
X.fold_run.restype = LL

rng = random.Random(56)

# SHA-256 KATs against hashlib
d32 = np.zeros(32, dtype=np.uint8)
sha_kat = 0
for n in (0, 3, 17, 55, 56, 63, 64, 65, 119, 1000, 4097):
    msg = rng.randbytes(n)
    X.sha256_portable(msg, n, d32.ctypes.data)
    need(d32.tobytes() == sha(msg), 'portable SHA-256 KAT failed at length %d' % n)
    sha_kat += 1
for tag in (0, 1, 2, 3):
    seed = rng.randbytes(16)
    X.tagged17(tag, seed, d32.ctypes.data)
    need(d32.tobytes() == sha(bytes([tag]) + seed), 'tagged 17-byte SHA-256 KAT failed (tag %d)' % tag)
    sha_kat += 1

# portable vs hashlib SHA-256 throughput (context only)
hb = rng.randbytes(4 << 20)
pt, ht = [], []
for _ in range(3):
    t0 = time.thread_time_ns()
    X.sha256_portable(hb, len(hb), d32.ctypes.data)
    pt.append(time.thread_time_ns() - t0)
    t0 = time.thread_time_ns()
    hashlib.sha256(hb).digest()
    ht.append(time.thread_time_ns() - t0)
sha_ns_block = {'portable': f(Fr(min(pt), len(hb) // 64), 2), 'hashlib': f(Fr(min(ht), len(hb) // 64), 2)}


# GGM forest oracle (sender side, Python)
def make_forest(r):
    roots = [r.randbytes(16) for _ in range(TREES)]
    hidden = bytes(r.randrange(256) for _ in range(TREES))
    forest = hashlib.sha256(bytes([3]))
    openings, leaf_seeds = [], []
    for t in range(TREES):
        lv = [[roots[t]]]
        for _ in range(8):
            lv.append([sha(bytes([side]) + x)[:16] for x in lv[-1] for side in (0, 1)])
        h = hidden[t]
        for i, x in enumerate(lv[8]):
            forest.update(sha(bytes([2]) + x))
            if i != h:
                leaf_seeds.append(x)
        openings.append(sha(bytes([2]) + lv[8][h]) + b''.join(lv[dd][(h >> (8 - dd)) ^ 1] for dd in range(1, 9)))
    return b''.join(openings), hidden, b''.join(leaf_seeds), forest.digest()


openings, hidden, leaf_ref, forest_ref = make_forest(rng)
need(len(openings) == TREES * OPEN and len(leaf_ref) == LEAVES * 16, 'oracle sizes wrong')
leaf = np.zeros(LEAVES * 16, dtype=np.uint8)
forest = np.zeros(32, dtype=np.uint8)
ns = X.ggm_commit(openings, hidden, leaf.ctypes.data, forest.ctypes.data)
ggm_oracle = {'leaf_seeds_match': leaf.tobytes() == leaf_ref, 'forest_match': forest.tobytes() == forest_ref, 'ns_positive': ns > 0}
need(all(ggm_oracle.values()), 'GGM receiver disagrees with Python oracle: %s' % ggm_oracle)
leaf_seeds = leaf.tobytes()


def flip(b, off):
    x = bytearray(b)
    x[off] ^= 1
    return bytes(x)


leaf_t = np.zeros(LEAVES * 16, dtype=np.uint8)
forest_t = np.zeros(32, dtype=np.uint8)
ctrl = {}
for name, op, hd in (('sibling_seed', flip(openings, 5 * OPEN + 32 + 16 * 3), hidden),
                     ('hidden_digest', flip(openings, 7 * OPEN), hidden),
                     ('hidden_index', openings, flip(hidden, 2))):
    X.ggm_commit(op, hd, leaf_t.ctypes.data, forest_t.ctypes.data)
    ctrl[name] = forest_t.tobytes() != forest_ref
    need(ctrl[name], 'forest digest unchanged under ' + name)

# correction oracle
cols = np.frombuffer(rng.randbytes(128 * N), dtype=np.uint8).copy()
corr = np.frombuffer(rng.randbytes(TREES * N), dtype=np.uint8).copy()
ref = cols.reshape(128, N).copy()
for t in range(TREES):
    for bit in range(8):
        if (hidden[t] >> bit) & 1:
            ref[8 * t + bit] ^= corr.reshape(TREES, N)[t]
X.correct(cols.ctypes.data, corr.ctypes.data, hidden)
corr_ok = bool(np.array_equal(cols.reshape(128, N), ref))
need(corr_ok, 'correction kernel disagrees with numpy oracle')

# conversion oracle
keys = np.zeros(W_NEW * 16, dtype=np.uint8)
X.convert(cols.ctypes.data, keys.ctypes.data)
kref = np.packbits(np.unpackbits(cols.reshape(128, N), axis=1, bitorder='little')[:, :W_NEW].T, axis=1, bitorder='little').reshape(-1)
conv_ok = bool(np.array_equal(keys, kref) and keys.any())
need(conv_ok, 'field conversion disagrees with numpy oracle')

# fold oracle (F55 kernel, 3-row hot ring)
rows = np.frombuffer(rng.randbytes(PER_TREE * WORDS * 4), dtype=np.uint32).reshape(PER_TREE, WORDS).copy()
suffix = np.zeros(WORDS, dtype=np.uint32)
fcols = np.zeros(TREES * 8 * WORDS, dtype=np.uint32)
fold_oracle = {}
for staged in (True, False):
    X.fold_run(rows.ctypes.data, 1 if staged else 0, suffix.ctypes.data, fcols.ctypes.data)
    s_ = np.zeros(WORDS, dtype=np.uint32)
    c_ = np.zeros((8, WORDS), dtype=np.uint32)
    for i in range(255, 0, -1):
        s_ ^= rows[255 - i] if staged else rows[(255 - i) % HOT_RING]
        c_[(i & -i).bit_length() - 1] ^= s_
    got = fcols.reshape(TREES, 8, WORDS)
    ok = bool(np.array_equal(got[0], c_) and np.array_equal(got[TREES - 1], c_) and c_.any())
    fold_oracle['staged' if staged else 'hot'] = ok
    need(ok, 'fold kernel disagrees with numpy oracle (%s)' % ('staged' if staged else 'hot'))

# keystream on the receiver's own GGM leaf seeds
salt = bytes(range(16))
buf = ct.create_string_buffer(R.ROW)
acc = ct.c_uint64()


def ks(lanes):
    v = lib.chacha_expand(lanes, 12, leaf_seeds, salt, LEAVES, R.ROW, buf, ct.byref(acc))
    need(v > 0, 'chacha expand failed (%d lanes)' % lanes)
    return Fr(int(v), 10 ** 6)


ks(4)
ks(8)
MASK_ALL = bytes([255] * TREES)


def ms(v, label):
    need(v > 0, label + ' timer non-positive')
    return Fr(int(max(v, 1)), 10 ** 6)


# ------------------------------------------------------------ 3. honest blocks (liboqs, same core)
import oqs  # noqa: E402

en = set(oqs.get_enabled_sig_mechanisms())
slh = next((a for a in SLH_ALIASES if a in en), None)
need(slh is not None, 'no SLH-DSA-SHA2-128s mechanism enabled')
need('Falcon-padded-512' in en and 'ML-DSA-44' in en, 'Falcon-padded-512 / ML-DSA-44 not enabled')


def prep(mech, nkeys):
    sig = oqs.Signature(mech)
    items = []
    for i in range(nkeys):
        pk = sig.generate_keypair()
        msg = sha(b'SR1-F56 honest block ' + mech.encode() + bytes([i]))
        sg = sig.sign(msg)
        need(sig.verify(msg, sg, pk), mech + ' rejected a valid signature')
        need(not sig.verify(bytes([msg[0] ^ 1]) + msg[1:], sg, pk), mech + ' accepted a changed digest')
        items.append((msg, sg, pk))
    for m, sg, pk in items:
        sig.verify(m, sg, pk)
    return sig, items


def per_verify(sig, items, reps):
    t0 = time.thread_time_ns()
    for _ in range(reps):
        for m, sg, pk in items:
            sig.verify(m, sg, pk)
    return Fr(time.thread_time_ns() - t0, reps * len(items) * 10 ** 6)


schemes = {'ML-DSA-44': (prep('ML-DSA-44', 16), 4),
           'Falcon-padded-512': (prep('Falcon-padded-512', 16), 4),
           'SLH-DSA-SHA2-128s': (prep(slh, 3), 2) if slh else None}

# ------------------------------------------------------------ 4. interleaved rounds
rounds = []
order = ['ks', 'fold', 'ggm', 'corr', 'conv', 'ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s']
for r in range(ROUNDS):
    k = r % len(order)
    rec = {}
    for item in order[k:] + order[:k]:
        if item == 'ks':
            rec['c12_l4'] = ks(4)
            rec['c12_l8'] = ks(8)
        elif item == 'fold':
            rec['fold_hot'] = ms(X.fold_run(rows.ctypes.data, 0, suffix.ctypes.data, fcols.ctypes.data), 'fold')
            rec['fold_staged'] = ms(X.fold_run(rows.ctypes.data, 1, suffix.ctypes.data, fcols.ctypes.data), 'fold')
        elif item == 'ggm':
            rec['ggm'] = ms(X.ggm_commit(openings, hidden, leaf_t.ctypes.data, forest_t.ctypes.data), 'ggm')
        elif item == 'corr':
            rec['corr'] = ms(X.correct(cols.ctypes.data, corr.ctypes.data, MASK_ALL), 'correction')
        elif item == 'conv':
            rec['conv'] = ms(X.convert(cols.ctypes.data, keys.ctypes.data), 'conversion')
        elif schemes.get(item):
            (sig, items), reps = schemes[item]
            rec[item] = H_COUNT[item] * per_verify(sig, items, reps)
    rec['x_c12'] = min(rec['c12_l4'], rec['c12_l8'])
    blocks = {kk: rec[kk] for kk in H_COUNT if kk in rec}
    rec['h_anchor'] = max(blocks, key=lambda kk: blocks[kk])
    rec['hstar'] = blocks[rec['h_anchor']]
    rec['s'] = max(Fr(1), rec['hstar'] / P_HIST_MS)
    rec['np_meas'] = rec['ggm'] + rec['corr'] + rec['conv']
    rec['t_full'] = rec['x_c12'] + rec['fold_hot'] + rec['np_meas'] + REST_MS * rec['s']
    rec['ratio'] = rec['t_full'] / rec['hstar']
    rounds.append(rec)
need(forest_t.tobytes() == forest_ref, 'timed GGM run produced a different forest digest')


# ------------------------------------------------------------ 5. Z3 and panels
def exceeds(t_env, hstar):
    rho = Fr(6, 5) * hstar / B
    s = z3.Solver()
    e, leg = z3.Ints('e leg')
    s.add(e >= 0, leg >= 0, D * e + leg <= B)
    s.add(q(t_env) * z3.ToReal(e) + q(rho) * z3.ToReal(leg) > q(Fr(6, 5) * hstar))
    res = s.check()
    out = {'result': str(res)}
    if res == z3.sat:
        m = s.model()
        out['witness'] = {'envelopes': m[e].as_long(), 'filler_wu': m[leg].as_long()}
    return out


def panel(label, hstar, x_c12, fold, ggm, cor, conv, s):
    rest = REST_MS * s
    t = x_c12 + fold + ggm + cor + conv + rest
    rho = Fr(6, 5) * hstar / B
    allow = rho * D
    f55_room = allow - (x_c12 + fold + rest)
    new = ggm + cor + conv
    ks_h, np_h = x_c12 / hstar, (t - x_c12) / hstar
    dmin = ceil_fr(t / rho)
    d_prime = max(-(-dmin // GRID) * GRID, E_BYTES)
    out = {'label': label, 'hstar_ms': f(hstar), 'x_c12_ms': f(x_c12), 'fold_ms': f(fold), 'ggm_commit_ms': f(ggm),
           'correction_ms': f(cor), 'conversion_ms': f(conv), 'rest_scaled_ms': f(rest), 't_full_ms': f(t),
           'allowance_at_D_ms': f(allow), 'ks_h': f(ks_h, 5), 'np_h': f(np_h, 5), 'ks_plus_np': f(ks_h + np_h, 5),
           'cap': f(ENV_MAX, 5), 'f55_room_ms': f(f55_room), 'new_steps_ms': f(new),
           'new_steps_share_of_f55_room': f(new / f55_room) if f55_room > 0 else None,
           'room_left_ms': f(allow - t), 'old_residual_scaled_ms': f(RESIDUAL_MS * s),
           'old_residual_covers_fold_plus_new': bool(RESIDUAL_MS * s >= fold + new),
           'D_prime_wu_R925d': d_prime, 'z3_D_exceeds_1p2Hstar': exceeds(t, hstar)}
    out['holds'] = out['z3_D_exceeds_1p2Hstar']['result'] == 'unsat'
    out['r925b_pass'] = bool(ks_h + np_h <= ENV_MAX)
    need(out['holds'] == out['r925b_pass'], label + ': Z3 and R9.25-b disagree')
    return out


mr = sorted(rounds, key=lambda x: x['ratio'])[len(rounds) // 2]
med = panel('median-ratio round, cache-hot fold', mr['hstar'], mr['x_c12'], mr['fold_hot'], mr['ggm'], mr['corr'], mr['conv'], mr['s'])
stress = panel('stress: fastest H*, slowest keystream, slowest fold (hot or staged), slowest GGM/correction/conversion, largest s',
               min(x['hstar'] for x in rounds), max(x['x_c12'] for x in rounds),
               max(max(x['fold_hot'], x['fold_staged']) for x in rounds), max(x['ggm'] for x in rounds),
               max(x['corr'] for x in rounds), max(x['conv'] for x in rounds), max(x['s'] for x in rounds))

f36_closed = med['holds'] and stress['holds']
if f36_closed:
    verdict = ('F36 named steps measured and inside D: GGM/commit %.3f + correction %.3f + conversion %.3f ms (stress) use %.1f%% of F55 room; '
               'full receiver ks+np = %.5f (median), %.5f (stress) <= 0.384. The four untimed steps are closed on this host; REST stays on cited measured rates.'
               % (stress['ggm_commit_ms'], stress['correction_ms'], stress['conversion_ms'], 100 * (stress['new_steps_share_of_f55_room'] or 0),
                  med['ks_plus_np'], stress['ks_plus_np']))
elif med['holds']:
    verdict = ('F36 OPEN (margin): median ks+np %.5f fits 0.384 but stress %.5f does not; R9.25-d fallback D_prime = %d WU (stress).'
               % (med['ks_plus_np'], stress['ks_plus_np'], stress['D_prime_wu_R925d']))
else:
    verdict = ('SR1-F56 CONFIRMED: measured receiver ks+np = %.5f (median) exceeds 0.384; R9.25-d fallback D_prime = %d WU, which moves SR-1H off the three-carrier cliff.'
               % (med['ks_plus_np'], med['D_prime_wu_R925d']))

blockers = [] if f36_closed else ['SR1-F36/F56: measured receiver exceeds 0.384 H*; apply R9.25-d D_prime (see panels)']
blockers.append('W2-F1: SIT-BIP-0001 W2 lemma and T-005B admission must adopt W2-e (bound the PQ-charged share only; subtract stock BIP-340/ECDSA checks)')
nonblocking = ['T-0501-RH consumer-host shards reporting ks_h, np_h, r_h (pre-activation qualification, R9.25-b)',
               'REST (quadratic checks, transcript, F48 XOR/gather, sighash) cited from F43/F48/R9.16 measured rates, not re-timed here']

status = 'PASS' if not fails else 'FAIL'
out = {
    'audit': 'SR1-F56: GGM seed opening, leaf commitments, correction and field conversion timed against R9.25-b in the same run as H*',
    'cited': {'rest_ms': f(REST_MS), 'old_residual_ms': f(RESIDUAL_MS), 'nonprg_ms': f(NONPRG_HIST_MS)},
    'pinned_cpu': cpu, 'arch': arch, 'flags': flags, 'kat': kat, 'asm_scan': asm, 'receiver_asm': rx_asm, 'slh_mechanism': slh,
    'sha256_kats': sha_kat, 'sha256_ns_per_block': sha_ns_block,
    'oracles': {'ggm': ggm_oracle, 'ggm_controls_rejected': ctrl, 'correction': corr_ok, 'conversion': conv_ok, 'fold': fold_oracle},
    'work_counts': {'ggm_expansions': TREES * 247, 'tagged_sha_calls': TREES * (2 * 247 + 255), 'forest_leaf_digests': TREES * 256,
                    'transposes_8x8': N * 16, 'correction_rows_worst_case': TREES * 8},
    'rounds': [{'x_c12_ms': f(x['x_c12']), 'fold_hot_ms': f(x['fold_hot']), 'fold_staged_ms': f(x['fold_staged']), 'ggm_ms': f(x['ggm']),
                'corr_ms': f(x['corr']), 'conv_ms': f(x['conv']), 'blocks_ms': {kk: f(x[kk]) for kk in H_COUNT if kk in x},
                'hstar_anchor': x['h_anchor'], 's': f(x['s']), 't_full_ms': f(x['t_full']), 'ratio': f(x['ratio'], 5)} for x in rounds],
    'panels': {'median': med, 'stress': stress},
    'f36_named_steps_closed': f36_closed,
    'verdict': verdict,
    'remaining_release_blockers': blockers,
    'nonblocking_open_items': nonblocking,
    'scope': ('One pinned server core. Steps 1-4 in baseline-ISA C with a portable SHA-256 (asm scanned: no SHA-NI, AES, ymm, zmm). '
              'GGM layout = Benchmarker SH16 (SHA256(side||seed)[:16]). Components timed separately in interleaved rounds and summed, each cache-warm; '
              'correction at worst case (128 rows). Keystream = R9.18 ChaCha12 on the receiver GGM leaf seeds. REST cited and scaled up, never down. '
              'H* via liboqs Python (call overhead inflates H*, favouring D). No consumer CPUs. D is block space paid to miners, not a burn. v0.9 unaffected.'),
    'notes': notes,
    'fails': fails,
    'status': status,
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1, default=str))
print('%s: F56 median H* %.2f ms | ks %.5f + np %.5f = %.5f (cap 0.384) holds=%s | stress %.5f holds=%s | new steps stress %.3f ms of F55 room %.3f ms | oracles ggm=%s conv=%s corr=%s | F36 named steps closed=%s' % (
    status, med['hstar_ms'], med['ks_h'], med['np_h'], med['ks_plus_np'], med['holds'], stress['ks_plus_np'], stress['holds'],
    stress['new_steps_ms'], stress['f55_room_ms'], all(ggm_oracle.values()), conv_ok, corr_ok, f36_closed))
for m in fails:
    print('FAIL: ' + m)
td.cleanup()
sys.exit(0 if status == 'PASS' else 1)
