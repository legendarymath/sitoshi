#!/usr/bin/env python3
'''SIT-BIP-0501 R9.26: baseline-ISA REST timing for the F36 receiver gate (0 consensus bytes).

F56 (Turn 1863) closed four named receiver steps in portable C, same run as H*, but left REST
(quadratic checks, transcript, F48 XOR/gather, sighash) on the cited R9.16 4.0908 ms. Its two
largest terms rest on accelerated instructions:
  * quadratic checks: 225,089 x 11.51 ns from F43, which compiled with -mpclmul (PCLMULQDQ);
  * transcript: 0.2165 ms per 393,859 B (~0.55 ns/B), a SHA-NI-class SHA-256 rate.
R9.18 made the leaf PRG hardware-neutral (no AES). R9.26 applies the same rule to REST:
  R9.26-a F36 qualification times REST with baseline-ISA kernels (no PCLMULQDQ/PMULL, no
          SHA-NI/ARMv8-SHA2), in the same pinned run as H*.
  R9.26-b checks = 4 GF(2^128) multiplies per column (K_a*K_b + Delta*K_c, chi-weighted
          accumulate, chi power step), at least a QuickSilver degree-2 verifier's work; transcript =
          portable SHA-256 over E = 453,891 B. XOR/gather/sighash stay cited (scaled by s).
  R9.26-c corrected total = F56 published ks+np - REST/209.77 (smallest share F56 can have
          subtracted, so conservative) + same-run baseline REST/H*. Overrun applies R9.25-d D'
          mechanically; no other constant moves.
The verdict is a finding; the script fails only on broken KATs/oracles. v1.1 unaffected.
'''
import ctypes as ct
import hashlib
import json
import os
import platform
import random
import shutil
import statistics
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
B, GRID, D = 4_000_000, 40_000, 1_280_000
E_BYTES, E_R913 = 453_891, 393_859
W_OLD, W_NEW = 195_590, 225_601
NCHK = W_NEW - 512
STD23_OFFSET = 1_320_469 - D
P_HIST = Fr('209.77')
CHECKS_MS = Fr(NCHK) * Fr('11.51') / 10 ** 6
TRANSCRIPT_MS = Fr('0.2165') * Fr(E_BYTES, E_R913)
XOR_MS = Fr('0.5796') * Fr(W_NEW, W_OLD)
GATHER_MS = Fr('0.4904') * Fr(W_NEW, W_OLD)
SIGHASH_MS = Fr('0.0163')
REST_MS = CHECKS_MS + TRANSCRIPT_MS + XOR_MS + GATHER_MS + SIGHASH_MS
OTHER_MS = XOR_MS + GATHER_MS + SIGHASH_MS
ENV_MAX = Fr(6, 5) * D / B
REST_SHARE_MIN = REST_MS / P_HIST
F56 = {'median': Fr('0.36295'), 'stress': Fr('0.37184')}
H_COUNT = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-SHA2-128s': 496}
SLH_ALIASES = ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple']
ROUNDS = 5
M64 = (1 << 64) - 1
POLY = (1 << 128) | 0x87
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def log(m):
    print('[r9.26 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def f(x, nd=6):
    return round(float(x), nd)


need(ENV_MAX == Fr(48, 125), 'cap is not 0.384')
need(abs(REST_MS - Fr('4.0908')) < Fr(5, 10000), 'cited REST no longer 4.0908 ms')


def gf_py(a, b):
    p = 0
    while b:
        if b & 1:
            p ^= a
        a <<= 1
        b >>= 1
    for i in range(p.bit_length() - 1, 127, -1):
        if (p >> i) & 1:
            p ^= POLY << (i - 128)
    return p


C_SRC = r'''
#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <time.h>
#ifdef USE_PCLMUL
#include <emmintrin.h>
#include <wmmintrin.h>
#endif
static int64_t now_ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return (int64_t)t.tv_sec*1000000000LL+t.tv_nsec;}
#ifdef USE_PCLMUL
static inline void clmul128(const uint64_t*a,const uint64_t*b,uint64_t*p){
  __m128i A=_mm_loadu_si128((const __m128i*)a),Bv=_mm_loadu_si128((const __m128i*)b);
  __m128i lo=_mm_clmulepi64_si128(A,Bv,0x00),hi=_mm_clmulepi64_si128(A,Bv,0x11);
  __m128i mi=_mm_xor_si128(_mm_clmulepi64_si128(A,Bv,0x01),_mm_clmulepi64_si128(A,Bv,0x10));
  uint64_t l[2],h[2],m[2];
  _mm_storeu_si128((__m128i*)l,lo);_mm_storeu_si128((__m128i*)h,hi);_mm_storeu_si128((__m128i*)m,mi);
  p[0]=l[0];p[1]=l[1]^m[0];p[2]=h[0]^m[1];p[3]=h[1];
}
#else
static inline uint64_t bmul32(uint32_t x,uint32_t y){
  uint64_t x0=x&0x11111111u,x1=x&0x22222222u,x2=x&0x44444444u,x3=x&0x88888888u;
  uint64_t y0=y&0x11111111u,y1=y&0x22222222u,y2=y&0x44444444u,y3=y&0x88888888u;
  uint64_t z0=(x0*y0)^(x1*y3)^(x2*y2)^(x3*y1);
  uint64_t z1=(x0*y1)^(x1*y0)^(x2*y3)^(x3*y2);
  uint64_t z2=(x0*y2)^(x1*y1)^(x2*y0)^(x3*y3);
  uint64_t z3=(x0*y3)^(x1*y2)^(x2*y1)^(x3*y0);
  return (z0&0x1111111111111111ULL)|(z1&0x2222222222222222ULL)|(z2&0x4444444444444444ULL)|(z3&0x8888888888888888ULL);
}
static inline void clmul64(uint64_t a,uint64_t b,uint64_t*lo,uint64_t*hi){
  uint32_t a0=(uint32_t)a,a1=(uint32_t)(a>>32),b0=(uint32_t)b,b1=(uint32_t)(b>>32);
  uint64_t m0=bmul32(a0,b0),m2=bmul32(a1,b1),m1=bmul32(a0^a1,b0^b1)^m0^m2;
  *lo=m0^(m1<<32);*hi=m2^(m1>>32);
}
static inline void clmul128(const uint64_t*a,const uint64_t*b,uint64_t*p){
  uint64_t l0,h0,l1,h1,l2,h2;
  clmul64(a[0],b[0],&l0,&h0);clmul64(a[1],b[1],&l2,&h2);clmul64(a[0]^a[1],b[0]^b[1],&l1,&h1);
  l1^=l0^l2;h1^=h0^h2;
  p[0]=l0;p[1]=h0^l1;p[2]=l2^h1;p[3]=h2;
}
#endif
static inline void gf_mul(const uint64_t*a,const uint64_t*b,uint64_t*r){
  uint64_t p[4];clmul128(a,b,p);
  uint64_t p2=p[2],p3=p[3];
  uint64_t t0=p2^(p2<<1)^(p2<<2)^(p2<<7);
  uint64_t t1=p3^(p3<<1)^(p3<<2)^(p3<<7)^(p2>>63)^(p2>>62)^(p2>>57);
  uint64_t t2=(p3>>63)^(p3>>62)^(p3>>57);
  t0^=t2^(t2<<1)^(t2<<2)^(t2<<7);
  r[0]=p[0]^t0;r[1]=p[1]^t1;
}
void gfmul_ext(const uint64_t*a,const uint64_t*b,uint64_t*r){gf_mul(a,b,r);}
static void check_core(const uint64_t*ka,const uint64_t*kb,const uint64_t*kc,const uint64_t*delta,const uint64_t*chi,long n,uint64_t*acc){
  uint64_t c[2]={chi[0],chi[1]},A[2]={0,0},t1[2],t2[2],t3[2];
  for(long j=0;j<n;j++){
    gf_mul(ka+2*j,kb+2*j,t1);gf_mul(kc+2*j,delta,t2);t1[0]^=t2[0];t1[1]^=t2[1];
    gf_mul(t1,c,t3);A[0]^=t3[0];A[1]^=t3[1];
    gf_mul(c,chi,t2);c[0]=t2[0];c[1]=t2[1];
  }
  acc[0]=A[0];acc[1]=A[1];
}
void check_ext(const uint64_t*ka,const uint64_t*kb,const uint64_t*kc,const uint64_t*d,const uint64_t*chi,long n,uint64_t*acc){check_core(ka,kb,kc,d,chi,n,acc);}
int64_t check_time(const uint64_t*ka,const uint64_t*kb,const uint64_t*kc,const uint64_t*d,const uint64_t*chi,long n,uint64_t*acc){int64_t t=now_ns();check_core(ka,kb,kc,d,chi,n,acc);return now_ns()-t;}
static const uint32_t K256[64]={
0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
#define ROR(x,n) (((x)>>(n))|((x)<<(32-(n))))
static void sha_block(uint32_t*h,const uint8_t*p){
  uint32_t w[64];int i;
  for(i=0;i<16;i++)w[i]=((uint32_t)p[4*i]<<24)|((uint32_t)p[4*i+1]<<16)|((uint32_t)p[4*i+2]<<8)|p[4*i+3];
  for(i=16;i<64;i++){uint32_t s0=ROR(w[i-15],7)^ROR(w[i-15],18)^(w[i-15]>>3);uint32_t s1=ROR(w[i-2],17)^ROR(w[i-2],19)^(w[i-2]>>10);w[i]=w[i-16]+s0+w[i-7]+s1;}
  uint32_t a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
  for(i=0;i<64;i++){uint32_t S1=ROR(e,6)^ROR(e,11)^ROR(e,25);uint32_t ch=(e&f)^(~e&g);uint32_t t1=hh+S1+ch+K256[i]+w[i];
    uint32_t S0=ROR(a,2)^ROR(a,13)^ROR(a,22);uint32_t mj=(a&b)^(a&c)^(b&c);uint32_t t2=S0+mj;
    hh=g;g=f;f=e;e=d+t1;d=c;c=b;b=a;a=t1+t2;}
  h[0]+=a;h[1]+=b;h[2]+=c;h[3]+=d;h[4]+=e;h[5]+=f;h[6]+=g;h[7]+=hh;
}
void sha256_ext(const uint8_t*m,size_t n,uint8_t*out){
  uint32_t h[8]={0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
  size_t i=0;for(;i+64<=n;i+=64)sha_block(h,m+i);
  uint8_t buf[128];size_t r=n-i;memcpy(buf,m+i,r);buf[r]=0x80;size_t tot=(r+9<=64)?64:128;
  memset(buf+r+1,0,tot-r-1);uint64_t bits=(uint64_t)n*8;int k;
  for(k=0;k<8;k++)buf[tot-1-k]=(uint8_t)(bits>>(8*k));
  sha_block(h,buf);if(tot==128)sha_block(h,buf+64);
  for(k=0;k<8;k++){out[4*k]=(uint8_t)(h[k]>>24);out[4*k+1]=(uint8_t)(h[k]>>16);out[4*k+2]=(uint8_t)(h[k]>>8);out[4*k+3]=(uint8_t)h[k];}
}
int64_t sha_time(const uint8_t*m,size_t n,uint8_t*out){int64_t t=now_ns();sha256_ext(m,n,out);return now_ns()-t;}
'''

x86 = platform.machine() in ('x86_64', 'AMD64')
try:
    cpuflags = Path('/proc/cpuinfo').read_text().split()
except OSError:
    cpuflags = []
has_pclmul = x86 and 'pclmulqdq' in cpuflags
cpu = min(os.sched_getaffinity(0))
os.sched_setaffinity(0, {cpu})
need(os.sched_getaffinity(0) == {cpu}, 'affinity not applied')

td = tempfile.TemporaryDirectory()
tmp = Path(td.name)
(tmp / 'r926.c').write_text(C_SRC)
cc = shutil.which('gcc') or shutil.which('cc')


def build(name, extra):
    so = tmp / (name + '.so')
    r = subprocess.run([cc, '-O2', '-std=c99', '-fPIC', '-shared', *extra, str(tmp / 'r926.c'), '-o', str(so)], capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit('build %s failed: %s' % (name, r.stderr[-2000:]))
    return so


def bind(so):
    lib = ct.CDLL(str(so))
    lib.gfmul_ext.argtypes = [ct.c_void_p] * 3
    lib.gfmul_ext.restype = None
    args = [ct.c_void_p] * 5 + [ct.c_long, ct.c_void_p]
    lib.check_ext.argtypes = args
    lib.check_ext.restype = None
    lib.check_time.argtypes = args
    lib.check_time.restype = ct.c_int64
    lib.sha256_ext.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p]
    lib.sha256_ext.restype = None
    lib.sha_time.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p]
    lib.sha_time.restype = ct.c_int64
    return lib


base_so = build('base', ['-mno-pclmul', '-mno-sha', '-mno-aes'] if x86 else [])
libs = {'baseline': bind(base_so)}
if has_pclmul:
    libs['pclmul'] = bind(build('pclmul', ['-msse2', '-mpclmul', '-DUSE_PCLMUL']))
asm = {}
if shutil.which('objdump'):
    dis = subprocess.run(['objdump', '-d', str(base_so)], capture_output=True, text=True).stdout
    asm = {'pclmul': 'pclmul' in dis, 'sha_ni': 'sha256rnds' in dis, 'aes': 'aesenc' in dis, 'pmull': 'pmull' in dis}
    need(not any(asm.values()), 'baseline build contains accelerated instructions: %s' % asm)
else:
    notes.append('objdump missing; ISA scan skipped')
log('built %s on %s (pclmul=%s)' % (list(libs), platform.machine(), has_pclmul))


def u2(x):
    return np.array([x & M64, x >> 64], dtype=np.uint64)


def from2(a):
    return int(a[0]) | (int(a[1]) << 64)


# ---------------------------------------------------------------- KATs and oracles
rr = random.Random(926)
pairs = [(0, 1), (1, 1), ((1 << 128) - 1, (1 << 128) - 1), (1 << 127, 1 << 127), (1 << 127, 2)]
pairs += [(rr.getrandbits(128), rr.getrandbits(128)) for _ in range(2000)]
gf_mism = {k: 0 for k in libs}
out = np.zeros(2, dtype=np.uint64)
for a, b in pairs:
    ref = gf_py(a, b)
    A, Bv = u2(a), u2(b)
    for k, lib in libs.items():
        lib.gfmul_ext(A.ctypes.data, Bv.ctypes.data, out.ctypes.data)
        gf_mism[k] += from2(out) != ref
for k, v in gf_mism.items():
    need(v == 0, '%s GF(2^128) multiply disagrees with Python oracle on %d pairs' % (k, v))


def rand_keys(rng, n):
    return np.frombuffer(rng.bytes(n * 16), dtype=np.uint64).reshape(n, 2).copy()


rng = np.random.default_rng(926)
n_or = 300
ka_s, kb_s, kc_s = rand_keys(rng, n_or), rand_keys(rng, n_or), rand_keys(rng, n_or)
delta_i, chi_i = rr.getrandbits(128) | 1, rr.getrandbits(128) | 1
delta, chi = u2(delta_i), u2(chi_i)
acc_ref, c = 0, chi_i
for j in range(n_or):
    bj = gf_py(from2(ka_s[j]), from2(kb_s[j])) ^ gf_py(from2(kc_s[j]), delta_i)
    acc_ref ^= gf_py(bj, c)
    c = gf_py(c, chi_i)
for k, lib in libs.items():
    lib.check_ext(ka_s.ctypes.data, kb_s.ctypes.data, kc_s.ctypes.data, delta.ctypes.data, chi.ctypes.data, n_or, out.ctypes.data)
    need(from2(out) == acc_ref, '%s check accumulator disagrees with Python oracle' % k)
sha_mism = 0
dig = ct.create_string_buffer(32)
for n in list(range(0, 200)) + [1000, 4096, 65537]:
    m = rr.randbytes(n)
    libs['baseline'].sha256_ext(m, n, dig)
    sha_mism += dig.raw != hashlib.sha256(m).digest()
need(sha_mism == 0, 'portable SHA-256 disagrees with hashlib on %d lengths' % sha_mism)
log('KAT gf %s | check oracle n=%d | sha mism %d' % (gf_mism, n_or, sha_mism))

# ---------------------------------------------------------------- full fixtures
ka, kb, kc = rand_keys(rng, NCHK), rand_keys(rng, NCHK), rand_keys(rng, NCHK)
transcript = np.frombuffer(rng.bytes(E_BYTES), dtype=np.uint8).copy()
tr_ref = hashlib.sha256(transcript.tobytes()).digest()
accs = {}
for k, lib in libs.items():
    lib.check_ext(ka.ctypes.data, kb.ctypes.data, kc.ctypes.data, delta.ctypes.data, chi.ctypes.data, NCHK, out.ctypes.data)
    accs[k] = from2(out)
if 'pclmul' in accs:
    need(accs['pclmul'] == accs['baseline'], 'full-width accumulator differs between PCLMUL and baseline')

# ---------------------------------------------------------------- H* (liboqs, same core)
import oqs  # noqa: E402

en = set(oqs.get_enabled_sig_mechanisms())
slh = next((a for a in SLH_ALIASES if a in en), None)
need(slh is not None and 'ML-DSA-44' in en and 'Falcon-padded-512' in en, 'required liboqs mechanisms missing')


def prep(mech, n):
    items = []
    for i in range(n):
        s = oqs.Signature(mech)
        pk = s.generate_keypair()
        m = hashlib.sha256(b'SIT-BIP-0501 R9.26 ' + mech.encode() + bytes([i])).digest()
        items.append((m, s.sign(m), pk))
    v = oqs.Signature(mech)
    need(all(v.verify(m, sg, pk) for m, sg, pk in items), mech + ': base signatures fail')
    return v, items


schemes = {'ML-DSA-44': (prep('ML-DSA-44', 8), 16), 'Falcon-padded-512': (prep('Falcon-padded-512', 8), 16),
           'SLH-DSA-SHA2-128s': (prep(slh, 3), 8)}
log('liboqs fixtures ready (SLH alias %s)' % slh)


def per_verify_ms(v, items, reps):
    ok = True
    t = time.perf_counter()
    for _ in range(reps):
        for m, sg, pk in items:
            ok &= v.verify(m, sg, pk)
    dt = time.perf_counter() - t
    need(ok, 'verify failed during timing')
    return dt * 1000.0 / (reps * len(items))


def t_check(lib):
    ns = lib.check_time(ka.ctypes.data, kb.ctypes.data, kc.ctypes.data, delta.ctypes.data, chi.ctypes.data, NCHK, out.ctypes.data)
    need(from2(out) == accs['baseline'], 'timed accumulator changed')
    return ns / 1e6


for lib in libs.values():
    t_check(lib)
libs['baseline'].sha_time(transcript.ctypes.data, E_BYTES, dig)
rounds = []
for r in range(ROUNDS):
    rec = {}
    for cls, ((v, items), reps) in schemes.items():
        rec[cls] = H_COUNT[cls] * per_verify_ms(v, items, reps)
    rec['chk_base'] = t_check(libs['baseline'])
    if 'pclmul' in libs:
        rec['chk_pclmul'] = t_check(libs['pclmul'])
    rec['sha_base'] = libs['baseline'].sha_time(transcript.ctypes.data, E_BYTES, dig) / 1e6
    need(dig.raw == tr_ref, 'timed transcript digest wrong')
    t = time.perf_counter()
    hashlib.sha256(transcript.tobytes()).digest()
    rec['sha_lib'] = (time.perf_counter() - t) * 1000.0
    blocks = {k: rec[k] for k in H_COUNT}
    rec['h_anchor'] = max(blocks, key=blocks.get)
    rec['hstar'] = blocks[rec['h_anchor']]
    rec['s'] = max(1.0, rec['hstar'] / float(P_HIST))
    rec['rest_base'] = rec['chk_base'] + rec['sha_base'] + float(OTHER_MS) * rec['s']
    rec['rest_base_ratio'] = rec['rest_base'] / rec['hstar']
    if 'chk_pclmul' in rec:
        rec['rest_pclmul'] = rec['chk_pclmul'] + rec['sha_lib'] + float(OTHER_MS) * rec['s']
        rec['rest_pclmul_ratio'] = rec['rest_pclmul'] / rec['hstar']
    rounds.append(rec)
    log('round %d: H* %.2f ms (%s) | checks base %.3f pclmul %s | sha base %.3f lib %.3f ms' % (
        r + 1, rec['hstar'], rec['h_anchor'], rec['chk_base'], ('%.3f' % rec['chk_pclmul']) if 'chk_pclmul' in rec else '-',
        rec['sha_base'], rec['sha_lib']))


# ---------------------------------------------------------------- panels
def d_prime(total):
    dmin = ceil_fr(Fr(total) * B / Fr(6, 5))
    return max(E_BYTES, -(-dmin // GRID) * GRID)


def exceeds(r, dv):
    s = z3.Solver()
    e, leg = z3.Ints('e leg')
    s.add(e >= 0, leg >= 0, dv * e + leg <= B)
    s.add(q(r) * z3.ToReal(e) + q(Fr(6, 5) / B) * z3.ToReal(leg) > q(Fr(6, 5)))
    return str(s.check())


def panel(profile, key_chk, key_sha):
    if not all(key_chk in x for x in rounds):
        return None
    med = Fr(statistics.median([x['rest_%s_ratio' % profile] for x in rounds]))
    stress = Fr(max(x[key_chk] for x in rounds) + max(x[key_sha] for x in rounds)
                + float(OTHER_MS) * max(x['s'] for x in rounds)) / Fr(min(x['hstar'] for x in rounds))
    res = {}
    for lab, pub, rest in (('median', F56['median'], med), ('stress', F56['stress'], stress)):
        tot = pub - REST_SHARE_MIN + rest
        dp = d_prime(tot)
        res[lab] = {'f56_published': f(pub, 5), 'cited_rest_share_removed': f(REST_SHARE_MIN, 6), 'rest_ratio_same_run': f(rest, 6),
                    'corrected_ks_plus_np': f(tot, 5), 'cap': 0.384, 'passes': bool(tot <= ENV_MAX),
                    'z3_at_D': exceeds(tot, D), 'D_prime_wu': dp, 'z3_at_D_prime': exceeds(tot, dp),
                    'std23_per_block_at_D_prime': B // (dp + STD23_OFFSET) if dp + STD23_OFFSET <= B else 0}
        need((res[lab]['z3_at_D'] == 'unsat') == res[lab]['passes'], profile + '/' + lab + ': Z3 and cap disagree')
        need(res[lab]['z3_at_D_prime'] == 'unsat', profile + '/' + lab + ': D_prime does not restore 1.2x')
    return res


med = lambda k: statistics.median([x[k] for x in rounds])  # noqa: E731
panels = {'baseline_isa': panel('base', 'chk_base', 'sha_base')}
if has_pclmul:
    panels['pclmul_reference'] = panel('pclmul', 'chk_pclmul', 'sha_lib')
term = {'checks_base_ms': f(med('chk_base'), 4), 'checks_base_ns_per_check': f(med('chk_base') * 1e6 / NCHK, 3),
        'checks_cited_ms': f(CHECKS_MS, 4), 'transcript_base_ms': f(med('sha_base'), 4),
        'transcript_base_ns_per_byte': f(med('sha_base') * 1e6 / E_BYTES, 3), 'transcript_cited_ms': f(TRANSCRIPT_MS, 4),
        'transcript_hashlib_ms': f(med('sha_lib'), 4), 'other_cited_ms_unscaled': f(OTHER_MS, 4),
        'hstar_median_ms': f(med('hstar'), 3), 'h_anchor': statistics.mode([x['h_anchor'] for x in rounds]),
        'rest_base_median_ms': f(med('rest_base'), 4), 'rest_cited_ms': f(REST_MS, 4)}
if has_pclmul:
    term['checks_pclmul_ms'] = f(med('chk_pclmul'), 4)
    term['checks_pclmul_ns_per_check'] = f(med('chk_pclmul') * 1e6 / NCHK, 3)
    term['baseline_over_pclmul_checks_x'] = f(med('chk_base') / med('chk_pclmul'), 3)
    notes.append('PCLMUL kernel at %.2f ns/check vs F43 11.51 ns: ratio >1 means R9.26-b over-counts check work (conservative).'
                 % term['checks_pclmul_ns_per_check'])
need(med('hstar') >= float(P_HIST) * 0.5, 'H* implausibly small')

bp = panels['baseline_isa']
if bp['median']['passes'] and bp['stress']['passes']:
    verdict = 'PASS_BASELINE'
    vtext = 'F36 closes on this host including REST at baseline ISA: corrected ks+np %.5f (median), %.5f (stress) <= 0.384. D stays 1,280,000 WU.' % (
        bp['median']['corrected_ks_plus_np'], bp['stress']['corrected_ks_plus_np'])
else:
    verdict = 'APPLY_R925D'
    vtext = 'Baseline-ISA REST pushes ks+np to %.5f (median), %.5f (stress) > 0.384 on this host. R9.25-d applies: D_prime = %d WU (%d std23 carriers per block).' % (
        bp['median']['corrected_ks_plus_np'], bp['stress']['corrected_ks_plus_np'], bp['stress']['D_prime_wu'], bp['stress']['std23_per_block_at_D_prime'])

rule_text = {
    'R9.26-a': 'F36 qualification times REST with baseline-ISA kernels (no PCLMULQDQ/PMULL, no SHA-NI/ARMv8-SHA2, no AES), in the same pinned run as H*, matching R9.18. Consumer nodes without crypto extensions are in scope.',
    'R9.26-b': 'Quadratic checks are charged as 4 GF(2^128) multiplies per column over %d columns; the transcript as portable SHA-256 over E = %d B. XOR, gather and sighash remain the cited R9.16 terms scaled by s = max(1, H*/209.77).' % (NCHK, E_BYTES),
    'R9.26-c': 'Corrected total = F56 published ks+np - REST/209.77 + same-run baseline REST/H*. If it exceeds 0.384, R9.25-d sets D_prime mechanically; nothing else changes. Only SR-1 is affected; v1.1 is not.',
}
status = 'PASS' if not fails else 'FAIL'
result = {
    'spec': 'SIT-BIP-0501 R9.26: baseline-ISA REST timing for F36; 0 consensus bytes',
    'host': {'machine': platform.machine(), 'core': cpu, 'pclmul_available': has_pclmul, 'baseline_asm_scan': asm},
    'kat': {'gf_mismatches': gf_mism, 'check_oracle_n': n_or, 'sha_mismatches': sha_mism, 'full_width_acc_equal': len(set(accs.values())) == 1},
    'terms': term, 'panels': panels, 'verdict': verdict, 'verdict_text': vtext, 'rule_text': rule_text,
    'rounds': [{k: (round(v, 4) if isinstance(v, float) else v) for k, v in x.items()} for x in rounds],
    'scope': 'One pinned core; H* via liboqs Python (call overhead inflates H*, favouring a pass, as in F54/F56). Check kernel over-approximates a QuickSilver degree-2 verifier; transcript assumed SHA-256. XOR/gather/sighash cited. Non-REST share taken from F56 published ratios with the minimum cited REST share removed (conservative).',
    'notes': notes, 'fails': fails, 'status': status, 'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(result, indent=1, default=str))
print('%s: R9.26 | checks base %.3f ms (%.2f ns/chk) vs cited %.3f | sha base %.3f ms vs cited %.3f | H* %.2f ms | corrected ks+np base med %.5f stress %.5f (cap 0.384) | %s | %.1f s' % (
    status, term['checks_base_ms'], term['checks_base_ns_per_check'], term['checks_cited_ms'], term['transcript_base_ms'],
    term['transcript_cited_ms'], term['hstar_median_ms'], bp['median']['corrected_ks_plus_np'], bp['stress']['corrected_ks_plus_np'],
    verdict, time.time() - T0))
sys.exit(0 if status == 'PASS' else 1)
