#!/usr/bin/env python3
'''SIT-BIP-0501 R10.1: apply the pre-registered R9.25-d fallback after R9.26 (0 wire bytes; D moves, nothing else).

R10-d froze the SR-1H table and named exactly two ways it may change before activation. Trigger (i) fired in
Turn 1968: with REST timed at baseline ISA (no PCLMULQDQ, no SHA-NI), corrected ks+np was 0.61061 (median)
and 0.62130 (stress), above the 0.384 receiver cap. R9.25-d is mechanical:
  D' = max(E, grid_ceil(4,000,000 * r_h / 1.2)), r_h = the binding (stress) host value.
This file (a) derives D' from the archived Turn 1968 figures, robust to their 5-decimal rounding, and takes the
max with a live R9.26 rerun; (b) restates the canonical charge D' + 533 + 1,664(n+1) and its capacity;
(c) proves with Z3 that every block stays <= 1.2 H* at D', and that the measured host breaks 1.2 H* at the old D
and one grid step below D'; (d) adds an informative, non-normative panel: a baseline-ISA check kernel computing
the identical accumulator with 1 general and 2 fixed-element GF(2^128) multiplies per column (Horner plus
batched Delta), checked bit-for-bit against R9.26's 4-multiply kernel and the R9.26 Python oracle.
D' is block space paid to miners, not a burn. v1.1 unaffected.
'''
import ctypes as ct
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
ROOT = Path(__file__).resolve().parents[2]
R926 = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r9_26_baseline_isa_rest_timing.py'
B, GRID = 4_000_000, 40_000
D_OLD, SK, UC, CL, US, NM, STD, E_BYTES = 1_280_000, 533, 1664, 239, 1425, 255, 23, 453_891
SIX5 = Fr(6, 5)
W_OLD, W_NEW = 195_590, 225_601
NCHK = W_NEW - 512
P_HIST = Fr('209.77')
OTHER_MS = (Fr('0.5796') + Fr('0.4904')) * Fr(W_NEW, W_OLD) + Fr('0.0163')
REST_MS = Fr(NCHK) * Fr('11.51') / 10 ** 6 + Fr('0.2165') * Fr(E_BYTES, 393_859) + OTHER_MS
REST_SHARE_MIN = REST_MS / P_HIST
F56 = {'median': Fr('0.36295'), 'stress': Fr('0.37184')}
T1968 = {'median': Fr('0.61061'), 'stress': Fr('0.62130')}
T1968_TERMS = {'checks_base_ms': 49.669, 'transcript_base_ms': 1.881, 'hstar_median_ms': 197.57}
HALF = Fr(5, 10 ** 6)
R_MAX, FILL = SIX5 * UC / B, SIX5 / B
ENV_OLD = SIX5 * D_OLD / B
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
POLY = (1 << 128) | 0x87
ROUNDS = 7
fails, notes = [], []


def need(c, m):
    if not c:
        fails.append(m)


def log(m):
    print('[r10.1 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def f(x, nd=6):
    return round(float(x), nd)


def d_prime(r):
    dmin = ceil_fr(Fr(r) * B / SIX5)
    return max(E_BYTES, -(-dmin // GRID) * GRID)


def charge(n, d):
    return d + SK + UC * (n + 1)


def find_json(s, key):
    dec = json.JSONDecoder()
    i = 0
    while True:
        i = s.find('{', i)
        if i < 0:
            return None
        try:
            j, _ = dec.raw_decode(s[i:])
            if isinstance(j, dict) and key in j:
                return j
        except ValueError:
            pass
        i += 1


need(CL + US == UC, 'CLAIM + U* != U_chain')
need(ENV_OLD == Fr(48, 125), 'old cap is not 0.384')
need(abs(REST_SHARE_MIN - Fr('0.019502')) < Fr(1, 10 ** 5), 'cited REST share moved off 0.019502')

# ---------------------------------------------------------------- (a) D' from the archive, robust to rounding
archive = {}
for k, v in T1968.items():
    lo, hi = d_prime(v - HALF), d_prime(v + HALF)
    need(lo == hi, '%s: 5-decimal rounding straddles a grid step (%d vs %d)' % (k, lo, hi))
    need(v - HALF > ENV_OLD, '%s: archived value does not exceed 0.384; trigger not fired' % k)
    archive[k] = {'ratio': f(v, 5), 'D_min_wu': ceil_fr(v * B / SIX5), 'D_prime_wu': hi}
D_ARCH = max(a['D_prime_wu'] for a in archive.values())
need(D_ARCH == archive['stress']['D_prime_wu'], 'stress is not the binding host value')
need(SIX5 * (D_ARCH - GRID) / B < T1968['stress'] - HALF, 'one grid step below D_arch still covers the stress host')

live = None
if os.environ.get('SITOSHI_SKIP_R926') != '1' and R926.exists():
    try:
        r = subprocess.run([sys.executable, str(R926)], capture_output=True, text=True, timeout=900, cwd=str(ROOT))
        j = find_json(r.stdout, 'panels')
        if r.returncode == 0 and j is not None and j.get('status') == 'PASS':
            bp = j['panels']['baseline_isa']
            live = {'median': bp['median']['corrected_ks_plus_np'], 'stress': bp['stress']['corrected_ks_plus_np'],
                    'D_prime_wu': max(bp['median']['D_prime_wu'], bp['stress']['D_prime_wu']),
                    'verdict': j.get('verdict'), 'terms': j.get('terms', {})}
        else:
            notes.append('R9.26 rerun rc=%d status=%s; archive only' % (r.returncode, j.get('status') if j else None))
    except Exception as ex:
        notes.append('R9.26 rerun unavailable (%s); archive only' % type(ex).__name__)
else:
    notes.append('R9.26 rerun skipped; archive only')
D_NEW = max(D_ARCH, live['D_prime_wu'] if live else 0)
ENV_NEW = SIX5 * D_NEW / B
need(D_NEW % GRID == 0 and D_NEW >= E_BYTES, 'D_prime off grid or below E')
need(T1968['stress'] + HALF <= ENV_NEW, 'archived stress host exceeds the new cap')
R_BIND = T1968['stress']
if live:
    ls = Fr(str(live['stress']))
    need(ls <= ENV_NEW + HALF, 'live stress host exceeds the new cap')
    R_BIND = max(R_BIND, ls)
MARGIN = ENV_NEW - R_BIND
log('D_arch %d | live %s | D_prime %d | cap %.4f' % (D_ARCH, live['D_prime_wu'] if live else '-', D_NEW, float(ENV_NEW)))


# ---------------------------------------------------------------- (b) capacity
def cap_table(d):
    per = {str(n): B // charge(n, d) for n in (1, STD, 30, 31, 128, NM)}
    best = max(range(1, NM + 1), key=lambda n: (n * (B // charge(n, d)), n))
    return {'charge_wu': {str(n): charge(n, d) for n in (1, STD, NM)}, 'carriers_per_block': per,
            'max_claims_per_block': best * (B // charge(best, d)), 'at_n': best}


cap_old, cap_new = cap_table(D_OLD), cap_table(D_NEW)
need(cap_old['carriers_per_block'][str(STD)] == 3 and cap_old['carriers_per_block'][str(NM)] == 2, 'R10 capacity not reproduced')


def d_max_for(k, n):
    return ((B // k - SK - UC * (n + 1)) // GRID) * GRID


thresholds = {}
for k, n in ((2, 1), (2, STD), (2, NM), (3, STD)):
    dm = d_max_for(k, n)
    thresholds['%d_per_block_n%d' % (k, n)] = {'D_max_grid_wu': dm, 'receiver_cap_ratio': f(SIX5 * dm / B, 4)}
need(thresholds['3_per_block_n23']['D_max_grid_wu'] == D_OLD, '3-per-block threshold is not the old D')


# ---------------------------------------------------------------- (c) Z3 host-free and measured-host lemmas
def block(dv, env, emin=0):
    s = z3.Solver()
    e, n, leg = z3.Ints('e n leg')
    s.add(e >= emin, n >= e, n <= NM * e, leg >= 0)
    s.add((dv + SK + UC) * e + (CL + US) * n + leg <= B)
    R = z3.ToReal
    s.add(q(env) * R(e) + q(R_MAX) * R(n) + q(R_MAX) * R(e) + q(FILL) * R(leg) > q(SIX5))
    res = s.check()
    out = {'result': str(res)}
    if res == z3.sat:
        m = s.model()
        out['witness'] = {'carriers': m[e].as_long(), 'claims': m[n].as_long(), 'filler_wu': m[leg].as_long()}
    return out


lem = {
    'L1_caps_at_D_prime': block(D_NEW, ENV_NEW),
    'L2_measured_host_at_D_prime': block(D_NEW, R_BIND + HALF),
    'L3_measured_host_at_old_D': block(D_OLD, R_BIND - HALF, emin=1),
    'L4_measured_host_one_grid_below': block(D_NEW - GRID, R_BIND - HALF, emin=1),
}
need(lem['L1_caps_at_D_prime']['result'] == 'unsat', 'L1 sat: caps at D_prime admit a block > 1.2 H*')
need(lem['L2_measured_host_at_D_prime']['result'] == 'unsat', 'L2 sat: measured host exceeds 1.2 H* at D_prime')
need(lem['L3_measured_host_at_old_D']['result'] == 'sat', 'L3 unsat: old D would have been safe')
need(lem['L4_measured_host_one_grid_below']['result'] == 'sat', 'L4 unsat: D_prime is not the minimal grid value')
log('z3 %s' % {k: v['result'] for k, v in lem.items()})

# ---------------------------------------------------------------- (d) informative identity kernel (baseline ISA)
C_SRC = r'''
#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <stddef.h>
#include <time.h>
static int64_t now_ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return (int64_t)t.tv_sec*1000000000LL+t.tv_nsec;}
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
static void check4(const uint64_t*ka,const uint64_t*kb,const uint64_t*kc,const uint64_t*delta,const uint64_t*chi,long n,uint64_t*acc){
  uint64_t c[2]={chi[0],chi[1]},A[2]={0,0},t1[2],t2[2],t3[2];
  for(long j=0;j<n;j++){
    gf_mul(ka+2*j,kb+2*j,t1);gf_mul(kc+2*j,delta,t2);t1[0]^=t2[0];t1[1]^=t2[1];
    gf_mul(t1,c,t3);A[0]^=t3[0];A[1]^=t3[1];
    gf_mul(c,chi,t2);c[0]=t2[0];c[1]=t2[1];
  }
  acc[0]=A[0];acc[1]=A[1];
}
void check4_ext(const uint64_t*ka,const uint64_t*kb,const uint64_t*kc,const uint64_t*d,const uint64_t*chi,long n,uint64_t*acc){check4(ka,kb,kc,d,chi,n,acc);}
int64_t check4_time(const uint64_t*ka,const uint64_t*kb,const uint64_t*kc,const uint64_t*d,const uint64_t*chi,long n,uint64_t*acc){int64_t t=now_ns();check4(ka,kb,kc,d,chi,n,acc);return now_ns()-t;}
static void mulx(uint64_t*c){uint64_t t=c[1]>>63;c[1]=(c[1]<<1)|(c[0]>>63);c[0]=(c[0]<<1)^(t?0x87ULL:0ULL);}
void fixtab_init(const uint64_t*chi,uint64_t*T){
  uint64_t cur[2]={chi[0],chi[1]},base[8][2];
  for(int k=0;k<16;k++){
    for(int i=0;i<8;i++){base[i][0]=cur[0];base[i][1]=cur[1];mulx(cur);}
    uint64_t*Tk=T+(size_t)k*512;
    Tk[0]=0;Tk[1]=0;
    for(int b=1;b<256;b++){int i=__builtin_ctz((unsigned)b);int p=b&(b-1);Tk[2*b]=Tk[2*p]^base[i][0];Tk[2*b+1]=Tk[2*p+1]^base[i][1];}
  }
}
static inline void fixmul(const uint64_t*T,const uint64_t*v,uint64_t*r){
  uint64_t r0=0,r1=0;
  for(int k=0;k<8;k++){const uint64_t*e=T+(size_t)k*512+2*((v[0]>>(8*k))&255);r0^=e[0];r1^=e[1];}
  for(int k=0;k<8;k++){const uint64_t*e=T+(size_t)(k+8)*512+2*((v[1]>>(8*k))&255);r0^=e[0];r1^=e[1];}
  r[0]=r0;r[1]=r1;
}
void fixmul_ext(const uint64_t*T,const uint64_t*v,uint64_t*r){fixmul(T,v,r);}
static void check3(const uint64_t*ka,const uint64_t*kb,const uint64_t*kc,const uint64_t*delta,const uint64_t*T,long n,uint64_t*acc){
  uint64_t s1[2]={0,0},s2[2]={0,0},t[2],u[2];
  for(long j=n-1;j>=0;j--){
    fixmul(T,s1,t);gf_mul(ka+2*j,kb+2*j,u);s1[0]=t[0]^u[0];s1[1]=t[1]^u[1];
    fixmul(T,s2,t);s2[0]=t[0]^kc[2*j];s2[1]=t[1]^kc[2*j+1];
  }
  gf_mul(delta,s2,u);s1[0]^=u[0];s1[1]^=u[1];fixmul(T,s1,acc);
}
void check3_ext(const uint64_t*ka,const uint64_t*kb,const uint64_t*kc,const uint64_t*d,const uint64_t*chi,uint64_t*T,long n,uint64_t*acc){fixtab_init(chi,T);check3(ka,kb,kc,d,T,n,acc);}
int64_t check3_time(const uint64_t*ka,const uint64_t*kb,const uint64_t*kc,const uint64_t*d,const uint64_t*chi,uint64_t*T,long n,uint64_t*acc){int64_t t=now_ns();fixtab_init(chi,T);check3(ka,kb,kc,d,T,n,acc);return now_ns()-t;}
'''

x86 = platform.machine() in ('x86_64', 'AMD64')
cpu = min(os.sched_getaffinity(0))
os.sched_setaffinity(0, {cpu})
need(os.sched_getaffinity(0) == {cpu}, 'affinity not applied')
td = tempfile.TemporaryDirectory()
tmp = Path(td.name)
(tmp / 'k.c').write_text(C_SRC)
cc = shutil.which('gcc') or shutil.which('cc')
so = tmp / 'k.so'
flags = ['-mno-pclmul', '-mno-sha', '-mno-aes'] if x86 else []
br = subprocess.run([cc, '-O2', '-std=gnu99', '-fPIC', '-shared', *flags, str(tmp / 'k.c'), '-o', str(so)], capture_output=True, text=True)
if br.returncode != 0:
    raise SystemExit('build failed: ' + br.stderr[-2000:])
asm = {}
if shutil.which('objdump'):
    dis = subprocess.run(['objdump', '-d', str(so)], capture_output=True, text=True).stdout
    asm = {'pclmul': 'pclmul' in dis, 'sha_ni': 'sha256rnds' in dis, 'aes': 'aesenc' in dis, 'pmull': 'pmull' in dis}
    need(not any(asm.values()), 'baseline build contains accelerated instructions: %s' % asm)
else:
    notes.append('objdump missing; ISA scan skipped')
lib = ct.CDLL(str(so))
V = ct.c_void_p
lib.gfmul_ext.argtypes = [V, V, V]
lib.gfmul_ext.restype = None
lib.fixtab_init.argtypes = [V, V]
lib.fixtab_init.restype = None
lib.fixmul_ext.argtypes = [V, V, V]
lib.fixmul_ext.restype = None
lib.check4_ext.argtypes = [V] * 5 + [ct.c_long, V]
lib.check4_ext.restype = None
lib.check4_time.argtypes = [V] * 5 + [ct.c_long, V]
lib.check4_time.restype = ct.c_int64
lib.check3_ext.argtypes = [V] * 6 + [ct.c_long, V]
lib.check3_ext.restype = None
lib.check3_time.argtypes = [V] * 6 + [ct.c_long, V]
lib.check3_time.restype = ct.c_int64


# Marshalling and oracle are exactly R9.26's (validated there against this same gf_mul on 2,005 pairs).
def u2(x):
    return np.array([x & M64, x >> 64], dtype=np.uint64)


def from2(a):
    return int(a[0]) | (int(a[1]) << 64)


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


# oracle self-checks (field definition, identity) before it is used as ground truth
need(gf_py(1 << 127, 2) == 0x87, 'oracle: x^128 does not reduce to x^7+x^2+x+1')
need(gf_py(M128, 1) == M128 and gf_py(1, M128) == M128, 'oracle: 1 is not the multiplicative identity')

rr = random.Random(1001)
pairs = [(0, 1), (1, 1), (M128, M128), (1 << 127, 1 << 127), (1 << 127, 2), (M128, 1 << 127)]
pairs += [(rr.getrandbits(128), rr.getrandbits(128)) for _ in range(2000)]
out = np.zeros(2, dtype=np.uint64)
gf_mism, comm_bad = 0, 0
for a, b in pairs:
    ref = gf_py(a, b)
    comm_bad += ref != gf_py(b, a)
    A, Bv = u2(a), u2(b)
    lib.gfmul_ext(A.ctypes.data, Bv.ctypes.data, out.ctypes.data)
    gf_mism += from2(out) != ref
need(comm_bad == 0, 'oracle not commutative on %d pairs' % comm_bad)
need(gf_mism == 0, 'general GF(2^128) multiply disagrees with oracle on %d pairs' % gf_mism)

chi_i = rr.getrandbits(128) | 1
delta_i = rr.getrandbits(128) | 1
chi, delta = u2(chi_i), u2(delta_i)
T = np.zeros(16 * 512, dtype=np.uint64)
lib.fixtab_init(chi.ctypes.data, T.ctypes.data)
fix_inputs = [0, 1, M128, 1 << 127, 1 << 64, M64] + [rr.getrandbits(128) for _ in range(2000)]
fix_mism = 0
for v in fix_inputs:
    Vv = u2(v)
    lib.fixmul_ext(T.ctypes.data, Vv.ctypes.data, out.ctypes.data)
    fix_mism += from2(out) != gf_py(chi_i, v)
need(fix_mism == 0, 'fixed-element multiply disagrees with oracle on %d inputs' % fix_mism)


def rand_keys(rng, n):
    return np.frombuffer(rng.bytes(n * 16), dtype=np.uint64).reshape(n, 2).copy()


rng = np.random.default_rng(1001)
n_or = 300
ka_s, kb_s, kc_s = rand_keys(rng, n_or), rand_keys(rng, n_or), rand_keys(rng, n_or)
acc_ref, c = 0, chi_i
for j in range(n_or):
    bj = gf_py(from2(ka_s[j]), from2(kb_s[j])) ^ gf_py(from2(kc_s[j]), delta_i)
    acc_ref ^= gf_py(bj, c)
    c = gf_py(c, chi_i)
lib.check4_ext(ka_s.ctypes.data, kb_s.ctypes.data, kc_s.ctypes.data, delta.ctypes.data, chi.ctypes.data, n_or, out.ctypes.data)
ok4 = from2(out) == acc_ref
need(ok4, '4-multiply check accumulator disagrees with Python oracle')
T_or = np.zeros(16 * 512, dtype=np.uint64)
lib.check3_ext(ka_s.ctypes.data, kb_s.ctypes.data, kc_s.ctypes.data, delta.ctypes.data, chi.ctypes.data, T_or.ctypes.data, n_or, out.ctypes.data)
ok3 = from2(out) == acc_ref
need(ok3, 'identity 3-multiply accumulator disagrees with Python oracle')

ka, kb, kc = rand_keys(rng, NCHK), rand_keys(rng, NCHK), rand_keys(rng, NCHK)
lib.check4_ext(ka.ctypes.data, kb.ctypes.data, kc.ctypes.data, delta.ctypes.data, chi.ctypes.data, NCHK, out.ctypes.data)
acc4 = from2(out)
lib.check3_ext(ka.ctypes.data, kb.ctypes.data, kc.ctypes.data, delta.ctypes.data, chi.ctypes.data, T.ctypes.data, NCHK, out.ctypes.data)
acc3 = from2(out)
full_eq = acc4 == acc3
need(full_eq, 'full-width accumulator differs between 4-multiply and identity kernels')
log('KAT gf %d fix %d | oracle n=%d | full width equal %s' % (gf_mism, fix_mism, n_or, full_eq))


def t4():
    ns = lib.check4_time(ka.ctypes.data, kb.ctypes.data, kc.ctypes.data, delta.ctypes.data, chi.ctypes.data, NCHK, out.ctypes.data)
    need(from2(out) == acc4, '4-multiply timed accumulator changed')
    return ns / 1e6


def t3():
    ns = lib.check3_time(ka.ctypes.data, kb.ctypes.data, kc.ctypes.data, delta.ctypes.data, chi.ctypes.data, T.ctypes.data, NCHK, out.ctypes.data)
    need(from2(out) == acc4, 'identity timed accumulator changed')
    return ns / 1e6


t4()
t3()
rounds = []
for rd in range(ROUNDS):
    a4, a3 = t4(), t3()
    rounds.append({'four_mult_ms': round(a4, 4), 'identity_ms': round(a3, 4)})
    log('round %d: 4-mult %.3f ms | identity 3-mult %.3f ms' % (rd + 1, a4, a3))
t4m = statistics.median([x['four_mult_ms'] for x in rounds])
t3m = statistics.median([x['identity_ms'] for x in rounds])
need(t4m > 0 and t3m > 0, 'non-positive kernel timing')
speed = t4m / t3m
ns4, ns3 = t4m * 1e6 / NCHK, t3m * 1e6 / NCHK
keep = Fr(t3m) / Fr(t4m)

# Informative only: remove the check time the identity kernel would save from the stress ratio upper bound.
# Savings use median checks time over median H* (smaller than the stress construction's max/min), so conservative.
inf_src = {'archive_t1968': (T1968['stress'] + HALF, Fr(str(T1968_TERMS['checks_base_ms'])), Fr(str(T1968_TERMS['hstar_median_ms'])))}
if live and live['terms'].get('checks_base_ms') and live['terms'].get('hstar_median_ms'):
    inf_src['live_r926'] = (Fr(str(live['stress'])) + HALF, Fr(str(live['terms']['checks_base_ms'])), Fr(str(live['terms']['hstar_median_ms'])))
inf = {}
for k, (rs, chk, hs) in inf_src.items():
    saved = chk * max(Fr(0), 1 - keep)
    ri = rs - saved / hs
    inf[k] = {'stress_ratio_upper': f(rs, 5), 'checks_ms': f(chk, 4), 'hstar_median_ms': f(hs, 3),
              'checks_saved_ms': f(saved, 4), 'ratio_with_identity_kernel': f(ri, 5), 'D_prime_wu': d_prime(ri)}
D_INF = max(v['D_prime_wu'] for v in inf.values())

identity_panel = {
    'normative': False,
    'kernel': '1 general + 2 fixed-element GF(2^128) multiplies per column (Horner in chi for sum K_a*K_b*chi^j and sum K_c*chi^j, one batched Delta multiply, final chi shift)',
    'four_mult_median_ms': round(t4m, 4), 'identity_median_ms': round(t3m, 4),
    'four_mult_ns_per_col': round(ns4, 2), 'identity_ns_per_col': round(ns3, 2), 'speedup_x': round(speed, 3),
    'accumulator_equal_full_width': full_eq, 'informative_D_inputs': inf, 'informative_D_prime_wu': D_INF,
    'rounds': rounds,
    'text': 'The identity kernel computes the same accumulator in %.0f%% of the 4-multiply time on this core and would price D at %d WU. Pricing with it requires a rule that replaces the R9.26-b 4-multiply charge in F36 qualification and passes Red-Team review. R10.1 does not do this.' % (100 * t3m / t4m, D_INF),
}

rule_text = {
    'R10.1-a': 'Trigger. Turn 1968 (R9.26) measured corrected ks+np = %.5f (median) and %.5f (stress) at baseline ISA, above 0.384. This is R10-d trigger (i).' % (T1968['median'], T1968['stress']),
    'R10.1-b': 'D_prime = max(E, grid_ceil(4,000,000 * r_h / 1.2)) with r_h the binding host value: minimum %d WU, so D = %d WU (was 1,280,000). The value is the same at both ends of the 5-decimal rounding interval.' % (ceil_fr(R_BIND * B / SIX5), D_NEW),
    'R10.1-c': 'Canonical charge: D_prime + 533 + 1,664*(n+1). Capacity: %d carrier(s) per block at n=23 and %d at n=255; at most %d claims per block (was %d).' % (
        cap_new['carriers_per_block'][str(STD)], cap_new['carriers_per_block'][str(NM)], cap_new['max_claims_per_block'], cap_old['max_claims_per_block']),
    'R10.1-d': 'Receiver cap becomes ks_h + np_h <= 1.2*D_prime/4,000,000 = %.4f. Binding measured host margin: %.5f. Consumer hosts above this cap trigger R9.25-d again (T-0501-RH).' % (float(ENV_NEW), float(MARGIN)),
    'R10.1-e': 'No other constant changes: U* = 1,425, U_chain = 1,664, CLAIM = 239, SKEL = 533 and the 40,000 WU grid stay the same. The R10-d freeze otherwise remains in force.',
}
status = 'PASS' if not fails else 'FAIL'
result = {
    'spec': 'SIT-BIP-0501 R10.1: apply the pre-registered R9.25-d fallback after R9.26; 0 wire bytes',
    'trigger': {'turn_1968': {k: f(v, 5) for k, v in T1968.items()}, 'f56_published': {k: f(v, 5) for k, v in F56.items()},
                'cap_old': 0.384, 'fired': bool(T1968['stress'] - HALF > ENV_OLD)},
    'derivation': {'archive': archive, 'D_arch_wu': D_ARCH, 'live_r926': live, 'D_prime_wu': D_NEW, 'D_old_wu': D_OLD,
                   'binding_host_ratio': f(R_BIND, 5), 'receiver_cap_new': f(ENV_NEW, 4), 'margin': f(MARGIN, 5)},
    'capacity': {'old': cap_old, 'new': cap_new, 'thresholds': thresholds},
    'z3': lem,
    'kat': {'gf_mismatches': gf_mism, 'gf_pairs': len(pairs), 'fixmul_mismatches': fix_mism, 'fixmul_inputs': len(fix_inputs),
            'check_oracle_n': n_or, 'check4_oracle_ok': ok4, 'check3_oracle_ok': ok3, 'full_width_equal': full_eq},
    'identity_kernel': identity_panel,
    'host': {'machine': platform.machine(), 'core': cpu, 'asm_scan': asm},
    'rule_text': rule_text,
    'verdict': 'APPLY_R925D',
    'scope': 'Pricing follows the pre-registered R9.25-d only. Z3 lemmas are host-free (L1) or use the archived/live R9.26 ratios (L2-L4). The kernel panel is one pinned core and does not change any rule.',
    'notes': notes, 'fails': fails, 'status': status, 'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(result, indent=1, default=str))
print('%s: R10.1 | trigger stress %.5f > 0.384 | D %d -> %d (cap %.4f, margin %.5f) | carriers n23 %d n255 %d | max claims/block %d (was %d) | z3 L1 %s L2 %s L3 %s L4 %s | identity kernel %.2fx (%.1f vs %.1f ns/col) -> informative D %d | %.1f s' % (
    status, float(T1968['stress']), D_OLD, D_NEW, float(ENV_NEW), float(MARGIN),
    cap_new['carriers_per_block'][str(STD)], cap_new['carriers_per_block'][str(NM)], cap_new['max_claims_per_block'], cap_old['max_claims_per_block'],
    lem['L1_caps_at_D_prime']['result'], lem['L2_measured_host_at_D_prime']['result'], lem['L3_measured_host_at_old_D']['result'],
    lem['L4_measured_host_one_grid_below']['result'], speed, ns3, ns4, D_INF, time.time() - T0))
sys.exit(0 if status == 'PASS' else 1)
