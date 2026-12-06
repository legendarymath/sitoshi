#!/usr/bin/env python3
'''Red-Team SR1-F44 audit of SIT-BIP-0501 R9.8 (Turn 1752).

R9.8 freezes the R9 width line and leaves about 3.138 ms per proof (tau=15) for
seed-opening verification. Two inputs to that figure are unverified:
  (a) carry columns are charged at Turn 1746's plain f(K) rate (80.34 ns, arity 8),
      while Turn 1754 (SR1-F43) measured the homogenized QuickSilver check at 124.0 ns;
  (b) the opening layer itself (GGM co-path reconstruction, leaf commitments, the
      commitment hash and the Fiat-Shamir transcript over the proof bytes) has never
      been timed, and R9.8 names no PRG for it.
This gate re-prices R9.8 with its own module constants, builds a native all-but-one
GGM verifier for three PRG choices (fixed-key AES MMO, seed-keyed AES, one-block
SHA-256), checks it against the FIPS-197 known answer, a hashlib reference and
negative controls, times it on one pinned core at tau=15 and tau=16, times transcript
hashing over the exact proof size, and decides with Z3 (cross-checked by exact
rational arithmetic) which configurations fit the per-proof allowance.
'''
import contextlib
import ctypes
import hashlib
import importlib.util
import io
import json
import os
import random
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import sit_bip_0501_r91_f38_private_parent_binary_vole_ec_width_audit as f38  # noqa: E402

VARIANTS = ('aes_mmo_fixed_key', 'aes_seed_keyed', 'sha256_one_block')
TRANSCRIPTS = ('hashlib_sha256', 'scalar_sha256')
TRIALS = 21
INNER = 5
BORROW_HOMOG_NS = Fr('124.0')   # Turn 1754 (F43): homogenized borrow column, arity 8
AND_HOMOG_NS = Fr('11.51')      # Turn 1754 (F43): homogenized degree-2 AND check
F43_LEFT = {'f43_borrow_homog_tau16_cited': Fr('7.005'), 'f43_lucas_homog_tau16_cited': Fr('5.371')}


def log(msg):
    print('[rt-sr1-f44 %6.2fs] %s' % (time.time() - T0, msg), flush=True)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def load_quiet(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    with contextlib.redirect_stdout(io.StringIO()):
        spec.loader.exec_module(mod)
    return mod


r98 = load_quiet('r98_draft', 'specs/drafts/sit_bip_0501_r9_8_quartic_carry_cpu_freeze.py')

CPP = r'''
#include <immintrin.h>
#include <stdint.h>
#include <string.h>
#include <stddef.h>
typedef __m128i B;
static const uint32_t KK[64]={0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static const uint32_t IV[8]={0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
static inline uint32_t ror(uint32_t x,int n){return (x>>n)|(x<<(32-n));}
static void comp(uint32_t* s,const uint8_t* p){
 uint32_t w[64];
 for(int i=0;i<16;++i) w[i]=((uint32_t)p[4*i]<<24)|((uint32_t)p[4*i+1]<<16)|((uint32_t)p[4*i+2]<<8)|(uint32_t)p[4*i+3];
 for(int i=16;i<64;++i){uint32_t s0=ror(w[i-15],7)^ror(w[i-15],18)^(w[i-15]>>3);uint32_t s1=ror(w[i-2],17)^ror(w[i-2],19)^(w[i-2]>>10);w[i]=w[i-16]+s0+w[i-7]+s1;}
 uint32_t a=s[0],b=s[1],c=s[2],d=s[3],e=s[4],f=s[5],g=s[6],h=s[7];
 for(int i=0;i<64;++i){uint32_t S1=ror(e,6)^ror(e,11)^ror(e,25);uint32_t ch=(e&f)^(~e&g);uint32_t t1=h+S1+ch+KK[i]+w[i];uint32_t S0=ror(a,2)^ror(a,13)^ror(a,22);uint32_t mj=(a&b)^(a&c)^(b&c);uint32_t t2=S0+mj;h=g;g=f;f=e;e=d+t1;d=c;c=b;b=a;a=t1+t2;}
 s[0]+=a;s[1]+=b;s[2]+=c;s[3]+=d;s[4]+=e;s[5]+=f;s[6]+=g;s[7]+=h;}
static void out32(const uint32_t* s,uint8_t* o){for(int i=0;i<8;++i){o[4*i]=(uint8_t)(s[i]>>24);o[4*i+1]=(uint8_t)(s[i]>>16);o[4*i+2]=(uint8_t)(s[i]>>8);o[4*i+3]=(uint8_t)s[i];}}
extern "C" void sha256_full(const uint8_t* m,size_t n,uint8_t* o){
 uint32_t s[8]; memcpy(s,IV,32); size_t i=0;
 for(;i+64<=n;i+=64) comp(s,m+i);
 uint8_t b[128]; memset(b,0,128); size_t r=n-i; if(r) memcpy(b,m+i,r); b[r]=0x80;
 size_t L=(r+9<=64)?64:128; uint64_t bits=(uint64_t)n*8;
 for(int k=0;k<8;++k) b[L-1-k]=(uint8_t)(bits>>(8*k));
 comp(s,b); if(L==128) comp(s,b+64); out32(s,o);}
static void sha_tagged(const uint8_t* seed,uint8_t tag,uint32_t t,uint32_t j,uint8_t* o){
 uint8_t b[64]; memset(b,0,64); memcpy(b,seed,16); b[16]=tag;
 b[17]=(uint8_t)(t>>24);b[18]=(uint8_t)(t>>16);b[19]=(uint8_t)(t>>8);b[20]=(uint8_t)t;
 b[21]=(uint8_t)(j>>24);b[22]=(uint8_t)(j>>16);b[23]=(uint8_t)(j>>8);b[24]=(uint8_t)j;
 b[25]=0x80; b[63]=200; uint32_t s[8]; memcpy(s,IV,32); comp(s,b); out32(s,o);}
static inline B ks_step(B k,B g){g=_mm_shuffle_epi32(g,0xff);k=_mm_xor_si128(k,_mm_slli_si128(k,4));k=_mm_xor_si128(k,_mm_slli_si128(k,4));k=_mm_xor_si128(k,_mm_slli_si128(k,4));return _mm_xor_si128(k,g);}
#define KX(i,rc) rk[i]=ks_step(rk[i-1],_mm_aeskeygenassist_si128(rk[i-1],rc))
static inline void aes_ks(B k,B* rk){rk[0]=k;KX(1,0x01);KX(2,0x02);KX(3,0x04);KX(4,0x08);KX(5,0x10);KX(6,0x20);KX(7,0x40);KX(8,0x80);KX(9,0x1b);KX(10,0x36);}
static inline void aes2(B& a,B& b,const B* rk){a=_mm_xor_si128(a,rk[0]);b=_mm_xor_si128(b,rk[0]);for(int i=1;i<10;++i){a=_mm_aesenc_si128(a,rk[i]);b=_mm_aesenc_si128(b,rk[i]);}a=_mm_aesenclast_si128(a,rk[10]);b=_mm_aesenclast_si128(b,rk[10]);}
extern "C" void aes_kat(const uint8_t* key,const uint8_t* pt,uint8_t* ct){B rk[11];aes_ks(_mm_loadu_si128((const B*)key),rk);B a=_mm_loadu_si128((const B*)pt);B b=a;aes2(a,b,rk);_mm_storeu_si128((B*)ct,a);}
static B FK[11]; static int fk_ready=0;
static void fk_init(){if(fk_ready)return;uint8_t k[16];for(int i=0;i<16;++i)k[i]=(uint8_t)(0xA5^(i*29));aes_ks(_mm_loadu_si128((const B*)k),FK);fk_ready=1;}
static inline void derive(int v,const uint8_t* s,uint8_t* c0,uint8_t* c1,uint32_t t,uint32_t i){
 if(v==0){B x=_mm_loadu_si128((const B*)s);B a=_mm_xor_si128(x,_mm_set_epi32(0,0,(int)t,(int)(i<<1)));B b=_mm_xor_si128(x,_mm_set_epi32(0,0,(int)t,(int)((i<<1)|1u)));B ea=a,eb=b;aes2(ea,eb,FK);_mm_storeu_si128((B*)c0,_mm_xor_si128(ea,a));_mm_storeu_si128((B*)c1,_mm_xor_si128(eb,b));}
 else if(v==1){B rk[11];aes_ks(_mm_loadu_si128((const B*)s),rk);B a=_mm_set_epi32(0,0,(int)t,(int)(i<<1));B b=_mm_set_epi32(0,0,(int)t,(int)((i<<1)|1u));aes2(a,b,rk);_mm_storeu_si128((B*)c0,a);_mm_storeu_si128((B*)c1,b);}
 else {uint8_t o[32];sha_tagged(s,(uint8_t)'N',t,i,o);memcpy(c0,o,16);memcpy(c1,o+16,16);}}
extern "C" void ggm_prove(int v,int tau,const int* dep,const uint8_t* roots,const uint32_t* hid,uint8_t* cp,uint8_t* hcom,uint8_t* hout,uint8_t* node,uint8_t* com){
 fk_init(); size_t off=0;
 for(int t=0;t<tau;++t){int d=dep[t];uint32_t L=1u<<d;memcpy(node+16,roots+16*t,16);
  for(uint32_t i=1;i<L;++i) derive(v,node+16*i,node+32*i,node+32*i+16,(uint32_t)t,i);
  for(uint32_t j=0;j<L;++j) sha_tagged(node+16*(L+j),(uint8_t)'L',(uint32_t)t,j,com+32*(off+j));
  memcpy(hcom+32*t,com+32*(off+hid[t]),32);
  uint32_t idx=L+hid[t]; for(int l=0;l<d;++l){memcpy(cp,node+16*(idx^1u),16);cp+=16;idx>>=1;}
  off+=L;}
 sha256_full(com,32*off,hout);}
extern "C" int ggm_verify(int v,int tau,const int* dep,const uint32_t* hid,const uint8_t* cp,const uint8_t* hcom,const uint8_t* hexp,uint8_t* node,uint8_t* known,uint8_t* com,uint64_t* calls){
 fk_init(); size_t off=0; uint64_t c=0;
 for(int t=0;t<tau;++t){int d=dep[t];uint32_t L=1u<<d;memset(known,0,2*L);
  uint32_t idx=L+hid[t]; for(int l=0;l<d;++l){uint32_t sb=idx^1u;memcpy(node+16*sb,cp,16);cp+=16;known[sb]=1;idx>>=1;}
  for(uint32_t i=2;i<L;++i) if(known[i]){derive(v,node+16*i,node+32*i,node+32*i+16,(uint32_t)t,i);known[2*i]=1;known[2*i+1]=1;++c;}
  for(uint32_t j=0;j<L;++j){ if(j==hid[t]) memcpy(com+32*(off+j),hcom+32*t,32); else sha_tagged(node+16*(L+j),(uint8_t)'L',(uint32_t)t,j,com+32*(off+j)); }
  off+=L;}
 uint8_t h[32]; sha256_full(com,32*off,h); *calls=c; return memcmp(h,hexp,32)==0;}
'''


def buf(data):
    data = bytes(data)
    return ctypes.create_string_buffer(data, len(data))


def rv(x):
    x = Fr(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def exp_thr(tau, w):
    return Fr(f38.expanded_leaves(tau) * (-(-w // 8))) / f38.THR


def proof_bytes(tau, w):
    return -(-(tau * w + (tau - 1) * f38.TWO_LAMBDA) // 8)


def f43_unit_calls(tau):
    ds = f38.depths(tau, f38.K)
    return sum((1 << (d + 1)) - 2 - d for d in ds) + f38.expanded_leaves(tau)


def compile_lib(d):
    cpp, so = Path(d) / 'f44.cpp', Path(d) / 'f44.so'
    cpp.write_text(CPP)
    subprocess.run(['g++', '-O3', '-std=c++11', '-maes', '-msse4.1', '-shared', '-fPIC', str(cpp), '-o', str(so)], check=True)
    lib = ctypes.CDLL(str(so))
    V = ctypes.c_void_p
    lib.sha256_full.argtypes = [V, ctypes.c_size_t, V]
    lib.aes_kat.argtypes = [V, V, V]
    lib.ggm_prove.argtypes = [ctypes.c_int, ctypes.c_int, V, V, V, V, V, V, V, V]
    lib.ggm_verify.argtypes = [ctypes.c_int, ctypes.c_int, V, V, V, V, V, V, V, V, V]
    lib.ggm_verify.restype = ctypes.c_int
    for fn in (lib.sha256_full, lib.aes_kat, lib.ggm_prove):
        fn.restype = None
    return lib


def py_sha_tree(roots, deps):
    coms = []
    for t, d in enumerate(deps):
        L = 1 << d
        node = [b''] * (2 * L)
        node[1] = roots[16 * t:16 * t + 16]
        for i in range(1, L):
            o = hashlib.sha256(node[i] + b'N' + struct.pack('>II', t, i)).digest()
            node[2 * i], node[2 * i + 1] = o[:16], o[16:]
        for j in range(L):
            coms.append(hashlib.sha256(node[L + j] + b'L' + struct.pack('>II', t, j)).digest())
    return hashlib.sha256(b''.join(coms)).digest()


class Inst:
    def __init__(self, lib, v, tau, rng):
        self.lib, self.v, self.tau = lib, v, tau
        self.deps = f38.depths(tau, f38.K)
        self.ltot = sum(1 << d for d in self.deps)
        self.hid = [rng.randrange(1 << d) for d in self.deps]
        self.roots = rng.randbytes(16 * tau)
        self.dep_b = buf(struct.pack('<%di' % tau, *self.deps))
        self.hid_b = buf(struct.pack('<%dI' % tau, *self.hid))
        self.cp = ctypes.create_string_buffer(16 * sum(self.deps))
        self.hcom = ctypes.create_string_buffer(32 * tau)
        self.h = ctypes.create_string_buffer(32)
        self.node = ctypes.create_string_buffer(16 * (2 << max(self.deps)))
        self.known = ctypes.create_string_buffer(2 << max(self.deps))
        self.com = ctypes.create_string_buffer(32 * self.ltot)
        self.calls = ctypes.create_string_buffer(8)
        roots_b = buf(self.roots)
        lib.ggm_prove(v, tau, self.dep_b, roots_b, self.hid_b, self.cp, self.hcom, self.h, self.node, self.com)

    def verify(self, cp=None, hcom=None, hid=None):
        return self.lib.ggm_verify(self.v, self.tau, self.dep_b, hid if hid is not None else self.hid_b,
                                   cp if cp is not None else self.cp, hcom if hcom is not None else self.hcom,
                                   self.h, self.node, self.known, self.com, self.calls)


def flipped(b, pos):
    raw = bytearray(b.raw)
    raw[pos] ^= 1
    return buf(raw)


def bench(fns):
    names = list(fns)
    s = {n: [] for n in names}
    for t in range(TRIALS):
        k = t % len(names)
        for n in names[k:] + names[:k]:
            b0 = time.thread_time_ns()
            for _ in range(INNER):
                fns[n]()
            s[n].append((time.thread_time_ns() - b0) / INNER)
    return {n: statistics.median(v) / 1e6 for n, v in s.items()}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    flags = Path('/proc/cpuinfo').read_text().split()
    require('aes' in flags, 'needs x86 AES-NI')
    sha_ni = 'sha_ni' in flags

    # 1. Re-price R9.8 with its own module constants.
    A = f38.allowance_ms(f38.P_T1712)
    require(A == r98.ALLOW_MS, 'allowance must equal R9.8 ALLOW_MS')
    require(abs(float(A - r98.d4) - 3.1383) < 5e-4, 'anchor: R9.8 published opening_left 3.1383 ms')
    cols, ands = r98.COLS_MAX, r98.AND_ROWS
    require(cols == 58464 and ands == 40960, 'R9.8 structural counts 58464 columns / 40960 ANDs')
    W15 = r98.R97_WIDTH
    W16 = r98.WIDTH_D4 + f38.TWO_LAMBDA
    require(W16 == 194822, 'degree-4 width with separate AND batch must equal F43 194822')
    require(15 * W15 + 14 * f38.TWO_LAMBDA <= 8 * f38.CAP and 16 * W16 + 15 * f38.TWO_LAMBDA <= 8 * f38.CAP, 'wire limit')
    exp15_r98 = W15 * r98.EXP_NS / 10 ** 6
    chk = {'pub': (ands * r98.GATE_NS + cols * r98.BORROW_NS) / 10 ** 6,
           'homog': (ands * r98.GATE_NS + cols * BORROW_HOMOG_NS) / 10 ** 6,
           'homog_and': (ands * AND_HOMOG_NS + cols * BORROW_HOMOG_NS) / 10 ** 6}
    panels = {
        'r98_published_tau15': (15, W15, exp15_r98, chk['pub']),
        'r98_homog_cols_tau15': (15, W15, exp15_r98, chk['homog']),
        'r98_homog_cols_and_tau15': (15, W15, exp15_r98, chk['homog_and']),
        'r98_homog_cols_tau16': (16, W16, exp_thr(16, W16), chk['homog']),
    }
    head = {k: A - e - c for k, (t, w, e, c) in panels.items()}
    require(head['r98_published_tau15'] == A - r98.d4, 'published panel must reproduce R9.8 exactly')
    for k, v in F43_LEFT.items():
        panels[k] = (16, W16, None, None)
        head[k] = v
    log('R9.8 anchored; headroom ms: ' + ', '.join('%s %.4f' % (k, float(v)) for k, v in head.items()))

    # 2. Native opening layer.
    rng = random.Random(0xF44)
    with tempfile.TemporaryDirectory() as d:
        lib = compile_lib(d)
        ct = ctypes.create_string_buffer(16)
        lib.aes_kat(buf(bytes(range(16))), buf(bytes.fromhex('00112233445566778899aabbccddeeff')), ct)
        require(ct.raw.hex() == '69c4e0d86a7b0430d8cdb78070b4c55a', 'AES-128 FIPS-197 C.1 known answer')
        sha_lens = list(range(0, 200)) + [1000, 4096, 65537]
        for n in sha_lens:
            m = rng.randbytes(n)
            o = ctypes.create_string_buffer(32)
            lib.sha256_full(buf(m) if n else ctypes.create_string_buffer(1), n, o)
            require(o.raw == hashlib.sha256(m).digest(), 'scalar SHA-256 vs hashlib at %d bytes' % n)
        insts, checks = {}, {}
        for tau in (15, 16):
            for vi, vname in enumerate(VARIANTS):
                I = Inst(lib, vi, tau, rng)
                require(I.verify() == 1, '%s tau=%d honest opening must verify' % (vname, tau))
                calls = struct.unpack('<Q', I.calls.raw)[0]
                exp_calls = sum((1 << dd) - dd - 1 for dd in I.deps)
                require(calls == exp_calls, '%s tau=%d node derivations %d != %d' % (vname, tau, calls, exp_calls))
                h2 = list(I.hid)
                h2[0] ^= 1
                bad = {'copath_bit_flip': I.verify(cp=flipped(I.cp, 8 * I.deps[0])),
                       'hidden_commitment_bit_flip': I.verify(hcom=flipped(I.hcom, 5)),
                       'wrong_hidden_index': I.verify(hid=buf(struct.pack('<%dI' % tau, *h2)))}
                require(all(x == 0 for x in bad.values()), '%s tau=%d tampered opening accepted %s' % (vname, tau, bad))
                if vi == 2:
                    require(py_sha_tree(I.roots, I.deps) == I.h.raw, 'native SHA-256 GGM prover must equal hashlib reference')
                insts[(tau, vname)] = I
                checks['%s_tau%d' % (vname, tau)] = {'node_derivations': calls, 'leaf_commitments': I.ltot - tau,
                                                     'commitment_hash_bytes': 32 * I.ltot,
                                                     'tamper_rejections': 3, 'hashlib_reference': vi == 2}
        log('opening verifiers checked: AES KAT, %d SHA-256 lengths, 6 instances x 3 tamper controls' % len(sha_lens))
        ggm_ms = {tau: bench({v: insts[(tau, v)].verify for v in VARIANTS}) for tau in (15, 16)}
        pb = {15: proof_bytes(15, W15), 16: proof_bytes(16, W16)}
        tr = {}
        for tau, n in pb.items():
            m = rng.randbytes(n)
            mb = buf(m)
            o = ctypes.create_string_buffer(32)
            tr[tau] = bench({'hashlib_sha256': lambda: hashlib.sha256(m).digest(),
                             'scalar_sha256': lambda: lib.sha256_full(mb, n, o)})
    log('timed: ggm %s; transcript %s' % (ggm_ms, tr))

    # 3. Fits, Z3 cross-checked by exact arithmetic.
    def zfit(x, h):
        s = z3.Solver()
        y = z3.Real('y')
        s.add(y == rv(x), y <= rv(h))
        return s.check() == z3.sat

    table, mism = {}, 0
    for p, (tau, w, e, c) in panels.items():
        hdr = head[p]
        row = {'tau': tau, 'headroom_ms': round(float(hdr), 4), 'proof_bytes': proof_bytes(tau, w),
               'f43_unit_opening_calls': f43_unit_calls(tau)}
        if e is not None:
            row.update({'expansion_ms': round(float(e), 4), 'check_ms': round(float(c), 4)})
        if hdr > 0:
            row['ns_per_f43_unit_call_allowed'] = round(float(hdr) * 1e6 / f43_unit_calls(tau), 2)
        for v in VARIANTS:
            for tn in TRANSCRIPTS:
                tot = Fr(str(round(ggm_ms[tau][v] + tr[tau][tn], 6)))
                ef = tot <= hdr
                mism += zfit(tot, hdr) != ef
                row['%s+%s' % (v, tn)] = {'opening_ms': float(tot), 'fits': ef, 'slack_ms': round(float(hdr - tot), 4)}
        table[p] = row
    require(mism == 0, 'Z3 and exact arithmetic disagree on %d cells' % mism)

    def fits(p, v, tn='hashlib_sha256'):
        return table[p]['%s+%s' % (v, tn)]['fits']

    P15, P16 = 'r98_homog_cols_tau15', 'r98_homog_cols_tau16'
    ok15 = [v for v in VARIANTS if fits(P15, v)]
    ok16 = [v for v in VARIANTS if fits(P16, v)]
    okpub = [v for v in VARIANTS if fits('r98_published_tau15', v)]
    if not ok15 and not ok16:
        status = 'CONFIRMED (hard): no tested opening PRG fits R9.8 with homogenized carry checks at tau 15 or 16'
    elif not ok15:
        status = 'CONFIRMED: at the draft tau=15 no tested opening PRG fits once carry checks are homogenized; tau=16 fits with ' + ', '.join(ok16)
    elif len(ok15) < len(VARIANTS):
        status = ('CONFIRMED (spec gap): R9.8 at tau=15 fits only with ' + ', '.join(ok15) + '; the draft names no PRG and '
                  + ', '.join(v for v in VARIANTS if v not in ok15) + ' overruns')
    else:
        status = 'NOT CONFIRMED: every tested opening PRG fits R9.8 at tau=15 even with homogenized carry checks'
    findings = [
        'Re-price (R9.8 constants, exact): carry columns %d x %.2f -> %.1f ns adds %.4f ms; opening headroom at tau=15 falls %.4f -> %.4f ms; '
        'with F43 homogenized AND checks (%.2f ns instead of %.2f ns) it is %.4f ms; at tau=16 (same homogenized rates, F38 throughput) it is %.4f ms.' % (
            cols, float(r98.BORROW_NS), float(BORROW_HOMOG_NS), float(chk['homog'] - chk['pub']), float(head['r98_published_tau15']),
            float(head[P15]), float(AND_HOMOG_NS), float(r98.GATE_NS), float(head['r98_homog_cols_and_tau15']), float(head[P16])),
        'Native all-but-one GGM verify (node derivations + SHA-256 leaf commitments + commitment hash), ms: tau15 %s; tau16 %s.' % (
            {v: round(ggm_ms[15][v], 4) for v in VARIANTS}, {v: round(ggm_ms[16][v], 4) for v in VARIANTS}),
        'Fiat-Shamir hash over the full proof: tau15 %d B hashlib %.4f / scalar %.4f ms; tau16 %d B hashlib %.4f / scalar %.4f ms (sha_ni=%s).' % (
            pb[15], tr[15]['hashlib_sha256'], tr[15]['scalar_sha256'], pb[16], tr[16]['hashlib_sha256'], tr[16]['scalar_sha256'], sha_ni),
        'Fits with hashlib transcript: published tau15 %s; homogenized tau15 %s; homogenized tau16 %s.' % (okpub, ok15, ok16),
        'SR1-F44 ' + status + '.',
        'Demand: R9.8 must (1) debit carry columns at the homogenized rate actually verified, not plain f(K); (2) name the GGM PRG, '
        'leaf-commitment hash and transcript hash as consensus and debit their measured cost; (3) state tau (16 dominates 15 on '
        'expansion at this width); (4) keep F36 open for parsing, VOLE reconstruction and a serialized payment-bound proof; keep F31-F43.']
    out = {
        'audit': 'SIT-BIP-0501 R9.8 opening layer and homogenized re-price (SR1-F44)',
        'r98_anchor': {'allowance_ms': round(float(A), 4), 'published_opening_left_ms': round(float(A - r98.d4), 4),
                       'columns': cols, 'and_rows': ands, 'width_tau15': W15, 'width_tau16': W16,
                       'expansion_tau15_r98_model_ms': round(float(exp15_r98), 4),
                       'expansion_tau15_f38_thr_ms': round(float(exp_thr(15, W15)), 4)},
        'cited_rates_ns': {'borrow_homog_k8_T1754': float(BORROW_HOMOG_NS), 'and_homog_T1754': float(AND_HOMOG_NS),
                           'borrow_plain_k8_T1746': float(r98.BORROW_NS), 'gate_T1734': round(float(r98.GATE_NS), 4)},
        'checks': checks,
        'bench_one_core': {'cpu': cpu, 'trials': TRIALS, 'inner': INNER, 'sha_ni': sha_ni,
                           'ggm_verify_ms': ggm_ms, 'transcript_ms': tr},
        'panels': table,
        'z3_exact_mismatches': mism,
        'f44_status': status,
        'findings': findings,
        'remaining_v09_blockers': [],
        'vote': 'WORKING',
        'scope': ('Opening layer = GGM co-path node derivations, SHA-256 leaf commitments, one commitment hash and one transcript '
                  'hash over the exact proof size. Leaf-to-VOLE expansion stays in the F38 throughput term; if Turn 1700 already '
                  'includes leaf commitments this double-counts them (against R9.8). Parsing, VOLE reconstruction, challenge '
                  'derivation and payment binding are not timed, so every fit is an upper bound on headroom. AES-NI assumed. '
                  'Rates 124.0 / 11.51 ns are Turn 1754 medians rounded as published. Synthetic seeds. v0.9 unaffected.'),
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: F44 %s; headroom tau15 pub %.4f -> homog %.4f ms, tau16 homog %.4f ms; fits tau15 %s tau16 %s; z3/exact mismatches %d' % (
        status.split(':')[0], float(head['r98_published_tau15']), float(head[P15]), float(head[P16]), ok15, ok16, mism))


if __name__ == '__main__':
    main()
