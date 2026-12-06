#!/usr/bin/env python3
"""SIT-BIP-0501 R9.18: hardware-neutral leaf PRG and worst-host debit pricing.

Responds to Red-Team SR1-F50 (Turn 1794). R9.10 mandated AES-128-CTR leaf expansion.
F50 masked AES-NI (OpenSSL 'vpaes' and 'table' paths, a proxy for ARMv8 boards without
crypto extensions) and found D(t) = 2,160,000-2,280,000 WU, with a frozen-debit block at
5.447x honest work P. The frozen 480,000 WU debit therefore holds only on AES hosts.

R9.18 (tau = 16, width 225,601 bits, E = 453,891 B, carrier class and the R9.17 per-envelope
charge all unchanged; the PRG does not change any wire byte because seeds stay 16 bytes):
  R9.18-a  The debit D is set by R9.13 D(t) on the WORST qualified consumer profile:
           x86-64 baseline (SSE2, no AES-NI) and ARMv8-A without crypto extensions.
  R9.18-b  The leaf PRG is whichever candidate minimises worst-profile D. Candidates:
           AES-128-CTR (OpenSSL, measured under AES-NI / vpaes / table masks) and ChaCha12 /
           ChaCha20 written only in GCC vector extensions (4 or 8 x 32-bit lanes), which compile
           to SSE2 on x86-64 and NEON on ARMv8 with no runtime dispatch and no crypto ISA.
           ChaCha leaf key = seed(16) || h0[0..16]; nonce = LE32(tree) || LE32(leaf) || 0;
           counter from 0. The public salt gives each proof and position its own domain.
           ChaCha8 is reported as a sensitivity row only and is not eligible.
  R9.18-c  (F50-a) D may be set only from a reference receiver whose row-XOR loops are verified
           vectorised and whose cipher context is selected once.
Timing model: t = 27.7651 ms (R9.16) + max(0, X_worst - X_aesni), i.e. the AES-NI keystream
share is replaced by the candidate's worst-profile keystream time. A faster PRG gets no credit
below the frozen estimate. Only verify_cmd counts. v0.9 is unaffected.

Usage: python3 <this> (full x86-64 gate) | --bench-only (any Linux arch; for the V2 bounty).
"""
import ctypes as ct
import json
import math
import os
import platform
import random
import re
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr
from pathlib import Path

WIDTH, TREES = 225601, 16
ROW = (WIDTH + 7) // 8                 # 28,201 B per leaf row
LEAVES = TREES * 256 - TREES           # 4,080 expanded leaves per proof
VOL = ROW * LEAVES                     # 115,060,080 B keystream per proof
ROUNDS, TRIALS = 3, 5
BLOCK_WU, GRID_WU = 4_000_000, 40_000
RATIO = Fr(6, 5)
P_MS = Fr(20977, 100)
E_BYTES = 453_891
D_FROZEN = 480_000
T_R916 = Fr('27.7651')
MASKS = {'native': None, 'vpaes': '~0x200000200000000', 'table': '~0x200020200000000'}
CHACHA_ALL = [('chacha12_l4', 4, 12), ('chacha12_l8', 8, 12), ('chacha20_l4', 4, 20),
              ('chacha20_l8', 8, 20), ('chacha8_l8', 8, 8)]
CHACHA_MASKED = [c for c in CHACHA_ALL if c[2] == 12]
M32 = 0xffffffff

CHACHA_HDR = r'''
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <time.h>
static inline uint32_t ld32(const uint8_t *p){return (uint32_t)p[0]|((uint32_t)p[1]<<8)|((uint32_t)p[2]<<16)|((uint32_t)p[3]<<24);}
static inline void st32(uint8_t *p,uint32_t w){p[0]=(uint8_t)w;p[1]=(uint8_t)(w>>8);p[2]=(uint8_t)(w>>16);p[3]=(uint8_t)(w>>24);}
static long long tns(void){struct timespec t;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t);return (long long)t.tv_sec*1000000000LL+t.tv_nsec;}
#define ROTL(x,n) (((x)<<(n))|((x)>>(32-(n))))
#define QR(a,b,c,d) do{a+=b;d^=a;d=ROTL(d,16);c+=d;b^=c;b=ROTL(b,12);a+=b;d^=a;d=ROTL(d,8);c+=d;b^=c;b=ROTL(b,7);}while(0)
'''

CHACHA_TMPL = r'''
typedef uint32_t v@N@ __attribute__((vector_size(4*@L@)));
static void chacha_@N@(const uint8_t *key,const uint8_t *nonce,uint32_t ctr,int rounds,uint8_t *out,size_t len){
  uint32_t s[16];
  s[0]=0x61707865u; s[1]=0x3320646eu; s[2]=0x79622d32u; s[3]=0x6b206574u;
  for(int i=0;i<8;i++) s[4+i]=ld32(key+4*i);
  s[12]=ctr;
  for(int i=0;i<3;i++) s[13+i]=ld32(nonce+4*i);
  uint8_t tail[64*@L@];
  while(len){
    v@N@ x[16], o[16];
    for(int i=0;i<16;i++) for(int j=0;j<@L@;j++) x[i][j]=s[i];
    for(int j=0;j<@L@;j++) x[12][j]=s[12]+(uint32_t)j;
    for(int i=0;i<16;i++) o[i]=x[i];
    for(int r=0;r<rounds;r+=2){
      QR(x[0],x[4],x[8],x[12]); QR(x[1],x[5],x[9],x[13]); QR(x[2],x[6],x[10],x[14]); QR(x[3],x[7],x[11],x[15]);
      QR(x[0],x[5],x[10],x[15]); QR(x[1],x[6],x[11],x[12]); QR(x[2],x[7],x[8],x[13]); QR(x[3],x[4],x[9],x[14]);
    }
    for(int i=0;i<16;i++) x[i]+=o[i];
    size_t n = len >= (size_t)(64*@L@) ? (size_t)(64*@L@) : len;
    uint8_t *dst = (n == (size_t)(64*@L@)) ? out : tail;
    for(int j=0;j<@L@;j++) for(int i=0;i<16;i++) st32(dst+64*j+4*i,(uint32_t)x[i][j]);
    if(dst==tail) memcpy(out,tail,n);
    out+=n; len-=n; s[12]+=@L@;
  }
}
'''

CHACHA_TAIL = r'''
static void chacha_any(int lanes,const uint8_t *k,const uint8_t *nn,uint32_t c,int r,uint8_t *o,size_t len){
  if(lanes==8) chacha_l8(k,nn,c,r,o,len); else chacha_l4(k,nn,c,r,o,len);
}
int chacha_fill(int lanes,const uint8_t *key,const uint8_t *nonce,uint32_t ctr,int rounds,uint8_t *out,size_t len){
  if(lanes!=4&&lanes!=8) return 1;
  if(rounds<2||rounds%2) return 2;
  chacha_any(lanes,key,nonce,ctr,rounds,out,len);
  return 0;
}
long long chacha_expand(int lanes,int rounds,const uint8_t *seeds,const uint8_t *salt,int n,size_t row,uint8_t *buf,uint64_t *acc){
  uint8_t key[32], nonce[12]; uint64_t a=0;
  memcpy(key+16,salt,16);
  long long t0=tns();
  for(int i=0;i<n;i++){
    memcpy(key,seeds+16*(size_t)i,16);
    st32(nonce,(uint32_t)(i/255)); st32(nonce+4,(uint32_t)(i%255)); st32(nonce+8,0);
    chacha_any(lanes,key,nonce,0,rounds,buf,row);
    uint64_t w; memcpy(&w,buf+((size_t)i*8)%(row-8),8); a^=w;
  }
  long long el=tns()-t0; *acc=a; return el;
}
'''

AES_SRC = r'''
#include <stdlib.h>
#include <openssl/evp.h>
int aes_fill(const uint8_t *key,const uint8_t *iv,uint8_t *out,int len){
  EVP_CIPHER_CTX *c=EVP_CIPHER_CTX_new(); int n=0;
  int ok = c && EVP_EncryptInit_ex(c,EVP_aes_128_ctr(),NULL,key,iv)==1 && EVP_EncryptUpdate(c,out,&n,out,len)==1 && n==len;
  if(c) EVP_CIPHER_CTX_free(c);
  return ok?0:1;
}
int ossl_chacha20(const uint8_t *key,const uint8_t *iv16,uint8_t *out,int len){
  EVP_CIPHER_CTX *c=EVP_CIPHER_CTX_new(); int n=0;
  int ok = c && EVP_EncryptInit_ex(c,EVP_chacha20(),NULL,key,iv16)==1 && EVP_EncryptUpdate(c,out,&n,out,len)==1 && n==len;
  if(c) EVP_CIPHER_CTX_free(c);
  return ok?0:1;
}
long long aes_expand(const uint8_t *seeds,const uint8_t *salt,int n,int row,uint8_t *buf,uint64_t *acc){
  EVP_CIPHER_CTX *c=EVP_CIPHER_CTX_new(); uint8_t *z=calloc((size_t)row,1); uint8_t iv[16]; int outl=0; uint64_t a=0;
  if(!c||!z||EVP_EncryptInit_ex(c,EVP_aes_128_ctr(),NULL,NULL,NULL)!=1){ if(c) EVP_CIPHER_CTX_free(c); free(z); return -1; }
  long long t0=tns();
  for(int i=0;i<n;i++){
    memcpy(iv,salt,8); st32(iv+8,(uint32_t)i); st32(iv+12,0);
    if(EVP_EncryptInit_ex(c,NULL,NULL,seeds+16*(size_t)i,iv)!=1||EVP_EncryptUpdate(c,buf,&outl,z,row)!=1||outl!=row){
      EVP_CIPHER_CTX_free(c); free(z); return -1; }
    uint64_t w; memcpy(&w,buf+((size_t)i*8)%((size_t)row-8),8); a^=w;
  }
  long long el=tns()-t0; EVP_CIPHER_CTX_free(c); free(z); *acc=a; return el;
}
'''


def chacha_src():
    return (CHACHA_HDR + CHACHA_TMPL.replace('@N@', 'l4').replace('@L@', '4') +
            CHACHA_TMPL.replace('@N@', 'l8').replace('@L@', '8') + CHACHA_TAIL)


def arch_flags():
    m = platform.machine()
    if m in ('x86_64', 'AMD64'):
        return m, ['-O3', '-march=x86-64', '-mtune=generic', '-std=gnu11']
    if m in ('aarch64', 'arm64'):
        return m, ['-O3', '-march=armv8-a', '-std=gnu11']
    return m, ['-O3', '-std=gnu11']


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def bind(lib):
    P, U64P = ct.c_void_p, ct.POINTER(ct.c_uint64)
    lib.chacha_fill.argtypes = [ct.c_int, ct.c_char_p, ct.c_char_p, ct.c_uint32, ct.c_int, P, ct.c_size_t]
    lib.chacha_fill.restype = ct.c_int
    lib.chacha_expand.argtypes = [ct.c_int, ct.c_int, ct.c_char_p, ct.c_char_p, ct.c_int, ct.c_size_t, P, U64P]
    lib.chacha_expand.restype = ct.c_longlong
    lib.aes_fill.argtypes = [ct.c_char_p, ct.c_char_p, P, ct.c_int]
    lib.aes_fill.restype = ct.c_int
    lib.ossl_chacha20.argtypes = [ct.c_char_p, ct.c_char_p, P, ct.c_int]
    lib.ossl_chacha20.restype = ct.c_int
    lib.aes_expand.argtypes = [ct.c_char_p, ct.c_char_p, ct.c_int, ct.c_int, P, U64P]
    lib.aes_expand.restype = ct.c_longlong
    return lib


def fill(lib, lanes, key, nonce, ctr, rounds, n):
    b = ct.create_string_buffer(n)
    require(lib.chacha_fill(lanes, key, nonce, ctr, rounds, b, n) == 0, 'chacha_fill rc')
    return b.raw


def py_chacha(key, nonce, ctr, rounds, n):
    def rl(x, k):
        return ((x << k) | (x >> (32 - k))) & M32
    out = b''
    while len(out) < n:
        s = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] + list(struct.unpack('<8I', key)) + \
            [ctr & M32] + list(struct.unpack('<3I', nonce))
        x = s[:]
        for _ in range(rounds // 2):
            for a, b, c, d in ((0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                               (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)):
                x[a] = (x[a] + x[b]) & M32; x[d] = rl(x[d] ^ x[a], 16)
                x[c] = (x[c] + x[d]) & M32; x[b] = rl(x[b] ^ x[c], 12)
                x[a] = (x[a] + x[b]) & M32; x[d] = rl(x[d] ^ x[a], 8)
                x[c] = (x[c] + x[d]) & M32; x[b] = rl(x[b] ^ x[c], 7)
        out += struct.pack('<16I', *[(x[i] + s[i]) & M32 for i in range(16)])
        ctr += 1
    return out[:n]


def kats(lib):
    res = {'zero_chacha20': None, 'ossl_diff_cases': 0, 'pyref_cases': 0, 'lane_agree_cases': 0, 'aes_zero': None}
    z = fill(lib, 4, bytes(32), bytes(12), 0, 20, 16).hex()
    res['zero_chacha20'] = z[:16]
    require(z.startswith('76b8e0ada0f13d90'), 'ChaCha20 zero-key KAT failed: ' + z)
    rng = random.Random(7)
    for _ in range(6):
        key, nonce = rng.randbytes(32), rng.randbytes(12)
        ctr = rng.choice([0, 1, 7, 1000])
        for n in (1, 63, 64, 65, 255, 256, 257, 511, 513, 1000, ROW):
            o = ct.create_string_buffer(n)
            require(lib.ossl_chacha20(key, ctr.to_bytes(4, 'little') + nonce, o, n) == 0, 'openssl chacha20')
            a4, a8 = fill(lib, 4, key, nonce, ctr, 20, n), fill(lib, 8, key, nonce, ctr, 20, n)
            require(a4 == o.raw and a8 == o.raw, 'ChaCha20 vs OpenSSL mismatch n=%d' % n)
            res['ossl_diff_cases'] += 1
            for r in (8, 12):
                b4, b8 = fill(lib, 4, key, nonce, ctr, r, n), fill(lib, 8, key, nonce, ctr, r, n)
                require(b4 == b8, 'lane disagreement r=%d n=%d' % (r, n))
                res['lane_agree_cases'] += 1
                if n <= 600:
                    require(b4 == py_chacha(key, nonce, ctr, r, n), 'pyref mismatch r=%d n=%d' % (r, n))
                    res['pyref_cases'] += 1
            if n <= 600:
                require(a4 == py_chacha(key, nonce, ctr, 20, n), 'pyref mismatch r=20')
                res['pyref_cases'] += 1
    b = ct.create_string_buffer(16)
    require(lib.aes_fill(bytes(16), bytes(16), b, 16) == 0, 'aes_fill rc')
    res['aes_zero'] = b.raw.hex()
    require(res['aes_zero'] == '66e94bd4ef8a2c3b884cfa59ca342b2e', 'AES-128 KAT failed')
    return res


def asm_scan(tmp, flags):
    src = tmp / 'chacha_only.c'
    src.write_text(chacha_src())
    s = tmp / 'chacha_only.s'
    subprocess.run(['gcc', *flags, '-S', str(src), '-o', str(s)], check=True)
    a = s.read_text(errors='replace')
    found = {k: bool(re.search(p, a)) for k, p in (('aes', r'\baes(enc|e)\b|aesenc'), ('pshufb', r'pshufb'),
                                                  ('ymm', r'%ymm'), ('zmm', r'%zmm'), ('xmm', r'%xmm'),
                                                  ('paddd', r'\bpaddd\b'), ('neon_add', r'\badd\s+v\d+\.4s'))}
    return found


def build(tmp, flags):
    c = tmp / 'prg.c'
    c.write_text(chacha_src() + AES_SRC)
    so = tmp / 'prg.so'
    subprocess.run(['gcc', *flags, '-fPIC', '-shared', '-Wno-deprecated-declarations', str(c), '-o', str(so), '-lcrypto'],
                   check=True)
    return str(so)


# ---------------------------------------------------------------- child side
def child(so, core, mode):
    core = int(core)
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'affinity')
    lib = bind(ct.CDLL(so))
    rng = random.Random(1)
    seeds = rng.randbytes(16 * LEAVES)
    salt = bytes(range(16))
    buf = ct.create_string_buffer(ROW)
    acc = ct.c_uint64()
    cfgs = [('aes128ctr', None)] + [(n, (l, r)) for n, l, r in (CHACHA_ALL if mode == 'full' else CHACHA_MASKED)]

    def run(cfg):
        name, p = cfg
        if p is None:
            ns = lib.aes_expand(seeds, salt, LEAVES, ROW, buf, ct.byref(acc))
        else:
            ns = lib.chacha_expand(p[0], p[1], seeds, salt, LEAVES, ROW, buf, ct.byref(acc))
        require(ns > 0, name + ' expand failed')
        return ns

    for cfg in cfgs:
        run(cfg)
    out = {c[0]: [] for c in cfgs}
    for t in range(TRIALS):
        k = t % len(cfgs)
        for cfg in cfgs[k:] + cfgs[:k]:
            out[cfg[0]].append(run(cfg))
    print(json.dumps({'samples_ns': out, 'ia32cap': os.environ.get('OPENSSL_ia32cap'), 'core': core}))


# --------------------------------------------------------------- parent side
def allow_ms(d):
    return RATIO * P_MS * d / BLOCK_WU


def debit(t):
    dmin = math.ceil(t * BLOCK_WU / (RATIO * P_MS))
    d = max(-(-dmin // GRID_WU) * GRID_WU, E_BYTES)
    return d if d <= BLOCK_WU else None


def mix_exceeds(d, t):
    import z3
    s = z3.Solver()
    n, w = z3.Int('n'), z3.Real('w')
    pq = z3.Q(P_MS.numerator, P_MS.denominator)
    tq = z3.Q(t.numerator, t.denominator)
    s.add(n >= 0, w >= 0, n * d + w <= BLOCK_WU)
    s.add(z3.ToReal(n) * tq + z3.Q(6, 5) * pq * w / BLOCK_WU > z3.Q(6, 5) * pq)
    return str(s.check())


def run_children(so, core, masks):
    raw = {}
    for r in range(ROUNDS):
        order = masks[r % len(masks):] + masks[:r % len(masks)]
        for m in order:
            env = {k: v for k, v in os.environ.items() if k != 'OPENSSL_ia32cap'}
            if MASKS[m]:
                env['OPENSSL_ia32cap'] = MASKS[m]
            p = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--child', so, str(core),
                                'full' if m == 'native' else 'masked'], env=env, capture_output=True, text=True, timeout=600)
            require(p.returncode == 0, 'child %s failed: %s' % (m, p.stderr[-800:]))
            rec = json.loads(p.stdout.strip().splitlines()[-1])
            require(rec['ia32cap'] == MASKS[m], 'mask not delivered')
            for name, xs in rec['samples_ns'].items():
                raw.setdefault((m, name), []).extend(xs)
    return {k: statistics.median(v) / 1e6 for k, v in raw.items()}, raw


def main():
    if len(sys.argv) > 1 and sys.argv[1] == '--child':
        child(*sys.argv[2:5])
        return
    T0 = time.time()
    bench_only = '--bench-only' in sys.argv
    require(sys.platform.startswith('linux'), 'Linux required')
    arch, flags = arch_flags()
    core = min(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        so = build(tmp, flags)
        asm = asm_scan(tmp, flags)
        lib = bind(ct.CDLL(so))
        kat = kats(lib)
        require(not asm['aes'] and not asm['pshufb'] and not asm['ymm'] and not asm['zmm'],
                'ChaCha kernel uses non-baseline instructions: %s' % asm)
        require(asm['paddd'] or asm['neon_add'], 'ChaCha kernel not vectorised: %s' % asm)
        masks = ['native'] if (bench_only or arch != 'x86_64') else ['native', 'vpaes', 'table']
        med, raw = run_children(so, core, masks)

    names = ['aes128ctr'] + [c[0] for c in CHACHA_ALL]
    med_ms = {m: {n: round(med[(m, n)], 4) for n in names if (m, n) in med} for m in masks}
    if bench_only or arch != 'x86_64':
        nat = med_ms['native']
        print(json.dumps({'mode': 'bench_only', 'arch': arch, 'flags': flags, 'keystream_bytes': VOL,
                          'median_ms_per_proof_volume': nat, 'kat': kat, 'asm': asm,
                          'chacha12_l4_over_aes': round(nat['chacha12_l4'] / nat['aes128ctr'], 4),
                          'chacha12_l8_over_aes': round(nat['chacha12_l8'] / nat['aes128ctr'], 4),
                          'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}, indent=1))
        return

    a_ni = med[('native', 'aes128ctr')]
    aes_vp = med[('vpaes', 'aes128ctr')] / a_ni
    require(aes_vp >= 1.5, 'AES-NI mask ineffective (%.3f)' % aes_vp)
    inv = {}
    for n, _, _ in CHACHA_MASKED:
        xs = [med[(m, n)] for m in masks]
        inv[n] = round(max(xs) / min(xs), 4)
        require(inv[n] <= 1.25, '%s varies %.3fx across OpenSSL masks (noise?)' % (n, inv[n]))
    require(debit(T_R916) == D_FROZEN, 'R9.16 baseline debit not reproduced')

    def worst(n):
        return max(med[(m, n)] for m in masks if (m, n) in med)

    def row(x_ms):
        x = Fr(x_ms).limit_denominator(10 ** 6)
        t = T_R916 + max(Fr(0), x - Fr(a_ni).limit_denominator(10 ** 6))
        d = debit(t)
        r = {'worst_keystream_ms': round(float(x), 4), 't_proof_ms': round(float(t), 4), 'd_wu': d,
             'proofs_per_block': (BLOCK_WU // d) if d else 0,
             'z3_mix_exceeds_at_d': mix_exceeds(d, t) if d else 'no_fit'}
        if d and d - GRID_WU >= E_BYTES:
            r['z3_mix_exceeds_at_d_minus_step'] = mix_exceeds(d - GRID_WU, t)
        n8 = BLOCK_WU // D_FROZEN
        r['frozen_480k_block_over_P'] = round(float((n8 * t + allow_ms(BLOCK_WU - n8 * D_FROZEN)) / P_MS), 4)
        return r, d, t

    cand = {}
    aes_row, aes_d, _ = row(worst('aes128ctr'))
    cand['AES-128-CTR'] = dict(aes_row, worst_profile=max(masks, key=lambda m: med[(m, 'aes128ctr')]))
    for prim, lanes_names in (('ChaCha12', ['chacha12_l4', 'chacha12_l8']), ('ChaCha20', ['chacha20_l4', 'chacha20_l8'])):
        best = min(lanes_names, key=worst)
        r, _, _ = row(worst(best))
        cand[prim] = dict(r, reference_impl=best)
    sens, _, _ = row(worst('chacha8_l8'))
    eligible = {k: v for k, v in cand.items() if v['d_wu']}
    chosen = min(eligible, key=lambda k: (eligible[k]['d_wu'], eligible[k]['t_proof_ms']))
    ch = cand[chosen]
    require(ch['z3_mix_exceeds_at_d'] == 'unsat', 'chosen D fails 1.2x mix')

    rule = {
        'R9.18-a': 'D = R9.13 D(t) evaluated on the worst qualified profile (x86-64 SSE2 baseline without AES-NI; ARMv8-A without crypto extensions). G2 becomes an activation precondition measured on real ARM64 hardware.',
        'R9.18-b': ('Leaf PRG = %s. ' % chosen) + ('ChaCha leaf key = seed(16)||h0[0..16], nonce = LE32(tree)||LE32(leaf)||0, counter from 0; reference kernel uses only 32-bit vector add/xor/shift (SSE2/NEON).' if chosen != 'AES-128-CTR' else 'AES-128-CTR retained, D priced at its worst masked profile.'),
        'R9.18-c': 'D only from a reference receiver whose row-XOR loops are verified vectorised and whose cipher context is selected once (F50-a); the T1780 receiver form is non-reference.',
        'unchanged': 'tau=16, width 225,601, E=453,891 B, carrier class (<=23 claims), R9.17 W_charged = W_tx + p*(max(E,D)-E); seeds stay 16 B so no wire byte changes.',
    }
    result = {
        'rule': 'SIT-BIP-0501 R9.18: worst-host debit pricing and hardware-neutral leaf PRG',
        'responds_to': 'Red-Team SR1-F50 (Turn 1794)',
        'fixture': {'width_bits': WIDTH, 'trees': TREES, 'leaves': LEAVES, 'row_bytes': ROW, 'keystream_bytes': VOL},
        'kat': kat, 'asm_scan_chacha_kernel': asm,
        'median_ms_per_proof_volume': med_ms,
        'aes_vpaes_over_aesni': round(aes_vp, 4),
        'aes_table_over_aesni': round(med[('table', 'aes128ctr')] / a_ni, 4),
        'chacha_mask_invariance_max_over_min': inv,
        'candidates': cand,
        'sensitivity_chacha8_not_eligible': sens,
        'chosen_prg': chosen,
        'chosen_d_wu': ch['d_wu'], 'chosen_proofs_per_block': ch['proofs_per_block'],
        'aes_worst_d_wu': aes_d,
        'rule_text': rule,
        'gates': ['G2: run --bench-only on Cortex-A72 (no crypto ext), Cortex-A76, Apple M, RISC-V; D = max over measured hosts via D(t)',
                  'G4 native tau=16 receiver re-timed with the chosen PRG',
                  'F36 independent end-to-end verifier still open'],
        'env': {'arch': arch, 'flags': flags, 'pinned_cpu': core, 'rounds': ROUNDS, 'trials_per_child': TRIALS, 'masks': MASKS},
        'scope': 'Keystream generation only, one pinned core, x86 OpenSSL masks as AES-less proxy; non-PRG receiver work taken from the R9.16 27.7651 ms estimate and never credited below it. P assumed AES-free (F50 convention). The debit is block space paid to miners, not a burn. No bitcoind; v0.9 unaffected.',
        'status': 'PASS',
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(result, indent=1))
    print('PASS: R9.18 chosen %s D=%s WU (%s proofs/block) vs AES worst D=%s | aes_ni %.2f ms vpaes x%.2f | chacha12 worst %.2f ms | kat ossl %d pyref %d | z3 %s' % (
        chosen, ch['d_wu'], ch['proofs_per_block'], aes_d, a_ni, aes_vp, cand['ChaCha12']['worst_keystream_ms'],
        kat['ossl_diff_cases'], kat['pyref_cases'], ch['z3_mix_exceeds_at_d']))


if __name__ == '__main__':
    main()
