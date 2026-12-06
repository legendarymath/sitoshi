'''Compare four SHAKE read schedules inside the same independent Falcon-512 verifier.

Run with --save-corpus FILE to retain the public fixtures. Run with --replay FILE
on another machine to use those exact payments. No secret keys are serialized.
'''
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs

PK, SIG, MSG = 897, 666, 32
ROW = PK + SIG + MSG
COUNT = 64
ALG = 'Falcon-padded-512'
SCHEDULES = (1, 8, 9, 10)

C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

enum { N = 512, Q = 12289, RATE = 136, PK = 897, SIG = 666, ROW = 1595 };
static const uint64_t rc[24] = {
  0x0000000000000001ULL,0x0000000000008082ULL,0x800000000000808aULL,0x8000000080008000ULL,
  0x000000000000808bULL,0x0000000080000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
  0x000000000000008aULL,0x0000000000000088ULL,0x0000000080008009ULL,0x000000008000000aULL,
  0x000000008000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
  0x8000000000008002ULL,0x8000000000000080ULL,0x000000000000800aULL,0x800000008000000aULL,
  0x8000000080008081ULL,0x8000000000008080ULL,0x0000000080000001ULL,0x8000000080008008ULL };
static const unsigned rot[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
static const unsigned dst[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
static uint64_t rol(uint64_t x, unsigned n) { return (x << n) | (x >> (64-n)); }
static void keccak(uint64_t a[25]) {
    uint64_t c[5];
    for (int round=0; round<24; ++round) {
        for (int x=0; x<5; ++x) c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (int x=0; x<5; ++x) {
            uint64_t d=c[(x+4)%5]^rol(c[(x+1)%5],1);
            for (int j=x; j<25; j+=5) a[j]^=d;
        }
        uint64_t t=a[1];
        for (int j=0; j<24; ++j) {
            uint64_t old=a[dst[j]]; a[dst[j]]=rol(t,rot[j]); t=old;
        }
        for (int y=0; y<25; y+=5) {
            for (int x=0; x<5; ++x) c[x]=a[y+x];
            for (int x=0; x<5; ++x) a[y+x]=c[x]^((~c[(x+1)%5])&c[(x+2)%5]);
        }
        a[0]^=rc[round];
    }
}
static void xor_byte(uint64_t a[25], int pos, uint8_t b) {
    a[pos/8]^=(uint64_t)b << (8*(pos%8));
}
static void squeeze(uint64_t a[25], uint8_t *out, int pages) {
    for (int p=0; p<pages; ++p) {
        keccak(a);
        for (int i=0; i<RATE; ++i) *out++=(uint8_t)(a[i/8]>>(8*(i%8)));
    }
}
/* Return pages actually squeezed, including prefetched pages. */
int challenge(const uint8_t *nonce, const uint8_t *msg, int first, int wanted, uint16_t *out) {
    if (first<1 || first>10 || wanted<1 || wanted>800) return -1;
    uint64_t state[25]={0}; uint8_t buf[10*RATE];
    for (int i=0; i<40; ++i) xor_byte(state,i,nonce[i]);
    for (int i=0; i<32; ++i) xor_byte(state,40+i,msg[i]);
    xor_byte(state,72,0x1f); xor_byte(state,RATE-1,0x80);
    int filled=0, pages=0, take=first;
    while (filled<wanted) {
        squeeze(state,buf,take); pages+=take;
        for (int i=0; i<take*RATE && filled<wanted; i+=2) {
            unsigned word=((unsigned)buf[i]<<8)|buf[i+1];
            if (word<5*Q) out[filled++]=(uint16_t)(word%Q);
        }
        take=1;
    }
    return pages;
}
static int power(int x, int e) {
    int v=1;
    while (e) { if (e&1) v=v*x%Q; x=x*x%Q; e>>=1; }
    return v;
}
static int twist[N], untwist_scaled[N], roots[2][N];
int prepare(void) {
    int psi=2;
    while (psi<Q && power(psi,N)!=Q-1) ++psi;
    if (psi==Q) return 0;
    int inv=power(psi,Q-2), omega=psi*psi%Q;
    twist[0]=1; untwist_scaled[0]=power(N,Q-2);
    for (int i=1; i<N; ++i) {
        twist[i]=twist[i-1]*psi%Q; untwist_scaled[i]=untwist_scaled[i-1]*inv%Q;
    }
    for (int inverse=0; inverse<2; ++inverse) {
        int w=inverse ? power(omega,Q-2) : omega;
        for (int h=1; h<N; h*=2) {
            int step=power(w,N/(2*h)); roots[inverse][h]=1;
            for (int j=1; j<h; ++j) roots[inverse][h+j]=roots[inverse][h+j-1]*step%Q;
        }
    }
    return 1;
}
static void ntt(int a[N], int inverse) {
    for (int i=1,j=0; i<N; ++i) {
        int bit=N/2;
        while (j&bit) { j^=bit; bit>>=1; }
        j^=bit;
        if (i<j) { int t=a[i]; a[i]=a[j]; a[j]=t; }
    }
    for (int h=1; h<N; h*=2) {
        for (int i=0; i<N; i+=2*h) for (int j=0; j<h; ++j) {
            int u=a[i+j], v=a[i+j+h]*roots[inverse][h+j]%Q;
            a[i+j]=(u+v)%Q; a[i+j+h]=(u+Q-v)%Q;
        }
    }
}
static int bits(const uint8_t *src, int limit, int *at, int count) {
    if (*at+count>limit) return -1;
    int value=0;
    while (count--) { int p=(*at)++; value=2*value+((src[p/8]>>(7-p%8))&1); }
    return value;
}
static int verify_one(const uint8_t *row, int first) {
    const uint8_t *sig=row+PK, *body=sig+41, *msg=sig+SIG;
    if (row[0]!=9 || sig[0]!=0x39) return 0;
    int h[N], s[N], pkbit=0, sigbit=0, limit=8*(SIG-41);
    uint64_t norm=0;
    for (int i=0; i<N; ++i) {
        int v=bits(row+1,8*(PK-1),&pkbit,14);
        if (v<0 || v>=Q) return 0;
        h[i]=v*twist[i]%Q;
        int b=bits(body,limit,&sigbit,8);
        if (b<0) return 0;
        int mag=b&127, stop;
        while ((stop=bits(body,limit,&sigbit,1))==0) {
            mag+=128; if (mag>2047) return 0;
        }
        if (stop<0 || ((b&128) && !mag)) return 0;
        int z=(b&128) ? -mag : mag;
        norm+=(uint64_t)(z*z); s[i]=(z+Q)*twist[i]%Q;
    }
    while (sigbit<limit) if (bits(body,limit,&sigbit,1)!=0) return 0;
    uint16_t c[N];
    if (challenge(sig+1,msg,first,N,c)<0) return 0;
    ntt(h,0); ntt(s,0);
    for (int i=0; i<N; ++i) s[i]=s[i]*h[i]%Q;
    ntt(s,1);
    for (int i=0; i<N; ++i) {
        int z=(c[i]+Q-s[i]*untwist_scaled[i]%Q)%Q;
        if (z>Q/2) z-=Q;
        norm+=(uint64_t)(z*z);
    }
    return norm<=34034726ULL;
}
int panel(const uint8_t *rows, int count, int first) {
    int ok=0;
    for (int i=0; i<count; ++i) ok+=verify_one(rows+(size_t)i*ROW,first);
    return ok;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def fixtures(args):
    if args.replay:
        data = args.replay.read_bytes()
    else:
        rows = []
        for i in range(COUNT):
            msg = hashlib.sha256(b'Sitoshi/Falcon/read-schedule/' + i.to_bytes(4, 'big')).digest()
            with oqs.Signature(ALG) as signer:
                key = signer.generate_keypair()
                sig = signer.sign(msg)
            require((len(key), len(sig)) == (PK, SIG), 'unexpected stock encoding length')
            rows.append(key + sig + msg)
        data = b''.join(rows)
    require(len(data) == COUNT * ROW, 'corpus length')
    rows = [data[i:i + ROW] for i in range(0, len(data), ROW)]
    require(len({r[:PK] for r in rows}) == COUNT, 'expected distinct public keys')
    require(len({r[-MSG:] for r in rows}) == COUNT, 'expected distinct payment digests')
    return data, rows


def reference(nonce, msg, wanted):
    shake = hashlib.shake_256(nonce + msg)
    pages = (wanted + 67) // 68
    while True:
        stream = shake.digest(136 * pages)
        out = []
        for i in range(0, len(stream), 2):
            w = 256 * stream[i] + stream[i + 1]
            if w < 61445:
                out.append(w % 12289)
                if len(out) == wanted:
                    return out, i // 136 + 1
        pages += 1


def check(lib, rows):
    histogram = {}
    with oqs.Signature(ALG) as stock:
        for row in rows:
            key, sig, msg = row[:PK], row[PK:-MSG], row[-MSG:]
            changed = bytes([msg[0] ^ 1]) + msg[1:]
            require(stock.verify(msg, sig, key), 'liboqs rejected a corpus payment')
            require(not stock.verify(changed, sig, key), 'liboqs accepted a changed payment')
            for wanted in (512, 800):
                expect, used = reference(sig[1:41], msg, wanted)
                if wanted == 512:
                    histogram[used] = histogram.get(used, 0) + 1
                else:
                    require(used > 10, 'continuation case did not cross ten pages')
                for first in SCHEDULES:
                    out = (ct.c_uint16 * wanted)()
                    pages = lib.challenge(sig[1:41], msg, first, wanted, out)
                    require(pages == max(used, first) and list(out) == expect, 'SHAKE reader disagrees with hashlib')
            for first in SCHEDULES:
                require(lib.panel(row, 1, first) == 1, 'native verifier rejected a stock payment')
                require(lib.panel(key + sig + changed, 1, first) == 0, 'native verifier accepted a changed payment')
    return histogram


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path)
    parser.add_argument('--save-corpus', type=Path)
    args = parser.parse_args()
    allowed = sorted(os.sched_getaffinity(0))
    cpu = allowed[os.getpid() % len(allowed)]
    os.sched_setaffinity(0, {cpu})
    data, rows = fixtures(args)
    cc = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    require(cc is not None, 'C compiler required')
    flags = ['-std=c99', '-O3', '-shared', '-fPIC']
    with tempfile.TemporaryDirectory() as tmp:
        source, so = Path(tmp)/'reader.c', Path(tmp)/'reader.so'
        source.write_text(C_SOURCE, encoding='ascii')
        subprocess.run([cc, *flags, str(source), '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        lib.prepare.argtypes = []
        lib.challenge.argtypes = [ct.c_char_p, ct.c_char_p, ct.c_int, ct.c_int, ct.POINTER(ct.c_uint16)]
        lib.panel.argtypes = [ct.c_char_p, ct.c_int, ct.c_int]
        require(lib.prepare() == 1, 'NTT initialization')
        histogram = check(lib, rows)
        if args.save_corpus:
            with args.save_corpus.open('xb') as stream:
                stream.write(data)
        samples = {p: [] for p in SCHEDULES}
        for p in SCHEDULES:
            require(lib.panel(data, COUNT, p) == COUNT, 'panel warmup')
        for r in range(24):
            # Each schedule occupies each position and follows each other schedule equally often within rounds.
            order = [SCHEDULES[(j + r) % 4] for j in (0, 1, 3, 2)]
            for p in order:
                start = time.thread_time_ns()
                ok = lib.panel(data, COUNT, p)
                elapsed = time.thread_time_ns() - start
                require(ok == COUNT and elapsed > 0, 'timed verification')
                samples[p].append(elapsed / COUNT)
        ratios = {p: statistics.median(x/y for x, y in zip(samples[p], samples[1])) for p in SCHEDULES}
        version = subprocess.check_output([cc, '--version'], text=True).splitlines()[0]
        print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'distinct_keys': COUNT,
              'corpus_sha256': hashlib.sha256(data).hexdigest(), 'adaptive_pages': histogram,
              'compiler': version, 'flags': flags, 'machine': platform.machine(), 'cpu': cpu,
              'native_source_sha256': hashlib.sha256(C_SOURCE.encode('ascii')).hexdigest(),
              'native_binary_sha256': hashlib.sha256(so.read_bytes()).hexdigest(),
              'median_ns_per_complete_verify': {p: statistics.median(v) for p,v in samples.items()},
              'median_paired_ratio_to_one_page': ratios, 'round_ns_per_verify': samples,
              'scope': 'Independent C verifier of valid padded signatures on 32-byte messages, with fresh decoding per call. liboqs is the interoperability reference. FE-1 disclosure reconstruction and mixed-block accounting are outside the timed path.'}, sort_keys=True))


if __name__ == '__main__':
    run()
