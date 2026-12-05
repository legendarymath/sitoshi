"""Measure first-use and repeat verification for a wallet's own Falcon-padded-512 key.

The cache is derived locally from the enrolled public key. Its storage must have
integrity and bind it to that enrollment. A wallet can rebuild it from the public
key on restore. Never accept a cache supplied by the transaction being verified.
--save-corpus and --load-corpus support exact replay using public data only.
"""
import argparse
import ctypes
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

ALG = 'Falcon-padded-512'
Q = 12289
N = 512
PSI = next(x for x in range(2, Q) if pow(x, N, Q) == Q - 1)

C = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#define N 512u
#define Q 12289u
#define PSI ROOT_VALUE
#define RATE 136u
#define BOUND 34034726u

typedef struct { uint64_t a[25]; unsigned pos; } Shake;
static uint64_t rol(uint64_t a, unsigned n) { return (a << n) | (a >> (64 - n)); }
static void permute(uint64_t a[25]) {
    static const uint64_t rc[24] = {
        0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
        0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
        0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
    static const unsigned rotation[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
    static const unsigned index[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
    uint64_t t[5];
    for (unsigned round = 0; round < 24; round++) {
        for (unsigned i = 0; i < 5; i++) t[i] = a[i]^a[i+5]^a[i+10]^a[i+15]^a[i+20];
        for (unsigned i = 0; i < 5; i++) {
            uint64_t d = t[(i+4)%5] ^ rol(t[(i+1)%5], 1);
            for (unsigned j = i; j < 25; j += 5) a[j] ^= d;
        }
        uint64_t prev = a[1];
        for (unsigned i = 0; i < 24; i++) {
            uint64_t next = a[index[i]];
            a[index[i]] = rol(prev, rotation[i]);
            prev = next;
        }
        for (unsigned j = 0; j < 25; j += 5) {
            for (unsigned i = 0; i < 5; i++) t[i] = a[j+i];
            for (unsigned i = 0; i < 5; i++) a[j+i] = t[i] ^ (~t[(i+1)%5] & t[(i+2)%5]);
        }
        a[0] ^= rc[round];
    }
}
static void mix(Shake *s, unsigned pos, unsigned v) {
    s->a[pos/8] ^= (uint64_t)v << (8*(pos%8));
}
static void absorb(Shake *s, const uint8_t *p, size_t len) {
    for (size_t i = 0; i < len; i++) {
        mix(s, s->pos++, p[i]);
        if (s->pos == RATE) { permute(s->a); s->pos = 0; }
    }
}
static void finish(Shake *s) {
    mix(s, s->pos, 31); mix(s, RATE-1, 128); permute(s->a); s->pos = 0;
}
static unsigned squeeze(Shake *s) {
    if (s->pos == RATE) { permute(s->a); s->pos = 0; }
    unsigned i = s->pos++;
    return (s->a[i/8] >> (8*(i%8))) & 255;
}
void xof(const uint8_t *p, size_t len, uint8_t *out, size_t n) {
    Shake s = {0}; absorb(&s, p, len); finish(&s);
    for (size_t i = 0; i < n; i++) out[i] = (uint8_t)squeeze(&s);
}
static unsigned mul(unsigned a, unsigned b) { return a*b % Q; }
static unsigned power(unsigned a, unsigned e) {
    unsigned r = 1;
    while (e) { if (e & 1) r = mul(r,a); a = mul(a,a); e >>= 1; }
    return r;
}
static void twist(uint16_t a[N], unsigned base, unsigned factor) {
    for (unsigned i = 0; i < N; i++) { a[i] = mul(a[i],factor); factor = mul(factor,base); }
}
static void transform(uint16_t a[N], int inverse) {
    unsigned base = inverse ? power(PSI,Q-2) : PSI;
    if (!inverse) twist(a,base,1);
    for (unsigned i = 1, j = 0; i < N; i++) {
        unsigned bit = N/2;
        while (j & bit) { j ^= bit; bit >>= 1; }
        j ^= bit;
        if (i < j) { uint16_t tmp = a[i]; a[i] = a[j]; a[j] = tmp; }
    }
    for (unsigned width = 2; width <= N; width *= 2) {
        unsigned step = power(base,2*N/width);
        for (unsigned off = 0; off < N; off += width) {
            unsigned w = 1;
            for (unsigned j = 0; j < width/2; j++) {
                unsigned ix = off+j, u = a[ix], v = mul(w,a[ix+width/2]);
                a[ix] = (u+v)%Q; a[ix+width/2] = (u+Q-v)%Q;
                w = mul(w,step);
            }
        }
    }
    if (inverse) twist(a,base,power(N,Q-2));
}
static unsigned read14(const uint8_t *p, unsigned i) {
    unsigned bit = 14*i, j = bit/8, r = bit%8;
    unsigned word = ((unsigned)p[j]<<16) | ((unsigned)p[j+1]<<8);
    if (r > 2) word |= p[j+2];
    return (word>>(10-r)) & 16383;
}
int prepare(const uint8_t *pk, size_t len, uint8_t *out) {
    if (len != 897 || pk[0] != 9) return 0;
    uint16_t a[N];
    for (unsigned i = 0; i < N; i++) { a[i] = read14(pk+1,i); if (a[i] >= Q) return 0; }
    transform(a,0);
    uint32_t acc = 0; unsigned bits = 0, n = 0;
    for (unsigned i = 0; i < N; i++) {
        acc = (acc<<14) | a[i]; bits += 14;
        while (bits >= 8) { bits -= 8; out[n++] = (uint8_t)(acc>>bits); }
    }
    return n == 896 && bits == 0;
}
static unsigned bit_at(const uint8_t *s, unsigned i) { return (s[i/8]>>(7-i%8)) & 1; }
static int decode(const uint8_t *p, uint16_t a[N], uint64_t *norm) {
    const unsigned end = 625*8;
    unsigned bit = 0;
    for (unsigned i = 0; i < N; i++) {
        if (bit+8 > end) return 0;
        unsigned sign = bit_at(p,bit++), v = 0;
        for (unsigned j = 0; j < 7; j++) v = 2*v+bit_at(p,bit++);
        while (bit < end && !bit_at(p,bit)) { bit++; v += 128; if (v > 2047) return 0; }
        if (bit == end || (sign && !v)) return 0;
        bit++; a[i] = sign ? Q-v : v; *norm += v*v;
    }
    while (bit < end) if (bit_at(p,bit++)) return 0;
    return *norm <= BOUND;
}
int cached(const uint8_t *cache, size_t clen, const uint8_t *m, size_t mlen,
           const uint8_t *sig, size_t slen) {
    if (clen != 896 || slen != 666 || sig[0] != 0x39) return 0;
    uint16_t a[N]; uint64_t norm = 0;
    if (!decode(sig+41,a,&norm)) return 0;
    transform(a,0);
    for (unsigned i = 0; i < N; i++) {
        unsigned h = read14(cache,i); if (h >= Q) return 0;
        a[i] = mul(a[i],h);
    }
    transform(a,1);
    Shake s = {0}; absorb(&s,sig+1,40); absorb(&s,m,mlen); finish(&s);
    for (unsigned i = 0; i < N; i++) {
        unsigned c;
        do { c = squeeze(&s)<<8; c |= squeeze(&s); } while (c >= 5*Q);
        unsigned d = (c+Q-a[i])%Q;
        if (d > Q/2) d = Q-d;
        norm += d*d;
    }
    return norm <= BOUND;
}
int fresh(const uint8_t *pk, size_t plen, const uint8_t *m, size_t mlen,
          const uint8_t *sig, size_t slen) {
    uint8_t cache[896];
    return prepare(pk,plen,cache) && cached(cache,sizeof(cache),m,mlen,sig,slen);
}
'''.replace('ROOT_VALUE', str(PSI))


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def public_cases():
    rows = []
    for i in range(8):
        msg = hashlib.sha256(f'Sitoshi Falcon cache fixture {i}'.encode()).digest()
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        rows.append([v.hex() for v in (pk, msg, sig)])
    return rows


def unpack14(buf):
    word = int.from_bytes(buf, 'big')
    return [(word >> (14*(N-1-i))) & 16383 for i in range(N)]


def check_transform(pk, cache):
    coeffs = unpack14(pk[1:])
    expected = []
    for k in range(N):
        point = pow(PSI, 2*k+1, Q)
        value = 0
        for a in reversed(coeffs):
            value = (value*point+a) % Q
        expected.append(value)
    require(unpack14(cache) == expected, 'all 512 independent polynomial evaluations')


def ns_call(fn):
    start = time.thread_time_ns()
    result = fn()
    elapsed = time.thread_time_ns() - start
    require(result, 'timed operation failed')
    return elapsed


def run(work, rows):
    src = work/'falcon.c'
    src.write_text(C)
    subprocess.run(['cc','-std=c11','-O2','-fPIC','-fstack-usage','-Wall','-Wextra','-Werror','-c','falcon.c','-o','falcon.o'], cwd=work, check=True)
    subprocess.run(['cc','-shared','falcon.o','-o','falcon.so'], cwd=work, check=True)
    lib = ctypes.CDLL(str(work/'falcon.so'))
    buf, size, dest = ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p
    lib.xof.argtypes = [buf,size,dest,size]
    lib.xof.restype = None
    lib.prepare.argtypes = [buf,size,dest]
    for fn in (lib.cached, lib.fresh):
        fn.argtypes = [buf,size,buf,size,buf,size]
        fn.restype = ctypes.c_int
    for n in (0,1,95,96,135,136,137,272,301):
        data = bytes(i%251 for i in range(n))
        out = ctypes.create_string_buffer(513)
        lib.xof(data,n,out,513)
        require(out.raw == hashlib.shake_256(data).digest(513), f'SHAKE256 length {n}')
    cases = [tuple(bytes.fromhex(v) for v in row) for row in rows]
    require(len(cases) >= 2 and len({pk for pk,_,_ in cases}) == len(cases), 'distinct keys required')
    caches = []
    scratch = ctypes.create_string_buffer(896)
    for pk, _, _ in cases:
        require(lib.prepare(pk,len(pk),scratch), 'cache generation')
        caches.append(scratch.raw)
    check_transform(cases[0][0], caches[0])
    malformed = bytes([9,255,255])+cases[0][0][3:]
    for invalid in (malformed,cases[0][0][:-1],bytes([0])+cases[0][0][1:]):
        require(not lib.prepare(invalid,len(invalid),scratch), 'malformed public key')
    samples = {k: [] for k in ('prepare','fresh','cached','liboqs')}
    with oqs.Signature(ALG) as ref:
        for i,(pk,msg,sig) in enumerate(cases):
            cache = caches[i]
            def native(fn,key,message,signature):
                return fn(key,len(key),message,len(message),signature,len(signature))
            alt = (i+1)%len(cases)
            for key,pre,m,s,expected in (
                (pk,cache,msg,sig,True), (pk,cache,msg+b'!',sig,False),
                (cases[alt][0],caches[alt],msg,sig,False),
                (pk,cache,msg,sig[:1]+bytes([sig[1]^1])+sig[2:],False),
                (pk,cache,msg,sig[:-1],False), (pk,cache,msg,sig+b'\x00',False),
                (pk,cache,msg,bytes([0])+sig[1:],False)):
                require(bool(ref.verify(m,s,key)) == expected, 'liboqs control')
                require(bool(native(lib.fresh,key,m,s)) == expected, 'first-use control')
                require(bool(native(lib.cached,pre,m,s)) == expected, 'repeat-use control')
            require(not native(lib.cached,cache[:-1],msg,sig), 'truncated cache')
            require(not native(lib.cached,b'\xff\xff'+cache[2:],msg,sig), 'out-of-field cache word')
            jobs = [('prepare',lambda: lib.prepare(pk,len(pk),scratch)),
                    ('fresh',lambda: native(lib.fresh,pk,msg,sig)),
                    ('cached',lambda: native(lib.cached,cache,msg,sig)),
                    ('liboqs',lambda: ref.verify(msg,sig,pk))]
            by_fixture = {k: [] for k in samples}
            for round_id in range(12):
                shift = (round_id+i)%len(jobs)
                for name,fn in jobs[shift:]+jobs[:shift]:
                    by_fixture[name].append(ns_call(fn))
            for k in samples:
                samples[k].append(statistics.median(by_fixture[k]))
    frames = {}
    for line in (work/'falcon.su').read_text().splitlines():
        where, amount, kind = line.split('\t')
        frames[where.rsplit(':',1)[-1]] = [int(amount),kind]
    encoded = json.dumps(rows,separators=(',',':')).encode()
    return {'status':'PASS','profile':ALG,'fixtures':len(cases),'cpu':min(os.sched_getaffinity(0)),
            'arch':platform.machine(),'compiler':subprocess.check_output(['cc','--version'],text=True).splitlines()[0],
            'liboqs':oqs.oqs_version(),'c_sha256':hashlib.sha256(C.encode()).hexdigest(),
            'corpus_sha256':hashlib.sha256(encoded).hexdigest(),'prepared_key_bytes':len(caches[0]),
            'signature_bytes':len(cases[0][2]),'public_key_bytes':len(cases[0][0]),
            'repeat_mutable_polynomial_bytes':N*ctypes.sizeof(ctypes.c_uint16),
            'compiler_frame_bytes_and_kind':frames,'sample_unit':'thread CPU ns including Python binding',
            'timings_per_operation_per_key':12,'median_ns_by_fixture':samples,
            'paired_fresh_minus_cached_ns':[a-b for a,b in zip(samples['fresh'],samples['cached'])],
            'scope':'Warm host timings. First-use includes cache construction on each call. Repeat-use assumes trusted enrollment storage. Compiler frames are individual functions. Physical peak RAM, signing, leakage and FN-DSA conformance remain open.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--save-corpus',type=Path)
    parser.add_argument('--load-corpus',type=Path)
    args = parser.parse_args()
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    rows = json.loads(args.load_corpus.read_text()) if args.load_corpus else public_cases()
    with tempfile.TemporaryDirectory() as temp:
        result = run(Path(temp),rows)
    if args.save_corpus:
        args.save_corpus.write_text(json.dumps(rows)+'\n')
    print(json.dumps(result,sort_keys=True))
