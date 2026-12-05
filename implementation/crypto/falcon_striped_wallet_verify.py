"""Compare three integer-only Falcon-padded-512 wallet self-checks on one CPU.

Write a replayable public corpus with --save-corpus PATH. Reuse it with
--corpus PATH. Cache enrollment is trusted and binds the wallet key and stripe
count. The scratch figures describe mutable polynomial coefficients only.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
import platform
import shlex
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

Q = 12289
N = 512
STRIPES = (1, 4, 8)
PROFILE = 'Falcon-padded-512'
ROOT = next(a for a in range(2, Q) if pow(a, N, Q) == Q - 1)

C = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#define N 512u
#define M (N/R)
#define Q 12289u
#define LIMIT 34034726u
_Static_assert(R == 1 || R == 4 || R == 8, "supported stripe counts");

static unsigned power(unsigned a, unsigned e) {
    unsigned v = 1;
    while (e) {
        if (e & 1) v = v*a % Q;
        a = a*a % Q;
        e >>= 1;
    }
    return v;
}

/* A natural-order, twisted NTT for y^M + 1. */
static void transform(uint16_t *a, int inverse) {
    unsigned psi = power(ROOT1024, R);
    if (inverse) psi = power(psi, Q-2);
    unsigned omega = psi*psi % Q;
    unsigned twist = 1;
    if (!inverse) {
        for (unsigned i=0; i<M; ++i) {
            a[i] = a[i]*twist % Q;
            twist = twist*psi % Q;
        }
    }
    for (unsigned i=1,j=0; i<M; ++i) {
        unsigned bit = M >> 1;
        while (j & bit) { j ^= bit; bit >>= 1; }
        j ^= bit;
        if (i<j) { uint16_t t=a[i]; a[i]=a[j]; a[j]=t; }
    }
    for (unsigned len=2; len<=M; len*=2) {
        unsigned step = power(omega, M/len);
        for (unsigned i=0; i<M; i+=len) {
            unsigned w=1;
            for (unsigned j=0; j<len/2; ++j) {
                unsigned u=a[i+j], v=a[i+j+len/2]*w % Q;
                a[i+j]=(u+v)%Q;
                a[i+j+len/2]=(u+Q-v)%Q;
                w=w*step%Q;
            }
        }
    }
    if (inverse) {
        twist=power(M,Q-2);
        for (unsigned i=0; i<M; ++i) {
            a[i]=a[i]*twist%Q;
            twist=twist*psi%Q;
        }
    }
}

/* Both the wire key and the local cache use big-endian 14-bit words. */
static unsigned read14(const uint8_t *p, unsigned i) {
    unsigned bit=14*i, skip=bit&7;
    p += bit/8;
    unsigned top=((unsigned)p[0]<<8)|p[1];
    if (skip<=2) return (top>>(2-skip)) & 16383;
    return (((top<<8)|p[2])>>(10-skip)) & 16383;
}
static void write14(uint8_t *p, unsigned i, unsigned v) {
    for (unsigned b=0; b<14; ++b) {
        unsigned k=14*i+b;
        p[k/8] |= ((v>>(13-b))&1u)<<(7-(k&7));
    }
}
int enroll(const uint8_t *pk, size_t pn, uint8_t *cache) {
    if (pn!=897 || pk[0]!=9) return 0;
    uint16_t a[M];
    memset(cache,0,896);
    for (unsigned j=0; j<R; ++j) {
        for (unsigned i=0; i<M; ++i) {
            unsigned v=read14(pk+1,R*i+j);
            if (v>=Q) return 0;
            a[i]=(uint16_t)v;
        }
        transform(a,0);
        for (unsigned i=0; i<M; ++i) write14(cache,j*M+i,a[i]);
    }
    return 1;
}

static unsigned getbit(const uint8_t *p, unsigned i) {
    return (p[i/8]>>(7-(i&7))) & 1u;
}
/* Decode the whole canonical signature, retaining one residue class. */
static int decode(const uint8_t *s, unsigned b, uint16_t *a, uint64_t *norm) {
    const unsigned end=666*8;
    unsigned pos=41*8;
    *norm=0;
    for (unsigned i=0; i<N; ++i) {
        if (end-pos<8) return 0;
        unsigned sign=getbit(s,pos++), mag=0;
        for (unsigned k=0; k<7; ++k) mag=2*mag+getbit(s,pos++);
        while (pos<end && !getbit(s,pos)) {
            ++pos;
            mag+=128;
            if (mag>2047) return 0;
        }
        if (pos==end || (sign && !mag)) return 0;
        ++pos;
        if (i%R==b) {
            a[i/R]=(uint16_t)(sign ? Q-mag : mag);
            *norm+=(uint64_t)mag*mag;
        }
    }
    while (pos<end) if (getbit(s,pos++)) return 0;
    return 1;
}

/* Write a(x)=sum_b x^b a_b(y) with y=x^R and y^M=-1.
   For output stripe j, b+d=j contributes a_b*h_d. When b+d=j+R,
   the term gains one factor y. Each frequency bin supplies its own y. */
int product_lane(const uint8_t *cache, const uint8_t *s, size_t sn,
                 unsigned j, uint16_t *out, uint64_t *s2norm) {
    if (sn!=666 || s[0]!=0x39 || j>=R) return 0;
#if R == 1
    uint16_t *a=out;
#else
    uint16_t a[M];
    memset(out,0,M*sizeof(*out));
#endif
    unsigned psi=power(ROOT1024,R), omega=psi*psi%Q;
    *s2norm=0;
    for (unsigned b=0; b<R; ++b) {
        uint64_t partial;
        if (!decode(s,b,a,&partial)) return 0;
        *s2norm+=partial;
        transform(a,0);
        unsigned d=(j+R-b)%R, y=psi;
        for (unsigned k=0; k<M; ++k) {
            unsigned term=(unsigned)a[k]*read14(cache,d*M+k)%Q;
            if (b>j) { term=term*y%Q; y=y*omega%Q; }
#if R == 1
            out[k]=(uint16_t)term;
#else
            out[k]=(out[k]+term)%Q;
#endif
        }
    }
    transform(out,1);
    return 1;
}

/* Incremental SHAKE256, with byte indexing independent of host endianness. */
typedef struct { uint64_t a[25]; unsigned pos; } sponge;
static const uint64_t rc[24]={
  0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
  0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
  0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
  0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
  0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
  0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
static uint64_t rot(uint64_t x,unsigned n) { return (x<<n)|(x>>(64-n)); }
static void permute(uint64_t *a) {
    static const unsigned dest[24]={10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
    static const unsigned shift[24]={1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
    uint64_t t[5];
    for (unsigned r=0; r<24; ++r) {
        for (unsigned x=0; x<5; ++x) t[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (unsigned x=0; x<5; ++x) {
            uint64_t v=t[(x+4)%5]^rot(t[(x+1)%5],1);
            for (unsigned i=x; i<25; i+=5) a[i]^=v;
        }
        uint64_t carry=a[1];
        for (unsigned i=0; i<24; ++i) {
            uint64_t next=a[dest[i]];
            a[dest[i]]=rot(carry,shift[i]);
            carry=next;
        }
        for (unsigned i=0; i<25; i+=5) {
            for (unsigned x=0; x<5; ++x) t[x]=a[i+x];
            for (unsigned x=0; x<5; ++x) a[i+x]=t[x]^((~t[(x+1)%5])&t[(x+2)%5]);
        }
        a[0]^=rc[r];
    }
}
static void mix(sponge *s,unsigned i,uint8_t v) { s->a[i/8]^=(uint64_t)v<<(8*(i%8)); }
static void absorb(sponge *s,const uint8_t *p,size_t n) {
    for (size_t i=0; i<n; ++i) {
        mix(s,s->pos++,p[i]);
        if (s->pos==136) { permute(s->a); s->pos=0; }
    }
}
static void start(sponge *s,const uint8_t *nonce,const uint8_t *msg,size_t mn) {
    memset(s,0,sizeof(*s));
    absorb(s,nonce,40); absorb(s,msg,mn);
    mix(s,s->pos,31); mix(s,135,128); permute(s->a); s->pos=0;
}
static unsigned nextbyte(sponge *s) {
    if (s->pos==136) { permute(s->a); s->pos=0; }
    unsigned i=s->pos++;
    return (unsigned)(s->a[i/8]>>(8*(i%8)))&255u;
}
static unsigned point(sponge *s) {
    unsigned v;
    do { v=nextbyte(s)<<8; v|=nextbyte(s); } while (v>=5*Q);
    return v%Q;
}
void challenge(const uint8_t *nonce,const uint8_t *msg,size_t mn,uint16_t *out) {
    sponge s; start(&s,nonce,msg,mn);
    for (unsigned i=0;i<N;++i) out[i]=(uint16_t)point(&s);
}
int verify(const uint8_t *cache,const uint8_t *sig,size_t sn,const uint8_t *msg,size_t mn) {
    uint16_t out[M];
    uint64_t norm=0;
    for (unsigned j=0; j<R; ++j) {
        uint64_t s2;
        if (!product_lane(cache,sig,sn,j,out,&s2)) return 0;
        if (j==0) norm=s2;
        sponge s; start(&s,sig+1,msg,mn);
        for (unsigned i=0; i<N; ++i) {
            int c=(int)point(&s);
            if (i%R!=j) continue;
            int v=c-(int)out[i/R];
            if (v>6144) v-=12289;
            if (v< -6144) v+=12289;
            norm+=(unsigned)(v*v);
        }
    }
    return norm<=LIMIT;
}
'''


def require(condition, label):
    if not condition:
        raise ValueError(label)


def build(base, stripes):
    folder = base / str(stripes)
    folder.mkdir()
    (folder / 'stripe.c').write_text(C, encoding='ascii')
    cc = shlex.split(os.environ.get('CC', 'cc'))
    flags = ['-std=c11', '-O2', '-fPIC', '-fstack-usage', f'-DR={stripes}', f'-DROOT1024={ROOT}']
    subprocess.run(cc + flags + ['-c', 'stripe.c', '-o', 'stripe.o'], cwd=folder, check=True)
    subprocess.run(cc + ['-shared', 'stripe.o', '-o', 'stripe.so'], cwd=folder, check=True)
    lib = ct.CDLL(str(folder / 'stripe.so'))
    ptr, size = ct.c_void_p, ct.c_size_t
    for name, args in {'enroll': [ptr,size,ptr], 'product_lane': [ptr,ptr,size,ct.c_uint,ptr,ptr], 'verify': [ptr,ptr,size,ptr,size], 'challenge': [ptr,ptr,size,ptr]}.items():
        fn = getattr(lib, name)
        fn.argtypes = args
        fn.restype = None if name == 'challenge' else ct.c_int
    frames = (folder / 'stripe.su').read_text().splitlines()
    return lib, frames


def make_corpus():
    rows = []
    for i, length in enumerate((0, 32, 95, 96, 97, 136, 272, 513)):
        msg = hashlib.shake_256(b'Sitoshi striped Falcon' + bytes([i])).digest(length)
        with oqs.Signature(PROFILE) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        rows.append(dict(pk=pk.hex(), sig=sig.hex(), msg=msg.hex()))
    return rows


def reference_product(pk, sig):
    key = int.from_bytes(pk[1:], 'big')
    h = [(key >> (14*(N-1-k))) & 16383 for k in range(N)]
    bits = ''.join(f'{b:08b}' for b in sig[41:])
    pos, coeff = 0, []
    for _ in range(N):
        head = int(bits[pos:pos+8], 2)
        stop = bits.index('1', pos+8)
        mag = (head & 127) + 128*(stop-pos-8)
        require(mag<=2047 and not (head>=128 and mag==0), 'reference signature encoding')
        coeff.append(-mag if head>=128 else mag)
        pos = stop+1
    require('1' not in bits[pos:] and max(h)<Q, 'reference padding or key')
    product = [0]*(2*N)
    for i, a in enumerate(coeff):
        for j, b in enumerate(h):
            product[i+j] += a*b
    return [(product[i]-product[i+N]) % Q for i in range(N)], sum(a*a for a in coeff)


def reference_challenge(nonce, msg):
    size = 2*N
    while True:
        raw = hashlib.shake_256(nonce+msg).digest(size)
        words = [int.from_bytes(raw[i:i+2], 'big') for i in range(0,size,2)]
        result = [w % Q for w in words if w < 5*Q]
        if len(result)>=N:
            return result[:N]
        size *= 2


def run(base, corpus):
    require(len(corpus)>=2, 'need at least two independent enrolled keys')
    vectors = [tuple(bytes.fromhex(row[k]) for k in ('pk','sig','msg')) for row in corpus]
    require(len({pk for pk,_,_ in vectors})==len(vectors), 'duplicate wallet key')
    builds = {r:build(base,r) for r in STRIPES}
    samples = {r:[] for r in STRIPES}
    with oqs.Signature(PROFILE) as oracle:
        for i, (pk, sig, msg) in enumerate(vectors):
            require(len(sig)==666 and len(pk)==897 and oracle.verify(msg,sig,pk), 'liboqs positive')
            other = vectors[(i+1)%len(vectors)][0]
            nonce_flip = sig[:1] + bytes([sig[1]^1]) + sig[2:]
            require(not oracle.verify(msg,nonce_flip,pk) and not oracle.verify(msg+b'!',sig,pk) and not oracle.verify(msg,sig,other), 'liboqs negative')
            expected, norm = reference_product(pk,sig)
            target = reference_challenge(sig[1:41],msg)
            caches = {}
            for r, (lib, _) in builds.items():
                cache, wrong = ct.create_string_buffer(896), ct.create_string_buffer(896)
                require(lib.enroll(pk,len(pk),cache) and lib.enroll(other,len(other),wrong), 'cache enrollment')
                caches[r] = cache
                got = (ct.c_uint16*N)()
                lib.challenge(sig[1:41],msg,len(msg),got)
                require(list(got)==target, 'challenge vs hashlib')
                for j in range(r):
                    lane = (ct.c_uint16*(N//r))()
                    counted = ct.c_uint64()
                    require(lib.product_lane(cache,sig,len(sig),j,lane,ct.byref(counted)), 'lane decoding')
                    require(list(lane)==expected[j::r] and counted.value==norm, 'negacyclic product or squared norm')
                require(lib.verify(cache,sig,len(sig),msg,len(msg)), 'wallet positive')
                for k, s, m in ((wrong,sig,msg),(cache,nonce_flip,msg),(cache,sig,msg+b'!'),(cache,sig[:-1],msg),(cache,sig+b'\x00',msg),(cache,b'\x00'+sig[1:],msg)):
                    require(not lib.verify(k,s,len(s),m,len(m)), 'wallet negative')
            per_key = {r:[] for r in STRIPES}
            for rep in range(9):
                for step in range(len(STRIPES)):
                    r = STRIPES[(step+i+rep)%len(STRIPES)]
                    verify = builds[r][0].verify
                    args = (caches[r],sig,len(sig),msg,len(msg))
                    begin = time.thread_time_ns()
                    ok = verify(*args)
                    elapsed = time.thread_time_ns()-begin
                    require(ok, 'timed verification')
                    per_key[r].append(elapsed)
            for r in STRIPES:
                samples[r].append(per_key[r])
    cc = shlex.split(os.environ.get('CC','cc'))
    return {'status':'PASS','arch':platform.machine(),'cpu':min(os.sched_getaffinity(0)),
            'compiler':subprocess.check_output(cc+['--version'],text=True).splitlines()[0],
            'liboqs':oqs.oqs_version(),'profile':PROFILE,'wallets':len(vectors),
            'c_sha256':hashlib.sha256(C.encode('ascii')).hexdigest(),
            'corpus_sha256':hashlib.sha256(json.dumps(corpus,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
            'results':[{'stripes':r,'cache_payload_bytes':896,'mutable_polynomial_bytes':(1 if r==1 else 2)*(N//r)*ct.sizeof(ct.c_uint16),
                        'full_signature_decodes':r*r,'hash_to_point_streams':r,'median_thread_ns_by_key':[statistics.median(v) for v in samples[r]],
                        'thread_ns_by_key':samples[r],'compiler_frames':builds[r][1]} for r in STRIPES],
            'scope':'Warm host CPU including ctypes. Each verifier rereads stable inputs and uses trusted, layout-bound enrollment. RAM figures count polynomial arrays. The sponge, parser, call frames, input storage, interrupts and firmware also consume memory. Physical peak RAM, signing leakage and FN-DSA conformance remain open.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus',type=Path)
    parser.add_argument('--save-corpus',type=Path)
    opts = parser.parse_args()
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    corpus = json.loads(opts.corpus.read_text()) if opts.corpus else make_corpus()
    with tempfile.TemporaryDirectory() as temp:
        result = run(Path(temp),corpus)
    if opts.save_corpus:
        with opts.save_corpus.open('x',encoding='ascii') as f:
            json.dump(corpus,f,sort_keys=True)
    print(json.dumps(result,sort_keys=True))


if __name__=='__main__':
    main()
