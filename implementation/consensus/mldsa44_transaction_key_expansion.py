"""Measure transaction-local ML-DSA-44 public-key expansion reuse on signed digests.

Run from the repository root. --replay checks the archived signatures and timing
arithmetic. The two scalar modes use the same verifier and compiler flags.
"""
import argparse
import base64
import ctypes as ct
import hashlib
import itertools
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

DATA = Path('benchmarks/mldsa44_transaction_key_expansion.json')
SIZES = (1, 2, 4, 8, 16, 32)
MODES = ('scalar_per_input', 'scalar_per_transaction', 'stock_liboqs')
ORDERS = tuple(itertools.permutations(range(3))) * 2
KEYS = 4

C = r'''
#include <openssl/evp.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

/* Only the public liboqs verifier ABI is used by the stock control. */
struct OQS_SIG;
extern struct OQS_SIG *OQS_SIG_new(const char *);
extern void OQS_SIG_free(struct OQS_SIG *);
extern int OQS_SIG_verify(const struct OQS_SIG *, const unsigned char *, size_t,
                          const unsigned char *, size_t, const unsigned char *);
typedef uint8_t byte;
typedef uint32_t word;
typedef word Poly[256];
#define Q 8380417u
#define G2 ((Q-1u)/88u)
static word roots[256], inv256;
static struct OQS_SIG *stock;
typedef struct { Poly a[4][4], t[4]; byte tr[64]; } Expanded;
size_t cache_bytes(void) { return sizeof(Expanded); }
static word add(word x, word y) { word z=x+y; return z>=Q ? z-Q : z; }
static word sub(word x, word y) { return x>=y ? x-y : x+Q-y; }
static word mul(word x, word y) { return (word)((uint64_t)x*y % Q); }
static word power(word a, word e) {
    word x=1;
    for (; e; e>>=1, a=mul(a,a)) if (e&1) x=mul(x,a);
    return x;
}
static void ntt(Poly a) {
    unsigned k=0;
    for (unsigned len=128; len; len>>=1) {
        for (unsigned start=0; start<256; start+=2*len) {
            word z=roots[++k];
            for (unsigned j=start; j<start+len; ++j) {
                word x=a[j], y=mul(z,a[j+len]);
                a[j]=add(x,y); a[j+len]=sub(x,y);
            }
        }
    }
}
static void inverse(Poly a) {
    unsigned k=256;
    for (unsigned len=1; len<256; len<<=1) {
        for (unsigned start=0; start<256; start+=2*len) {
            word z=Q-roots[--k];
            for (unsigned j=start; j<start+len; ++j) {
                word x=a[j], y=a[j+len];
                a[j]=add(x,y); a[j+len]=mul(z,sub(x,y));
            }
        }
    }
    for (unsigned j=0; j<256; ++j) a[j]=mul(a[j],inv256);
}
int setup(void) {
    for (unsigned i=0; i<256; ++i) {
        unsigned r=0;
        for (unsigned b=0; b<8; ++b) r=(r<<1)|((i>>b)&1u);
        roots[i]=power(1753,r);
    }
    inv256=power(256,Q-2);
    Poly p;
    for (unsigned i=0; i<256; ++i) p[i]=i*i+1;
    ntt(p); inverse(p);
    for (unsigned i=0; i<256; ++i) if (p[i]!=i*i+1) return 0;
    stock=OQS_SIG_new("ML-DSA-44");
    return stock!=NULL;
}
void finish(void) { OQS_SIG_free(stock); stock=NULL; }
static void shake(const EVP_MD *md, const byte *in, size_t n, byte *out, size_t m) {
    EVP_MD_CTX *ctx=EVP_MD_CTX_new();
    if (!ctx || EVP_DigestInit_ex(ctx,md,NULL)!=1 || EVP_DigestUpdate(ctx,in,n)!=1 ||
        EVP_DigestFinalXOF(ctx,out,m)!=1) abort();
    EVP_MD_CTX_free(ctx);
}
/* Generate a longer prefix on exhaustion. The initial buffer is an optimization,
   never a rejection bound on either FIPS rejection sampler. */
typedef struct {
    byte local[840], *buf;
    const byte *seed;
    const EVP_MD *md;
    size_t seedlen, size, pos;
} Reader;
static void begin(Reader *r,const EVP_MD *md,const byte *seed,size_t n,size_t initial) {
    r->buf=r->local; r->seed=seed; r->md=md; r->seedlen=n; r->size=initial; r->pos=0;
    shake(md,seed,n,r->buf,initial);
}
static byte next_byte(Reader *r) {
    if (r->pos==r->size) {
        if (r->size>SIZE_MAX/2) abort();
        r->size*=2;
        if (r->buf!=r->local) free(r->buf);
        r->buf=malloc(r->size);
        if (!r->buf) abort();
        shake(r->md,r->seed,r->seedlen,r->buf,r->size);
    }
    return r->buf[r->pos++];
}
static void end(Reader *r) { if (r->buf!=r->local) free(r->buf); }
static word unpack(const byte *p,unsigned i,unsigned width) {
    unsigned bit=i*width, shift=bit&7, count=(shift+width+7)/8;
    word v=0;
    for (unsigned j=0; j<count; ++j) v|=(word)p[bit/8+j]<<(8*j);
    return (v>>shift)&((1u<<width)-1);
}
static void prepare(Expanded *key,const byte *pk) {
    byte seed[34];
    memcpy(seed,pk,32);
    shake(EVP_shake256(),pk,1312,key->tr,64);
    for (unsigned row=0; row<4; ++row) {
        for (unsigned col=0; col<4; ++col) {
            Reader r;
            seed[32]=(byte)col; seed[33]=(byte)row;
            begin(&r,EVP_shake128(),seed,sizeof seed,840);
            for (unsigned j=0; j<256;) {
                word x=next_byte(&r);
                x|=(word)next_byte(&r)<<8;
                x|=(word)(next_byte(&r)&127)<<16;
                if (x<Q) key->a[row][col][j++]=x;
            }
            end(&r);
        }
        for (unsigned j=0; j<256; ++j) {
            word v=unpack(pk+32+320*row,j,10)<<13;
            key->t[row][j]=v>=Q ? v-Q : v;
        }
        ntt(key->t[row]);
    }
}
static void challenge(Poly c,const byte *seed) {
    Reader r;
    begin(&r,EVP_shake256(),seed,32,136);
    uint64_t signs=0;
    for (unsigned i=0; i<8; ++i) signs|=(uint64_t)next_byte(&r)<<(8*i);
    memset(c,0,sizeof(Poly));
    for (unsigned i=256-39; i<256; ++i) {
        unsigned b;
        do { b=next_byte(&r); } while (b>i);
        c[i]=c[b]; c[b]=(signs&1) ? Q-1 : 1; signs>>=1;
    }
    end(&r); ntt(c);
}
static word use_hint(word v,byte hint) {
    word high=(v+G2-1)/(2*G2);
    if (high==44) high=0;
    if (!hint) return high;
    int low=(int)v-(int)(high*2*G2);
    if (low>(int)((Q-1)/2)) low-=(int)Q;
    return low>0 ? (high+1)%44 : (high+43)%44;
}
static int check(const Expanded *key,const byte *msg,const byte *sig) {
    byte hints[4][256]={{0}}, input[98], transcript[64+768], digest[32];
    Poly z[4], c, w;
    const byte *h=sig+2336;
    unsigned used=0;
    for (unsigned row=0; row<4; ++row) {
        unsigned stop=h[80+row], first=used;
        if (stop<used || stop>80) return 0;
        for (; used<stop; ++used) {
            if (used>first && h[used]<=h[used-1]) return 0;
            hints[row][h[used]]=1;
        }
    }
    for (; used<80; ++used) if (h[used]) return 0;
    for (unsigned col=0; col<4; ++col) {
        for (unsigned j=0; j<256; ++j) {
            int x=131072-(int)unpack(sig+32+576*col,j,18);
            if (abs(x)>=131072-78) return 0;
            z[col][j]=(word)(x<0 ? x+(int)Q : x);
        }
        ntt(z[col]);
    }
    memcpy(input,key->tr,64); input[64]=0; input[65]=0; memcpy(input+66,msg,32);
    shake(EVP_shake256(),input,sizeof input,transcript,64);
    challenge(c,sig);
    for (unsigned row=0; row<4; ++row) {
        for (unsigned j=0; j<256; ++j) {
            word sum=0;
            for (unsigned col=0; col<4; ++col)
                sum=add(sum,mul(key->a[row][col][j],z[col][j]));
            w[j]=sub(sum,mul(c[j],key->t[row][j]));
        }
        inverse(w);
        for (unsigned j=0; j<256; j+=4) {
            word packed=0;
            for (unsigned k=0; k<4; ++k) packed|=use_hint(w[j+k],hints[row][j+k])<<(6*k);
            byte *p=transcript+64+192*row+3*(j/4);
            p[0]=(byte)packed; p[1]=(byte)(packed>>8); p[2]=(byte)(packed>>16);
        }
    }
    shake(EVP_shake256(),transcript,sizeof transcript,digest,32);
    return memcmp(digest,sig,32)==0;
}
/* Each call represents one transaction with one resolved key. No cache survives
   the call. Count every check so the controls can detect acceptance by position. */
int series(int mode,const byte *pk,const byte *messages,const byte *sigs,unsigned n) {
    Expanded key;
    int accepted=0;
    if (mode<0 || mode>2 || !n || n>32) return -1;
    if (mode==1) prepare(&key,pk);
    for (unsigned i=0; i<n; ++i) {
        const byte *m=messages+32*i, *s=sigs+2420*i;
        if (mode==2) accepted+=OQS_SIG_verify(stock,m,32,s,2420,pk)==0;
        else {
            if (mode==0) prepare(&key,pk);
            accepted+=check(&key,m,s);
        }
    }
    return accepted;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def native(directory):
    # Link to the same instance from which the stock Python signer obtains its keys.
    mapped = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            mapped.add(Path(fields[5]).resolve(strict=True))
    require(len(mapped) == 1, f'Expected one mapped liboqs, found {mapped}')
    libpath = mapped.pop()
    cc = shutil.which('cc') or shutil.which('gcc')
    require(cc, 'C compiler unavailable')
    source = directory / 'verify.c'
    library = directory / 'verify.so'
    source.write_text(C)
    flags = ['-std=c11', '-O3', '-fPIC', '-shared', '-Wall', '-Wextra', '-Werror']
    subprocess.run([cc, *flags, str(source), str(libpath), '-lcrypto', '-o', str(library)], check=True)
    dll = ct.CDLL(str(library))
    dll.series.argtypes = [ct.c_int, ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_uint]
    dll.series.restype = ct.c_int
    dll.setup.argtypes = dll.finish.argtypes = dll.cache_bytes.argtypes = []
    dll.finish.restype = None
    dll.cache_bytes.restype = ct.c_size_t
    require(dll.setup() == 1, 'NTT round trip or stock verifier setup failed')
    meta = {'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0],
            'flags': flags, 'c_sha256': sha(C.encode()), 'liboqs_sha256': sha(libpath.read_bytes()),
            'machine': platform.machine(), 'cpu': sorted(os.sched_getaffinity(0)),
            'expanded_key_bytes': dll.cache_bytes()}
    return dll, meta


def fixtures():
    corpus = []
    for group in range(KEYS):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            msgs = [hashlib.sha256(f'Sitoshi ML-DSA shared key/{group}/{i}'.encode()).digest()
                    for i in range(max(SIZES))]
            sigs = [signer.sign(m) for m in msgs]
            require(len(pk) == 1312 and all(len(s) == 2420 for s in sigs), 'Stock ML-DSA widths')
            corpus.append((pk, b''.join(msgs), b''.join(sigs)))
    return corpus


def controls(dll, corpus):
    n = max(SIZES)
    require(len(corpus) == KEYS and len({x[0] for x in corpus}) == KEYS, 'Independent public keys')
    for group, (pk, msgs, sigs) in enumerate(corpus):
        require(tuple(map(len, (pk, msgs, sigs))) == (1312, 32*n, 2420*n), 'Fixture widths')
        other_pk = corpus[(group+1) % KEYS][0]
        for mode in range(3):
            require(dll.series(mode, pk, msgs, sigs, n) == n, 'Valid signature failed')
            require(dll.series(mode, other_pk, msgs, sigs, n) == 0, 'Unexpected key accepted')
            require(dll.series(mode, pk, msgs[32:]+msgs[:32], sigs, n) == 0, 'Rotated digest accepted')
            for i in (0, n//2, n-1):
                for offset in (0, 2419):
                    changed = bytearray(sigs)
                    pos = 2420*i + offset
                    changed[pos] = changed[pos]^1 if offset == 0 else 255
                    require(dll.series(mode, pk, msgs, bytes(changed), n) == n-1,
                            'Single invalid input changed the wrong acceptance count')
                    require(dll.series(mode, pk, msgs[32*i:32*i+32], bytes(changed[2420*i:2420*(i+1)]), 1) == 0,
                            'Invalid signature accepted in isolation')


def summarize(rows):
    out = []
    require([row['n'] for row in rows] == list(SIZES), 'Grid mismatch')
    for row in rows:
        rounds = row['rounds']
        require(len(rounds) == len(ORDERS), 'Round count')
        samples = {m: [] for m in MODES}
        for r, (entry, order) in enumerate(zip(rounds, ORDERS)):
            require(entry['order'] == [MODES[i] for i in order], 'Order mismatch')
            require(entry['first_key'] == r % KEYS, 'Corpus order mismatch')
            require(set(entry['thread_ns']) == set(MODES), 'Missing path')
            for m in MODES:
                value = entry['thread_ns'][m]
                require(type(value) is int and value > 0, 'Invalid thread time')
                samples[m].append(value / KEYS)
        paired = [a-b for a, b in zip(samples[MODES[0]], samples[MODES[1]])]
        out.append({'checks_per_transaction': row['n'],
                    'median_ns_per_transaction': {m: statistics.median(s) for m, s in samples.items()},
                    'median_paired_ns_saved_per_transaction': statistics.median(paired),
                    'reuse_strict_wins_over_scalar_per_input': sum(v > 0 for v in paired)})
    return out


def measure(dll, corpus):
    rows = []
    for n in SIZES:
        rounds = []
        for r, order in enumerate(ORDERS):
            first = r % KEYS
            groups = corpus[first:]+corpus[:first]
            times = {}
            for mode in order:
                start = time.thread_time_ns()
                count = sum(dll.series(mode, pk, msgs, sigs, n) for pk, msgs, sigs in groups)
                elapsed = time.thread_time_ns() - start
                require(count == KEYS*n, 'Timed signature check failed')
                times[MODES[mode]] = elapsed
            rounds.append({'order': [MODES[i] for i in order], 'first_key': first, 'thread_ns': times})
        rows.append({'n': n, 'rounds': rounds})
    return rows


def corpus_digest(corpus):
    return sha(b''.join(part for group in corpus for part in group))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory() as scratch:
        dll, meta = native(Path(scratch))
        try:
            if args.replay:
                data = json.loads(DATA.read_text())
                require(data['schema'] == 1 and data['status'] == 'PASS', 'Receipt header')
                corpus = [tuple(base64.b64decode(p, validate=True) for p in group) for group in data['fixtures_b64']]
                require(data['corpus_sha256'] == corpus_digest(corpus), 'Corpus hash')
                require(data['environment']['c_sha256'] == meta['c_sha256'] and
                        data['environment']['expanded_key_bytes'] == meta['expanded_key_bytes'], 'Verifier identity')
                controls(dll, corpus)
                require(summarize(data['raw']) == data['summary'], 'Timing arithmetic')
                print(json.dumps({'status': 'PASS', 'replayed': str(DATA), 'corpus_sha256': data['corpus_sha256']}))
                return
            corpus = fixtures()
            controls(dll, corpus)
            raw = measure(dll, corpus)
            data = {'schema': 1, 'status': 'PASS', 'environment': meta, 'raw': raw,
                    'summary': summarize(raw), 'corpus_sha256': corpus_digest(corpus),
                    'fixtures_b64': [[base64.b64encode(p).decode('ascii') for p in group] for group in corpus],
                    'fixture_order': ['public_key', 'concatenated_32_byte_messages', 'concatenated_2420_byte_signatures'],
                    'scope': 'Each call starts with one resolved public key and pays expansion from scratch. Each signature has its own synthetic digest. Raw thread times cover four calls and Python dispatch. Expanded bytes count the C key object. Transaction parsing, reference resolution, sighash generation and total peak RAM are outside the timing. The paired difference compares the two portable scalar paths. Stock liboqs supplies an independent optimized control. This receipt supplies no cross-CPU price or release qualification.'}
            DATA.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False) as tmp:
                json.dump(data, tmp, separators=(',', ':'), allow_nan=False)
                tmp.write('\n')
                pending = Path(tmp.name)
            try:
                os.replace(pending, DATA)
            finally:
                pending.unlink(missing_ok=True)
            print(json.dumps({'status': 'PASS', 'dataset': str(DATA), 'expanded_key_bytes': meta['expanded_key_bytes'],
                              'corpus_sha256': data['corpus_sha256'], 'summary': data['summary']}))
        finally:
            dll.finish()


if __name__ == '__main__':
    main()
