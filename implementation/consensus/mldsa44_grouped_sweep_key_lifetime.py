"""Measure expanded-key lifetime for independent ML-DSA-44 checks in a resolved sweep.

Run with `measure` to publish a checked dataset or `replay` to verify its public
fixtures, native schedules, allocation requests and timing summaries. All messages
are synthetic 32-byte payment digests. Input order is preserved within each key.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import random
import ssl
import statistics
import subprocess
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/mldsa44_grouped_sweep_key_lifetime.json'
SCHEME = 'ML-DSA-44'
WIDTH = 32
KEY_COUNTS = (1, 4, 7, 16, 32)
MODES = ('expand_per_input', 'retain_first_use', 'group_by_key')
FLAGS = ('-std=c99', '-O3', '-fPIC', '-shared')

NATIVE = r'''
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/evp.h>
#include <openssl/crypto.h>

enum { Q=8380417, N=256, K=4, PK=1312, SIG=2420, WIDTH=32 };
typedef uint8_t Byte;
typedef int32_t Poly[N];
typedef struct { Poly matrix[K][K], t1[K]; Byte tr[64]; } Prepared;
static int32_t zeta[N];
static int32_t mul(int32_t a, int32_t b) { return (int64_t)a*b % Q; }
static int32_t add(int32_t a, int32_t b) { int32_t s=a+b; return s>=Q ? s-Q : s; }
static int32_t sub(int32_t a, int32_t b) { return a>=b ? a-b : a+Q-b; }
void init_roots(void) {
    int32_t powers[N]; powers[0]=1;
    for (int i=1;i<N;i++) powers[i]=mul(powers[i-1],1753);
    for (unsigned i=0;i<N;i++) {
        unsigned rev=0;
        for (unsigned j=0;j<8;j++) rev=(rev<<1)|((i>>j)&1);
        zeta[i]=powers[rev];
    }
}
const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }
size_t prepared_bytes(void) { return sizeof(Prepared); }
static void ntt(Poly a) {
    int m=0;
    for (int len=128;len;len/=2) for (int base=0;base<N;base+=2*len) {
        int32_t z=zeta[++m];
        for (int j=base;j<base+len;j++) {
            int32_t x=a[j], t=mul(z,a[j+len]);
            a[j]=add(x,t); a[j+len]=sub(x,t);
        }
    }
}
static void inverse(Poly a) {
    int m=256;
    for (int len=1;len<N;len*=2) for (int base=0;base<N;base+=2*len) {
        int32_t z=Q-zeta[--m];
        for (int j=base;j<base+len;j++) {
            int32_t x=a[j], y=a[j+len];
            a[j]=add(x,y); a[j+len]=mul(z,sub(x,y));
        }
    }
    for (int j=0;j<N;j++) a[j]=mul(a[j],8347681);
}
static void xof(const EVP_MD *md, const Byte *in, size_t n, Byte *out, size_t bytes) {
    EVP_MD_CTX *ctx=EVP_MD_CTX_new();
    if (!ctx || EVP_DigestInit_ex(ctx,md,NULL)!=1 || EVP_DigestUpdate(ctx,in,n)!=1 ||
        EVP_DigestFinalXOF(ctx,out,bytes)!=1) abort();
    EVP_MD_CTX_free(ctx);
}
/* Recompute a longer SHAKE prefix if rejection sampling exhausts the first one. */
static void matrix_poly(const Byte in[34], Poly a) {
    for (size_t cap=840;;cap*=2) {
        Byte *buf=malloc(cap); if (!buf) abort();
        xof(EVP_shake128(),in,34,buf,cap);
        int used=0;
        for (size_t i=0;i+2<cap && used<N;i+=3) {
            int v=buf[i]+((int)buf[i+1]<<8)+((int)(buf[i+2]&127)<<16);
            if (v<Q) a[used++]=v;
        }
        free(buf); if (used==N) return;
        if (cap>SIZE_MAX/2) abort();
    }
}
static void challenge(const Byte *seed, Poly a) {
    for (size_t cap=136;;cap*=2) {
        Byte *buf=malloc(cap); if (!buf) abort();
        xof(EVP_shake256(),seed,32,buf,cap);
        memset(a,0,sizeof(Poly));
        size_t pos=8; int step=0;
        for (;step<39;step++) {
            int i=N-39+step;
            while (pos<cap && buf[pos]>i) pos++;
            if (pos==cap) break;
            int j=buf[pos++]; a[i]=a[j];
            a[j]=((buf[step/8]>>(step%8))&1) ? Q-1 : 1;
        }
        free(buf); if (step==39) return;
        if (cap>SIZE_MAX/2) abort();
    }
}
static void unpack(const Byte *src, unsigned bits, Poly dst) {
    uint32_t acc=0, mask=(1u<<bits)-1; unsigned held=0;
    for (int i=0;i<N;i++) {
        while (held<bits) { acc|=(uint32_t)*src++ << held; held+=8; }
        dst[i]=acc & mask; acc>>=bits; held-=bits;
    }
}
static void prepare(const Byte *pk, Prepared *key) {
    Byte seed[34]; memcpy(seed,pk,32);
    xof(EVP_shake256(),pk,PK,key->tr,64);
    for (int row=0;row<K;row++) {
        seed[33]=row;
        for (int col=0;col<K;col++) {
            seed[32]=col; matrix_poly(seed,key->matrix[row][col]);
        }
        unpack(pk+32+320*row,10,key->t1[row]);
        for (int j=0;j<N;j++) key->t1[row][j]<<=13;
        ntt(key->t1[row]);
    }
}
static int high_bits(int v, int hint) {
    const int gamma=(Q-1)/88;
    int hi=(v+gamma-1)/(2*gamma), lo=v-hi*2*gamma;
    if (hi==44) { hi=0; lo=v-Q; }
    if (hint) hi=(hi+(lo>0 ? 1 : 43))%44;
    return hi;
}
static int verify(const Prepared *key, const Byte *msg, const Byte *sig) {
    Poly c,z[K],w;
    const Byte *hint=sig+32+K*576;
    Byte mu_input[98], hash_input[64+K*192], expected[32];
    memcpy(mu_input,key->tr,64); mu_input[64]=0; mu_input[65]=0;
    memcpy(mu_input+66,msg,32);
    xof(EVP_shake256(),mu_input,sizeof(mu_input),hash_input,64);
    challenge(sig,c); ntt(c);
    for (int col=0;col<K;col++) {
        unpack(sig+32+576*col,18,z[col]);
        for (int j=0;j<N;j++) {
            int t=131072-z[col][j];
            if (abs(t)>=131072-78) return 0;
            z[col][j]=t<0 ? t+Q : t;
        }
        ntt(z[col]);
    }
    int first=0;
    for (int row=0;row<K;row++) {
        int end=hint[80+row];
        if (end<first || end>80) return 0;
        for (int p=first+1;p<end;p++) if (hint[p]<=hint[p-1]) return 0;
        for (int j=0;j<N;j++) {
            int32_t v=0;
            for (int col=0;col<K;col++) v=add(v,mul(key->matrix[row][col][j],z[col][j]));
            w[j]=sub(v,mul(c[j],key->t1[row][j]));
        }
        inverse(w);
        Byte *packed=hash_input+64+192*row;
        for (int j=0;j<N;j+=4) {
            uint32_t word=0;
            for (int t=0;t<4;t++) {
                int marked=first<end && hint[first]==j+t;
                first+=marked; word|=(uint32_t)high_bits(w[j+t],marked)<<(6*t);
            }
            *packed++=(Byte)word; *packed++=(Byte)(word>>8); *packed++=(Byte)(word>>16);
        }
    }
    for (;first<80;first++) if (hint[first]) return 0;
    xof(EVP_shake256(),hash_input,sizeof(hash_input),expected,32);
    return memcmp(sig,expected,32)==0;
}
/* Callers supply WIDTH immutable, previously resolved jobs. Each result is required. */
int sweep(int mode, int keys, const Byte *ids, const Byte *pks, const Byte *msgs,
          const Byte *sigs, unsigned *expansions, size_t *allocation) {
    if (keys<1 || keys>WIDTH || mode<0 || mode>2) return -1;
    for (int i=0;i<WIDTH;i++) if (ids[i]>=keys) return -1;
    *allocation=sizeof(Prepared)*(mode==1 ? keys : 1); *expansions=0;
    Prepared *cache=malloc(*allocation); if (!cache) return -1;
    int ok=1;
    if (mode==2) {
        int head[WIDTH], next[WIDTH];
        for (int k=0;k<keys;k++) head[k]=-1;
        for (int i=WIDTH-1;i>=0;i--) { next[i]=head[ids[i]]; head[ids[i]]=i; }
        for (int k=0;k<keys && ok;k++) {
            if (head[k]<0) continue;
            prepare(pks+k*PK,cache); ++*expansions;
            for (int i=head[k];i>=0 && ok;i=next[i]) ok=verify(cache,msgs+32*i,sigs+SIG*i);
        }
    } else {
        Byte seen[WIDTH]={0};
        for (int i=0;i<WIDTH && ok;i++) {
            int k=ids[i]; Prepared *entry=cache+(mode==1 ? k : 0);
            if (mode==0 || !seen[k]) { prepare(pks+k*PK,entry); ++*expansions; seen[k]=1; }
            ok=verify(entry,msgs+32*i,sigs+SIG*i);
        }
    }
    free(cache); return ok;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def native_build(directory):
    source = directory / 'sweep.c'
    library = directory / 'sweep.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', *FLAGS, str(source), '-lcrypto', '-o', str(library)], check=True)
    lib = ct.CDLL(str(library))
    lib.init_roots.argtypes = []
    lib.init_roots.restype = None
    lib.init_roots()
    lib.crypto_version.restype = ct.c_char_p
    lib.prepared_bytes.restype = ct.c_size_t
    lib.sweep.argtypes = [ct.c_int, ct.c_int, *([ct.c_char_p] * 4), ct.POINTER(ct.c_uint), ct.POINTER(ct.c_size_t)]
    lib.sweep.restype = ct.c_int
    return lib


def fixtures(k):
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(SCHEME)) for _ in range(k)]
        keys = [signer.generate_keypair() for signer in signers]
        messages = [hashlib.sha256(b'Sitoshi/MLDSA44/grouped-sweep/v1' + bytes([k, i])).digest() for i in range(WIDTH)]
        ids = bytes(i % k for i in range(WIDTH))
        signatures = [signers[key_id].sign(msg) for key_id, msg in zip(ids, messages)]
    return {'key_ids': list(ids), 'public_keys': [x.hex() for x in keys], 'messages': [x.hex() for x in messages], 'signatures': [x.hex() for x in signatures]}


def load_jobs(fixture, k):
    keys, messages, signatures = ([bytes.fromhex(s) for s in fixture[field]] for field in ('public_keys', 'messages', 'signatures'))
    ids = bytes(fixture['key_ids'])
    require(ids == bytes(i % k for i in range(WIDTH)), 'interleaving')
    require(len(keys) == k and len(set(keys)) == k and all(len(x) == 1312 for x in keys), 'public keys')
    require(len(messages) == WIDTH and len(set(messages)) == WIDTH and all(len(x) == 32 for x in messages), 'messages')
    require(len(signatures) == WIDTH and all(len(x) == 2420 for x in signatures), 'signature lengths')
    with oqs.Signature(SCHEME) as verifier:
        for i, (msg, sig) in enumerate(zip(messages, signatures)):
            require(verifier.verify(msg, sig, keys[ids[i]]), 'stock positive')
        altered = bytes([messages[-1][0] ^ 1]) + messages[-1][1:]
        malformed = signatures[-1][:-1] + bytes([81])
        require(not verifier.verify(altered, signatures[-1], keys[ids[-1]]), 'stock changed message')
        require(not verifier.verify(messages[-1], malformed, keys[ids[-1]]), 'stock malformed hint')
    prefix = (k, ids, b''.join(keys))
    msg_blob, sig_blob = b''.join(messages), b''.join(signatures)
    return (prefix + (msg_blob, sig_blob), prefix + (msg_blob[:-32] + altered, sig_blob), prefix + (msg_blob, sig_blob[:-2420] + malformed))


def execute(lib, mode, jobs):
    count, size = ct.c_uint(), ct.c_size_t()
    count_ptr, size_ptr = ct.byref(count), ct.byref(size)
    args = (mode, *jobs, count_ptr, size_ptr)
    start = time.thread_time_ns()
    result = lib.sweep(*args)
    elapsed = time.thread_time_ns() - start
    return result, elapsed, count.value, size.value


def check_schedules(lib, jobs):
    k = jobs[0][0]
    allocations = []
    for mode in range(len(MODES)):
        ok, _, count, size = execute(lib, mode, jobs[0])
        require(ok == 1 and count == (WIDTH if mode == 0 else k), 'native positive or expansion count')
        require(size == lib.prepared_bytes() * (k if mode == 1 else 1), 'prepared allocation')
        for negative in jobs[1:]:
            require(execute(lib, mode, negative)[0] == 0, 'native negative control')
        allocations.append(size)
    return allocations


def order_for(k):
    orders = list(itertools.permutations(range(3))) * 2
    random.Random(32000 + k).shuffle(orders)
    return [list(order) for order in orders]


def summarize(rows, k):
    require([r['order'] for r in rows] == order_for(k), 'paired orders')
    samples = [r['thread_cpu_ns'] for r in rows]
    require(all(len(s) == 3 and all(type(x) is int and x > 0 for x in s) for s in samples), 'timer samples')
    med = statistics.median
    return {'keys': k, 'median_sweep_cpu_ns': {name: med(s[m] for s in samples) for m, name in enumerate(MODES)}, 'median_paired_group_over_retain': med(s[2] / s[1] for s in samples), 'median_paired_group_over_per_input': med(s[2] / s[0] for s in samples), 'group_faster_than_retain_rounds': sum(s[2] < s[1] for s in samples)}


def measure(lib):
    panels = []
    for k in KEY_COUNTS:
        fixture = fixtures(k)
        jobs = load_jobs(fixture, k)
        sizes = check_schedules(lib, jobs)
        rows = []
        for order in order_for(k):
            times = [0] * len(MODES)
            for mode in order:
                ok, elapsed, count, size = execute(lib, mode, jobs[0])
                require(ok == 1 and count == (WIDTH if mode == 0 else k) and size == sizes[mode], 'timed sweep')
                times[mode] = elapsed
            rows.append({'order': order, 'thread_cpu_ns': times})
        panels.append({'keys': k, 'fixture': fixture, 'prepared_allocation_bytes': dict(zip(MODES, sizes)), 'rounds': rows, 'summary': summarize(rows, k)})
    return {'schema': 'sitoshi.mldsa44.grouped-sweep.v1', 'scheme': SCHEME, 'modes': list(MODES), 'panels': panels, 'program_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'metadata': {'platform': platform.platform(), 'cpu_affinity': sorted(os.sched_getaffinity(0)), 'clock': 'CLOCK_THREAD_CPUTIME_ID via time.thread_time_ns', 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0], 'flags': list(FLAGS), 'native_openssl': lib.crypto_version().decode(), 'python_openssl': ssl.OPENSSL_VERSION, 'liboqs': str(getattr(oqs, 'oqs_version', lambda: 'unreported')())}, 'scope': 'Resolved positive checks with fixed 32-byte digests, round-robin key IDs and empty ML-DSA context. The timer includes the binding call, allocation, grouping, key expansion and verification. Storage records the native allocation request for prepared keys only. Group index arrays, verifier scratch, allocator metadata and SHAKE contexts are outside that count. This measures the bundled scalar verifier. Script evaluation, stock verifier latency, first-failure ordering, consensus charging and whole-node peak RAM are outside the experiment.'}


def replay(data, lib):
    require(data['schema'] == 'sitoshi.mldsa44.grouped-sweep.v1' and data['scheme'] == SCHEME and data['modes'] == list(MODES), 'dataset schema')
    require(data['program_sha256'] == hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'source mismatch')
    require([p['keys'] for p in data['panels']] == list(KEY_COUNTS), 'missing panel')
    for p in data['panels']:
        k = p['keys']
        sizes = check_schedules(lib, load_jobs(p['fixture'], k))
        require(p['prepared_allocation_bytes'] == dict(zip(MODES, sizes)), 'archived allocations')
        require(p['summary'] == summarize(p['rounds'], k), 'archived timing summary')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('measure', 'replay'))
    args = parser.parse_args()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory() as directory:
        lib = native_build(Path(directory))
        if args.action == 'measure':
            data = measure(lib)
            with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as fp:
                pending = Path(fp.name)
            try:
                pending.write_text(json.dumps(data, separators=(',', ':'), allow_nan=False) + '\n', encoding='utf-8')
                replay(json.loads(pending.read_bytes()), lib)
                os.replace(pending, DATASET)
            finally:
                pending.unlink(missing_ok=True)
        else:
            data = json.loads(DATASET.read_bytes())
            replay(data, lib)
    print(json.dumps({'status': 'PASS', 'action': args.action, 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), 'panels': [dict(p['summary'], prepared_allocation_bytes=p['prepared_allocation_bytes']) for p in data['panels']]}, sort_keys=True))


if __name__ == '__main__':
    main()
