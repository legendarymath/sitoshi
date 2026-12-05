"""Time an exact-match SLH-DSA-SHA2-128s top-layer cache on public test records.

Run with python3 implementation/crypto/slh128s_bounded_cache_replay.py.
The native verifier accepts the pure, empty-context mode and 32-byte messages.
Its process-local cache is single-threaded. Only fully verified entries are stored.
"""
import ctypes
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

NATIVE = r'''
#include <openssl/sha.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

typedef unsigned char byte;
enum { N=16, SIG=7856, TOP=704, RECORD=32+32+SIG };
typedef struct {
    byte valid, pk[32], child[N], top[TOP];
} Entry;
static Entry cache[512];
void clear_cache(void) { memset(cache, 0, sizeof cache); }
size_t cache_bytes(void) { return sizeof cache; }

typedef struct {
    SHA256_CTX seeded;
    uint64_t tree, calls;
    unsigned layer;
} Tree;
static void be32(byte *p, uint32_t v) {
    p[0]=(byte)(v>>24); p[1]=(byte)(v>>16); p[2]=(byte)(v>>8); p[3]=(byte)v;
}
static uint64_t read_be(const byte *p, unsigned n) {
    uint64_t value=0;
    for (unsigned i=0;i<n;i++) value=(value<<8)|p[i];
    return value;
}
/* SHA2 compressed address followed by the F, H or T input. */
static void node(Tree *t, unsigned type, unsigned keypair, unsigned a, unsigned b,
                 const byte *input, size_t length, byte out[N]) {
    byte address[22]={0}, digest[32];
    address[0]=(byte)t->layer;
    be32(address+1,(uint32_t)(t->tree>>32)); be32(address+5,(uint32_t)t->tree);
    address[9]=(byte)type; be32(address+10,keypair); be32(address+14,a); be32(address+18,b);
    SHA256_CTX h=t->seeded;
    SHA256_Update(&h,address,sizeof address); SHA256_Update(&h,input,length);
    SHA256_Final(digest,&h); memcpy(out,digest,N); t->calls++;
}
static void message_digest(const byte *pk, const byte *msg, const byte *r, byte out[32]) {
    const byte prefix[2]={0,0};
    byte inner[32], mgf[68]={0};
    SHA256_CTX h; SHA256_Init(&h); SHA256_Update(&h,r,N); SHA256_Update(&h,pk,32);
    SHA256_Update(&h,prefix,sizeof prefix); SHA256_Update(&h,msg,32); SHA256_Final(inner,&h);
    memcpy(mgf,r,N); memcpy(mgf+N,pk,N); memcpy(mgf+32,inner,32);
    SHA256(mgf,sizeof mgf,out);
}
static void ascend(Tree *t, unsigned type, unsigned keypair, unsigned index,
                   const byte *siblings, unsigned height, byte root[N]) {
    for (unsigned level=1;level<=height;level++,siblings+=N) {
        byte pair[2*N]; unsigned side=index&1u;
        memcpy(pair+side*N,root,N); memcpy(pair+(1u-side)*N,siblings,N);
        index>>=1; node(t,type,keypair,level,index,pair,sizeof pair,root);
    }
}
static void fors(Tree *t, unsigned leaf, const byte md[32], const byte *sig, byte root[N]) {
    byte roots[14*N];
    for (unsigned i=0;i<14;i++) {
        unsigned digit=0;
        for (unsigned j=0;j<12;j++) {
            unsigned bit=12*i+j; digit=(digit<<1)|((md[bit/8]>>(7-bit%8))&1u);
        }
        unsigned index=(i<<12)|digit;
        byte *value=roots+i*N;
        node(t,3,leaf,0,index,sig,N,value);
        ascend(t,3,leaf,index,sig+N,12,value); sig+=13*N;
    }
    node(t,4,leaf,0,0,roots,sizeof roots,root);
}
static void xmss(Tree *t, unsigned leaf, const byte *sig, byte root[N]) {
    byte digits[35], endpoints[35*N]; unsigned checksum=0;
    for (unsigned i=0;i<32;i++) {
        digits[i]=(i&1u)?root[i/2]&15u:root[i/2]>>4;
        checksum+=15u-digits[i];
    }
    digits[32]=(byte)(checksum>>8); digits[33]=(byte)((checksum>>4)&15); digits[34]=(byte)(checksum&15);
    for (unsigned i=0;i<35;i++) {
        byte *value=endpoints+i*N; memcpy(value,sig+i*N,N);
        for (unsigned j=digits[i];j<15;j++) node(t,0,leaf,i,j,value,N,value);
    }
    node(t,1,leaf,0,0,endpoints,sizeof endpoints,root);
    ascend(t,2,0,leaf,sig+35*N,9,root);
}
/* Fixed records are pk || message || signature. The leaf index selects the cache slot. */
static int verify_one(const byte *record, int cached, uint64_t *calls, uint64_t *hits) {
    const byte *pk=record, *msg=record+32, *sig=record+64;
    byte md[32], seed_block[64]={0}, root[N], child[N];
    Tree t={0}; message_digest(pk,msg,sig,md);
    t.tree=read_be(md+21,7)&((UINT64_C(1)<<54)-1);
    unsigned leaf=(unsigned)(read_be(md+28,2)&511u);
    memcpy(seed_block,pk,N); SHA256_Init(&t.seeded); SHA256_Update(&t.seeded,seed_block,64);
    fors(&t,leaf,md,sig+N,root);
    const byte *layer_sig=sig+N+14*13*N;
    for (t.layer=0;t.layer<6;t.layer++,layer_sig+=TOP) {
        xmss(&t,leaf,layer_sig,root); leaf=(unsigned)(t.tree&511u); t.tree>>=9;
    }
    Entry *e=cache+leaf;
    if (cached && e->valid && !memcmp(pk,e->pk,32) && !memcmp(root,e->child,N) && !memcmp(layer_sig,e->top,TOP)) {
        (*hits)++; *calls+=t.calls; return 1;
    }
    memcpy(child,root,N); xmss(&t,leaf,layer_sig,root); *calls+=t.calls;
    if (memcmp(root,pk+N,N)) return 0;
    if (cached) {
        memcpy(e->pk,pk,32); memcpy(e->child,child,N); memcpy(e->top,layer_sig,TOP); e->valid=1;
    }
    return 1;
}
int check_batch(const byte *data, size_t length, int cached, uint64_t *calls, uint64_t *hits) {
    *calls=0; *hits=0;
    if (!length || length%RECORD) return 0;
    for (size_t off=0;off<length;off+=RECORD)
        if (!verify_one(data+off,cached,calls,hits)) return 0;
    return 1;
}
'''

SIG_BYTES = 7856
RECORD_BYTES = 64 + SIG_BYTES


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def load_native(directory):
    root = Path(directory)
    source = root / 'slh_cache.c'
    library = root / 'slh_cache.so'
    source.write_text(NATIVE)
    compiler = shutil.which('cc') or shutil.which('gcc')
    require(compiler, 'C compiler unavailable')
    subprocess.run([compiler, '-std=c11', '-O2', '-Wall', '-Wextra', '-Wno-deprecated-declarations', '-shared', '-fPIC', str(source), '-lcrypto', '-o', str(library)], check=True)
    lib = ctypes.CDLL(str(library))
    counter = ctypes.POINTER(ctypes.c_uint64)
    lib.check_batch.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_int, counter, counter]
    lib.check_batch.restype = ctypes.c_int
    lib.clear_cache.argtypes = []
    lib.clear_cache.restype = None
    lib.cache_bytes.argtypes = []
    lib.cache_bytes.restype = ctypes.c_size_t
    return lib


def native(lib, blob, cached):
    calls = ctypes.c_uint64()
    hits = ctypes.c_uint64()
    ok = lib.check_batch(blob, len(blob), cached, ctypes.byref(calls), ctypes.byref(hits))
    return bool(ok), calls.value, hits.value


def top_leaf(record):
    pk, message, r = record[:32], record[32:64], record[64:80]
    inner = hashlib.sha256(r + pk + bytes(2) + message).digest()
    md = hashlib.sha256(r + pk[:16] + inner + bytes(4)).digest()
    tree = int.from_bytes(md[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def make_record(signer, pk, number):
    msg = hashlib.sha256(b'Sitoshi SLH exact-match cache replay v1' + number.to_bytes(4, 'big')).digest()
    sig = signer.sign(msg)
    require(len(pk) == 32 and len(sig) == SIG_BYTES, 'Unexpected algorithm framing')
    return pk + msg + sig


def stock_verify(verifier, record):
    return verifier.verify(record[32:64], record[64:], record[:32])


def make_corpora(lib, alg, verifier):
    fixed, by_leaf = [], {}
    pair = None
    with oqs.Signature(alg) as signer:
        pk = signer.generate_keypair()
        for i in range(80):
            record = make_record(signer, pk, i)
            if i == 0:
                require(stock_verify(verifier, record) and native(lib, record, False)[0], 'Pure-mode reference disagrees with liboqs on first signature')
            if i < 40:
                fixed.append(record)
            leaf = top_leaf(record)
            if leaf in by_leaf and pair is None:
                previous = by_leaf[leaf]
                require(previous[32:64] != record[32:64] and previous[-704:] == record[-704:], 'Shared-leaf fixture disagrees with top-layer encoding')
                pair = [previous, record]
            by_leaf[leaf] = record
            if i >= 39 and pair is not None:
                break
        shared_signed = i + 1
    independent = []
    for i in range(4):
        with oqs.Signature(alg) as signer:
            independent.append(make_record(signer, signer.generate_keypair(), 100 + i))
    require(len({r[:32] for r in independent + fixed[:1]}) == 5, 'Test key collision')
    require(len({r[32:64] for r in fixed + independent}) == 44, 'Repeated payment in timing corpus')
    return fixed, independent, pair, shared_signed


def controls(lib, verifier, original, other):
    lib.clear_cache()
    require(native(lib, original, True)[0], 'Cache prime failed')
    require(native(lib, original, True)[2] == 1, 'Exact replay missed')
    positions = [0, 16, 32, 64, 80, len(original)-705, len(original)-704, len(original)-1]
    changed = [original[:i] + bytes([original[i] ^ 1]) + original[i+1:] for i in positions]
    changed.append(other[:32] + original[32:])
    for record in changed:
        require(not stock_verify(verifier, record), 'liboqs accepted changed fixture')
        for cached in (False, True):
            accepted, _, hits = native(lib, record, cached)
            require(not accepted and hits == 0, 'Native verifier accepted changed fixture')
    for bad_length in (b'', original[:-1], original + bytes(1)):
        require(not native(lib, bad_length, True)[0], 'Accepted incomplete or extended record')
    require(native(lib, original, True)[2] == 1, 'Rejected input displaced verified entry')
    return {'changed_records': len(changed), 'framing_controls': 3, 'verified_entry_survived': True}


def measure(lib, verifier, records):
    blob = b''.join(records)
    # Materialize the liboqs arguments before timing. Native calls consume the same bytes in one batch.
    arguments = [(r[32:64], r[64:], r[:32]) for r in records]
    expected_hits = len(records) - len({(r[:32], top_leaf(r)) for r in records})
    times = {key: [] for key in ('stock', 'full', 'cached')}
    counters = {}
    for order in itertools.permutations(times):
        for mode in order:
            start = time.thread_time_ns()
            if mode == 'stock':
                ok = all(verifier.verify(*args) for args in arguments)
            else:
                if mode == 'cached':
                    lib.clear_cache()
                ok, calls, hits = native(lib, blob, mode == 'cached')
            elapsed = time.thread_time_ns() - start
            require(ok, f'{mode} rejected valid batch')
            if mode != 'stock':
                require(hits == (expected_hits if mode == 'cached' else 0), 'Wrong cache hit count')
                require(counters.setdefault(mode, (calls, hits)) == (calls, hits), 'Unstable operation count')
            times[mode].append(elapsed)
    saved_calls = counters['full'][0] - counters['cached'][0]
    require((saved_calls > 0) == (expected_hits > 0), 'Logical hash saving disagrees with cache hits')
    return {'records': len(records), 'corpus_sha256': hashlib.sha256(blob).hexdigest(), 'cache_hits': expected_hits, 'full_tree_hash_calls': counters['full'][0], 'cached_tree_hash_calls': counters['cached'][0], 'tree_hash_calls_saved': saved_calls, 'thread_ns': times, 'paired_median_full_minus_cached_ns': statistics.median(a-b for a,b in zip(times['full'], times['cached']))}


def main():
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    names = [n for n in oqs.get_enabled_sig_mechanisms() if ''.join(c for c in n.upper() if c.isalnum()) in {'SLHDSAPURESHA2128S', 'SLHDSASHA2128S'}]
    require(names, 'Pure SLH-DSA-SHA2-128s unavailable')
    alg = names[0]
    with tempfile.TemporaryDirectory() as directory, oqs.Signature(alg) as verifier:
        lib = load_native(directory)
        shared, independent, pair, shared_signed = make_corpora(lib, alg, verifier)
        tested = controls(lib, verifier, shared[0], independent[0])
        results = {'shared_fixed': measure(lib, verifier, shared), 'independent_fixed': measure(lib, verifier, independent)}
        if pair is not None:
            results['selected_distinct_collision_pair'] = measure(lib, verifier, pair)
            require(results['selected_distinct_collision_pair']['cache_hits'] == 1, 'Selected pair failed to reuse top layer')
        print(json.dumps({'status': 'PASS', 'algorithm': alg, 'liboqs_version': getattr(oqs, 'oqs_version', lambda: 'unreported')(), 'host': platform.machine(), 'cpu': cpu, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'shared_records_signed': shared_signed, 'distinct_collision_observed': pair is not None, 'cache_bytes': lib.cache_bytes(), 'serialized_signature_bytes': SIG_BYTES, 'controls': tested, 'results': results, 'scope': 'The fixed cohorts use fresh software keys and ordinary signatures. Up to 40 additional payments may supply a separate selected collision pair. Timings include binding overhead and the cached batch reset. The two native paths use identical hash code. Tree hash counts cover F/H/T invocations, each of which can span multiple SHA-256 compression blocks. The stock path has one Python/liboqs call per record. These are host measurements of public-input verification. Hardware signing leakage and block validation are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
