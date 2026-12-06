'''Measure exact upper-leaf reuse in complete SHA2-128s batch verification.

Each input is an immutable public key, a 32-byte synthetic payment digest and a
stock signature. Every input gets its own decision. A table entry references a
previously accepted row in this batch and stores its computed top-layer input.
No digest substitutes for a byte comparison. The table expires with the batch.
'''
import concurrent.futures
import ctypes as ct
import hashlib
import json
import multiprocessing
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import tempfile
import time

import oqs

SIZES = (16, 64, 256, 1024)
PK, MSG, SIG = 32, 32, 7856
ROW = PK + MSG + SIG

C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <openssl/sha.h>

typedef unsigned char byte;
enum { N=16, PK=32, MSG=32, SIG=7856, ROW=PK+MSG+SIG, TOP=704 };
typedef struct { const byte *row; byte child[N]; } Entry;
typedef struct { uint64_t hits, hashes; } Stats;
size_t table_bytes(void) { return 512 * sizeof(Entry); }

static void be32(byte *p, uint32_t x) {
    for (int j=3; j>=0; --j) { p[j]=(byte)x; x >>= 8; }
}

/* F, H and T_l share the SHA2-128s seeded hash and compressed address. */
static void thash(const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                  unsigned type, unsigned keypair, unsigned a, unsigned b,
                  const byte *data, size_t size, byte out[N], Stats *stats) {
    byte ad[22], digest[32];
    ad[0]=(byte)layer;
    for (int j=8; j>=1; --j) { ad[j]=(byte)tree; tree >>= 8; }
    ad[9]=(byte)type;
    be32(ad+10,keypair); be32(ad+14,a); be32(ad+18,b);
    SHA256_CTX ctx=*prefix;
    SHA256_Update(&ctx,ad,sizeof(ad)); SHA256_Update(&ctx,data,size);
    SHA256_Final(digest,&ctx); memcpy(out,digest,N);
    ++stats->hashes;
}

static void message_digest(const byte *pk, const byte *msg, const byte *r,
                           int fips, byte out[32]) {
    const byte empty_context[2]={0,0}, counter[4]={0,0,0,0};
    byte inner[32]; SHA256_CTX c;
    SHA256_Init(&c); SHA256_Update(&c,r,N); SHA256_Update(&c,pk,PK);
    if (fips) SHA256_Update(&c,empty_context,sizeof(empty_context));
    SHA256_Update(&c,msg,MSG); SHA256_Final(inner,&c);
    /* Only 30 bytes of MGF1 output are consumed. One block suffices. */
    SHA256_Init(&c); SHA256_Update(&c,r,N); SHA256_Update(&c,pk,N);
    SHA256_Update(&c,inner,sizeof(inner)); SHA256_Update(&c,counter,4);
    SHA256_Final(out,&c);
}

static void climb(const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                  unsigned type, unsigned keypair, unsigned index,
                  unsigned height, const byte *auth, byte node[N], Stats *s) {
    for (unsigned h=1; h<=height; ++h, auth+=N) {
        byte pair[2*N]; unsigned side=index & 1u;
        memcpy(pair+N*side,node,N); memcpy(pair+N*(1u-side),auth,N);
        index >>= 1;
        thash(prefix,layer,tree,type,keypair,h,index,pair,sizeof(pair),node,s);
    }
}

static void fors_root(const SHA256_CTX *prefix, const byte *digest,
                      const byte *sig, uint64_t tree, unsigned leaf,
                      int fips, byte node[N], Stats *s) {
    byte roots[14*N];
    for (unsigned k=0; k<14; ++k, sig+=13*N) {
        unsigned index=0;
        for (unsigned j=0; j<12; ++j) {
            unsigned pos=k*12+j, x=digest[pos/8];
            if (fips) index=2*index+((x>>(7-pos%8))&1u);
            else index|=((x>>(pos%8))&1u)<<j;
        }
        index+=k*(1u<<12);
        byte *root=roots+k*N;
        thash(prefix,0,tree,3,leaf,0,index,sig,N,root,s);
        climb(prefix,0,tree,3,leaf,index,12,sig+N,root,s);
    }
    thash(prefix,0,tree,4,leaf,0,0,roots,sizeof(roots),node,s);
}

static void xmss_root(const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                      unsigned leaf, const byte *sig, byte node[N], Stats *s) {
    unsigned digits[35], csum=0; byte ends[35*N];
    for (unsigned i=0; i<N; ++i) {
        digits[2*i]=node[i]>>4; digits[2*i+1]=node[i]&15;
        csum+=30-digits[2*i]-digits[2*i+1];
    }
    digits[32]=csum>>8; digits[33]=(csum>>4)&15; digits[34]=csum&15;
    for (unsigned i=0; i<35; ++i) {
        byte *v=ends+i*N; memcpy(v,sig+i*N,N);
        for (unsigned step=digits[i]; step<15; ++step)
            thash(prefix,layer,tree,0,leaf,i,step,v,N,v,s);
    }
    thash(prefix,layer,tree,1,leaf,0,0,ends,sizeof(ends),node,s);
    climb(prefix,layer,tree,2,0,leaf,9,sig+35*N,node,s);
}

static int check_row(const byte *row, int fips, Entry *table, Stats *s) {
    const byte *pk=row, *msg=row+PK, *sig=msg+MSG;
    byte padded[64]={0}, md[32], node[N]; SHA256_CTX prefix;
    memcpy(padded,pk,N); SHA256_Init(&prefix);
    SHA256_Update(&prefix,padded,sizeof(padded)); message_digest(pk,msg,sig,fips,md);
    uint64_t tree=0;
    for (unsigned i=21; i<28; ++i) tree=(tree<<8)|md[i];
    tree &= (UINT64_C(1)<<54)-1;
    unsigned leaf=(((unsigned)md[28]<<8)|md[29])&511;
    fors_root(&prefix,md,sig+N,tree,leaf,fips,node,s);
    const byte *part=sig+N+14*13*N;
    for (unsigned layer=0; layer<6; ++layer, part+=TOP) {
        xmss_root(&prefix,layer,tree,leaf,part,node,s);
        leaf=(unsigned)(tree&511); tree >>= 9;
    }
    /* The top tree address is always zero after consuming 54 tree bits. */
    if (tree!=0 || part+TOP!=row+ROW) return 0;
    Entry *e=table ? table+leaf : NULL;
    if (e && e->row && !memcmp(pk,e->row,PK) && !memcmp(node,e->child,N)
        && !memcmp(part,e->row+ROW-TOP,TOP)) { ++s->hits; return 1; }
    byte child[N]; memcpy(child,node,N);
    xmss_root(&prefix,6,0,leaf,part,node,s);
    if (memcmp(node,pk+N,N)) return 0;
    if (e) { e->row=row; memcpy(e->child,child,N); }
    return 1;
}

void batch(const byte *rows, size_t count, int fips, int cached,
           byte *decisions, Stats *s) {
    Entry table[512];
    if (cached) memset(table,0,sizeof(table));
    s->hits=0; s->hashes=0;
    for (size_t i=0; i<count; ++i)
        decisions[i]=(byte)check_row(rows+i*ROW,fips,cached?table:NULL,s);
}
'''


def require(value, message):
    if not value:
        raise RuntimeError(message)


def select_scheme():
    names = {re.sub('[^a-z0-9]', '', n.lower()): n for n in oqs.get_enabled_sig_mechanisms()}
    for key in ('slhdsapuresha2128s', 'slhdsasha2128s', 'slhdsasha2128spure'):
        if key in names:
            return names[key], True
    legacy = 'sphincssha2128ssimple'
    if legacy in names:
        return names[legacy], False
    raise RuntimeError('No supported pure SHA2-128s scheme in this liboqs build')


def fixtures(job):
    name, shared_pk, shared_sk, start, stop = job
    shared, independent = [], []
    with oqs.Signature(name, secret_key=shared_sk) as wallet, oqs.Signature(name) as fresh:
        for index in range(start, stop):
            msg = hashlib.sha256(b'Sitoshi/top-leaf/batch/v1' + index.to_bytes(4, 'big')).digest()
            pk = fresh.generate_keypair()
            for owner, signer, dest in ((shared_pk, wallet, shared), (pk, fresh, independent)):
                sig = signer.sign(msg)
                require(len(owner) == PK and len(sig) == SIG, 'unexpected stock dimensions')
                require(signer.verify(msg, sig, owner), 'stock oracle rejected generated fixture')
                dest.append(owner + msg + sig)
    return shared, independent


class Stats(ct.Structure):
    _fields_ = [('hits', ct.c_uint64), ('hashes', ct.c_uint64)]


def compile_native(directory):
    src, lib = Path(directory)/'top_leaf.c', Path(directory)/'top_leaf.so'
    src.write_text(C_SOURCE)
    subprocess.run(['cc', '-std=c11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations', str(src), '-o', str(lib), '-lcrypto'], check=True)
    dll = ct.CDLL(str(lib))
    dll.batch.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.POINTER(ct.c_ubyte), ct.POINTER(Stats)]
    dll.batch.restype = None
    dll.table_bytes.argtypes = []
    dll.table_bytes.restype = ct.c_size_t
    return dll


def run(dll, blob, fips, cached):
    require(len(blob) % ROW == 0, 'partial row')
    count = len(blob) // ROW
    decisions, stats = (ct.c_ubyte * count)(), Stats()
    start = time.thread_time_ns()
    dll.batch(blob, count, fips, cached, decisions, ct.byref(stats))
    elapsed = time.thread_time_ns() - start
    return bytes(decisions), stats.hits, stats.hashes, elapsed


def flip(row, offset):
    value = bytearray(row)
    value[offset] ^= 1
    return bytes(value)


def check_controls(dll, name, fips, row, other):
    # Warm with an authentic row, then exercise each boundary of the reuse check.
    # The trailing authentic row also checks that rejected rows leave the entry usable.
    layer0 = PK + MSG + 16 + 14 * 13 * 16
    offsets = [0, 16, PK, PK+MSG, PK+MSG+16, PK+MSG+32, ROW-1]
    offsets += [layer0 + 704*i + delta for i in range(7) for delta in (0, 560)]
    cases = [row, row] + [flip(row, i) for i in offsets] + [other[:PK] + row[PK:], row]
    with oqs.Signature(name) as stock:
        expected = bytes(stock.verify(r[PK:PK+MSG], r[PK+MSG:], r[:PK]) for r in cases)
    require(expected == bytes([1, 1] + [0]*(len(cases)-3) + [1]), 'stock control decisions')
    for cached in (False, True):
        got, hits, _, _ = run(dll, b''.join(cases), fips, cached)
        require(got == expected and hits == (2 if cached else 0), 'warm-table differential control failed')
    # Exercise replacement at an occupied slot by changing the public root alone.
    # The child and all 704 top bytes still match. The cache must compare the key.
    return len(cases)


def panel(dll, rows, fips, expect_independent):
    result = {}
    for n in SIZES:
        blob = b''.join(rows[:n])
        expected = bytes([1])*n
        warm = [run(dll, blob, fips, flag) for flag in (False, True)]
        require(all(x[0] == expected for x in warm), 'fresh stock differential failed')
        expected_hits = warm[1][1]
        require(warm[0][1] == 0 and warm[0][2] >= warm[1][2], 'hash accounting')
        if expect_independent:
            require(expected_hits == 0 and warm[0][2] == warm[1][2], 'independent-key control')
        elif expected_hits:
            require(warm[0][2] > warm[1][2], 'cache hit saved no hash work')
        pairs = []
        for trial in range(6):
            times = {}
            for flag in ((False, True) if trial % 2 == 0 else (True, False)):
                decisions, hits, hashes, elapsed = run(dll, blob, fips, flag)
                require((decisions, hits, hashes) == warm[int(flag)][:3], 'unstable decisions or work')
                times['reuse' if flag else 'full'] = elapsed
            pairs.append(times)
        result[n] = {'hits': expected_hits, 'full_thash_calls': warm[0][2], 'saved_thash_calls': warm[0][2]-warm[1][2], 'median_full_ms': statistics.median(p['full'] for p in pairs)/1e6, 'median_reuse_ms': statistics.median(p['reuse'] for p in pairs)/1e6, 'median_paired_reuse_over_full': statistics.median(p['reuse']/p['full'] for p in pairs), 'thread_cpu_ns': pairs}
    return result


def main():
    affinity = sorted(os.sched_getaffinity(0))
    name, fips = select_scheme()
    with tempfile.TemporaryDirectory() as directory:
        dll = compile_native(directory)
        with oqs.Signature(name) as wallet:
            pk = wallet.generate_keypair()
            sk = wallet.export_secret_key()
        # Fail early on message-domain or address mismatches before bulk signing.
        first, fresh = fixtures((name, pk, sk, 0, 1))
        controls = check_controls(dll, name, fips, first[0], fresh[0])
        jobs = [(name, pk, sk, start, min(start+16, max(SIZES))) for start in range(1, max(SIZES), 16)]
        shared, independent = list(first), list(fresh)
        with concurrent.futures.ProcessPoolExecutor(max_workers=min(16, len(affinity)), mp_context=multiprocessing.get_context('spawn')) as pool:
            for a, b in pool.map(fixtures, jobs):
                shared.extend(a)
                independent.extend(b)
        del sk
        require(len(shared) == len(independent) == max(SIZES), 'incomplete corpus')
        require(len({r[:PK] for r in independent}) == len(independent), 'duplicate independent key')
        require(len({r[PK:PK+MSG] for r in shared}) == len(shared), 'duplicate payment message')
        os.sched_setaffinity(0, {affinity[0]})
        try:
            a = panel(dll, shared, fips, False)
            b = panel(dll, independent, fips, True)
        finally:
            os.sched_setaffinity(0, affinity)
        require(a[max(SIZES)]['hits'] >= max(SIZES)-512, 'top-leaf pigeonhole check')
        print(json.dumps({'status': 'PASS', 'scheme': name, 'profile': 'FIPS 205 pure, empty context' if fips else 'legacy SPHINCS+-SHA2-128s-simple', 'host': platform.machine(), 'core': affinity[0], 'openssl_header_runtime': subprocess.check_output(['openssl', 'version'], text=True).strip(), 'control_decisions': controls, 'table_bytes': dll.table_bytes(), 'ownership': {'single_key': a, 'independent_keys': b}, 'corpus_sha256': [hashlib.sha256(b''.join(x)).hexdigest() for x in (shared, independent)], 'scope': 'Fresh synthetic payment digests, immutable resident rows. Native OpenSSL evaluator on both timed paths. Stock liboqs verifies fixtures outside timing. Counters count seeded tweakable hash invocations of varying input length. Timings include cache initialization and comparisons. No consensus weight, device RAM or block-wide CPU qualification.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
