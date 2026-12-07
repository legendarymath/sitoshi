'''Single-core verification of distinct SLH-DSA-SHA2-128s payment digests.

The proposed optimization is local to a verifier. Witnesses and their order are
identical in each comparison. The native worker accepts only fixed-width records
built by this harness. Each call starts a fresh, single-threaded cache lifetime.
'''
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import shlex
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'slh128s_verified_top_tree_cache.json'
N = 128
PK, MSG, SIG = 32, 32, 7856
RECORD = PK + MSG + SIG
TOP = SIG - 704
MODES = ('liboqs', 'native_full', 'native_cache')

NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <openssl/sha.h>
#include <oqs/oqs.h>

typedef uint8_t byte;
enum { RECORD = 7920, UPPER = 704, SLOTS = 512 };
struct entry { byte pk[32], child[16], proof[UPPER]; };
static struct entry entries[SLOTS];
static byte used[SLOTS];
static OQS_SIG *alg;

int setup(const char *name) {
    alg = OQS_SIG_new(name);
    return alg && alg->length_public_key == 32 && alg->length_signature == 7856;
}
void finish(void) { OQS_SIG_free(alg); alg = NULL; }
size_t cache_bytes(void) { return sizeof(entries) + sizeof(used); }

static void be(byte *out, unsigned n, uint64_t v) {
    while (n) { out[--n] = (byte)v; v >>= 8; }
}
static uint64_t read_be(const byte *in, unsigned n) {
    uint64_t v = 0;
    for (unsigned i = 0; i < n; ++i) v = (v << 8) | in[i];
    return v;
}
/* FIPS 205 SHA2 compressed address, with every field initialized. */
static void address(byte a[22], unsigned layer, uint64_t tree, unsigned type,
                    unsigned keypair, unsigned x, unsigned y) {
    a[0] = (byte)layer; be(a+1, 8, tree); a[9] = (byte)type;
    be(a+10, 4, keypair); be(a+14, 4, x); be(a+18, 4, y);
}
static void tweak(const SHA256_CTX *prefix, const byte a[22],
                  const byte *data, size_t len, byte out[16]) {
    SHA256_CTX ctx = *prefix;
    byte digest[32];
    SHA256_Update(&ctx, a, 22); SHA256_Update(&ctx, data, len);
    SHA256_Final(digest, &ctx); memcpy(out, digest, 16);
}
static void ascend(const SHA256_CTX *prefix, byte a[22], unsigned index,
                   const byte *path, unsigned height, byte node[16]) {
    byte pair[32];
    for (unsigned h = 1; h <= height; ++h, path += 16) {
        unsigned side = index & 1;
        memcpy(pair + 16*side, node, 16);
        memcpy(pair + 16*(1-side), path, 16);
        index >>= 1; be(a+14, 4, h); be(a+18, 4, index);
        tweak(prefix, a, pair, sizeof(pair), node);
    }
}
static void message_hash(const byte pk[32], const byte msg[32],
                         const byte randomizer[16], byte out[32]) {
    SHA256_CTX ctx;
    byte prehash[32], mgf[68] = {0};
    const byte pure_empty_context[2] = {0, 0};
    SHA256_Init(&ctx); SHA256_Update(&ctx, randomizer, 16);
    SHA256_Update(&ctx, pk, 32); SHA256_Update(&ctx, pure_empty_context, 2);
    SHA256_Update(&ctx, msg, 32); SHA256_Final(prehash, &ctx);
    memcpy(mgf, randomizer, 16); memcpy(mgf+16, pk, 16);
    memcpy(mgf+32, prehash, 32); /* Last four bytes encode MGF1 counter zero. */
    SHA256(mgf, sizeof(mgf), out);
}
static void fors(const SHA256_CTX *prefix, const byte digest[32],
                 uint64_t tree, unsigned leaf, const byte *p, byte node[16]) {
    byte a[22], roots[14*16];
    for (unsigned i = 0; i < 14; ++i, p += 13*16) {
        unsigned bit = 12*i, off = bit/8;
        unsigned digit = (((unsigned)digest[off] << 8) | digest[off+1]);
        digit = (digit >> (4 - bit%8)) & 4095;
        unsigned index = (i << 12) | digit;
        address(a, 0, tree, 3, leaf, 0, index);
        tweak(prefix, a, p, 16, roots+16*i);
        ascend(prefix, a, index, p+16, 12, roots+16*i);
    }
    address(a, 0, tree, 4, leaf, 0, 0);
    tweak(prefix, a, roots, sizeof(roots), node);
}
static void xmss(const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                 unsigned leaf, const byte *proof, byte node[16]) {
    unsigned digits[35], checksum = 0;
    byte a[22], ends[35*16];
    for (unsigned i = 0; i < 32; ++i) {
        digits[i] = (node[i/2] >> ((1-i%2)*4)) & 15;
        checksum += 15 - digits[i];
    }
    for (unsigned i = 32; i < 35; ++i)
        digits[i] = (checksum >> (4*(34-i))) & 15;
    for (unsigned chain = 0; chain < 35; ++chain) {
        byte *v = ends + 16*chain;
        memcpy(v, proof + 16*chain, 16);
        address(a, layer, tree, 0, leaf, chain, 0);
        for (unsigned step = digits[chain]; step < 15; ++step) {
            a[21] = (byte)step; tweak(prefix, a, v, 16, v);
        }
    }
    address(a, layer, tree, 1, leaf, 0, 0);
    tweak(prefix, a, ends, sizeof(ends), node);
    address(a, layer, tree, 2, 0, 0, 0);
    ascend(prefix, a, leaf, proof+35*16, 9, node);
}
static int native_verify(const byte *pk, const byte *msg, const byte *sig,
                         int cache, unsigned *hits) {
    byte digest[32], node[16], seedblock[64] = {0}, child[16];
    SHA256_CTX prefix;
    memcpy(seedblock, pk, 16); SHA256_Init(&prefix);
    SHA256_Update(&prefix, seedblock, sizeof(seedblock));
    message_hash(pk, msg, sig, digest);
    uint64_t tree = read_be(digest+21, 7) & ((UINT64_C(1)<<54)-1);
    unsigned leaf = (unsigned)read_be(digest+28, 2) & 511;
    fors(&prefix, digest, tree, leaf, sig+16, node);
    const byte *proof = sig + 16 + 14*13*16;
    for (unsigned layer = 0; layer < 6; ++layer, proof += UPPER) {
        xmss(&prefix, layer, tree, leaf, proof, node);
        leaf = (unsigned)(tree & 511); tree >>= 9;
    }
    /* At layer six tree is always zero, so leaf identifies the slot.
       A slot collision evicts an entry only after full root verification. */
    struct entry *e = &entries[leaf];
    if (cache && used[leaf] && memcmp(e->pk, pk, 32) == 0 &&
        memcmp(e->child, node, 16) == 0 && memcmp(e->proof, proof, UPPER) == 0) {
        ++*hits; return 1;
    }
    if (cache) memcpy(child, node, 16);
    xmss(&prefix, 6, tree, leaf, proof, node);
    if (memcmp(node, pk+16, 16) != 0) return 0;
    if (cache) {
        memcpy(e->pk, pk, 32); memcpy(e->child, child, 16);
        memcpy(e->proof, proof, UPPER); used[leaf] = 1;
    }
    return 1;
}
unsigned panel(unsigned mode, const byte *p, size_t count, byte *decisions) {
    unsigned hits = 0;
    if (mode == 2) memset(used, 0, sizeof(used));
    for (size_t i = 0; i < count; ++i, p += RECORD) {
        if (mode == 0)
            decisions[i] = OQS_SIG_verify(alg, p+32, 32, p+64, 7856, p) == OQS_SUCCESS;
        else decisions[i] = native_verify(p, p+32, p+64, mode == 2, &hits);
    }
    return hits;
}
'''


def require(value, message):
    if not value:
        raise RuntimeError(message)


def build_worker(directory, algorithm):
    src, lib = directory / 'worker.c', directory / 'worker.so'
    src.write_text(NATIVE)
    try:
        flags = shlex.split(subprocess.check_output(
            ['pkg-config', '--cflags', '--libs', 'liboqs'], text=True,
            stderr=subprocess.DEVNULL))
    except (FileNotFoundError, subprocess.CalledProcessError):
        flags = ['-loqs']
    cc = shlex.split(os.environ.get('CC', 'cc'))
    opts = ['-std=c11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    subprocess.run(cc + opts + [str(src), '-o', str(lib)] + flags + ['-lcrypto'], check=True)
    worker = ct.CDLL(str(lib))
    worker.setup.argtypes = [ct.c_char_p]
    worker.panel.argtypes = [ct.c_uint, ct.c_char_p, ct.c_size_t, ct.POINTER(ct.c_ubyte)]
    worker.panel.restype = ct.c_uint
    worker.cache_bytes.restype = ct.c_size_t
    worker.finish.restype = None
    require(worker.setup(algorithm.encode()), 'Native liboqs algorithm or width mismatch')
    compiler = subprocess.check_output(cc + ['--version'], text=True).splitlines()[0]
    return worker, {'compiler': compiler, 'flags': opts + flags + ['-lcrypto']}


def fixtures(alg):
    independent, shared = [], []
    with oqs.Signature(alg) as common:
        common_pk = common.generate_keypair()
        for i in range(N):
            digest = hashlib.sha256(b'Sitoshi SLH top tree bench v1' + i.to_bytes(4, 'big')).digest()
            shared.append(common_pk + digest + common.sign(digest))
            with oqs.Signature(alg) as signer:
                pk = signer.generate_keypair()
                independent.append(pk + digest + signer.sign(digest))
    require(all(len(r) == RECORD for r in shared + independent), 'Unexpected record width')
    require(len({r[:PK] for r in independent} | {common_pk}) == N+1, 'Duplicate generated key')
    return {'independent': independent, 'shared': shared,
            'mixed': [shared[i] if i % 2 == 0 else independent[i] for i in range(N)]}


def measure_call(worker, mode, data):
    require(len(data) % RECORD == 0, 'Truncated benchmark record')
    count = len(data) // RECORD
    output = (ct.c_ubyte * count)()
    start = time.thread_time_ns()
    hits = worker.panel(mode, data, count, output)
    elapsed = time.thread_time_ns() - start
    return bytes(output), hits, elapsed


def controls(worker, good):
    start = PK + MSG
    cases = {'public_seed': 0, 'public_root': 16, 'message': PK, 'randomizer': start,
             'fors': start+16, 'layer_below_cache': start+TOP-1}
    cases.update({f'top_component_{j}': start+TOP+16*j for j in range(44)})
    for name, index in cases.items():
        bad = bytearray(good)
        bad[index] ^= 1
        for mode in range(3):
            # Exercise a cold rejection, then a warm rejection between two valid records.
            answers, hits, _ = measure_call(worker, mode, bytes(bad)+good+bytes(bad)+good)
            require(answers == bytes((0, 1, 0, 1)), f'Differential control {name} mode {mode}')
            require(hits == int(mode == 2), f'Cache insertion or eviction on rejection: {name}')
    return list(cases)


def benchmark(worker, name, records):
    data = b''.join(records)
    require(len({r[PK:PK+MSG] for r in records}) == N, 'Repeated timed digest')
    timings = {m: [] for m in MODES}
    hit_counts = []
    orders = list(itertools.permutations(range(3))) * 2
    for order in orders:
        for mode in order:
            decisions, hits, elapsed = measure_call(worker, mode, data)
            require(decisions == bytes([1])*N, f'Valid signature rejected in {name}/{MODES[mode]}')
            timings[MODES[mode]].append(elapsed)
            if mode == 2:
                hit_counts.append(hits)
    require(len(set(hit_counts)) == 1, 'Cache outcomes changed across rounds')
    if name == 'independent':
        require(hit_counts[0] == 0, 'Cache hit across independent keys')
    baseline, cached = timings['native_full'], timings['native_cache']
    return {'layout': name, 'payments': N, 'distinct_keys': len({r[:PK] for r in records}),
            'corpus_sha256': hashlib.sha256(data).hexdigest(), 'verified_top_tree_hits': hit_counts[0],
            'panel_thread_ns': timings, 'round_order': [[MODES[i] for i in order] for order in orders],
            'median_ns_per_payment': {k: statistics.median(v)/N for k, v in timings.items()},
            'median_paired_speedup_full_over_cache': statistics.median(x/y for x, y in zip(baseline, cached)),
            'cache_faster_rounds': sum(y < x for x, y in zip(baseline, cached))}


def main():
    accepted_names = ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')
    enabled = set(oqs.get_enabled_sig_mechanisms())
    alg = next((name for name in accepted_names if name in enabled), None)
    require(alg, 'Pure SLH-DSA-SHA2-128s unavailable')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as temp:
        worker, build = build_worker(Path(temp), alg)
        try:
            corpus = fixtures(alg)
            negatives = controls(worker, corpus['shared'][0])
            rows = [benchmark(worker, name, records) for name, records in corpus.items()]
            result = {'status': 'PASS', 'algorithm': alg, 'liboqs': oqs.oqs_version(),
                      'native_build': build, 'cpu_affinity': sorted(os.sched_getaffinity(0)),
                      'platform': platform.platform(), 'python': sys.version.split()[0],
                      'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'cache_storage_bytes': worker.cache_bytes(), 'negative_controls': negatives,
                      'rows': rows, 'scope': 'Resident synthetic 32-byte payment digests. Each timed call includes its native verification loop and one Python/native boundary. Cache mode includes clearing slot validity. Signing and corpus generation are outside timing. Single host. No Bitcoin Core integration or cross-CPU price verdict.'}
        finally:
            worker.finish()
    DEST.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DEST.parent, delete=False) as out:
        tmp = Path(out.name)
        try:
            json.dump(result, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, DEST)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST.relative_to(ROOT)),
                      'cache_storage_bytes': result['cache_storage_bytes'], 'negative_controls': len(negatives),
                      'rows': [{k: v for k, v in r.items() if k not in ('panel_thread_ns', 'round_order')} for r in rows]}))


if __name__ == '__main__':
    main()
