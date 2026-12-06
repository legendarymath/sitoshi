"""Measure cross-payment reuse of the final XMSS layer of FIPS 205 SHA2-128s.

Only a successful root comparison installs a cache entry. Each timed panel
starts empty. Each payment uses a fresh message and is presented exactly once.
The cache belongs to this single-threaded experiment. No consensus rule changes.
"""
import ctypes as ct
import hashlib
import itertools
import json
import multiprocessing as mp
import os
from pathlib import Path
import platform
import shlex
import statistics
import subprocess
import tempfile
import time

import oqs

COUNT = 384
ROUNDS = 7
UPPER = 704
SIG_BYTES = 7856
METHODS = ('liboqs', 'full', 'upper_cache')
DATASET = 'benchmarks/slh128s_cross_payment_upper_cache.json'

NATIVE = r'''
#include <openssl/sha.h>
#include <oqs/oqs.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

enum { N = 16, D = 7, HEIGHT = 9, WOTS = 35, FORS = 14, A = 12,
       XMSS_BYTES = (WOTS + HEIGHT) * N, SIG_BYTES = 7856 };
typedef unsigned char byte;
typedef struct {
    byte valid, pk[32], child[N], upper[XMSS_BYTES];
} Entry;
static Entry cache[1u << HEIGHT];
static OQS_SIG *stock;

int start_stock(const char *name) {
    stock = OQS_SIG_new(name);
    return stock && stock->length_public_key == 32 && stock->length_signature == SIG_BYTES;
}
void stop_stock(void) { OQS_SIG_free(stock); stock = NULL; }
size_t cache_bytes(void) { return sizeof(cache); }
const char *oqs_build(void) { return OQS_version(); }

static void be32(byte *out, uint32_t v) {
    for (int i = 3; i >= 0; --i) { out[i] = (byte)v; v >>= 8; }
}
/* Compressed SHA2 address from FIPS 205. x and y are type-specific. */
static void thash(const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                  unsigned type, unsigned keypair, unsigned x, unsigned y,
                  const byte *in, size_t len, byte out[N]) {
    byte ad[22], digest[32];
    ad[0] = (byte)layer;
    for (int i = 8; i >= 1; --i) { ad[i] = (byte)tree; tree >>= 8; }
    ad[9] = (byte)type;
    be32(ad+10, keypair); be32(ad+14, x); be32(ad+18, y);
    SHA256_CTX ctx = *prefix;
    SHA256_Update(&ctx, ad, sizeof(ad)); SHA256_Update(&ctx, in, len);
    SHA256_Final(digest, &ctx); memcpy(out, digest, N);
}

static void message_digest(const byte *pk, const byte *msg, const byte *r, byte digest[32]) {
    const byte domain[2] = {0,0};  /* pure SLH-DSA with empty context */
    const byte counter[4] = {0,0,0,0};
    byte inner[32]; SHA256_CTX ctx;
    SHA256_Init(&ctx); SHA256_Update(&ctx, r, N); SHA256_Update(&ctx, pk, 32);
    SHA256_Update(&ctx, domain, 2); SHA256_Update(&ctx, msg, 32); SHA256_Final(inner, &ctx);
    /* Here m=30, so MGF1 needs only its first SHA-256 block. */
    SHA256_Init(&ctx); SHA256_Update(&ctx, r, N); SHA256_Update(&ctx, pk, N);
    SHA256_Update(&ctx, inner, 32); SHA256_Update(&ctx, counter, 4); SHA256_Final(digest, &ctx);
}

static void ascend(const SHA256_CTX *prefix, unsigned layer, uint64_t tree, unsigned type,
                   unsigned keypair, unsigned idx, unsigned height, const byte *path, byte node[N]) {
    for (unsigned level = 1; level <= height; ++level, path += N) {
        byte pair[2*N]; unsigned side = idx & 1u;
        memcpy(pair + side*N, node, N); memcpy(pair + (1-side)*N, path, N); idx >>= 1;
        thash(prefix, layer, tree, type, keypair, level, idx, pair, sizeof(pair), node);
    }
}

static void fors_root(const SHA256_CTX *prefix, uint64_t tree, unsigned leaf,
                      const byte *digest, const byte *sig, byte root[N]) {
    byte roots[FORS*N];
    for (unsigned i = 0; i < FORS; ++i) {
        unsigned idx = 0;
        for (unsigned b = i*A; b < (i+1)*A; ++b)
            idx = (idx << 1) | ((digest[b/8] >> (7-b%8)) & 1u);
        idx += i << A;
        byte *node = roots + i*N;
        thash(prefix, 0, tree, 3, leaf, 0, idx, sig, N, node);
        ascend(prefix, 0, tree, 3, leaf, idx, A, sig+N, node);
        sig += (A+1)*N;
    }
    thash(prefix, 0, tree, 4, leaf, 0, 0, roots, sizeof(roots), root);
}

static void xmss_root(const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                      unsigned leaf, const byte *sig, byte root[N]) {
    byte ends[WOTS*N]; unsigned digit[WOTS], checksum = 0;
    for (unsigned i = 0; i < 2*N; ++i) {
        digit[i] = (i & 1) ? root[i/2] & 15u : root[i/2] >> 4;
        checksum += 15 - digit[i];
    }
    digit[32] = checksum >> 8; digit[33] = (checksum >> 4) & 15; digit[34] = checksum & 15;
    for (unsigned i = 0; i < WOTS; ++i) {
        byte *end = ends + i*N; memcpy(end, sig + i*N, N);
        for (unsigned step = digit[i]; step < 15; ++step)
            thash(prefix, layer, tree, 0, leaf, i, step, end, N, end);
    }
    thash(prefix, layer, tree, 1, leaf, 0, 0, ends, sizeof(ends), root);
    ascend(prefix, layer, tree, 2, 0, leaf, HEIGHT, sig + WOTS*N, root);
}

static int verify(const byte *pk, const byte *msg, const byte *sig, int use_cache, unsigned *hits) {
    byte digest[32], root[N], seedblock[64] = {0}; uint64_t tree = 0;
    message_digest(pk, msg, sig, digest);
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | digest[i];
    tree &= (UINT64_C(1) << 54) - 1;
    unsigned leaf = ((unsigned)digest[28] << 8 | digest[29]) & 511u;
    SHA256_CTX prefix; memcpy(seedblock, pk, N); SHA256_Init(&prefix);
    SHA256_Update(&prefix, seedblock, sizeof(seedblock));
    sig += N; fors_root(&prefix, tree, leaf, digest, sig, root); sig += FORS*(A+1)*N;
    for (unsigned layer = 0; layer < D; ++layer, sig += XMSS_BYTES) {
        if (use_cache && layer == D-1) {
            Entry *entry = &cache[leaf]; byte child[N]; memcpy(child, root, N);
            if (entry->valid && !memcmp(entry->pk, pk, 32) && !memcmp(entry->child, child, N)
                && !memcmp(entry->upper, sig, XMSS_BYTES)) { ++*hits; return 1; }
            xmss_root(&prefix, layer, tree, leaf, sig, root);
            if (memcmp(root, pk+N, N)) return 0;
            memcpy(entry->pk, pk, 32); memcpy(entry->child, child, N);
            memcpy(entry->upper, sig, XMSS_BYTES); entry->valid = 1; return 1;
        }
        xmss_root(&prefix, layer, tree, leaf, sig, root);
        leaf = (unsigned)(tree & 511u); tree >>= HEIGHT;
    }
    return memcmp(root, pk+N, N) == 0;
}

/* Every call is an independent stream. All three modes use the same ABI. */
unsigned panel(int mode, unsigned count, const byte *keys, const byte *msgs,
               const byte *sigs, byte *verdicts) {
    unsigned hits = 0; if (mode == 2) memset(cache, 0, sizeof(cache));
    for (unsigned i = 0; i < count; ++i, keys += 32, msgs += 32, sigs += SIG_BYTES) {
        verdicts[i] = mode == 0 ? OQS_SIG_verify(stock, msgs, 32, sigs, SIG_BYTES, keys) == OQS_SUCCESS
                                : verify(keys, msgs, sigs, mode == 2, &hits);
    }
    return hits;
}
'''


def make_payment(job):
    alg, index, shared = job
    label = b'shared' if shared else b'distinct'
    msg = hashlib.sha256(b'Sitoshi/upper-cache/v1/' + label + index.to_bytes(4, 'big')).digest()
    if shared:
        pk, sk = shared
        with oqs.Signature(alg, secret_key=sk) as signer:
            sig = signer.sign(msg)
    else:
        with oqs.Signature(alg) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
    if (len(pk), len(sig)) != (32, SIG_BYTES):
        raise ValueError('unexpected public key or signature length')
    return bytes(pk), msg, bytes(sig)


def pack(rows):
    return tuple(b''.join(column) for column in zip(*rows))


def flipped(blob, offset):
    return blob[:offset] + bytes([blob[offset] ^ 1]) + blob[offset+1:]


def predicted_hits(rows):
    # Independent predictor for authentic signatures. The top leaf is the high
    # nine bits of the 54-bit tree index. An authentic suffix under this key and
    # leaf authenticates a unique, signer-generated child for this fixture.
    slots = {}
    hits = 0
    for pk, msg, sig in rows:
        r = sig[:16]
        inner = hashlib.sha256(r + pk + bytes(2) + msg).digest()
        digest = hashlib.sha256(r + pk[:16] + inner + bytes(4)).digest()
        slot = (int.from_bytes(digest[21:28], 'big') >> 45) & 511
        value = (pk, sig[-UPPER:])
        hits += slots.get(slot) == value
        slots[slot] = value
    return hits


def exercise(lib, rows, expected, rounds):
    buffers = pack(rows)
    count = len(rows)
    output = ct.create_string_buffer(count)
    times = {name: [] for name in METHODS}
    predicted = predicted_hits(rows) if all(expected) else None
    cache_hits = None
    for rep in range(rounds):
        order = tuple(itertools.permutations(range(3)))[rep % 6]
        for mode in order:
            start = time.thread_time_ns()
            hits = lib.panel(mode, count, *buffers, output)
            elapsed = time.thread_time_ns() - start
            if output.raw != bytes(expected):
                first = next(i for i, (a, b) in enumerate(zip(output.raw, expected)) if a != b)
                raise RuntimeError(f'{METHODS[mode]} verdict mismatch at row {first}')
            if mode == 2:
                if predicted is not None and hits != predicted:
                    raise RuntimeError(f'cache hits {hits} differ from predictor {predicted}')
                if cache_hits is not None and cache_hits != hits:
                    raise RuntimeError('cache state leaked across panel calls')
                cache_hits = hits
            elif hits:
                raise RuntimeError('unexpected hit counter outside cache mode')
            times[METHODS[mode]].append(elapsed)
    return {'payments': count, 'cache_hits': cache_hits, 'thread_cpu_ns_by_round': times,
            'median_ns_per_payment': {k: statistics.median(v)/count for k, v in times.items()},
            'paired_median_full_over_cache': statistics.median(a/b for a, b in zip(times['full'], times['upper_cache']))}


def run(lib, alg):
    lib.start_stock.argtypes = [ct.c_char_p]
    lib.panel.argtypes = [ct.c_int, ct.c_uint, ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_void_p]
    lib.panel.restype = ct.c_uint
    lib.cache_bytes.restype = ct.c_size_t
    lib.oqs_build.restype = ct.c_char_p
    if not lib.start_stock(alg.encode()):
        raise RuntimeError('native liboqs mechanism or dimensions differ')
    allowed = sorted(os.sched_getaffinity(0))
    workers = min(16, len(allowed))
    with oqs.Signature(alg) as signer:
        common = (bytes(signer.generate_keypair()), bytes(signer.export_secret_key()))
    jobs = [(alg, i, shared) for shared in (common, None) for i in range(COUNT)]
    with mp.get_context('fork').Pool(workers) as pool:
        payments = pool.map(make_payment, jobs, chunksize=4)
    shared_rows, distinct_rows = payments[:COUNT], payments[COUNT:]
    if len({r[0] for r in shared_rows}) != 1 or len({r[0] for r in distinct_rows}) != COUNT:
        raise RuntimeError('key panel cardinality differs')
    if len({r[1] for r in payments}) != len(payments):
        raise RuntimeError('payment digest repeated')
    os.sched_setaffinity(0, {allowed[0]})
    try:
        # A valid entry precedes each altered component. The FORS mutation
        # preserves the leaf index and every upper byte but changes the child.
        pk, msg, sig = first = shared_rows[0]
        bad = [(pk, msg, flipped(sig, 16)), (pk, msg, flipped(sig, SIG_BYTES-UPPER)),
               (pk, msg, flipped(sig, SIG_BYTES-1)), (flipped(pk, 16), msg, sig),
               (distinct_rows[0][0], msg, sig), (pk, flipped(msg, 0), sig)]
        controls = [first] + bad + [first]
        result = exercise(lib, controls, [1] + [0]*len(bad) + [1], 1)
        if result['cache_hits'] != 1:
            raise RuntimeError('negative controls disturbed the authenticated entry')
        panels = {}
        for name, rows in [('shared_key', shared_rows), ('distinct_keys', distinct_rows)]:
            # Warm the code and providers. Each measured pass clears the logical cache.
            exercise(lib, rows[:4], [1]*4, 1)
            panels[name] = exercise(lib, rows, [1]*len(rows), ROUNDS)
        if panels['distinct_keys']['cache_hits'] or not panels['shared_key']['cache_hits']:
            raise RuntimeError('the panels did not exercise both cache regimes')
        cpu = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
        return {'status': 'PASS', 'algorithm': alg, 'liboqs': lib.oqs_build().decode(),
                'cpu_model': cpu, 'pinned_logical_cpu': allowed[0], 'fixture_workers': workers,
                'cache_bytes': lib.cache_bytes(), 'upper_signature_bytes': UPPER,
                'invalid_controls_rejected_per_verifier': len(bad), 'panels': panels,
                'scope': 'Process-warm one-core verification, including the per-panel cache clear. The shared-key stream models key reuse. Coverage excludes sighash calculation, parsing a Bitcoin block, concurrent caching and a network-wide hit-rate estimate.'}
    finally:
        os.sched_setaffinity(0, allowed)
        lib.stop_stock()


def main():
    supported = set(oqs.get_enabled_sig_mechanisms())
    alg = next((v for v in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s') if v in supported), None)
    if not alg:
        raise RuntimeError('pure FIPS 205 SHA2-128s mechanism unavailable')
    compiler = shlex.split(os.environ.get('CC', 'cc'))
    with tempfile.TemporaryDirectory() as tmp:
        source, module = Path(tmp)/'upper.c', Path(tmp)/'upper.so'
        source.write_text(NATIVE)
        flags = ['-O3', '-std=c11', '-fPIC', '-shared', '-Wno-deprecated-declarations', '-I/usr/local/include', '-L/usr/local/lib']
        subprocess.run([*compiler, *flags, str(source), '-o', str(module), '-loqs', '-lcrypto'], check=True)
        data = run(ct.CDLL(str(module)), alg)
        data['compiler'] = subprocess.check_output([*compiler, '--version'], text=True).splitlines()[0]
        data['compiler_flags'] = flags
    target = Path(__file__).resolve().parents[2]/DATASET
    with tempfile.NamedTemporaryFile(mode='w', dir=target.parent, delete=False) as out:
        json.dump(data, out, indent=2, allow_nan=False)
        out.write('\n')
        staged = Path(out.name)
    os.replace(staged, target)
    print(json.dumps({'status': 'PASS', 'dataset': DATASET, 'cache_bytes': data['cache_bytes'],
                      'panels': {k: {field: row[field] for field in ('payments', 'cache_hits', 'median_ns_per_payment', 'paired_median_full_over_cache')} for k, row in data['panels'].items()}}))


if __name__ == '__main__':
    main()
