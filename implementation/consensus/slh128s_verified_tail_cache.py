"""Measure block-local reuse of a verified FIPS 205 SHA2-128s top layer.

Run from any directory with Python 3, liboqs-python, cc and OpenSSL headers.
The native code receives fixed-width, length-checked arrays from the driver.
"""
import ctypes as ct
import hashlib
import json
import multiprocessing as mp
import os
import platform
import statistics
import subprocess
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'slh128s_verified_tail_cache.json'
SIZES = (16, 64, 256, 1024)
SIG_BYTES = 7856
TOP_BYTES = 704
NATIVE = r'''
#include <openssl/sha.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

enum { N = 16, HEIGHT = 9, WOTS_LEN = 35, LAYERS = 7,
       FORS_HEIGHT = 12, FORS_TREES = 14, SIG_BYTES = 7856,
       LAYER_BYTES = (WOTS_LEN + HEIGHT) * N };
typedef unsigned char byte;
typedef struct { byte value[22]; } Address;
typedef struct { byte input[N]; const byte *tail; } Entry;

static void put32(byte *p, uint32_t x) {
    for (int i = 3; i >= 0; --i) { p[i] = (byte)x; x >>= 8; }
}
static Address address(unsigned layer, uint64_t tree, unsigned type, unsigned keypair) {
    Address a = {{0}};
    a.value[0] = (byte)layer;
    for (int i = 8; i >= 1; --i) { a.value[i] = (byte)tree; tree >>= 8; }
    a.value[9] = (byte)type;
    put32(a.value + 10, keypair);
    return a;
}
static void tweak(const SHA256_CTX *prefix, Address a, const byte *input,
                  size_t length, byte out[N]) {
    SHA256_CTX ctx = *prefix;
    byte digest[32];
    SHA256_Update(&ctx, a.value, sizeof a.value);
    SHA256_Update(&ctx, input, length);
    SHA256_Final(digest, &ctx);
    memcpy(out, digest, N);
}
/* The pure FIPS 205 message representation has an empty context here. */
static void message_digest(const byte *pk, const byte *r, const byte *message, byte out[32]) {
    const byte domain[2] = {0, 0};
    byte seed[2*N + 32 + 4] = {0};
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, r, N);
    SHA256_Update(&ctx, pk, 2*N);
    SHA256_Update(&ctx, domain, sizeof domain);
    SHA256_Update(&ctx, message, 32);
    SHA256_Final(seed + 2*N, &ctx);
    memcpy(seed, r, N);
    memcpy(seed + N, pk, N);
    /* H_msg needs only 30 bytes, all in MGF1 counter block zero. */
    SHA256(seed, sizeof seed, out);
}
static void ascend(const SHA256_CTX *prefix, Address a, uint32_t index,
                   int height, const byte *auth, byte node[N]) {
    for (int level = 1; level <= height; ++level, auth += N) {
        byte pair[2*N];
        unsigned side = index & 1u;
        memcpy(pair + side*N, node, N);
        memcpy(pair + (1u-side)*N, auth, N);
        index >>= 1;
        put32(a.value + 14, (uint32_t)level);
        put32(a.value + 18, index);
        tweak(prefix, a, pair, sizeof pair, node);
    }
}
static void fors(const SHA256_CTX *prefix, uint64_t tree, unsigned leaf,
                 const byte *digest, const byte *sig, byte out[N]) {
    byte roots[FORS_TREES*N];
    unsigned bit = 0;
    for (unsigned i = 0; i < FORS_TREES; ++i, sig += (1 + FORS_HEIGHT)*N) {
        unsigned local = 0;
        for (int j = 0; j < FORS_HEIGHT; ++j, ++bit)
            local = (local << 1) | ((digest[bit/8] >> (7-bit%8)) & 1u);
        uint32_t index = (i << FORS_HEIGHT) + local;
        Address a = address(0, tree, 3, leaf);
        put32(a.value + 18, index);
        byte *node = roots + i*N;
        tweak(prefix, a, sig, N, node);
        ascend(prefix, a, index, FORS_HEIGHT, sig + N, node);
    }
    tweak(prefix, address(0, tree, 4, leaf), roots, sizeof roots, out);
}
static void xmss(const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                 unsigned leaf, const byte *sig, byte root[N]) {
    byte digits[WOTS_LEN], ends[WOTS_LEN*N];
    unsigned checksum = 0;
    for (unsigned i = 0; i < N; ++i) {
        digits[2*i] = root[i] >> 4;
        digits[2*i+1] = root[i] & 15;
        checksum += 30u - digits[2*i] - digits[2*i+1];
    }
    digits[32] = (byte)(checksum >> 8);
    digits[33] = (byte)((checksum >> 4) & 15);
    digits[34] = (byte)(checksum & 15);
    Address a = address(layer, tree, 0, leaf);
    for (unsigned i = 0; i < WOTS_LEN; ++i) {
        byte *v = ends + i*N;
        memcpy(v, sig + i*N, N);
        put32(a.value + 14, i);
        for (unsigned step = digits[i]; step < 15; ++step) {
            put32(a.value + 18, step);
            tweak(prefix, a, v, N, v);
        }
    }
    tweak(prefix, address(layer, tree, 1, leaf), ends, sizeof ends, root);
    ascend(prefix, address(layer, tree, 2, 0), leaf, HEIGHT, sig + WOTS_LEN*N, root);
}
static int verify_one(const byte *pk, const SHA256_CTX *prefix, const byte *message,
                      const byte *sig, Entry *cache, size_t *hits) {
    byte digest[32], root[N];
    message_digest(pk, sig, message, digest);
    uint64_t tree = 0;
    for (int i = 21; i < 28; ++i) tree = (tree << 8) | digest[i];
    tree &= (UINT64_C(1) << 54) - 1;
    unsigned leaf = ((unsigned)digest[28]*256 + digest[29]) & 511u;
    sig += N;
    fors(prefix, tree, leaf, digest, sig, root);
    sig += FORS_TREES*(1+FORS_HEIGHT)*N;
    for (unsigned layer = 0; layer < LAYERS; ++layer, sig += LAYER_BYTES) {
        if (layer == LAYERS-1 && cache) {
            /* tree is zero here. This table belongs to one key and one batch.
               Every stored tail points into the caller's immutable batch. */
            Entry *entry = &cache[leaf];
            if (entry->tail && memcmp(entry->input, root, N) == 0 &&
                memcmp(entry->tail, sig, LAYER_BYTES) == 0) {
                ++*hits;
                return 1;
            }
            byte input[N];
            memcpy(input, root, N);
            xmss(prefix, layer, tree, leaf, sig, root);
            if (memcmp(root, pk + N, N) != 0) return 0;
            memcpy(entry->input, input, N);
            entry->tail = sig;
            return 1;
        }
        xmss(prefix, layer, tree, leaf, sig, root);
        leaf = (unsigned)(tree & 511u);
        tree >>= HEIGHT;
    }
    return memcmp(root, pk + N, N) == 0;
}
static size_t run(const byte *pk, const byte *messages, const byte *sigs,
                  size_t count, Entry *cache, byte *accepted) {
    byte block[64] = {0};
    memcpy(block, pk, N);
    SHA256_CTX prefix;
    SHA256_Init(&prefix);
    SHA256_Update(&prefix, block, sizeof block);
    size_t hits = 0;
    for (size_t i = 0; i < count; ++i)
        accepted[i] = (byte)verify_one(pk, &prefix, messages+32*i, sigs+SIG_BYTES*i, cache, &hits);
    return hits;
}
size_t run_plain(const byte *pk, const byte *m, const byte *s, size_t n, byte *v) {
    return run(pk, m, s, n, NULL, v);
}
size_t run_cached(const byte *pk, const byte *m, const byte *s, size_t n, byte *v) {
    Entry cache[512] = {{ {0}, NULL }};
    return run(pk, m, s, n, cache, v);
}
size_t cache_bytes(void) { return 512*sizeof(Entry); }
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def pick_algorithm():
    names = {'SLHDSASHA2128S', 'SLHDSAPURESHA2128S', 'SLHDSASHA2128SPURE'}
    for name in oqs.get_enabled_sig_mechanisms():
        if ''.join(ch for ch in name.upper() if ch.isalnum()) in names:
            return name
    raise RuntimeError('Pure FIPS 205 SLH-DSA-SHA2-128s unavailable')


def worker_init(algorithm, secret):
    global worker_signer
    worker_signer = oqs.Signature(algorithm, secret_key=secret)


def sign_message(message):
    return worker_signer.sign(message)


def compile_native(directory):
    source = directory / 'verify.c'
    library = directory / 'verify.so'
    source.write_text(NATIVE, encoding='utf-8')
    flags = ['-std=c11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    subprocess.run(['cc', *flags, str(source), '-lcrypto', '-o', str(library)], check=True)
    native = ct.CDLL(str(library))
    for func in (native.run_plain, native.run_cached):
        func.argtypes = [ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_size_t, ct.POINTER(ct.c_ubyte)]
        func.restype = ct.c_size_t
    native.cache_bytes.argtypes = []
    native.cache_bytes.restype = ct.c_size_t
    return native, flags


def batch(messages, signatures):
    require(len(messages) == len(signatures) and len(messages) > 0, 'unpaired batch')
    require(all(len(m) == 32 for m in messages), 'message width')
    require(all(len(s) == SIG_BYTES for s in signatures), 'signature width')
    return b''.join(messages), b''.join(signatures), len(messages)


def invoke(func, public, fixture):
    require(len(public) == 32, 'public key width')
    messages, sigs, count = fixture
    verdicts = (ct.c_ubyte * count)()
    start = time.thread_time_ns()
    hits = func(public, messages, sigs, count, verdicts)
    elapsed = time.thread_time_ns() - start
    return bytes(verdicts), hits, elapsed


def flip(value, index):
    changed = bytearray(value)
    changed[index] ^= 1
    return bytes(changed)


def controls(native, verifier, public, msg, sig):
    cases = [(msg, sig), (msg, sig), (flip(msg, 0), sig)]
    positions = [0, 16, 16+16, SIG_BYTES-TOP_BYTES-1, SIG_BYTES-TOP_BYTES,
                 SIG_BYTES-TOP_BYTES+35*16, SIG_BYTES-1]
    cases.extend((msg, flip(sig, i)) for i in positions)
    cases.append((msg, sig))
    fixture = batch(*zip(*cases))
    reference = bytes(verifier.verify(m, s, public) for m, s in cases)
    require(reference == bytes([1, 1] + [0]*(1+len(positions)) + [1]), 'liboqs controls')
    for func, expected_hits in [(native.run_plain, 0), (native.run_cached, 2)]:
        got, hits, _ = invoke(func, public, fixture)
        require(got == reference and hits == expected_hits, 'native mixed-batch controls')
        wrong_key = flip(public, 31)
        require(not verifier.verify(msg, sig, wrong_key), 'liboqs key control')
        got, hits, _ = invoke(func, wrong_key, fixture)
        require(not any(got) and hits == 0, 'key isolation control')
    return {'signature_flip_offsets': positions, 'changed_message_rejected': True,
            'changed_public_root_rejected': True, 'valid_repeat_cache_hits': 2}


def measure(native, public, messages, signatures):
    rows = []
    for n in SIZES:
        fixture = batch(messages[:n], signatures[:n])
        expected = bytes([1])*n
        funcs = {'plain': native.run_plain, 'cached': native.run_cached}
        for func in funcs.values():
            require(invoke(func, public, fixture)[0] == expected, 'warm-up verdict')
        pairs = []
        hit_counts = set()
        for i in range(5):
            sample = {}
            for name in (('plain', 'cached') if i % 2 == 0 else ('cached', 'plain')):
                verdicts, hits, elapsed = invoke(funcs[name], public, fixture)
                require(verdicts == expected, 'measured verdict')
                if name == 'cached':
                    hit_counts.add(hits)
                else:
                    require(hits == 0, 'unexpected baseline cache hit')
                sample[name] = elapsed
            pairs.append(sample)
        require(len(hit_counts) == 1, 'inconsistent cache reuse on identical corpus')
        rows.append({'payments': n, 'signature_bytes': len(fixture[1]),
                     'distinct_top_layer_checks_reused': None,
                     'top_layer_checks_skipped': hit_counts.pop(), 'paired_thread_cpu_ns': pairs,
                     'median_plain_cpu_ns': statistics.median(p['plain'] for p in pairs),
                     'median_cached_cpu_ns': statistics.median(p['cached'] for p in pairs),
                     'median_paired_cpu_ns_saved': statistics.median(p['plain']-p['cached'] for p in pairs)})
    return rows


def main():
    algorithm = pick_algorithm()
    affinity = os.sched_getaffinity(0)
    messages = [hashlib.sha256(b'Sitoshi SLH tail cache payment v1\x00' + i.to_bytes(4, 'big')).digest()
                for i in range(max(SIZES))]
    require(len(set(messages)) == len(messages), 'distinct payment digests')
    with tempfile.TemporaryDirectory() as temp, oqs.Signature(algorithm) as verifier:
        native, flags = compile_native(Path(temp))
        public = verifier.generate_keypair()
        secret = verifier.export_secret_key()
        require(len(public) == 32, 'unexpected SLH parameter set')
        first = verifier.sign(messages[0])
        control_data = controls(native, verifier, public, messages[0], first)
        with ProcessPoolExecutor(max_workers=min(16, len(affinity)), mp_context=mp.get_context('spawn'),
                                 initializer=worker_init, initargs=(algorithm, secret)) as pool:
            signatures = [first, *pool.map(sign_message, messages[1:], chunksize=4)]
        del secret
        require(all(verifier.verify(m, s, public) for m, s in zip(messages, signatures)),
                'independent liboqs corpus verification')
        cpu = min(affinity)
        try:
            os.sched_setaffinity(0, {cpu})
            rows = measure(native, public, messages, signatures)
        finally:
            os.sched_setaffinity(0, affinity)
        result = {'status': 'PASS', 'algorithm': algorithm, 'public_key_hex': public.hex(),
                  'message_corpus_sha256': hashlib.sha256(b''.join(messages)).hexdigest(),
                  'signature_corpus_sha256': hashlib.sha256(b''.join(signatures)).hexdigest(),
                  'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  'logical_cpu': cpu, 'machine': platform.machine(), 'compiler_flags': flags,
                  'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                  'liboqs': str(oqs.oqs_version()), 'cache_table_bytes': native.cache_bytes(),
                  'controls': control_data, 'rows': rows,
                  'scope': 'Pure FIPS 205, empty context, fresh synthetic key, distinct 32-byte payment digests. Each invocation starts with an empty table for one key and borrows the resident signature buffers. Times include table setup and native verification. They exclude signing, liboqs cross-checks, batch assembly and transaction processing. Results apply to repeated use of one key. Consensus pricing also has to cover independent keys and cold misses.'}
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
        json.dump(result, out, indent=2, allow_nan=False)
        out.write('\n')
        tmp = Path(out.name)
    os.replace(tmp, DATA)
    receipt = json.loads(DATA.read_text(encoding='utf-8'))
    require(receipt == result, 'dataset readback')
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)),
                      'sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(),
                      'cache_table_bytes': result['cache_table_bytes'],
                      'batches': [{k: row[k] for k in ('payments', 'top_layer_checks_skipped',
                                  'median_plain_cpu_ns', 'median_cached_cpu_ns',
                                  'median_paired_cpu_ns_saved')} for row in rows]}))


if __name__ == '__main__':
    main()
