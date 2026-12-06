"""Replay public Falcon enrollment fixtures across two builds on the Core pod.

The clean generator uses the archived PQClean C sources. Its test-only adapter
gets SHAKE256 prefixes from hashlib and serves incremental reads from memory.
The stock enrollment process exits before the parent loads the stock signer.
All seeds and keys in this experiment are reproducible public test data.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import time


SCHEME = 'Falcon-padded-512'
COUNT = 16
ROOT = Path('/workspace/sitoshi/tools/liboqs-r625-src')
CLEAN = ROOT / 'src/sig/falcon/pqclean_falcon-padded-512_clean'
SOURCES = ('codec.c', 'common.c', 'fft.c', 'fpr.c', 'keygen.c', 'pqclean.c', 'rng.c', 'sign.c', 'vrfy.c')
BYTE = ct.c_ubyte
PTR = ct.POINTER(BYTE)
RNG = ct.CFUNCTYPE(None, PTR, ct.c_size_t)
XOF = ct.CFUNCTYPE(ct.c_int, PTR, ct.c_size_t, PTR, ct.c_size_t)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def seed_for(i):
    return hashlib.shake_256(b'Sitoshi/public Falcon cross-build fixture/v1/' + i.to_bytes(4, 'big')).digest(48)


def file_hash(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def stock_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    require(len(paths) == 1, f'Expected one mapped liboqs, found {paths}')
    return paths.pop()


def enroll(destination):
    import oqs
    with oqs.Signature(SCHEME) as unused:
        path = stock_library()
    lib = ct.CDLL(str(path))
    lib.OQS_randombytes_custom_algorithm.argtypes = [RNG]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ct.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ct.c_int
    rows = []
    for i in range(COUNT):
        seed = seed_for(i)
        requests = []

        @RNG
        def supply(out, length):
            requests.append(length)
            if requests != [len(seed)]:
                os.write(2, f'Unexpected stock RNG requests at fixture {i}: {requests}\n'.encode())
                os._exit(3)
            ct.memmove(out, seed, length)

        with oqs.Signature(SCHEME) as signer:
            lib.OQS_randombytes_custom_algorithm(supply)
            try:
                pk = signer.generate_keypair()
                sk = signer.export_secret_key()
            finally:
                require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'Stock RNG reset failed')
        require(requests == [48] and (len(pk), len(sk)) == (897, 1281), f'Stock enrollment {i}')
        rows.append({'id': i, 'pk': pk.hex(), 'sk': sk.hex(), 'requests': requests})
    destination.write_text(json.dumps({'stock_sha256': file_hash(path), 'rows': rows}))


SHAKE_HEADER = r'''#ifndef SIT_TEST_FIPS202_H
#define SIT_TEST_FIPS202_H
#include <stddef.h>
#include <stdint.h>
typedef struct {
    uint8_t *message, *prefix;
    size_t message_len, capacity, consumed;
    int finalized;
} shake256incctx;
void shake256_inc_init(shake256incctx *);
void shake256_inc_absorb(shake256incctx *, const uint8_t *, size_t);
void shake256_inc_finalize(shake256incctx *);
void shake256_inc_squeeze(uint8_t *, size_t, shake256incctx *);
void shake256_inc_ctx_release(shake256incctx *);
#endif
'''
RNG_HEADER = r'''#ifndef SIT_TEST_RANDOMBYTES_H
#define SIT_TEST_RANDOMBYTES_H
#include <stddef.h>
#include <stdint.h>
int fixture_randombytes(uint8_t *, size_t);
#define randombytes fixture_randombytes
#endif
'''
DRIVER = r'''#include "api.h"
#include "fips202.h"
#include "randombytes.h"
#include <stdlib.h>
#include <string.h>

typedef int (*prefix_fn)(const uint8_t *, size_t, uint8_t *, size_t);
static prefix_fn get_prefix;
static const uint8_t *active_seed;
static unsigned requests;
typedef char check_pk_size[PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_PUBLICKEYBYTES == 897 ? 1 : -1];
typedef char check_sk_size[PQCLEAN_FALCONPADDED512_CLEAN_CRYPTO_SECRETKEYBYTES == 1281 ? 1 : -1];

int fixture_randombytes(uint8_t *out, size_t n) {
    if (!active_seed || requests != 0 || n != 48) abort();
    ++requests;
    memcpy(out, active_seed, n);
    return 0;
}
void shake256_inc_init(shake256incctx *s) { *s = (shake256incctx){0}; }
void shake256_inc_absorb(shake256incctx *s, const uint8_t *in, size_t n) {
    if (s->finalized || n > SIZE_MAX - s->message_len) abort();
    if (!n) return;
    uint8_t *p = realloc(s->message, s->message_len + n);
    if (!p) abort();
    s->message = p;
    memcpy(p + s->message_len, in, n);
    s->message_len += n;
}
void shake256_inc_finalize(shake256incctx *s) {
    if (s->finalized) abort();
    s->finalized = 1;
}
void shake256_inc_squeeze(uint8_t *out, size_t n, shake256incctx *s) {
    if (!s->finalized || n > SIZE_MAX - s->consumed) abort();
    if (!n) return;
    size_t end = s->consumed + n;
    if (end > s->capacity) {
        size_t cap = s->capacity ? s->capacity : 256;
        while (cap < end) {
            if (cap > SIZE_MAX / 2) { cap = end; break; }
            cap *= 2;
        }
        uint8_t *p = realloc(s->prefix, cap);
        if (!p || !get_prefix(s->message, s->message_len, p, cap)) abort();
        s->prefix = p;
        s->capacity = cap;
    }
    memcpy(out, s->prefix + s->consumed, n);
    s->consumed = end;
}
void shake256_inc_ctx_release(shake256incctx *s) {
    free(s->message);
    free(s->prefix);
    *s = (shake256incctx){0};
}
void probe(prefix_fn fn, uint8_t *out) {
    uint8_t input[200];
    for (size_t i = 0; i < sizeof input; ++i) input[i] = (uint8_t)i;
    shake256incctx s;
    get_prefix = fn;
    shake256_inc_init(&s);
    shake256_inc_absorb(&s, input, 137);
    shake256_inc_absorb(&s, input + 137, 63);
    shake256_inc_finalize(&s);
    shake256_inc_squeeze(out, 135, &s);
    shake256_inc_squeeze(out + 135, 122, &s);
    shake256_inc_squeeze(out + 257, 4096, &s);
    shake256_inc_ctx_release(&s);
    get_prefix = NULL;
}
int restore(prefix_fn fn, const uint8_t *seed, uint8_t *pk, uint8_t *sk) {
    get_prefix = fn;
    requests = 0;
    active_seed = seed;
    int rc = PQCLEAN_FALCONPADDED512_CLEAN_crypto_sign_keypair(pk, sk);
    active_seed = NULL;
    get_prefix = NULL;
    return rc == 0 && requests == 1;
}
'''


@XOF
def shake_prefix(message, length, out, capacity):
    try:
        data = ct.string_at(message, length) if length else b''
        ct.memmove(out, hashlib.shake_256(data).digest(capacity), capacity)
        return 1
    except Exception:
        return 0


def compile_clean(tmp):
    (tmp / 'fips202.h').write_text(SHAKE_HEADER)
    (tmp / 'randombytes.h').write_text(RNG_HEADER)
    driver = tmp / 'driver.c'
    driver.write_text(DRIVER)
    shared = tmp / 'fixture_clean.so'
    sources = [CLEAN / name for name in SOURCES]
    compiler = os.environ.get('CC', 'cc')
    # Keep the test headers first. All key-generation source files are compiled as archived.
    cmd = [compiler, '-std=c99', '-O2', '-fPIC', '-shared', '-Wl,-Bsymbolic', '-Wl,-z,defs',
           '-I' + str(tmp), '-I' + str(CLEAN), '-I' + str(ROOT / 'src/common/pqclean_shims'),
           str(driver), *map(str, sources), '-lm', '-o', str(shared)]
    subprocess.run(cmd, check=True)
    binary = ct.CDLL(str(shared))
    binary.probe.argtypes = [XOF, PTR]
    binary.probe.restype = None
    binary.restore.argtypes = [XOF, PTR, PTR, PTR]
    binary.restore.restype = ct.c_int
    sample = (BYTE * 4353)()
    binary.probe(shake_prefix, sample)
    require(bytes(sample) == hashlib.shake_256(bytes(range(200))).digest(len(sample)), 'Incremental SHAKE adapter mismatch')
    files = sorted(sources + list(CLEAN.glob('*.h')))
    manifest = ''.join(f'{file_hash(p)}  {p.name}\n' for p in files)
    provenance = {'clean_source_manifest_sha256': hashlib.sha256(manifest.encode()).hexdigest(),
                  'harness_sha256': file_hash(Path(__file__)), 'clean_binary_sha256': file_hash(shared),
                  'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]}
    return binary, provenance


def run():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with tempfile.TemporaryDirectory(prefix='falcon-cross-build-') as work:
        tmp = Path(work)
        clean, provenance = compile_clean(tmp)
        fixture_file = tmp / 'public-fixtures.json'
        subprocess.run([sys.executable, __file__, '--enroll', str(fixture_file)], check=True)
        enrollment = json.loads(fixture_file.read_text())
        rows = enrollment['rows']
        require([r['id'] for r in rows] == list(range(COUNT)), 'Missing or reordered enrollment row')
        require(len({r['pk'] for r in rows}) == COUNT, 'Duplicate enrollment key')
        import oqs
        receipts = []
        with oqs.Signature(SCHEME) as verifier:
            require(file_hash(stock_library()) == enrollment['stock_sha256'], 'Stock library changed between processes')
            for row in reversed(rows):
                i = row['id']
                seed = (BYTE * 48).from_buffer_copy(seed_for(i))
                pk, sk = (BYTE * 897)(), (BYTE * 1281)()
                start = time.thread_time_ns()
                ok = clean.restore(shake_prefix, seed, pk, sk)
                restore_ns = time.thread_time_ns() - start
                original_pk = bytes.fromhex(row['pk'])
                require(ok and row['requests'] == [48], f'Entropy contract failed at fixture {i}')
                require(bytes(pk) == original_pk, f'Public key differs at fixture {i}')
                require(bytes(sk) == bytes.fromhex(row['sk']), f'Expanded key differs at fixture {i}')
                digest = hashlib.sha256(b'Sitoshi/public test payment/' + original_pk).digest()
                changed = bytes([digest[0] ^ 1]) + digest[1:]
                with oqs.Signature(SCHEME, secret_key=bytes(sk)) as signer:
                    signature = signer.sign(digest)
                require(len(signature) == 666, f'Unexpected padded signature length at fixture {i}')
                require(verifier.verify(digest, signature, original_pk), f'Payment failed at fixture {i}')
                require(not verifier.verify(changed, signature, original_pk), f'Changed payment accepted at fixture {i}')
                receipts.append({'fixture': i, 'pk_sha256': hashlib.sha256(original_pk).hexdigest(),
                                 'backup_bytes': len(seed), 'pk_bytes': len(pk), 'sk_bytes': len(sk),
                                 'signature_bytes': len(signature), 'clean_restore_thread_ns': restore_ns})
        print(json.dumps({'scheme': SCHEME, 'host_arch': platform.machine(), 'pinned_cpu': core,
                          'stock_library_sha256': enrollment['stock_sha256'], **provenance,
                          'fixtures': receipts, 'matched_keypairs': len(receipts),
                          'timing_scope': 'Host clean keygen including the test-only hashlib prefix adapter.',
                          'status': 'PASS'}, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--enroll':
        enroll(Path(sys.argv[2]))
    elif len(sys.argv) == 1:
        run()
    else:
        raise SystemExit('Unexpected arguments')
