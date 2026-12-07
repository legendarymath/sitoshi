"""Compare BIP340 verification paths in one libsecp256k1 build for SIT-BIP-0103.

Run from the repository root with the RunPod oqs Python environment. The
experimental batch verifier uses internal APIs from the named upstream version.
The dataset records the source archive digest and individual paired timings.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tarfile
import tempfile
import time
import urllib.request
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks/sit_bip_0103_same_library_msm.json'
TAG = 'v0.4.1'
ARCHIVE_URL = f'https://codeload.github.com/bitcoin-core/secp256k1/tar.gz/refs/tags/{TAG}'
WIDTHS = (1, 2, 4, 8, 16, 64, 256, 1024)
SCRATCH_BYTES = 4 * 1024 * 1024
NATIVE = r'''
#include <stdint.h>
#include <string.h>
#include "src/secp256k1.c"

enum { MAX_ROWS = 1024, ROW_BYTES = 128 };
static secp256k1_context *context;
static secp256k1_scratch_space *scratch;
/* One worker. No parsed key, scalar or point is reused across verifications. */
static secp256k1_scalar factors[2 * MAX_ROWS];
static secp256k1_ge points[2 * MAX_ROWS];

int start_worker(size_t bytes) {
    context = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    if (!context) return 0;
    scratch = secp256k1_scratch_space_create(context, bytes);
    return scratch != NULL;
}
void stop_worker(void) {
    secp256k1_scratch_space_destroy(context, scratch);
    secp256k1_context_destroy(context);
}
/* The packed fixture is x-only key || 32-byte message || BIP340 signature. */
int make_row(unsigned char *row, const unsigned char *key, const unsigned char *msg) {
    secp256k1_keypair pair;
    secp256k1_xonly_pubkey pub;
    memcpy(row + 32, msg, 32);
    return secp256k1_keypair_create(context, &pair, key)
        && secp256k1_keypair_xonly_pub(context, &pub, NULL, &pair)
        && secp256k1_xonly_pubkey_serialize(context, row, &pub)
        && secp256k1_schnorrsig_sign32(context, row + 64, msg, &pair, NULL);
}
int individual(const unsigned char *rows, size_t n) {
    if (!n || n > MAX_ROWS) return 0;
    for (size_t i = 0; i < n; i++) {
        const unsigned char *row = rows + ROW_BYTES * i;
        secp256k1_xonly_pubkey pub;
        if (!secp256k1_xonly_pubkey_parse(context, &pub, row) ||
            !secp256k1_schnorrsig_verify(context, row + 64, row + 32, 32, &pub)) return 0;
    }
    return 1;
}
static int term(secp256k1_scalar *s, secp256k1_ge *p, size_t i, void *unused) {
    (void)unused;
    *s = factors[i];
    *p = points[i];
    return 1;
}
static int lift_even(secp256k1_ge *point, const unsigned char *x) {
    secp256k1_xonly_pubkey pub;
    return secp256k1_xonly_pubkey_parse(context, &pub, x)
        && secp256k1_xonly_pubkey_load(context, point, &pub);
}
/* Check (sum a*s)G - sum a*R - sum a*e*P = infinity. The caller supplies
   fresh independent 16-byte strings after fixing the ordered signed rows. */
int batch(const unsigned char *rows, size_t n, const unsigned char *randomness) {
    secp256k1_scalar total, one;
    secp256k1_gej result;
    if (!n || n > MAX_ROWS) return 0;
    secp256k1_scalar_set_int(&total, 0);
    secp256k1_scalar_set_int(&one, 1);
    for (size_t i = 0; i < n; i++) {
        const unsigned char *row = rows + ROW_BYTES * i;
        const unsigned char *sig = row + 64;
        secp256k1_scalar a = one, e, s, product;
        int overflow = 0;
        if (!lift_even(&points[2*i], sig) || !lift_even(&points[2*i+1], row)) return 0;
        secp256k1_scalar_set_b32(&s, sig + 32, &overflow);
        if (overflow) return 0;
        if (i) {
            unsigned char be[32] = {0};
            memcpy(be + 16, randomness + (i-1)*16, 16);
            secp256k1_scalar_set_b32(&a, be, NULL);
            secp256k1_scalar_add(&a, &a, &one);
        }
        secp256k1_schnorrsig_challenge(&e, sig, row + 32, 32, row);
        secp256k1_scalar_mul(&product, &a, &s);
        secp256k1_scalar_add(&total, &total, &product);
        secp256k1_scalar_negate(&factors[2*i], &a);
        secp256k1_scalar_mul(&factors[2*i+1], &factors[2*i], &e);
    }
    if (!secp256k1_ecmult_multi_var(&context->error_callback, scratch, &result,
                                     &total, term, NULL, 2*n)) return 0;
    return secp256k1_gej_is_infinity(&result);
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def build(tmp):
    # A cached upstream archive can be supplied on an offline RunPod rerun.
    cached = os.environ.get('SITOSHI_SECP256K1_V041_TARBALL')
    if cached:
        archive = Path(cached).read_bytes()
    else:
        with urllib.request.urlopen(ARCHIVE_URL, timeout=35) as response:
            archive = response.read()
    archive_path = tmp / 'source.tar.gz'
    archive_path.write_bytes(archive)
    with tarfile.open(archive_path) as tar:
        tar.extractall(tmp, filter='data')
    src = tmp / 'secp256k1-0.4.1'
    compiler = os.environ.get('CC', 'cc')
    wrapper = tmp / 'wrapper.c'
    wrapper.write_text(NATIVE, encoding='utf-8')
    binary = tmp / 'verifiers.so'
    flags = ['-std=c99', '-O3', '-DNDEBUG', '-fPIC', '-shared',
             '-DENABLE_MODULE_EXTRAKEYS=1', '-DENABLE_MODULE_SCHNORRSIG=1',
             '-DECMULT_WINDOW_SIZE=15', '-DECMULT_GEN_PREC_BITS=4']
    subprocess.run([compiler, *flags, '-I', str(src), '-I', str(src/'include'),
                    '-I', str(src/'src'), str(wrapper), str(src/'src/precomputed_ecmult.c'),
                    str(src/'src/precomputed_ecmult_gen.c'), '-o', str(binary)], check=True)
    lib = ct.CDLL(str(binary))
    signatures = {'start_worker': ([ct.c_size_t], ct.c_int), 'stop_worker': ([], None),
                  'make_row': ([ct.c_void_p, ct.c_char_p, ct.c_char_p], ct.c_int),
                  'individual': ([ct.c_char_p, ct.c_size_t], ct.c_int),
                  'batch': ([ct.c_char_p, ct.c_size_t, ct.c_char_p], ct.c_int)}
    for name, (args, result) in signatures.items():
        fn = getattr(lib, name)
        fn.argtypes = args
        fn.restype = result
    provenance = {'upstream_tag': TAG, 'upstream_url': ARCHIVE_URL,
                  'archive_sha256': sha(archive).hex(), 'cached_archive': bool(cached),
                  'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
                  'flags': flags, 'wrapper_sha256': sha(NATIVE.encode()).hex()}
    return lib, provenance


def signed_row(lib, secret, msg):
    buf = ct.create_string_buffer(128)
    require(lib.make_row(buf, secret, msg) == 1, 'BIP340 fixture signing failed')
    return buf.raw


def schnorr(lib, method, rows, n):
    if method == 'individual':
        return lib.individual(rows, n) == 1
    return lib.batch(rows, n, os.urandom(16 * (n-1))) == 1


def panel(lib, signer, public, rows, n):
    methods = ('individual', 'batch')
    intent = sha(b'Sitoshi/0103/bench/ordered-sweep/v1' + n.to_bytes(4, 'big') + rows)
    auth = signer.sign(intent)
    require(signer.verify(intent, auth, public), 'shared authorization failed')
    require(not signer.verify(sha(intent), auth, public), 'changed sweep accepted')
    for method in methods:
        require(schnorr(lib, method, rows, n), f'{method} rejected valid width {n}')
    # Check the Schnorr paths independently so the ML-DSA envelope cannot mask a discrepancy.
    for i in sorted({0, n//2, n-1}):
        changed = bytearray(rows)
        changed[128*i + 32] ^= 1
        for method in methods:
            require(not schnorr(lib, method, bytes(changed), n), f'{method} accepted changed row {i}')
    for field_offset in (0, 64, 96):
        changed = bytearray(rows)
        changed[field_offset:field_offset+32] = b'\xff' * 32
        for method in methods:
            require(not schnorr(lib, method, bytes(changed), n), f'{method} accepted out-of-range field')
    samples = []
    # Warm each complete path after the rejection controls have finished.
    for method in methods:
        require(schnorr(lib, method, rows, n) and signer.verify(intent, auth, public), 'warmup failed')
    for k in range(8):
        order = methods if k % 2 == 0 else methods[::-1]
        elapsed = {}
        for method in order:
            start = time.thread_time_ns()
            valid = schnorr(lib, method, rows, n) and signer.verify(intent, auth, public)
            elapsed[method] = time.thread_time_ns() - start
            require(valid and elapsed[method] > 0, 'invalid timed observation')
        samples.append({'order': list(order), 'ns': elapsed})
    deltas = [p['ns']['individual'] - p['ns']['batch'] for p in samples]
    return {'deposits': n, 'rows_sha256': sha(rows).hex(), 'intent_hex': intent.hex(),
            'pq_signature_sha256': sha(auth).hex(), 'samples': samples,
            'median_ns': {m: statistics.median(p['ns'][m] for p in samples) for m in methods},
            'median_paired_batch_saving_ns': statistics.median(deltas),
            'batch_faster_pairs': sum(delta > 0 for delta in deltas)}


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with tempfile.TemporaryDirectory() as directory:
        lib, provenance = build(Path(directory))
        require(lib.start_worker(SCRATCH_BYTES) == 1, 'native worker allocation failed')
        try:
            vector = signed_row(lib, (3).to_bytes(32, 'big'), bytes(32))
            require(vector[:32].hex() == 'f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9', 'BIP340 vector key mismatch')
            for m in ('individual', 'batch'):
                require(schnorr(lib, m, vector, 1), 'vector check failed')
            rows = []
            for i in range(max(WIDTHS)):
                index = i.to_bytes(4, 'big')
                rows.append(signed_row(lib, sha(b'0103/fixture/key/' + index),
                                       sha(b'0103/fixture/message/' + index)))
            with oqs.Signature('ML-DSA-44') as signer:
                public = signer.generate_keypair()
                panels = [panel(lib, signer, public, b''.join(rows[:n]), n) for n in WIDTHS]
        finally:
            lib.stop_worker()
    cpu_info = Path('/proc/cpuinfo').read_text()
    model = next((line.split(':', 1)[1].strip() for line in cpu_info.splitlines()
                  if line.startswith(('model name', 'Hardware')) and ':' in line), platform.machine())
    data = {'proposal': 'sit-bip-0103-distinct-schnorr-shared-mldsa', 'schema_version': 1,
            'source': provenance, 'system': platform.platform(), 'python': platform.python_version(),
            'liboqs': oqs.oqs_version(), 'cpu_model': model, 'affinity_cpu': core,
            'clock': 'thread_time_ns', 'batch_scratch_bytes': SCRATCH_BYTES,
            'shared_pq_key_sha256': sha(public).hex(), 'panels': panels,
            'timed_work': 'One native call over packed rows including parsing, plus one stock ML-DSA-44 verify. Batch also draws fresh OS randomness. Both paths use the same precomputed 32-byte sweep intent.',
            'scope': 'Valid synthetic deposits on one pinned host thread with a reusable worker. No transaction decoding, sighash construction, Core block connection or invalid-batch fallback is timed. Random coefficients are experimental verifier inputs.'}
    require(len(panels) == len(WIDTHS) and all(len(p['samples']) == 8 for p in panels), 'incomplete dataset')
    payload = (json.dumps(data, indent=2, allow_nan=False) + '\n').encode()
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=OUTPUT.parent, delete=False) as tmp:
        staged = Path(tmp.name)
    try:
        staged.write_bytes(payload)
        require(json.loads(staged.read_bytes()) == data, 'dataset round-trip failed')
        os.replace(staged, OUTPUT)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(OUTPUT.relative_to(ROOT)), 'sha256': sha(payload).hex(),
                      'panels': [{k: p[k] for k in ('deposits', 'median_ns', 'median_paired_batch_saving_ns', 'batch_faster_pairs')} for p in panels]}))


if __name__ == '__main__':
    main()
