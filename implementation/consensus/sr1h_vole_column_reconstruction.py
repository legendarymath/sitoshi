"""Benchmark one SR-1H R9 verifier component. Run with the repository venv.

The experiment starts with already-derived public test leaf seeds. Each opened
leaf expands under AES-128-CTR with a zero IV. Slot h is absent. Output row 0
is the XOR of all opened leaves. Row j+1 is the XOR over slots i for which
bit j of (i XOR h) is set. Bits are numbered from the least significant end.
The last output byte retains its low witness_bits % 8 bits when nonzero.

These definitions specify this benchmark's wire-independent workload. A full
FAEST or R9 verifier has additional protocol operations and parameters.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import statistics
import subprocess
import sys
import tempfile
import time

import oqs


NATIVE = r'''
#include <openssl/evp.h>
#include <openssl/crypto.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const unsigned char *keys;
    unsigned char *rows, *scratch, *zeros;
    EVP_CIPHER_CTX *aes;
    size_t width;
    unsigned missing;
    unsigned char tail_mask;
} Panel;

const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }

static void xor_into(unsigned char *restrict dst,
                     const unsigned char *restrict src, size_t n) {
    for (size_t i = 0; i < n; ++i) dst[i] ^= src[i];
}

/* Visit slots in challenge-relative order. The unpublished slot is logical 0. */
static int leaf(Panel *p, unsigned logical, unsigned char *dst) {
    static const unsigned char iv[16] = {0};
    if (logical == 0) {
        memset(dst, 0, p->width);
        return 1;
    }
    const unsigned char *key = p->keys + 16u * (logical ^ p->missing);
    int written = 0;
    if (!EVP_EncryptInit_ex(p->aes, NULL, NULL, key, iv) ||
        !EVP_EncryptUpdate(p->aes, dst, &written, p->zeros, (int)p->width) ||
        written != (int)p->width) return 0;
    dst[p->width - 1] &= p->tail_mask;
    return 1;
}

static int direct(Panel *p, unsigned depth) {
    for (unsigned i = 1; i < (1u << depth); ++i) {
        if (!leaf(p, i, p->scratch)) return 0;
        xor_into(p->rows, p->scratch, p->width);
        for (unsigned bit = 0; bit < depth; ++bit) {
            if ((i >> bit) & 1u)
                xor_into(p->rows + (bit + 1u) * p->width, p->scratch, p->width);
        }
    }
    return 1;
}

/* Each right subtree contributes its total once to the split bit's row.
   Scratch slot d-1 belongs to this frame and is disjoint from its children. */
static int subtree(Panel *p, unsigned base, unsigned d, unsigned char *total) {
    if (!d) return leaf(p, base, total);
    unsigned char *right = p->scratch + (d - 1u) * p->width;
    if (!subtree(p, base, d - 1u, total) ||
        !subtree(p, base + (1u << (d - 1u)), d - 1u, right)) return 0;
    xor_into(p->rows + d * p->width, right, p->width);
    xor_into(total, right, p->width);
    return 1;
}

int columns(int tree, unsigned depth, unsigned missing, unsigned bits,
            const unsigned char *keys, unsigned char *rows) {
    if ((tree != 0 && tree != 1) || depth < 1 || depth > 12 ||
        missing >= (1u << depth) || !bits || bits > 1000000u) return 0;
    size_t width = (bits + 7u) / 8u;
    Panel p = {0};
    p.keys = keys; p.rows = rows; p.width = width; p.missing = missing;
    p.tail_mask = bits % 8u ? (unsigned char)((1u << (bits % 8u)) - 1u) : 255;
    p.scratch = malloc((tree ? depth : 1u) * width);
    p.zeros = calloc(width, 1);
    p.aes = EVP_CIPHER_CTX_new();
    memset(rows, 0, (depth + 1u) * width);
    int ok = p.scratch && p.zeros && p.aes &&
             EVP_EncryptInit_ex(p.aes, EVP_aes_128_ctr(), NULL, NULL, NULL);
    if (ok) ok = tree ? subtree(&p, 0, depth, rows) : direct(&p, depth);
    EVP_CIPHER_CTX_free(p.aes);
    free(p.zeros); free(p.scratch);
    return ok;
}
'''

WITNESS_BITS = 204150
CHALLENGE_BITS = 120
TRIALS = 8


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def build(directory):
    src = directory / 'columns.c'
    lib = directory / 'columns.so'
    src.write_text(NATIVE, encoding='utf-8')
    cc = shlex.split(os.environ.get('CC', 'cc'))
    flags = ['-std=c11', '-O3', '-fPIC', '-shared']
    subprocess.run(cc + flags + [str(src), '-lcrypto', '-o', str(lib)], check=True)
    native = ct.CDLL(str(lib))
    native.columns.argtypes = [ct.c_int, ct.c_uint, ct.c_uint, ct.c_uint,
                               ct.c_char_p, ct.POINTER(ct.c_ubyte)]
    native.columns.restype = ct.c_int
    native.crypto_version.restype = ct.c_char_p
    return native, {'cc': subprocess.check_output(cc + ['--version'], text=True).splitlines()[0],
                    'flags': flags, 'libcrypto': native.crypto_version().decode(),
                    'c_source_sha256': sha(NATIVE.encode())}


def inputs(label, depth):
    material = hashlib.shake_256(b'Sitoshi/R9/column-bench/v1/' + label).digest(16 * (1 << depth) + 2)
    return material[:-2], int.from_bytes(material[-2:], 'big') % (1 << depth)


def destination(depth, bits):
    return (ct.c_ubyte * ((depth + 1) * ((bits + 7) // 8)))()


def oracle(native):
    # CLI produces the streams. Python enumerates physical slots in stock order
    # and selects each row independently, including the missing-slot correction.
    depth = 3
    keys, _ = inputs(b'oracle', depth)
    def stream(key, width):
        return subprocess.run(['openssl', 'enc', '-aes-128-ctr', '-K', key.hex(),
                               '-iv', '00' * 16, '-nosalt', '-nopad'], input=bytes(width),
                              stdout=subprocess.PIPE, check=True).stdout
    require(stream(bytes(16), 16).hex() == '66e94bd4ef8a2c3b884cfa59ca342b2e', 'AES known answer')
    cases = 0
    for bits in (1, 8, 127, 128, 129, 263):
        width = (bits + 7) // 8
        values = [int.from_bytes(stream(keys[16*i:16*(i+1)], width), 'little') & ((1 << bits) - 1)
                  for i in range(1 << depth)]
        for missing in range(1 << depth):
            expected = bytearray()
            for r in range(depth + 1):
                value = 0
                for i, v in enumerate(values):
                    if i != missing and (r == 0 or ((i ^ missing) >> (r - 1)) & 1):
                        value ^= v
                expected.extend(value.to_bytes(width, 'little'))
            for mode in (0, 1):
                out = destination(depth, bits)
                require(native.columns(mode, depth, missing, bits, keys, out) == 1, 'native oracle error')
                require(bytes(out) == expected, 'column oracle mismatch')
            cases += 1
    return cases


def profile(native, tau):
    short, extra = divmod(CHALLENGE_BITS, tau)
    depths = [short + 1] * extra + [short] * (tau - extra)
    require(sum(depths) == CHALLENGE_BITS, 'profile depth allocation')
    width = (WITNESS_BITS + 7) // 8
    expanded = sum((1 << d) - 1 for d in depths)
    samples = []
    for trial in range(-1, TRIALS):
        trees = [(d, *inputs(f'{tau}/{trial}/{i}'.encode(), d)) for i, d in enumerate(depths)]
        outputs = [[destination(d, WITNESS_BITS) for d in depths] for _ in range(2)]
        order = (0, 1) if trial % 2 == 0 else (1, 0)
        ns = [0, 0]
        for mode in order:
            start = time.thread_time_ns()
            for (d, keys, missing), out in zip(trees, outputs[mode]):
                require(native.columns(mode, d, missing, WITNESS_BITS, keys, out) == 1, 'profile EVP error')
            ns[mode] = time.thread_time_ns() - start
        digest = hashlib.sha256()
        for direct, tree in zip(*outputs):
            require(bytes(direct) == bytes(tree), 'full-profile column mismatch')
            digest.update(bytes(tree))
        if trial >= 0:
            samples.append({'trial': trial, 'first': ['direct', 'tree'][order[0]], 'direct_ns': ns[0],
                            'tree_ns': ns[1], 'tree_over_direct': ns[1] / ns[0], 'columns_sha256': digest.hexdigest()})
    return {'tau': tau, 'depths': depths, 'expanded_leaves': expanded, 'expanded_bytes': expanded * width,
            'column_output_bytes_including_totals': (tau + CHALLENGE_BITS) * width,
            'scratch_bytes_excluding_zero_buffer_output_and_evp': {'direct': width, 'tree_max': max(depths) * width},
            'samples': samples, 'median_paired_tree_over_direct': statistics.median(s['tree_over_direct'] for s in samples),
            'median_cpu_ms': {k: statistics.median(s[k + '_ns'] for s in samples) / 1e6 for k in ('direct', 'tree')}}


def stock_faest():
    panel = {}
    msg = b'Sitoshi/R9/stock-reference/v1'
    for alg in ('FAEST-128S', 'FAEST-128F'):
        with oqs.Signature(alg) as signer, oqs.Signature(alg) as verifier:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            require(verifier.verify(msg, sig, pk) and not verifier.verify(msg + b'x', sig, pk), 'FAEST fixture')
            samples = []
            for _ in range(TRIALS):
                start = time.thread_time_ns()
                valid = verifier.verify(msg, sig, pk)
                samples.append(time.thread_time_ns() - start)
                require(valid, 'FAEST verification failed')
            panel[alg] = {'public_key_bytes': len(pk), 'signature_bytes': len(sig), 'verify_thread_ns': samples,
                          'median_verify_ms': statistics.median(samples) / 1e6, 'distinct_signatures': 1}
    return panel


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    path = parser.parse_args().output
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    with tempfile.TemporaryDirectory() as tmp:
        native, build_info = build(Path(tmp))
        cases = oracle(native)
        profiles = [profile(native, tau) for tau in (11, 13, 16)]
    cpu_info = Path('/proc/cpuinfo').read_text().splitlines()
    report = {'schema': 1, 'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'source_sha256': sha(Path(__file__).read_bytes()), 'platform': platform.platform(), 'cpu': cpu,
              'cpu_model': next((s.partition(':')[2].strip() for s in cpu_info if s.startswith('model name')), 'unknown'),
              'python': sys.version.split()[0], 'liboqs': oqs.oqs_version(), 'build': build_info,
              'witness_bits': WITNESS_BITS, 'challenge_bits': CHALLENGE_BITS, 'small_oracle_cases': cases,
              'profiles': profiles, 'stock_faest': stock_faest(),
              'scope': 'Synthetic component workload with prederived leaf seeds. Timings include FFI calls, EVP setup, scratch allocation, expansion and column reduction. Input generation, Python output allocation and comparison are outside the timer. Stock FAEST timings cover complete warm verification on a separate message. R9 proof serialization, GGM reconstruction, consistency checks, payment binding and block validation remain unmeasured.'}
    encoded = json.dumps(report, indent=2, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=path.name + '.', delete=False) as f:
        staging = Path(f.name)
    try:
        staging.write_text(encoded, encoding='utf-8')
        require(json.loads(staging.read_text(encoding='utf-8')) == report, 'dataset round trip')
        os.replace(staging, path)
    finally:
        staging.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(path), 'sha256': sha(path.read_bytes()),
                      'profiles': [{k: p[k] for k in ('tau', 'expanded_bytes', 'median_cpu_ms', 'median_paired_tree_over_direct')} for p in profiles],
                      'stock_verify_ms': {k: v['median_verify_ms'] for k, v in report['stock_faest'].items()}}))


if __name__ == '__main__':
    main()
