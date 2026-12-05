"""Measure ML-DSA-44 verification with shared, copied and independent public keys."""

import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile

import oqs


ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks' / 'r7_mldsa_key_layout.json'
ALGORITHM = 'ML-DSA-44'
COUNT = 2048
SEED = 70441
NAMES = ('shared_buffer', 'copied_key', 'independent_keys')

# Python supplies the address of the public OQS_SIG_verify function from the
# same loaded liboqs used to sign. All per-signature calls occur inside C.
NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <stddef.h>
#include <stdint.h>
#include <time.h>

typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

int64_t verify_pass(verify_fn verify, const OQS_SIG *algorithm,
                    const uint8_t *messages, const uint8_t *signatures,
                    const uint8_t *keys, size_t signature_width,
                    size_t key_stride, const uint32_t *order, size_t count)
{
    struct timespec start, finish;
    if (clock_gettime(CLOCK_MONOTONIC, &start) != 0) return -2;
    for (size_t position = 0; position < count; ++position) {
        const size_t i = order[position];
        if (verify(algorithm, messages + 32 * i, 32,
                   signatures + signature_width * i, signature_width,
                   keys + key_stride * i) != 0) return -1;
    }
    if (clock_gettime(CLOCK_MONOTONIC, &finish) != 0) return -2;
    return (int64_t)(finish.tv_sec - start.tv_sec) * INT64_C(1000000000)
           + (finish.tv_nsec - start.tv_nsec);
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def load_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) == 6 and Path(parts[5]).name.split('.so')[0] == 'liboqs':
            paths.add(Path(parts[5]).resolve())
    require(len(paths) == 1, f'Expected one mapped liboqs, found {paths}')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    return lib, path


def build_corpus():
    messages = [hashlib.sha256(b'Sitoshi R7 key layout' + i.to_bytes(4, 'big')).digest() for i in range(COUNT)]
    require(len(set(messages)) == COUNT, 'Duplicate digest')
    with oqs.Signature(ALGORITHM) as signer:
        shared = bytes(signer.generate_keypair())
        shared_sigs = [bytes(signer.sign(message)) for message in messages]
    keys, independent_sigs = [], []
    for message in messages:
        with oqs.Signature(ALGORITHM) as signer:
            keys.append(bytes(signer.generate_keypair()))
            independent_sigs.append(bytes(signer.sign(message)))
    require(len(set(keys + [shared])) == COUNT + 1, 'Duplicate generated public key')
    require(all(len(key) == 1312 for key in keys + [shared]), 'Unexpected ML-DSA-44 key width')
    require(all(len(sig) == 2420 for sig in shared_sigs + independent_sigs), 'Unexpected ML-DSA-44 signature width')
    packed_sigs = b''.join(shared_sigs)
    layouts = {
        'shared_buffer': (packed_sigs, shared, 0),
        'copied_key': (packed_sigs, shared * COUNT, len(shared)),
        'independent_keys': (b''.join(independent_sigs), b''.join(keys), len(shared)),
    }
    return b''.join(messages), layouts


def build_runner(directory):
    source = directory / 'verify_pass.c'
    binary = directory / 'verify_pass.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', '-std=c11', '-O2', '-fPIC', '-shared', str(source), '-o', str(binary)], check=True)
    runner = ct.CDLL(str(binary)).verify_pass
    runner.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_char_p, ct.c_char_p,
                       ct.c_size_t, ct.c_size_t, ct.POINTER(ct.c_uint32), ct.c_size_t]
    runner.restype = ct.c_int64
    return runner


def measure(runner, lib, algorithm, messages, layouts):
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    def run(name, digests, order):
        signatures, keys, stride = layouts[name]
        return runner(verify, algorithm, digests, signatures, keys, 2420, stride, order, len(order))

    identity = (ct.c_uint32 * COUNT)(*range(COUNT))
    first_only = (ct.c_uint32 * 1)(0)
    unrelated = hashlib.sha256(b'unrelated approval').digest()
    require(unrelated != messages[:32], 'Digest control collision')
    for name in NAMES:
        require(run(name, unrelated, first_only) == -1, f'{name} accepted unrelated digest or clock failed')
        require(run(name, messages, identity) > 0, f'{name} failed full-corpus warm-up')

    rounds = []
    orders = list(itertools.permutations(NAMES))
    random.Random(SEED).shuffle(orders)
    for number, layout_order in enumerate(orders):
        seed = SEED + number + 1
        indices = list(range(COUNT))
        random.Random(seed).shuffle(indices)
        order = (ct.c_uint32 * COUNT)(*indices)
        elapsed = {}
        for name in layout_order:
            elapsed[name] = run(name, messages, order)
            require(elapsed[name] > 0, f'{name} failed timed verification')
        rounds.append({'index_shuffle_seed': seed, 'layout_order': layout_order, 'elapsed_ns': elapsed})
    return rounds


def write_receipt(result):
    RECEIPT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=RECEIPT.parent, delete=False) as handle:
        temp_path = Path(handle.name)
        try:
            json.dump(result, handle, indent=2, sort_keys=True, allow_nan=False)
            handle.write('\n')
        except BaseException:
            temp_path.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp_path, RECEIPT)
    finally:
        temp_path.unlink(missing_ok=True)


def main():
    messages, layouts = build_corpus()
    lib, library_path = load_oqs()
    algorithm = lib.OQS_SIG_new(ALGORITHM.encode('ascii'))
    require(algorithm, 'Native ML-DSA-44 verifier unavailable')
    try:
        with tempfile.TemporaryDirectory(prefix='sitoshi-r7-layout-') as work:
            runner = build_runner(Path(work))
            affinity = os.sched_getaffinity(0)
            cpu = min(affinity)
            os.sched_setaffinity(0, {cpu})
            try:
                rounds = measure(runner, lib, algorithm, messages, layouts)
            finally:
                os.sched_setaffinity(0, affinity)
    finally:
        lib.OQS_SIG_free(algorithm)

    per_check = {name: statistics.median(row['elapsed_ns'][name] / COUNT for row in rounds) for name in NAMES}
    ratios = {name: statistics.median(row['elapsed_ns'][name] / row['elapsed_ns']['shared_buffer'] for row in rounds)
              for name in NAMES[1:]}
    cpu_model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                      if line.startswith('model name')), platform.machine())
    result = {
        'algorithm': ALGORITHM, 'checks_per_pass': COUNT, 'digest_bytes': 32,
        'source_sha256': sha256(Path(__file__).read_bytes()), 'digest_corpus_sha256': sha256(messages),
        'layouts': {name: {'public_key_buffer_bytes': len(keys), 'key_stride_bytes': stride,
                           'public_key_buffer_sha256': sha256(keys), 'signatures_sha256': sha256(signatures)}
                    for name, (signatures, keys, stride) in layouts.items()},
        'host': {'platform': platform.platform(), 'cpu': cpu_model, 'pinned_logical_cpu': cpu,
                 'liboqs': lib.OQS_version().decode(), 'liboqs_binary_sha256': sha256(library_path.read_bytes())},
        'controls': {'unrelated_digest_rejected_by': list(NAMES), 'full_corpus_warmup_passed': list(NAMES)},
        'rounds': rounds, 'median_ns_per_check': per_check, 'median_paired_ratio_to_shared_buffer': ratios,
        'scope': 'Single-thread native liboqs verification over resident buffers. Only the shared and copied layouts hold signatures and key material identical. The independent layout changes both. Timing excludes witness parsing, key copying, signing and Bitcoin Core validation. Public-key buffer bytes describe the supplied arrays, not process memory usage.',
    }
    write_receipt(result)
    print(json.dumps({'median_ns_per_check': per_check, 'median_paired_ratio_to_shared_buffer': ratios}))
    print('PASS', RECEIPT.relative_to(ROOT))


if __name__ == '__main__':
    main()
