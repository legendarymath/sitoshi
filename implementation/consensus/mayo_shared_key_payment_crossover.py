"""Measure CompactSize-framed key/signature fields and warm native verify CPU."""
import argparse
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
from pathlib import Path

ALGS = ('MAYO-1', 'MAYO-2', 'Falcon-padded-512', 'ML-DSA-44')
KEYS = 8
PAYMENTS = 32
COUNTS = (1, 2, 4, 8, 16, 32)
ROUNDS = 16
# Each algorithm occupies each position once per four rounds. Each ordered
# pair occurs once as immediate neighbors within that four-round cycle.
ORDERS = ((0, 1, 3, 2), (1, 2, 0, 3), (2, 3, 1, 0), (3, 0, 2, 1))
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/mayo_shared_key_payment_crossover.json'

NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stddef.h>
#include <time.h>

typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

int64_t panel(verify_fn verify, const OQS_SIG *scheme, const uint8_t *keys,
              size_t key_bytes, const uint8_t *messages, const uint8_t *signatures,
              size_t sig_bytes, size_t key_count, size_t stride, size_t count) {
    struct timespec start, end;
    if (!count || count > stride || clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) return -2;
    for (size_t k = 0; k < key_count; ++k) {
        const uint8_t *pk = keys + k * key_bytes;
        for (size_t i = 0; i < count; ++i) {
            size_t record = k * stride + i;
            if (verify(scheme, messages + record * 32, 32,
                       signatures + record * sig_bytes, sig_bytes, pk) != 0) return -1;
        }
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) return -2;
    return ((int64_t)end.tv_sec - start.tv_sec) * INT64_C(1000000000)
           + (end.tv_nsec - start.tv_nsec);
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def field(payload):
    size = len(payload)
    if size < 253:
        prefix = bytes([size])
    elif size <= 65535:
        prefix = b'\xfd' + size.to_bytes(2, 'little')
    elif size <= 4294967295:
        prefix = b'\xfe' + size.to_bytes(4, 'little')
    else:
        prefix = b'\xff' + size.to_bytes(8, 'little')
    return prefix + payload


def messages():
    return [hashlib.sha256(b'Sitoshi/MAYO/shared-key/v1\x00' + bytes([k, i])).digest()
            for k in range(KEYS) for i in range(PAYMENTS)]


def fixtures(oqs, alg, digests):
    keys, signatures, rows = [], [], []
    for k in range(KEYS):
        with oqs.Signature(alg) as signer:
            pk = bytes(signer.generate_keypair())
            require(pk not in keys, 'repeated public key')
            keys.append(pk)
            key_field = field(pk)
            shared = bytearray(key_field)
            repeated = bytearray()
            lengths = []
            for i in range(PAYMENTS):
                j = k * PAYMENTS + i
                sig = bytes(signer.sign(digests[j]))
                require(signer.verify(digests[j], sig, pk), 'stock verification failed')
                require(not signer.verify(digests[j ^ 1], sig, pk), 'changed digest verified')
                signatures.append(sig)
                sig_field = field(sig)
                shared.extend(sig_field)
                repeated.extend(key_field)
                repeated.extend(sig_field)
                lengths.append([len(shared), len(repeated)])
            rows.append(lengths)
    require(len({len(pk) for pk in keys}) == 1, 'variable public-key length')
    require(len({len(sig) for sig in signatures}) == 1, 'variable signature length')
    require(all(row == rows[0] for row in rows), 'wire rows differ between keys')
    packed_keys, packed_sigs = b''.join(keys), b''.join(signatures)
    corpus = hashlib.sha256()
    for part in (alg.encode(), packed_keys, b''.join(digests), packed_sigs):
        corpus.update(field(part))
    return (packed_keys, packed_sigs), {
        'pk_bytes': len(keys[0]), 'sig_bytes': len(signatures[0]),
        'field_bytes_shared_repeated': rows[0], 'public_corpus_sha256': corpus.hexdigest()}


def native_libraries(directory):
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) == 6 and Path(parts[5]).name.split('.so')[0] == 'liboqs':
            paths.add(Path(parts[5]).resolve(strict=True))
    require(len(paths) == 1, 'expected one liboqs shared object in the signing process')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    src, so = Path(directory) / 'panel.c', Path(directory) / 'panel.so'
    src.write_text(NATIVE)
    subprocess.run(['cc', '-std=c11', '-O2', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
    worker = ct.CDLL(str(so))
    worker.panel.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_size_t,
                             ct.c_char_p, ct.c_char_p, ct.c_size_t, ct.c_size_t,
                             ct.c_size_t, ct.c_size_t]
    worker.panel.restype = ct.c_int64
    return path, lib, worker


def cpu_panel(directory, data, blobs, packed_messages):
    path, lib, worker = native_libraries(directory)
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    handles = {}

    def call(alg, count, msgs):
        pk, sig = blobs[alg]
        info = data['schemes'][alg]
        return worker.panel(verify, handles[alg], pk, info['pk_bytes'], msgs, sig,
                            info['sig_bytes'], KEYS, PAYMENTS, count)

    try:
        for alg in ALGS:
            handles[alg] = lib.OQS_SIG_new(alg.encode())
            require(handles[alg], 'native context unavailable for ' + alg)
            # Swap in a different signed message at the very first record.
            changed = packed_messages[32:64] + packed_messages[32:]
            require(call(alg, 1, changed) == -1, 'native digest control failed')
            require(call(alg, PAYMENTS, packed_messages) > 0, 'full native warm-up failed')
        for r in range(ROUNDS):
            for offset in range(len(COUNTS)):
                n = COUNTS[(r + offset) % len(COUNTS)]
                order = [ALGS[i] for i in ORDERS[(r + COUNTS.index(n)) % 4]]
                times = {alg: call(alg, n, packed_messages) for alg in order}
                require(all(t > 0 for t in times.values()), 'timed verification failed')
                data['rounds'].append({'round': r, 'payments_per_key': n, 'order': order,
                                       'verify_thread_ns': times})
    finally:
        for handle in handles.values():
            if handle:
                lib.OQS_SIG_free(handle)
    data['liboqs'] = {'path': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                      'version': lib.OQS_version().decode()}


def summary(data):
    results = {}
    for candidate in ALGS[:2]:
        for baseline in ALGS[2:]:
            a = data['schemes'][candidate]['field_bytes_shared_repeated']
            b = data['schemes'][baseline]['field_bytes_shared_repeated']
            first = [next((n for n in range(1, PAYMENTS + 1) if a[n-1][col] < b[n-1][col]), None)
                     for col in (0, 1)]
            ratios = {}
            for n in COUNTS:
                pairs = [row['verify_thread_ns'] for row in data['rounds'] if row['payments_per_key'] == n]
                ratios[str(n)] = statistics.median(p[candidate] / p[baseline] for p in pairs)
            results[candidate + ' vs ' + baseline] = {'first_strictly_smaller_shared': first[0],
                'first_strictly_smaller_repeated': first[1], 'median_paired_verify_ratio': ratios}
    return results


def validate(data):
    require(data['schema'] == 1 and data['keys_per_scheme'] == KEYS and
            data['payments_per_key'] == PAYMENTS, 'fixture dimensions')
    require(set(data['schemes']) == set(ALGS), 'scheme coverage')
    require(len(bytes.fromhex(data['liboqs']['sha256'])) == 32, 'library fingerprint')
    for scheme in data['schemes'].values():
        sizes = [scheme['pk_bytes'], scheme['sig_bytes']]
        require(all(0 < v <= 65535 for v in sizes), 'unexpected field size')
        key, sig = [v + (1 if v <= 252 else 3) for v in sizes]
        expected = [[key + n * sig, n * (key + sig)] for n in range(1, PAYMENTS + 1)]
        require(scheme['field_bytes_shared_repeated'] == expected, 'wire accounting mismatch')
        require(len(bytes.fromhex(scheme['public_corpus_sha256'])) == 32, 'corpus fingerprint')
    require(len(data['rounds']) == len(COUNTS) * ROUNDS, 'round count')
    for n in COUNTS:
        rows = [r for r in data['rounds'] if r['payments_per_key'] == n]
        require(sorted(r['round'] for r in rows) == list(range(ROUNDS)), 'incomplete timing pairs')
        for row in rows:
            require(sorted(row['order']) == sorted(ALGS), 'algorithm order')
            require(set(row['verify_thread_ns']) == set(ALGS) and
                    all(isinstance(v, int) and v > 0 for v in row['verify_thread_ns'].values()), 'timer data')
        for position in range(len(ALGS)):
            for alg in ALGS:
                require(sum(r['order'][position] == alg for r in rows) == ROUNDS // 4, 'order imbalance')
    require(summary(data) == data['comparisons'], 'summary replay mismatch')


def measure():
    import oqs
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    require(field(bytes(252))[:1] == b'\xfc' and field(bytes(253))[:3] == b'\xfd\xfd\x00', 'CompactSize boundary')
    digests = messages()
    require(len(set(digests)) == KEYS * PAYMENTS, 'digest collision')
    model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                  if line.startswith('model name')), platform.machine())
    data = {'schema': 1, 'keys_per_scheme': KEYS, 'payments_per_key': PAYMENTS,
            'pinned_cpu': cpu, 'cpu_model': model, 'architecture': platform.machine(),
            'schemes': {}, 'rounds': [],
            'scope': 'One shared disclosure or one disclosure per payment, one signature per payment. Counts include each field length prefix. Scripts, key-reference instructions, witness counts, transaction framing, sighash computation and consensus charges are outside this comparison. Each timing covers eight separate same-key groups and the native verification loop. Null crossover means no strict win through 32 payments.'}
    blobs = {}
    for alg in ALGS:
        blobs[alg], data['schemes'][alg] = fixtures(oqs, alg, digests)
    with tempfile.TemporaryDirectory() as directory:
        cpu_panel(directory, data, blobs, b''.join(digests))
    data['comparisons'] = summary(data)
    validate(data)
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATA.parent, mode='w', encoding='utf-8', delete=False) as handle:
        temp = Path(handle.name)
    try:
        temp.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n', encoding='utf-8')
        validate(json.loads(temp.read_bytes()))
        os.replace(temp, DATA)
    finally:
        temp.unlink(missing_ok=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='recompute summaries from the saved dataset')
    if not parser.parse_args().check:
        measure()
    raw = DATA.read_bytes()
    saved = json.loads(raw)
    validate(saved)
    print(json.dumps({'status': 'PASS', 'dataset': DATA.relative_to(ROOT).as_posix(),
                      'sha256': hashlib.sha256(raw).hexdigest(), 'comparisons': saved['comparisons']}))
