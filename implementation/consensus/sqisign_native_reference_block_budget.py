"""Measure valid SQIsign verification against two W3.3 reference workloads.

Run on Linux with the council liboqs build, its Python bindings and a C compiler.
Each observation is native thread CPU for public-key signature verification.
Block parsing, sighash generation, relay, fees and key generation are outside it.
"""
import argparse
import bisect
import ctypes as C
import hashlib
import itertools
import json
import os
import platform
import random
import shutil
import statistics
import subprocess
import tempfile
from contextlib import ExitStack
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sqisign_native_reference_block_budget.json'
COUNTS = {'Falcon-padded-512': 2306, 'ML-DSA-44': 1024, 'SQIsign-p324-3': 64}
FALCON, MLDSA, SQI = COUNTS
ROUNDS = 12
SEED = 196300

# The OQS_SIG_verify ABI takes an opaque algorithm handle, a message, a
# signature and a public key. Python resolves the symbol from its loaded DSO.
NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stddef.h>
#include <time.h>
typedef int (*verify_fn)(const void *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
static int stamp(uint64_t *value) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) return -1;
    *value = (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
    return 0;
}
/* A positive return identifies the first failed verification (one-based). */
int timed_panel(verify_fn verify, const void *algorithm, const uint8_t *keys,
                size_t key_bytes, const uint8_t *messages, const uint8_t *sigs,
                size_t stride, const size_t *sig_lengths, const uint32_t *order,
                size_t count, uint64_t *elapsed) {
    uint64_t start, now;
    if (stamp(&start)) return -1;
    for (size_t i = 0; i < count; ++i) {
        size_t j = order[i];
        if (verify(algorithm, messages + 32*j, 32, sigs + stride*j,
                   sig_lengths[j], keys + key_bytes*j)) return (int)(i + 1);
        if (stamp(&now)) return -1;
        elapsed[i] = now - start;
    }
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) == 6 and Path(parts[5]).name.startswith('liboqs.so'):
            paths.add(Path(parts[5]).resolve(strict=True))
    require(len(paths) == 1, f'Expected one loaded liboqs DSO, found {paths}')
    path = paths.pop()
    lib = C.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [C.c_char_p]
    lib.OQS_SIG_new.restype = C.c_void_p
    lib.OQS_SIG_free.argtypes = [C.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = C.c_char_p
    return lib, path


def build_loop(directory):
    cc = shutil.which('cc') or shutil.which('gcc')
    require(cc, 'C compiler missing')
    source = Path(directory) / 'panel.c'
    target = source.with_suffix('.so')
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run([cc, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(target)], check=True)
    loop = C.CDLL(str(target)).timed_panel
    loop.argtypes = [C.c_void_p, C.c_void_p, C.c_char_p, C.c_size_t, C.c_char_p, C.c_char_p, C.c_size_t, C.POINTER(C.c_size_t), C.POINTER(C.c_uint32), C.c_size_t, C.POINTER(C.c_uint64)]
    loop.restype = C.c_int
    compiler = subprocess.check_output([cc, '--version'], text=True).splitlines()[0]
    return loop, compiler


class Fixtures:
    def __init__(self, oqs, name, count):
        keys, messages, signatures = [], [], []
        digest = hashlib.sha256()
        for index in range(count):
            message = hashlib.sha256(b'Sitoshi/SQI-reference-block/v1\0' + name.encode('ascii') + index.to_bytes(4, 'big')).digest()
            with oqs.Signature(name) as signer:
                key = signer.generate_keypair()
                signature = signer.sign(message)
            keys.append(key)
            messages.append(message)
            signatures.append(signature)
            for field in (key, message, signature):
                digest.update(len(field).to_bytes(4, 'big'))
                digest.update(field)
        require(len(set(keys)) == count and len(set(messages)) == count, f'Duplicate fixture in {name}')
        self.key_bytes = len(keys[0])
        require(self.key_bytes > 0 and all(len(key) == self.key_bytes for key in keys), f'Key width changed for {name}')
        sizes = list(map(len, signatures))
        require(min(sizes) > 0, f'Empty signature for {name}')
        if name == FALCON:
            require(set(sizes) == {666}, 'Falcon fixture outside SIT-BIP-0002 padded field')
        if name == MLDSA:
            require(set(sizes) == {2420}, 'Unexpected ML-DSA-44 signature width')
        self.stride = max(sizes)
        self.keys = b''.join(keys)
        self.messages = b''.join(messages)
        self.signatures = b''.join(sig.ljust(self.stride, b'\0') for sig in signatures)
        self.lengths = (C.c_size_t * count)(*sizes)
        self.metadata = {'count': count, 'key_bytes': self.key_bytes, 'min_signature_bytes': min(sizes), 'max_signature_bytes': max(sizes), 'ordered_public_fixture_sha256': digest.hexdigest()}

    def run(self, loop, verify, handle, order, negative_control=False):
        indices = (C.c_uint32 * len(order))(*order)
        elapsed = (C.c_uint64 * len(order))()
        messages = self.messages
        if negative_control:
            require(order == [0], 'Negative control must use fixture zero')
            messages = bytes([messages[0] ^ 1]) + messages[1:]
        rc = loop(verify, handle, self.keys, self.key_bytes, messages, self.signatures, self.stride, self.lengths, indices, len(order), elapsed)
        if negative_control:
            require(rc == 1, f'Changed message returned {rc}')
            return []
        require(rc == 0, f'Native panel stopped at {rc}')
        return list(elapsed)


def boundary(prefix, reference_ns):
    # Integer arithmetic includes equality. A full passing panel is censored.
    budget = 6 * reference_ns // 5
    fit = bisect.bisect_right(prefix, budget)
    return {'budget_ns': budget, 'passing_count': fit, 'passing_cpu_ns': prefix[fit-1] if fit else 0, 'next_count': fit + 1 if fit < len(prefix) else None, 'next_cpu_ns': prefix[fit] if fit < len(prefix) else None}


def validate(data):
    require(data['schema'] == 1 and data['counts'] == COUNTS, 'Unexpected workload')
    require(data['order_seed'] == SEED, 'Unexpected fixture order seed')
    require(len(data['rounds']) == ROUNDS, 'Incomplete timing panel')
    for name, count in COUNTS.items():
        meta = data['fixtures'][name]
        require(meta['count'] == count and meta['key_bytes'] > 0 and 0 < meta['min_signature_bytes'] <= meta['max_signature_bytes'], 'Invalid fixture metadata')
        require(len(bytes.fromhex(meta['ordered_public_fixture_sha256'])) == 32, 'Missing fixture digest')
    orders = list(itertools.permutations(COUNTS))
    fits = {name: [] for name in (FALCON, MLDSA)}
    censored = {name: 0 for name in fits}
    for index, row in enumerate(data['rounds']):
        require(row['round'] == index and tuple(row['order']) == orders[index % len(orders)], 'Unbalanced round order')
        prefix = row['sqisign_prefix_cpu_ns']
        require(len(prefix) == COUNTS[SQI] and all(type(ns) is int and ns > 0 for ns in prefix), 'Invalid prefix CPU time')
        require(all(a < b for a, b in zip(prefix, prefix[1:])), 'Prefix clock failed to advance')
        for name in fits:
            ref = row['reference_cpu_ns'][name]
            require(type(ref) is int and ref > 0, 'Invalid reference CPU time')
            cut = boundary(prefix, ref)
            require(cut == row['boundaries'][name], 'Archived boundary differs from raw clocks')
            require(5 * cut['passing_cpu_ns'] <= 6 * ref, 'Passing prefix exceeds budget')
            if cut['next_cpu_ns'] is None:
                censored[name] += 1
            else:
                require(5 * cut['next_cpu_ns'] > 6 * ref, 'First over-budget prefix still fits')
            fits[name].append(cut['passing_count'])
    return {name: {'min_passing_count': min(values), 'max_passing_count': max(values), 'right_censored_rounds': censored[name], 'median_reference_cpu_ms': statistics.median(row['reference_cpu_ns'][name] for row in data['rounds']) / 1e6} for name, values in fits.items()}


def measure():
    import oqs
    available = os.sched_getaffinity(0)
    cpu = min(available)
    os.sched_setaffinity(0, {cpu})
    try:
        require(os.sched_getaffinity(0) == {cpu}, 'Affinity was not applied')
        require(set(COUNTS) <= set(oqs.get_enabled_sig_mechanisms()), 'Required liboqs mechanism missing')
        lib, path = loaded_oqs()
        fixtures = {name: Fixtures(oqs, name, count) for name, count in COUNTS.items()}
        rows = []
        with tempfile.TemporaryDirectory() as tmp, ExitStack() as cleanup:
            loop, compiler = build_loop(tmp)
            verify = C.cast(lib.OQS_SIG_verify, C.c_void_p)
            handles = {}
            for name, batch in fixtures.items():
                handle = lib.OQS_SIG_new(name.encode('ascii'))
                require(handle, f'Could not open native {name}')
                cleanup.callback(lib.OQS_SIG_free, handle)
                handles[name] = handle
                batch.run(loop, verify, handle, [0], negative_control=True)
                batch.run(loop, verify, handle, list(range(COUNTS[name])))
            orders = list(itertools.permutations(COUNTS))
            for index in range(ROUNDS):
                order = orders[index % len(orders)]
                clocks = {}
                for name in order:
                    indices = list(range(COUNTS[name]))
                    random.Random(f'{SEED}/{index}/{name}').shuffle(indices)
                    clocks[name] = fixtures[name].run(loop, verify, handles[name], indices)
                refs = {name: clocks[name][-1] for name in (FALCON, MLDSA)}
                prefix = clocks[SQI]
                rows.append({'round': index, 'order': list(order), 'reference_cpu_ns': refs, 'sqisign_prefix_cpu_ns': prefix, 'boundaries': {name: boundary(prefix, ns) for name, ns in refs.items()}})
        return {'schema': 1, 'counts': COUNTS, 'order_seed': SEED, 'scope': 'Valid public-key checks on warmed fixture corpora. Each group uses distinct fresh public keys and 32-byte benchmark messages. One native thread-clock read follows each successful check in all three groups. The two reference budgets are empirical host observations. A null next_count denotes right censoring.', 'host': {'machine': platform.machine(), 'cpu': cpu, 'kernel': platform.release(), 'python': platform.python_version(), 'compiler': compiler, 'liboqs': lib.OQS_version().decode(), 'liboqs_dso_sha256': sha(path.read_bytes())}, 'fixtures': {name: batch.metadata for name, batch in fixtures.items()}, 'rounds': rows}
    finally:
        os.sched_setaffinity(0, available)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['measure', 'replay'])
    mode = parser.parse_args().mode
    for reference, want in [(4, 0), (5, 1), (10, 2), (15, 3)]:
        require(boundary([6, 12, 18], reference)['passing_count'] == want, 'Boundary equality or censoring failed')
    if mode == 'measure':
        data = measure()
        summary = validate(data)
        data['summary'] = summary
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as f:
            pending = Path(f.name)
            try:
                json.dump(data, f, indent=2, allow_nan=False)
                f.write('\n')
            except BaseException:
                pending.unlink(missing_ok=True)
                raise
        try:
            require(validate(json.loads(pending.read_bytes())) == summary, 'Serialized replay failed')
            os.replace(pending, DATA)
        finally:
            pending.unlink(missing_ok=True)
    raw = DATA.read_bytes()
    data = json.loads(raw)
    result = validate(data)
    require(result == data['summary'], 'Summary differs from timing rows')
    print(json.dumps({'status': 'PASS', 'mode': mode, 'dataset': str(DATA.relative_to(ROOT)), 'dataset_sha256': sha(raw), 'by_reference': result}, sort_keys=True))


if __name__ == '__main__':
    main()
