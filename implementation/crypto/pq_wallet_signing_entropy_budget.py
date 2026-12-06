'''Measure wallet signing demand at the Linux liboqs randombytes boundary.'''
import collections
import ctypes
import hashlib
import json
import multiprocessing
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

import oqs


# The installed callback has no error return. An exhausted test worker exits
# before returning bytes to liboqs. Its parent never receives a signature.
METER_C = r'''
#define _DEFAULT_SOURCE
#include <errno.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <unistd.h>

static unsigned char *pool;
static size_t capacity, used, calls, requested, largest;
static int bounded;

static void os_random(unsigned char *out, size_t n) {
    while (n) {
        ssize_t r = getrandom(out, n, 0);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) _exit(87);
        out += (size_t)r;
        n -= (size_t)r;
    }
}

void direct_mode(void) {
    if (pool) {
        explicit_bzero(pool, capacity);
        free(pool);
    }
    pool = NULL;
    capacity = used = calls = requested = largest = 0;
    bounded = 0;
}

void budget_mode(size_t n) {
    direct_mode();
    if (n) {
        pool = malloc(n);
        if (!pool) _exit(88);
        os_random(pool, n);
    }
    capacity = n;
    bounded = 1;
}

void supply(unsigned char *out, size_t n) {
    ++calls;
    requested += n;
    if (n > largest) largest = n;
    if (!bounded) {
        os_random(out, n);
        return;
    }
    if (n > capacity - used) _exit(86);
    if (n) memcpy(out, pool + used, n);
    used += n;
}

size_t call_count(void) { return calls; }
size_t byte_count(void) { return requested; }
size_t largest_call(void) { return largest; }
'''


def bind_meter(directory):
    source = directory / 'entropy.c'
    library = directory / 'entropy.so'
    source.write_text(METER_C)
    subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        columns = line.split(None, 5)
        if len(columns) == 6 and columns[5].startswith('/'):
            path = Path(columns[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    if len(paths) != 1:
        raise RuntimeError(f'Expected one mapped liboqs image, found {paths}')
    path = paths.pop()
    native = ctypes.CDLL(str(path))
    meter = ctypes.CDLL(str(library))
    meter.direct_mode.argtypes = []
    meter.direct_mode.restype = None
    meter.budget_mode.argtypes = [ctypes.c_size_t]
    meter.budget_mode.restype = None
    for name in ('call_count', 'byte_count', 'largest_call'):
        function = getattr(meter, name)
        function.argtypes = []
        function.restype = ctypes.c_size_t
    native.OQS_randombytes_custom_algorithm.argtypes = [ctypes.c_void_p]
    native.OQS_randombytes_custom_algorithm.restype = None
    native.OQS_randombytes.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
    native.OQS_randombytes.restype = None
    native.OQS_randombytes_custom_algorithm(ctypes.cast(meter.supply, ctypes.c_void_p))
    return native, meter, path


def counts(meter):
    return (meter.call_count(), meter.byte_count(), meter.largest_call())


def isolated(operation):
    # This single-threaded Linux driver gives each bounded trial its own
    # address space. Each worker obtains fresh OS bytes after the fork.
    context = multiprocessing.get_context('fork')
    reader, writer = context.Pipe(duplex=False)

    def run():
        reader.close()
        writer.send(operation())
        writer.close()

    worker = context.Process(target=run)
    worker.start()
    writer.close()
    try:
        try:
            result = reader.recv()
        except EOFError:
            result = None
    finally:
        reader.close()
        worker.join()
    if worker.exitcode == 86 and result is None:
        return {'outcome': 'budget_exhausted'}
    if worker.exitcode != 0 or result is None:
        raise RuntimeError(f'Unexpected entropy worker exit {worker.exitcode}')
    return result


def calibration(native, meter):
    def probe(budget):
        meter.budget_mode(budget)
        buf = (ctypes.c_ubyte * 19)()
        native.OQS_randombytes(buf, 7)
        native.OQS_randombytes(buf, 19)
        return {'outcome': 'completed', 'counts': counts(meter)}

    assert isolated(lambda: probe(26)) == {'outcome': 'completed', 'counts': (2, 26, 19)}
    assert isolated(lambda: probe(25)) == {'outcome': 'budget_exhausted'}


def trial(meter, signer, pubkey, digest, budget):
    start = time.perf_counter_ns()
    if budget is None:
        meter.direct_mode()
    else:
        meter.budget_mode(budget)
    ready = time.perf_counter_ns()
    signature = signer.sign(digest)
    finished = time.perf_counter_ns()
    sign_counts = counts(meter)
    if budget is not None:
        assert sign_counts[1] <= budget
    meter.direct_mode()
    assert signer.verify(digest, signature, pubkey)
    changed = bytes([digest[0] ^ 1]) + digest[1:]
    assert not signer.verify(changed, signature, pubkey)
    return {'outcome': 'completed', 'sign_counts': sign_counts,
            'signature_bytes': len(signature), 'setup_ns': ready - start,
            'sign_ns': finished - ready}


def distribution(rows):
    histogram = collections.Counter(rows)
    return [{'calls': c, 'bytes': b, 'largest_request_bytes': m, 'observations': n}
            for (c, b, m), n in sorted(histogram.items())]


def summarize(rows):
    complete = [r for r in rows if r['outcome'] == 'completed']
    return {'completed': len(complete), 'exhausted': len(rows) - len(complete),
            'sign_requests': distribution(r['sign_counts'] for r in complete),
            'signature_lengths': sorted({r['signature_bytes'] for r in complete}),
            'median_completed_setup_ns': statistics.median(r['setup_ns'] for r in complete) if complete else None,
            'median_completed_sign_ns': statistics.median(r['sign_ns'] for r in complete) if complete else None}


def profile(name, meter):
    keygen, training, pub_lengths = [], [], set()
    holdout = collections.defaultdict(list)
    budget = None
    for key_index in range(4):
        with oqs.Signature(name) as signer:
            meter.direct_mode()
            pubkey = signer.generate_keypair()
            keygen.append(counts(meter))
            pub_lengths.add(len(pubkey))
            for payment in range(4):
                digest = hashlib.sha256(f'Sitoshi/entropy/v1/{name}/{key_index}/{payment}'.encode()).digest()
                if key_index < 2:
                    training.append(trial(meter, signer, pubkey, digest, None))
                    continue
                modes = [('direct', None), ('observed_max', budget)]
                if budget > 0:
                    modes.append(('one_byte_less', budget - 1))
                offset = (4 * key_index + payment) % len(modes)
                for label, limit in modes[offset:] + modes[:offset]:
                    row = isolated(lambda: trial(meter, signer, pubkey, digest, limit))
                    holdout[label].append(row)
        if key_index == 1:
            budget = max(r['sign_counts'][1] for r in training)
    assert len(training) == 8 and len(holdout['direct']) == 8
    assert all(r['outcome'] == 'completed' for r in holdout['direct'])
    assert all(len(rows) == 8 for rows in holdout.values())
    return {'scheme': name, 'public_key_lengths': sorted(pub_lengths),
            'keygen_requests': distribution(keygen), 'calibration': summarize(training),
            'observed_budget_bytes': budget,
            'holdout': {label: summarize(rows) for label, rows in holdout.items()}}


def main():
    enabled = oqs.get_enabled_sig_mechanisms()
    names = {s.upper().replace('-', '_'): s for s in enabled}
    slh = next((names[k] for k in ('SLH_DSA_PURE_SHA2_128S', 'SLH_DSA_SHA2_128S') if k in names), None)
    if slh is None:
        raise RuntimeError('Stock SHA2-128s SLH-DSA mechanism missing')
    schemes = [names['FALCON_PADDED_512'], names['ML_DSA_44'], slh, names['MAYO_2']]
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        native, meter, image = bind_meter(Path(tmp))
        calibration(native, meter)
        reports = [profile(s, meter) for s in schemes]
        print(json.dumps({'status': 'PASS', 'machine': platform.machine(), 'pinned_cpu': cpu,
                          'liboqs_sha256': hashlib.sha256(image.read_bytes()).hexdigest(),
                          'controls': '7+19 byte requests complete at 26 and exhaust at 25',
                          'rows': reports, 'scope': 'Counts cover calls through the installed liboqs randombytes callback. Each successful bounded signature uses a fresh reservoir. Exhaustion exits only the isolated harness worker. Timings are Linux wall times around Python bindings for precomputed 32-byte digests. The sampled maximum is an empirical test budget. Physical entropy collection, firmware failure handling, other RNG entry points, leakage and Bitcoin sighash generation require separate measurements.'}, sort_keys=True))


if __name__ == '__main__':
    main()
