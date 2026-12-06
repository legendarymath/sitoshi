"""Compare W1 verification loops on one Linux CPU using the installed liboqs."""
import ctypes as ct
import hashlib
import json
import multiprocessing as mp
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import oqs


# W1 counts and the historical legacy reference from Turn 1812.
COUNTS = {'ML-DSA-44': 1024, 'Falcon-padded-512': 2306, 'SLH-DSA-SHA2-128s': 496}
LEGACY_NS = 209_770_000
TRIALS = 8
# Accept spelling variants of pure SHA2-128s. Prehash variants and historical
# SPHINCS+ mechanisms have different message processing and stay separate.
NAMES = {
    'ML-DSA-44': ('mldsa44',),
    'Falcon-padded-512': ('falconpadded512', 'falcon512padded'),
    'SLH-DSA-SHA2-128s': ('slhdsapuresha2128s', 'slhdsasha2128s', 'slhdsasha2128spure'),
}
NATIVE = r'''
#include <oqs/oqs.h>
#include <stddef.h>
#include <stdint.h>

size_t count_valid(const OQS_SIG *alg, size_t count, const uint8_t *messages,
                   const uint8_t *signatures, size_t sig_bytes,
                   const uint8_t *keys, size_t key_bytes) {
    size_t valid = 0;
    for (size_t i = 0; i < count; ++i) {
        OQS_STATUS result = OQS_SIG_verify(alg, messages + 32*i, 32,
                                           signatures + sig_bytes*i, sig_bytes,
                                           keys + key_bytes*i);
        valid += (result == OQS_SUCCESS);
    }
    return valid;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def resolve():
    enabled = sorted(oqs.get_enabled_sig_mechanisms())
    chosen = {}
    for label, aliases in NAMES.items():
        matches = [name for name in enabled if re.sub('[^a-z0-9]', '', name.lower()) in aliases]
        if len(matches) != 1:
            related = [s for s in enabled if any(k in s.lower() for k in ('slh', '128s', 'falcon', 'ml-dsa'))]
            raise RuntimeError(f'{label}: expected one exact variant, got {matches}. Related enabled IDs: {related}')
        chosen[label] = matches[0]
    return chosen


def mapped_oqs():
    paths = set()
    for row in Path('/proc/self/maps').read_text().splitlines():
        parts = row.split(None, 5)
        if len(parts) == 6 and re.fullmatch(r'liboqs\.so(?:\.[\w.-]+)?', Path(parts[5]).name):
            paths.add(Path(parts[5]).resolve(strict=True))
    require(len(paths) == 1, f'Expected one mapped liboqs binary, found {paths}')
    return paths.pop()


def build_native(directory, library):
    source = directory / 'w1.c'
    module = directory / 'w1.so'
    source.write_text(NATIVE)
    flags = []
    if shutil.which('pkg-config'):
        probe = subprocess.run(['pkg-config', '--cflags', 'liboqs'], capture_output=True, text=True)
        if probe.returncode == 0:
            flags = shlex.split(probe.stdout)
    roots = [library.parent.parent, library.parent.parent.parent, Path(sys.prefix), Path('/usr/local')]
    if os.environ.get('OQS_INSTALL_PATH'):
        roots.insert(0, Path(os.environ['OQS_INSTALL_PATH']))
    for root in roots:
        if (root / 'include/oqs/oqs.h').is_file():
            flags.insert(0, '-I' + str(root / 'include'))
            break
    subprocess.run(['cc', '-O2', '-std=c11', '-shared', '-fPIC', *flags, str(source), str(library), '-o', str(module)], check=True)
    native = ct.CDLL(str(module))
    loaded = ct.CDLL(str(library))
    require(ct.cast(native.OQS_SIG_verify, ct.c_void_p).value == ct.cast(loaded.OQS_SIG_verify, ct.c_void_p).value,
            'Native loop linked a different verifier')
    native.OQS_SIG_new.argtypes = [ct.c_char_p]
    native.OQS_SIG_new.restype = ct.c_void_p
    native.OQS_SIG_free.argtypes = [ct.c_void_p]
    native.OQS_SIG_free.restype = None
    native.OQS_version.argtypes = []
    native.OQS_version.restype = ct.c_char_p
    native.count_valid.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_char_p, ct.c_char_p, ct.c_size_t, ct.c_char_p, ct.c_size_t]
    native.count_valid.restype = ct.c_size_t
    return native


def make_fixture(job):
    label, mechanism, index = job
    message = hashlib.sha256(b'Sitoshi/W1/native-block/v1\x00' + label.encode() + index.to_bytes(4, 'big')).digest()
    with oqs.Signature(mechanism) as signer:
        key = signer.generate_keypair()
        signature = signer.sign(message)
    return label, message, signature, key


def collect_fixtures(chosen, workers):
    panels = {label: [] for label in COUNTS}
    jobs = ((label, chosen[label], i) for label in reversed(COUNTS) for i in range(COUNTS[label]))
    # Spawn before pinning the timing thread. Workers exit before measurements.
    with mp.get_context('spawn').Pool(workers) as pool:
        for label, message, signature, key in pool.imap(make_fixture, jobs, chunksize=8):
            panels[label].append((message, signature, key))
    return panels


def timed(run, expected):
    start = time.thread_time_ns()
    accepted = run()
    elapsed = time.thread_time_ns() - start
    require(accepted == expected, f'Accepted {accepted} of {expected} valid signatures')
    return elapsed


def measure(native, mechanism, rows):
    count = len(rows)
    messages, signatures, keys = zip(*rows)
    require(len(set(keys)) == count and len(set(messages)) == count, 'Fixture collision')
    sig_bytes, key_bytes = len(signatures[0]), len(keys[0])
    require(all(len(s) == sig_bytes for s in signatures), 'Variable signature width in fixed-width panel')
    require(all(len(k) == key_bytes for k in keys), 'Variable public key width')
    packed_messages = b''.join(messages)
    packed_signatures = b''.join(signatures)
    packed_keys = b''.join(keys)
    require(len(packed_messages) == 32 * count, 'Unexpected digest width')
    alg = native.OQS_SIG_new(mechanism.encode())
    require(alg, f'OQS_SIG_new failed for {mechanism}')
    try:
        with oqs.Signature(mechanism) as verifier:
            def python_loop():
                return sum(verifier.verify(m, s, k) for m, s, k in rows)

            def native_loop(data=packed_messages):
                return native.count_valid(alg, count, data, packed_signatures, sig_bytes, packed_keys, key_bytes)

            changed = bytearray(packed_messages)
            for i in (0, count // 2, count - 1):
                changed[32*i] ^= 1
                require(not verifier.verify(bytes(changed[32*i:32*i+32]), signatures[i], keys[i]), 'Changed digest accepted in Python')
            require(native_loop(bytes(changed)) == count - 3, 'Native changed-digest check failed')
            require(python_loop() == count and native_loop() == count, 'Valid corpus failed warm-up')
            paired = []
            for trial in range(TRIALS):
                if trial % 2 == 0:
                    p = timed(python_loop, count)
                    c = timed(native_loop, count)
                else:
                    c = timed(native_loop, count)
                    p = timed(python_loop, count)
                paired.append({'python_ns': p, 'native_ns': c})
    finally:
        native.OQS_SIG_free(alg)
    digest = hashlib.sha256()
    for payload in (packed_messages, packed_signatures, packed_keys):
        digest.update(payload)
    return {'enabled_id': mechanism, 'count': count, 'signature_bytes': sig_bytes, 'public_key_bytes': key_bytes,
            'corpus_sha256': digest.hexdigest(), 'paired_trials': paired,
            'median_native_over_python': statistics.median(r['native_ns'] / r['python_ns'] for r in paired)}


def reference(panels, method):
    field = method + '_ns'
    medians = {label: statistics.median(r[field] for r in panel['paired_trials']) for label, panel in panels.items()}
    medians['legacy_historical'] = LEGACY_NS
    winners = []
    for i in range(TRIALS):
        times = {label: panel['paired_trials'][i][field] for label, panel in panels.items()}
        times['legacy_historical'] = LEGACY_NS
        winners.append(max(times, key=times.get))
    return {'block_median_ms': {k: v / 1e6 for k, v in medians.items()}, 'anchor_by_median': max(medians, key=medians.get),
            'anchor_by_trial_index': winners, 'historical_legacy_ns': LEGACY_NS}


def main():
    chosen = resolve()
    library = mapped_oqs()
    allowed = sorted(os.sched_getaffinity(0))
    workers = min(8, len(allowed))
    print(json.dumps({'resolved': chosen, 'library': str(library), 'fixture_workers': workers}), flush=True)
    with tempfile.TemporaryDirectory(prefix='sitoshi_w1_') as directory:
        native = build_native(Path(directory), library)
        panels = collect_fixtures(chosen, workers)
        os.sched_setaffinity(0, {allowed[0]})
        measured = {}
        for label, rows in panels.items():
            require(len(rows) == COUNTS[label], f'Incomplete {label} panel')
            measured[label] = measure(native, chosen[label], rows)
        print(json.dumps({'status': 'PASS', 'cpu': allowed[0], 'architecture': platform.machine(),
                          'liboqs_version': native.OQS_version().decode(), 'library_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
                          'clock': 'thread CPU nanoseconds', 'panels': measured,
                          'references': {m: reference(measured, m) for m in ('python', 'native')},
                          'scope': 'Warm verification of fresh independently keyed digests. Each pair uses identical bytes and order. Trial indices across schemes refer to sequential panels. Legacy time is historical. Full Bitcoin block and recovery receiver costs remain unmeasured here.'}, sort_keys=True))


if __name__ == '__main__':
    main()
