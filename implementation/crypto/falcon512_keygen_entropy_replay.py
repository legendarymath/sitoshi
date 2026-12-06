"""Measure same-build Falcon key restoration using public, disposable test vectors.

The enrollment worker records only bytes actually requested via OQS_randombytes.
The restore worker receives those bytes, never the enrolled keys or the fixture
stream generator's output beyond that boundary. The controller checks exact key
encodings and verifies signatures with the normal liboqs verifier. No test key,
entropy transcript or signature is persisted. This is a Linux RunPod benchmark.
"""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import time


SCHEME = 'Falcon-padded-512'
FIXTURES = 12
STREAM_LIMIT = 65536
MARKER = 'SITOSHI_FALCON_REPLAY='
RANDOM_CALLBACK = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def payment_digest(index):
    return hashlib.sha256(b'Sitoshi/Falcon/test-payment/v1\x00' + index.to_bytes(4, 'big')).digest()


def enrollment_stream(index):
    label = b'Sitoshi/Falcon/public-keygen-fixture/v1\x00' + index.to_bytes(4, 'big')
    return hashlib.shake_256(label).digest(STREAM_LIMIT)


def loaded_liboqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(Path(fields[5]).resolve(strict=True))
    require(len(paths) == 1, f'Expected one mapped liboqs shared object, found {paths}')
    path = paths.pop()
    lib = ctypes.CDLL(str(path))
    lib.OQS_randombytes_custom_algorithm.argtypes = [RANDOM_CALLBACK]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ctypes.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ctypes.c_int
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ctypes.c_char_p
    with path.open('rb') as source:
        binary_hash = hashlib.file_digest(source, 'sha256').hexdigest()
    return lib, {'version': lib.OQS_version().decode(), 'library_sha256': binary_hash}


def key_from_stream(oqs, lib, stream, index, restoring):
    cursor = 0
    requests = []

    @RANDOM_CALLBACK
    def copy_random(destination, length):
        nonlocal cursor
        try:
            end = cursor + length
            if end > len(stream) or (length and not destination):
                os.write(2, b'Falcon requested bytes beyond the supplied entropy record or a null destination\n')
                os._exit(81)
            if length:
                ctypes.memmove(destination, stream[cursor:end], length)
            requests.append(length)
            cursor = end
        except BaseException:
            # ctypes callbacks have no error return. Stop this isolated worker.
            os._exit(82)

    with oqs.Signature(SCHEME) as signer:
        lib.OQS_randombytes_custom_algorithm(copy_random)
        try:
            start = time.thread_time_ns()
            public_key = signer.generate_keypair()
            elapsed = time.thread_time_ns() - start
        finally:
            require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'System RNG reset failed')
        require(cursor > 0, 'The stock key generator did not use the observed randomness provider')
        if restoring:
            require(cursor == len(stream), 'The restored key generator left entropy unread')
        secret_key = signer.export_secret_key()
        row = {'id': index, 'public': public_key.hex(), 'secret': secret_key.hex(),
               'requests': requests, 'cpu_ns': elapsed}
        if restoring:
            # Signing uses fresh system entropy after the key-generation hook is removed.
            row['signature'] = signer.sign(payment_digest(index)).hex()
        else:
            row['entropy'] = stream[:cursor].hex()
        return row


def worker(mode):
    import oqs
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    # Instantiate the binding before identifying the shared object behind it.
    with oqs.Signature(SCHEME):
        pass
    lib, build = loaded_liboqs()
    if mode == 'enroll':
        cases = ((i, enrollment_stream(i)) for i in range(FIXTURES))
    else:
        records = json.load(sys.stdin)
        cases = ((r['id'], bytes.fromhex(r['entropy'])) for r in records)
    rows = [key_from_stream(oqs, lib, stream, i, mode == 'restore') for i, stream in cases]
    print(MARKER + json.dumps({'core': core, 'build': build, 'rows': rows}, separators=(',', ':')))


def run_worker(mode, records=None):
    result = subprocess.run([sys.executable, __file__, mode],
                            input=json.dumps(records), text=True, capture_output=True, timeout=60)
    require(result.returncode == 0, f'{mode} worker exited {result.returncode}: {result.stderr[-1800:]}')
    payloads = [line[len(MARKER):] for line in result.stdout.splitlines() if line.startswith(MARKER)]
    require(len(payloads) == 1, f'Missing or ambiguous {mode} worker record')
    return json.loads(payloads[0])


def main():
    import oqs
    enrollment = run_worker('enroll')
    enrolled = enrollment['rows']
    require([row['id'] for row in enrolled] == list(range(FIXTURES)), 'Incomplete enrollment')
    require(len({row['public'] for row in enrolled}) == FIXTURES, 'Repeated fixture key')
    records = [{'id': row['id'], 'entropy': row['entropy']} for row in reversed(enrolled)]
    restore = run_worker('restore', records)
    require(enrollment['build'] == restore['build'], 'Workers loaded different liboqs builds')
    require(enrollment['core'] == restore['core'], 'Workers ran on different cores')
    require([row['id'] for row in restore['rows']] == [r['id'] for r in records], 'Incomplete restoration')
    results = []
    with oqs.Signature(SCHEME) as verifier:
        for restored in restore['rows']:
            i = restored['id']
            original = enrolled[i]
            require(restored['public'] == original['public'], f'Receiving key mismatch at {i}')
            require(restored['secret'] == original['secret'], f'Expanded signing key mismatch at {i}')
            require(restored['requests'] == original['requests'], f'Random request sequence changed at {i}')
            pk = bytes.fromhex(original['public'])
            sig = bytes.fromhex(restored['signature'])
            require(verifier.verify(payment_digest(i), sig, pk), f'Restored signature failed at {i}')
            require(not verifier.verify(payment_digest(i + 1), sig, pk), f'Changed digest accepted at {i}')
            raw_size = len(bytes.fromhex(original['entropy']))
            require(raw_size == sum(original['requests']), 'Recorded entropy count mismatch')
            results.append({'id': i, 'receiving_key_sha256': hashlib.sha256(pk).hexdigest(),
                            'keygen_rng_requests_bytes': original['requests'], 'raw_backup_bytes': raw_size,
                            'expanded_secret_bytes': len(bytes.fromhex(original['secret'])),
                            'enroll_cpu_ns': original['cpu_ns'], 'restore_cpu_ns': restored['cpu_ns']})
    results.sort(key=lambda r: r['id'])
    print(json.dumps({'status': 'PASS', 'scheme': SCHEME, 'build': restore['build'],
                      'arch': platform.machine(), 'core': restore['core'], 'fixtures': FIXTURES,
                      'raw_backup_byte_counts': sorted({r['raw_backup_bytes'] for r in results}),
                      'expanded_secret_byte_counts': sorted({r['expanded_secret_bytes'] for r in results}),
                      'median_restore_cpu_ns': statistics.median(r['restore_cpu_ns'] for r in results),
                      'timing_scope': 'Stock key generation including Python binding and RNG callback on one host core.',
                      'backup_scope': 'Public test fixtures enrolled with this liboqs binary and backend. Raw sizes exclude wallet descriptors, algorithm and build identifiers, integrity protection and recovery instructions. Cross-build and device recovery are untested.',
                      'rows': results}, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 1:
        main()
    elif sys.argv[1:] in (['enroll'], ['restore']):
        worker(sys.argv[1])
    else:
        raise SystemExit('Run without arguments for the complete verification gate')
