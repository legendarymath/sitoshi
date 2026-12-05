"""Measure native PQ approval verification directly from an enrolled public-key file.

Each sample opens a fresh private mapping. mincore checks the page cache before
verification. An eviction request alone never qualifies a sample as nonresident.
The shared-key row measures the detached authorization pattern of SIT-BIP-0103.
Bitcoin script execution, enrollment authentication and physical media latency
are outside the measurement. Run with Python 3 on the Linux Sitoshi pod.
"""
import ctypes as ct
import hashlib
import json
import mmap
import os
from pathlib import Path
import platform
import random
import resource
import statistics
import sys
import tempfile
import time

import oqs


OWNERS = 256
ROUNDS = 9
PAGE = os.sysconf('SC_PAGE_SIZE')
ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'sweep_file_backed_key_verify.json'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve())
    require(len(paths) == 1, f'Expected one loaded liboqs shared object, found {paths}')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_SIG_verify.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_size_t,
                                   ct.c_char_p, ct.c_size_t, ct.c_void_p]
    lib.OQS_SIG_verify.restype = ct.c_int
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    return path, lib


LIBC = ct.CDLL(None, use_errno=True)
LIBC.mincore.argtypes = [ct.c_void_p, ct.c_size_t, ct.POINTER(ct.c_ubyte)]
LIBC.mincore.restype = ct.c_int


def residency(address, length):
    vector = (ct.c_ubyte * ((length + PAGE - 1) // PAGE))()
    if LIBC.mincore(address, length, vector) != 0:
        err = ct.get_errno()
        raise OSError(err, os.strerror(err))
    return sum(value & 1 for value in vector), len(vector)


def file_digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def io_read_bytes():
    try:
        for line in Path('/proc/self/io').read_text().splitlines():
            field, value = line.split(':', 1)
            if field == 'read_bytes':
                return int(value)
    except OSError:
        pass
    return None


def mount_details(path):
    matches = []
    for line in Path('/proc/self/mountinfo').read_text().splitlines():
        left, right = line.split(' - ', 1)
        mount = Path(left.split()[4].replace('\\040', ' '))
        if path.is_relative_to(mount):
            matches.append((len(mount.parts), str(mount), right.split()[0]))
    _, mount, fs = max(matches)
    return {'mount': mount, 'filesystem': fs, 'device': os.stat(path).st_dev}


def enroll(directory, label, suite, count, digest):
    path = directory / (label + '.keys')
    signatures = []
    sig_hash = hashlib.sha256()
    key_hash = hashlib.sha256()
    with path.open('xb') as out:
        for index in range(count):
            with oqs.Signature(suite) as signer:
                key = signer.generate_keypair()
                signature = signer.sign(digest)
                key_size = int(signer.details['length_public_key'])
                require(len(key) == key_size, f'{label}: unexpected key length')
                if index == 0:
                    require(signer.verify(digest, signature, key), f'{label}: stock positive control')
            out.write(key)
            key_hash.update(key)
            signatures.append(signature)
            sig_hash.update(len(signature).to_bytes(4, 'little') + signature)
        out.flush()
        os.fsync(out.fileno())
    require(path.stat().st_size == count * key_size, f'{label}: key file length')
    require(file_digest(path) == key_hash.hexdigest(), f'{label}: key file readback')
    metadata = {'suite': suite, 'checks': count, 'bytes_per_key': key_size,
                'prior_raw_key_bytes': path.stat().st_size,
                'signature_bytes': sum(map(len, signatures)),
                'key_file_sha256': key_hash.hexdigest(),
                'length_prefixed_signatures_sha256': sig_hash.hexdigest()}
    return path, signatures, metadata


def native_controls(lib, handle, fixture, digest):
    path, signatures, meta = fixture
    changed = bytes([digest[0] ^ 1]) + digest[1:]
    with path.open('rb') as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_COPY) as view:
        base = ct.addressof(ct.c_ubyte.from_buffer(view))
        sig = signatures[0]
        def check(msg, key_address):
            return lib.OQS_SIG_verify(handle, msg, len(msg), sig, len(sig), key_address)
        require(check(digest, base) == 0, 'Native positive control failed')
        require(check(changed, base) != 0, 'Native verifier accepted a different digest')
        if len(signatures) > 1:
            require(check(digest, base + meta['bytes_per_key']) != 0,
                    'Native verifier accepted another owner key')


def sample(lib, handle, fixture, order, digest, request):
    path, signatures, meta = fixture
    with path.open('rb', buffering=0) as stream:
        fd = stream.fileno()
        if request == 'prefill':
            while stream.read(1024 * 1024):
                pass
        else:
            os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
        with mmap.mmap(fd, 0, access=mmap.ACCESS_COPY) as view:
            base = ct.addressof(ct.c_ubyte.from_buffer(view))
            calls = [(signatures[i], len(signatures[i]), base + i * meta['bytes_per_key'])
                     for i in order]
            before, pages = residency(base, len(view))
            read_start = io_read_bytes()
            usage_start = resource.getrusage(resource.RUSAGE_THREAD)
            wall_start = time.perf_counter_ns()
            cpu_start = time.thread_time_ns()
            for signature, size, key_address in calls:
                result = lib.OQS_SIG_verify(handle, digest, len(digest), signature, size, key_address)
                if result != 0:
                    raise RuntimeError(f"{meta['suite']}: enrolled approval failed")
            cpu = time.thread_time_ns() - cpu_start
            wall = time.perf_counter_ns() - wall_start
            usage_end = resource.getrusage(resource.RUSAGE_THREAD)
            read_end = io_read_bytes()
            after, _ = residency(base, len(view))
    state = 'fully_resident' if before == pages else 'partially_resident'
    if before == 0:
        state = 'fully_nonresident'
    return {'request': request, 'observed_start': state, 'pages': pages,
            'resident_before': before, 'resident_after': after, 'checks': len(calls),
            'wall_ns': wall, 'thread_cpu_ns': cpu,
            'minor_faults': usage_end.ru_minflt - usage_start.ru_minflt,
            'major_faults': usage_end.ru_majflt - usage_start.ru_majflt,
            'process_storage_read_bytes': None if read_start is None or read_end is None else read_end - read_start}


def paired_results(records, labels):
    by_key = {(r['round'], r['request'], r['profile']): r for r in records}
    output = []
    for request, state in [('prefill', 'fully_resident'), ('evict', 'fully_nonresident')]:
        for label in labels:
            if label == 'shared_ml_dsa':
                continue
            ratios = {'wall_ns': [], 'thread_cpu_ns': []}
            for number in range(ROUNDS):
                target = by_key[number, request, label]
                reference = by_key[number, request, 'padded_falcon']
                if target['observed_start'] == reference['observed_start'] == state:
                    for metric in ratios:
                        ratios[metric].append(target[metric] / reference[metric])
            row = {'profile': label, 'observed_start': state,
                   'matched_rounds': len(ratios['wall_ns']), 'attempted_rounds': ROUNDS}
            for metric, values in ratios.items():
                row[metric + '_median_ratio_to_falcon'] = statistics.median(values) if values else None
                row[metric + '_rounds_within_1_2x'] = sum(value <= 1.2 for value in values)
            output.append(row)
    return output


def publish(data):
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=OUTPUT.parent, delete=False, mode='w', encoding='utf-8') as out:
        temp = Path(out.name)
        try:
            json.dump(data, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            out.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temp.read_text()) == data, 'Dataset round trip failed')
        os.replace(temp, OUTPUT)
    finally:
        temp.unlink(missing_ok=True)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    enabled = {name.casefold(): name for name in oqs.get_enabled_sig_mechanisms()}
    expanded = next((enabled[k] for k in ('ov-is', 'ov-is-classic') if k in enabled), None)
    require(expanded is not None, f'Expanded UOV-Is suite missing from {sorted(k for k in enabled if k.startswith("ov-is"))}')
    profiles = {'compact_uov': ('OV-Is-pkc', OWNERS), 'expanded_uov': (expanded, OWNERS),
                'padded_falcon': ('Falcon-padded-512', OWNERS),
                'independent_ml_dsa': ('ML-DSA-44', OWNERS), 'shared_ml_dsa': ('ML-DSA-44', 1)}
    # All signers receive the same synthetic ordered-outpoint digest. No chain access is timed.
    outpoints = b''.join(hashlib.sha256(i.to_bytes(4, 'little')).digest() + bytes(4) for i in range(OWNERS))
    digest = hashlib.sha256(b'Sitoshi/sweep-file-backed-key-verify/v1' + outpoints).digest()
    lib_path, lib = loaded_oqs()
    handles = {}
    with tempfile.TemporaryDirectory(prefix='sitoshi-sweep-keys-') as tmp:
        directory = Path(tmp).resolve()
        fixtures = {}
        records = []
        try:
            for label, (suite, count) in profiles.items():
                print(f'Enrolling {label}', file=sys.stderr, flush=True)
                fixtures[label] = enroll(directory, label, suite, count, digest)
                handles[label] = lib.OQS_SIG_new(suite.encode('ascii'))
                require(handles[label], f'Cannot create native verifier for {suite}')
                native_controls(lib, handles[label], fixtures[label], digest)
            require(fixtures['expanded_uov'][2]['bytes_per_key'] > fixtures['compact_uov'][2]['bytes_per_key'],
                    'UOV key formats were not distinct')
            rng = random.Random(1145)
            for number in range(ROUNDS):
                order = list(range(OWNERS))
                rng.shuffle(order)
                schedule = [(label, request) for label in profiles for request in ('prefill', 'evict')]
                rng.shuffle(schedule)
                for label, request in schedule:
                    indices = [0] if label == 'shared_ml_dsa' else order
                    row = sample(lib, handles[label], fixtures[label], indices, digest, request)
                    records.append(dict(row, round=number, profile=label))
            keys = {(r['round'], r['profile'], r['request']) for r in records}
            require(len(keys) == len(records) == 2 * ROUNDS * len(profiles), 'Incomplete paired schedule')
            require(all(r['checks'] == profiles[r['profile']][1] and r['thread_cpu_ns'] > 0
                        and r['wall_ns'] > 0 for r in records), 'Invalid timing or check count')
            pairs = paired_results(records, profiles)
            data = {'status': 'PASS', 'rounds': ROUNDS, 'owners': OWNERS, 'order_seed': 1145,
                    'message_digest_hex': digest.hex(), 'cpu': cpu, 'machine': platform.machine(),
                    'kernel': platform.release(), 'python': platform.python_version(),
                    'page_bytes': PAGE, 'key_store': mount_details(directory),
                    'liboqs_version': lib.OQS_version().decode(), 'liboqs_sha256': file_digest(lib_path),
                    'source_sha256': file_digest(Path(__file__)),
                    'profiles': {label: fixture[2] for label, fixture in fixtures.items()},
                    'samples': records, 'paired_results': pairs,
                    'scope': 'Fresh independent enrollment per format. Signatures are in process memory. Time includes Python loop, FFI, native verification and mapped key access. Each mapping starts with fresh page tables. Nonresident refers to Linux file pages. Device and remote caches may still be warm. Shared ML-DSA measures one common-owner detached approval. The 1.2x column compares matched sweep timings only.'}
            publish(data)
        finally:
            for handle in handles.values():
                if handle:
                    lib.OQS_SIG_free(handle)
    print(json.dumps({'status': 'PASS', 'dataset': str(OUTPUT.relative_to(ROOT)),
                      'sha256': file_digest(OUTPUT), 'key_store': data['key_store'],
                      'profiles': data['profiles'], 'paired_results': pairs}))


if __name__ == '__main__':
    main()
