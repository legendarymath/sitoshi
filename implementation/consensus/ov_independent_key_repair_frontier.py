"""Measure independent OV payment authorizations against the ML-DSA-44 reference.

The receiver already has the ordered funding commitments, payment digests and suite.
The experimental frame carries signatures and, on a cache miss, a bitmap request
and ordered full public keys. All wire counts are application payload bytes.
"""

import argparse
import ctypes as ct
import hashlib
import json
import multiprocessing
import os
import platform
import random
import shutil
import statistics
import struct
import subprocess
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'ov_independent_key_repair_frontier.json'
N = 256
ML = 'ML-DSA-44'
ML_BLOCK = 4_000_000 // 3907
LIMIT = 50_000
TRIALS = 12
HEADER = struct.Struct('>BBH')
COUNT = struct.Struct('>H')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def message(index):
    return digest(b'Sitoshi/independent-payment/OV/v1\x00' + struct.pack('>I', index))


def select_suite():
    candidates = []
    for name in oqs.get_enabled_sig_mechanisms():
        if not name.upper().startswith(('OV', 'UOV')):
            continue
        with oqs.Signature(name) as algorithm:
            info = algorithm.details
            if int(info['claimed_nist_level']) == 1:
                candidates.append({'name': name, 'key_B': int(info['length_public_key']),
                                   'signature_B': int(info['length_signature'])})
    require(candidates, 'No enabled level-1 OV or UOV suite in the loaded library')
    candidates.sort(key=lambda x: (x['key_B'] + x['signature_B'], x['signature_B'],
                                   len(x['name']), x['name']))
    return candidates[0]['name'], candidates


def make_chunk(task):
    name, start, end = task
    rows = []
    for i in range(start, end):
        msg = message(i)
        with oqs.Signature(name) as signer:
            pk = bytes(signer.generate_keypair())
            sig = bytes(signer.sign(msg))
        rows.append((msg, sig, pk))
    return rows


def corpus(pool, suite, size):
    tasks = [(suite, i, min(i + 8, size)) for i in range(0, size, 8)]
    rows = [row for chunk in pool.map(make_chunk, tasks) for row in chunk]
    require(len(rows) == size and len({digest(pk) for _, _, pk in rows}) == size,
            'Corpus size or independent key check failed')
    require(all(msg == message(i) for i, (msg, _, _) in enumerate(rows)), 'Payment order')
    require(len({(len(sig), len(pk)) for _, sig, pk in rows}) == 1, 'Variable-length records')
    with oqs.Signature(suite) as verifier:
        for i in (0, size - 1):
            msg, sig, pk = rows[i]
            other = rows[(i + 1) % size]
            require(verifier.verify(msg, sig, pk), 'Positive binding control')
            require(not verifier.verify(other[0], sig, pk), 'Wrong digest accepted')
            require(not verifier.verify(msg, sig, other[2]), 'Wrong key accepted')
    return rows


def wire_panel(rows, suite_id):
    rows = rows[:N]
    sig_len, key_len = len(rows[0][1]), len(rows[0][2])
    frame = HEADER.pack(1, suite_id, N) + b''.join(sig for _, sig, _ in rows)
    require(HEADER.unpack_from(frame) == (1, suite_id, N), 'Signature frame header')
    commitments = [digest(pk) for _, _, pk in rows]
    order = list(range(N))
    random.Random(2260).shuffle(order)
    bitmap_bytes = (N + 7) // 8

    def size(m):
        return len(frame) + (2 + bitmap_bytes + 2 + m * key_len if m else 0)

    cutoff = max((m for m in range(N + 1) if size(m) <= LIMIT), default=None)
    cases = {0, 1, 32, N}
    if cutoff is not None:
        cases.update((cutoff, min(cutoff + 1, N)))
    panels = []
    for m in sorted(cases):
        missing = set(order[:m])
        cache = {commitments[i]: rows[i][2] for i in range(N) if i not in missing}
        request = reply = b''
        if missing:
            bitmap = bytearray(bitmap_bytes)
            for i in missing:
                bitmap[i // 8] |= 1 << (i % 8)
            request = COUNT.pack(N) + bitmap
            count = COUNT.unpack_from(request)[0]
            requested = [i for i in range(count) if request[2 + i // 8] & (1 << (i % 8))]
            require(requested == sorted(missing), 'Request bitmap round trip')
            reply = COUNT.pack(len(requested)) + b''.join(rows[i][2] for i in requested)
            require(COUNT.unpack_from(reply)[0] == m and len(reply) == 2 + m * key_len,
                    'Key reply framing')
            for j, i in enumerate(requested):
                pk = reply[2 + j * key_len:2 + (j + 1) * key_len]
                require(digest(pk) == commitments[i], 'Funding commitment mismatch')
                cache[commitments[i]] = pk
        for i, (_, sig, pk) in enumerate(rows):
            start = HEADER.size + i * sig_len
            require(frame[start:start + sig_len] == sig and cache[commitments[i]] == pk,
                    'Receiver failed to restore authorization')
        total = len(frame) + len(request) + len(reply)
        require(total == size(m), 'Serialized endpoint disagrees with occupancy calculation')
        panels.append({'missing': m, 'signature_frame_B': len(frame), 'request_B': len(request),
                       'reply_B': len(reply), 'total_B': total, 'fits': total <= LIMIT,
                       'reply_sha256': hashlib.sha256(reply).hexdigest()})
    return {'signature_B': sig_len, 'public_key_B': key_len, 'max_missing_within_budget': cutoff,
            'funding_commitments_sha256': hashlib.sha256(b''.join(commitments)).hexdigest(),
            'signature_frame_sha256': hashlib.sha256(frame).hexdigest(), 'panels': panels}


# Keep Python dispatch and buffer conversion outside the timed verification loop.
# The function pointer comes from the same liboqs image that generated the corpus.
C_BATCH = r'''
#include <stddef.h>
#include <stdint.h>
typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
typedef struct {
    const uint8_t *message;
    const uint8_t *signature;
    const uint8_t *public_key;
} payment;
size_t run_batch(verify_fn verify, const OQS_SIG *suite, const payment *rows,
                 size_t count, size_t signature_bytes) {
    size_t passed = 0;
    for (size_t i = 0; i < count; ++i) {
        passed += verify(suite, rows[i].message, 32, rows[i].signature,
                         signature_bytes, rows[i].public_key) == 0;
    }
    return passed;
}
'''


class Payment(ct.Structure):
    _fields_ = [('message', ct.c_char_p), ('signature', ct.c_char_p), ('public_key', ct.c_char_p)]


def native_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) == 6 and Path(parts[5]).name.startswith('liboqs.so'):
            paths.add(Path(parts[5]).resolve())
    require(len(paths) == 1, 'Expected one mapped liboqs.so after generating signatures')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.restype = ct.c_char_p
    return lib, path


def time_batches(rows, ov, directory):
    lib, path = native_library()
    cc = shutil.which('cc') or shutil.which('gcc')
    require(cc, 'C compiler required for native batch loop')
    source = directory / 'batch.c'
    binary = directory / 'batch.so'
    source.write_text(C_BATCH)
    subprocess.run([cc, '-std=c11', '-O2', '-shared', '-fPIC', str(source), '-o', str(binary)], check=True)
    runner = ct.CDLL(str(binary)).run_batch
    runner.restype = ct.c_size_t
    runner.argtypes = [ct.c_void_p, ct.c_void_p, ct.POINTER(Payment), ct.c_size_t, ct.c_size_t]
    fn = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    allowed = sorted(os.sched_getaffinity(0))
    core = allowed[os.getpid() % len(allowed)]
    os.sched_setaffinity(0, {core})
    handles = {}
    samples = []
    try:
        for name in rows:
            handles[name] = lib.OQS_SIG_new(name.encode())
            require(handles[name], 'Native suite initialization failed: ' + name)
        for trial in range(-1, TRIALS):
            arrays = {}
            for name, records in rows.items():
                indices = list(range(len(records)))
                random.Random(3700 + trial).shuffle(indices)
                arrays[name] = (Payment * len(records))(*(Payment(*records[i]) for i in indices))
            order = [ov, ML] if trial % 2 == 0 else [ML, ov]
            sample = {'trial': trial, 'order': order, 'times': {}}
            for name in order:
                count = len(rows[name])
                width = len(rows[name][0][1])
                wall = time.perf_counter_ns()
                cpu = time.thread_time_ns()
                passed = runner(fn, handles[name], arrays[name], count, width)
                thread_ns = time.thread_time_ns() - cpu
                wall_ns = time.perf_counter_ns() - wall
                require(passed == count, 'Native verifier rejected genuine payments: ' + name)
                sample['times'][name] = {'wall_ns': wall_ns, 'thread_ns': thread_ns, 'verified': passed}
            if trial >= 0:
                samples.append(sample)
    finally:
        for handle in handles.values():
            if handle:
                lib.OQS_SIG_free(handle)
        os.sched_setaffinity(0, allowed)
    cpu_model = next((s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines()
                      if s.startswith('model name')), platform.machine())
    env = {'core': core, 'cpu': cpu_model, 'machine': platform.machine(), 'python': platform.python_version(),
           'liboqs': lib.OQS_version().decode(), 'liboqs_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
           'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0]}
    return samples, env


def check_receipt(data):
    ov = data['ov_suite']
    require(data['schema'] == 1 and data['budget_B'] == LIMIT, 'Receipt version or budget')
    require(data['selection'][0]['name'] == ov, 'Suite selection')
    require(set(data['wire']) == {ov, ML}, 'Missing wire panel')
    for row in data['wire'].values():
        sig, key = row['signature_B'], row['public_key_B']
        require(sig > 0 and key > 0, 'Record dimensions')
        accepted = []
        for m in range(N + 1):
            wire_bytes = 4 + N * sig
            if m:
                wire_bytes += 36 + m * key
            if wire_bytes <= LIMIT:
                accepted.append(m)
        cutoff = max(accepted, default=None)
        require(cutoff == row['max_missing_within_budget'], 'Cache cutoff replay')
        needed = {0, 1, 32, N}
        if cutoff is not None:
            needed.update((cutoff, min(N, cutoff + 1)))
        require([p['missing'] for p in row['panels']] == sorted(needed), 'Boundary receipts')
        for p in row['panels']:
            m = p['missing']
            parts = (4 + N * sig, 34 if m else 0, 2 + m * key if m else 0)
            require(parts == (p['signature_frame_B'], p['request_B'], p['reply_B']), 'Wire components')
            require(sum(parts) == p['total_B'] and p['fits'] == (sum(parts) <= LIMIT), 'Wire sum')
    samples = data['samples']
    require(len(samples) == TRIALS, 'Timing panel incomplete')
    fits = {'wall_ns': 0, 'thread_ns': 0}
    ratios = {clock: [] for clock in fits}
    for i, item in enumerate(samples):
        require(item['trial'] == i and item['order'] == ([ov, ML] if i % 2 == 0 else [ML, ov]), 'Pair order')
        a, b = item['times'][ov], item['times'][ML]
        require(a['verified'] == N and b['verified'] == ML_BLOCK, 'Batch denominators')
        for clock in fits:
            require(min(a[clock], b[clock]) > 0, 'Zero-duration sample')
            fits[clock] += int(a[clock] <= b[clock])
            ratios[clock].append(a[clock] / b[clock])
    return {'ov_suite': ov, 'warm_frame_B': data['wire'][ov]['panels'][0]['total_B'],
            'max_missing': data['wire'][ov]['max_missing_within_budget'], 'pairs': TRIALS,
            'within_measured_ml_block': fits,
            'median_batch_ratio': {clock: statistics.median(values) for clock, values in ratios.items()}}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        data = json.loads(DATA.read_text())
        summary = check_receipt(data)
        require(summary == data['summary'], 'Stored summary differs from raw measurements')
    else:
        ov, candidates = select_suite()
        workers = min(4, len(os.sched_getaffinity(0)))
        with ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context('spawn')) as pool:
            rows = {ov: corpus(pool, ov, N), ML: corpus(pool, ML, ML_BLOCK)}
        wire = {name: wire_panel(rows[name], i) for i, name in enumerate((ML, ov), start=1)}
        require((wire[ov]['public_key_B'], wire[ov]['signature_B']) ==
                (candidates[0]['key_B'], candidates[0]['signature_B']), 'OV encoding differs from metadata')
        require((wire[ML]['public_key_B'], wire[ML]['signature_B']) == (1312, 2420), 'ML reference encoding')
        with tempfile.TemporaryDirectory() as tmp:
            samples, env = time_batches(rows, ov, Path(tmp))
        data = {'schema': 1, 'budget_B': LIMIT, 'ov_suite': ov, 'selection': candidates,
                'environment': env, 'wire': wire, 'samples': samples,
                'scope': 'Independent synthetic 32-byte digests. Ordered funding commitments and suite known to receiver. Fixed-width application payload. Key generation, key recovery and commitment hashing outside native verification timer. No transaction, transport headers, aggregation proof or consensus admission test.'}
        summary = check_receipt(data)
        data['summary'] = summary
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
            tmp_path = Path(out.name)
            json.dump(data, out, indent=2, allow_nan=False)
            out.write('\n')
        try:
            require(check_receipt(json.loads(tmp_path.read_text())) == summary, 'Serialized receipt replay')
            os.replace(tmp_path, DATA)
        finally:
            tmp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'mode': 'receipt_replay' if args.replay else 'live_native',
                      'dataset': str(DATA.relative_to(ROOT)), 'sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(),
                      **summary}, sort_keys=True))


if __name__ == '__main__':
    main()
