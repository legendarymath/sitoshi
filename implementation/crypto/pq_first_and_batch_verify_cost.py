"""Compare first-payment and batch verification on identical signed fixtures.

Run with python3 on the Linux liboqs pod. Every timed input is a valid signature.
Each arm starts in a new interpreter. Key generation runs only in the parent.
"""
import concurrent.futures
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import random
import shlex
import statistics
import subprocess
import sys
import tempfile
import threading
import time

import oqs


SCHEMES = ('MAYO-2', 'Falcon-padded-512')
COUNT = 64
ROUNDS = 7
SELF = Path(__file__).resolve()

NATIVE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <oqs/oqs.h>
#include <stdint.h>
#include <stddef.h>

const char *image_path(void) {
    Dl_info info;
    return dladdr((void *)OQS_SIG_verify, &info) ? info.dli_fname : NULL;
}

OQS_SIG *make_context(const char *name) { return OQS_SIG_new(name); }
void drop_context(OQS_SIG *ctx) { OQS_SIG_free(ctx); }

int verify_run(const OQS_SIG *ctx, const uint8_t *pk, const uint8_t *msgs,
               const uint8_t *sigs, size_t siglen, size_t start, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        size_t index = (start + i) % 64;
        if (OQS_SIG_verify(ctx, msgs + 32 * index, 32, sigs + siglen * index,
                           siglen, pk) != OQS_SUCCESS) return 0;
    }
    return 1;
}
'''


def sha(data):
    return hashlib.sha256(data).hexdigest()


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(Path(fields[5]).resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'expected one loaded liboqs image, found {paths}')
    return paths.pop()


def compile_helper(directory):
    source = directory / 'verify.c'
    library = directory / 'verify.so'
    source.write_text(NATIVE)
    try:
        flags = shlex.split(subprocess.check_output(
            ['pkg-config', '--cflags', '--libs', 'liboqs'], text=True,
            stderr=subprocess.DEVNULL))
    except (FileNotFoundError, subprocess.CalledProcessError):
        flags = ['-loqs']
    subprocess.run(['cc', '-std=c11', '-O2', '-shared', '-fPIC', str(source),
                    '-o', str(library), *flags, '-ldl'], check=True)
    return library


def make_fixture(scheme, path):
    with oqs.Signature(scheme) as signer:
        pk = signer.generate_keypair()
        prefix = b'Sitoshi/first-and-batch-verify/v1/' + scheme.encode()
        msgs = [hashlib.sha256(prefix + i.to_bytes(2, 'big')).digest() for i in range(COUNT)]
        sigs = [signer.sign(msg) for msg in msgs]
        if len(set(msgs)) != COUNT or len({len(sig) for sig in sigs}) != 1:
            raise RuntimeError('fixture requires distinct digests and fixed-length signatures')
        if not all(signer.verify(msg, sig, pk) for msg, sig in zip(msgs, sigs)):
            raise RuntimeError('fixture verification failed')
    path.write_text(json.dumps({'pk': pk.hex(), 'msgs': [m.hex() for m in msgs],
                                'sigs': [s.hex() for s in sigs]}, sort_keys=True))


def native_library(path, expected_image):
    lib = ct.CDLL(str(path))
    lib.image_path.argtypes = []
    lib.image_path.restype = ct.c_char_p
    image = lib.image_path()
    if not image or not os.path.samefile(os.fsdecode(image), expected_image):
        raise RuntimeError('native helper resolved a different liboqs binary')
    lib.make_context.argtypes = [ct.c_char_p]
    lib.make_context.restype = ct.c_void_p
    lib.drop_context.argtypes = [ct.c_void_p]
    lib.drop_context.restype = None
    lib.verify_run.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_char_p, ct.c_char_p,
                               ct.c_size_t, ct.c_size_t, ct.c_size_t]
    lib.verify_run.restype = ct.c_int
    return lib


def measure(run, start):
    result = {}
    for label, count in [('first_ns', 1), ('batch64_ns', COUNT), ('repeat_first_ns', 1)]:
        begin = time.thread_time_ns()
        valid = run(start, count)
        elapsed = time.thread_time_ns() - begin
        if not valid or elapsed <= 0:
            raise RuntimeError(f'invalid timed sample for {label}')
        result[label] = elapsed
    return result


def worker(scheme, arm, fixture_path, helper_path, start):
    fixture = json.loads(Path(fixture_path).read_bytes())
    pk = bytes.fromhex(fixture['pk'])
    msgs = [bytes.fromhex(m) for m in fixture['msgs']]
    sigs = [bytes.fromhex(s) for s in fixture['sigs']]
    if (len(msgs) != COUNT or len(sigs) != COUNT or any(len(m) != 32 for m in msgs)
            or len({len(s) for s in sigs}) != 1 or not sigs[0]):
        raise RuntimeError('invalid fixture dimensions')
    packed_msgs, packed_sigs = b''.join(msgs), b''.join(sigs)
    image = loaded_oqs()
    lib = native_library(helper_path, image)
    if loaded_oqs() != image:
        raise RuntimeError('library identity changed after helper load')

    def panel():
        if arm == 'python':
            with oqs.Signature(scheme) as verifier:
                def run(offset, count):
                    for i in range(count):
                        index = (offset + i) % COUNT
                        if not verifier.verify(msgs[index], sigs[index], pk):
                            return False
                    return True
                return measure(run, start)
        if arm != 'native':
            raise ValueError(arm)
        ctx = lib.make_context(scheme.encode())
        if not ctx:
            raise RuntimeError(f'could not initialize {scheme}')
        try:
            def run(offset, count):
                return lib.verify_run(ctx, pk, packed_msgs, packed_sigs,
                                      len(sigs[0]), offset, count) == 1
            return measure(run, start)
        finally:
            lib.drop_context(ctx)

    def on_new_thread():
        result = concurrent.futures.Future()
        def target():
            try:
                result.set_result(panel())
            except BaseException as exc:
                result.set_exception(exc)
        thread = threading.Thread(target=target)
        thread.start()
        thread.join()
        return result.result()

    first = on_new_thread()
    replacement = on_new_thread()
    return {'first_thread': first, 'replacement_thread': replacement,
            'library_sha256': sha(image.read_bytes()),
            'fixture_sha256': sha(Path(fixture_path).read_bytes()),
            'cpu': sorted(os.sched_getaffinity(0))}


def medians(rows, arm, thread):
    samples = [row[arm][thread] for row in rows]
    return {field: statistics.median(s[field] for s in samples) for field in samples[0]}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    library_hash = sha(loaded_oqs().read_bytes())
    report = {'cpu': cpu, 'library_sha256': library_hash, 'schemes': {}}
    with tempfile.TemporaryDirectory(prefix='pq-first-batch-') as tmp:
        directory = Path(tmp)
        helper = compile_helper(directory)
        for scheme in SCHEMES:
            path = directory / f'{scheme}.json'
            make_fixture(scheme, path)
            fixture_hash = sha(path.read_bytes())
            rows = []
            order = ['native', 'python']
            random.Random(2687).shuffle(order)
            for r in range(ROUNDS):
                start = (9 * r) % COUNT
                row = {'start_index': start}
                for arm in order:
                    output = subprocess.check_output([sys.executable, str(SELF), '--worker',
                        scheme, arm, str(path), str(helper), str(start)], text=True)
                    sample = json.loads(output.strip().splitlines()[-1])
                    if (sample.pop('library_sha256') != library_hash
                            or sample.pop('fixture_sha256') != fixture_hash
                            or sample.pop('cpu') != [cpu]):
                        raise RuntimeError('paired run identity mismatch')
                    row[arm] = sample
                rows.append(row)
                order.reverse()
            report['schemes'][scheme] = {
                'fixture_sha256': fixture_hash, 'raw_ns': rows,
                'median_ns': {arm: {t: medians(rows, arm, t) for t in
                             ('first_thread', 'replacement_thread')} for arm in order}}
    report['status'] = 'passed'
    report['scope'] = ('Valid signatures for 64 distinct synthetic payment digests under one key. '
        'First means first explicit verification in that worker. Both threads create their own context. '
        'CPU intervals include the binding or native-loop call and exclude key generation, context creation, '
        'thread startup and I/O. Batch64 includes the first digest once. The repeat uses that identical '
        'signature. The OS page cache is uncontrolled. These timings measure host signature checks only.')
    print(json.dumps(report))


if __name__ == '__main__':
    if sys.argv[1:2] == ['--worker']:
        print(json.dumps(worker(*sys.argv[2:6], int(sys.argv[6]))))
    else:
        main()
