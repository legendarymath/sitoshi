"""Measure the wire and verifier tradeoff of disclosing an expanded OV public key.

Run from any directory with the Sitoshi liboqs build and its Python binding.
The wire observation covers one CompactSize-prefixed public key and every
CompactSize-prefixed signature. Common transaction fields are excluded. Each
batch models one disclosure, with the remaining inputs referencing that key.
The benchmark signs common 32-byte fixture digests. It does not execute Script.
"""

import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import statistics
import struct
import subprocess
import tempfile

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'ov_key_format_relay_cpu_crossover.json'
SIZES = (1, 8, 32, 126, 201)
FAMILIES = (('OV-Ip', 'OV-Ip-pkc'), ('OV-Is', 'OV-Is-pkc'))
CONTROL = 'ML-DSA-44'
SUITES = (*FAMILIES[0], *FAMILIES[1], CONTROL)
KEYS = 3
ROUNDS = 12


NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <time.h>

/* Return distinct error codes so controls exercise the intended check. */
int run_batch(const OQS_SIG *scheme, const unsigned char *pk, size_t pk_len,
              const unsigned char *expected, const unsigned char *messages,
              const unsigned char *signatures, size_t sig_len, size_t count,
              size_t repeats, uint64_t *elapsed_ns) {
    struct timespec start, end;
    unsigned char digest[SHA256_DIGEST_LENGTH];
    if (!scheme || !count || !repeats || pk_len != scheme->length_public_key ||
        sig_len != scheme->length_signature) return 3;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) return 4;
    for (size_t rep = 0; rep < repeats; ++rep) {
        if (!SHA256(pk, pk_len, digest)) return 4;
        for (size_t i = 0; i < count; ++i) {
            if (CRYPTO_memcmp(digest, expected + 32*i, 32)) return 1;
            if (OQS_SIG_verify(scheme, messages + 32*i, 32,
                               signatures + sig_len*i, sig_len, pk) != OQS_SUCCESS)
                return 2;
        }
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) return 4;
    int64_t ns = (int64_t)(end.tv_sec - start.tv_sec) * 1000000000LL
               + end.tv_nsec - start.tv_nsec;
    if (ns <= 0) return 4;
    *elapsed_ns = (uint64_t)ns;
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def native_library(directory):
    source = directory / 'verify.c'
    output = directory / 'verify.so'
    source.write_text(NATIVE, encoding='utf-8')
    flags = []
    if shutil.which('pkg-config'):
        probe = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if probe.returncode == 0:
            flags = shlex.split(probe.stdout)
    if not flags:
        prefixes = [Path('/usr/local'), Path.home() / '_oqs']
        if os.environ.get('OQS_INSTALL_PATH'):
            prefixes.insert(0, Path(os.environ['OQS_INSTALL_PATH']))
        for prefix in prefixes:
            if (prefix / 'include/oqs/oqs.h').is_file():
                flags.append('-I' + str(prefix / 'include'))
                for libdir in (prefix / 'lib', prefix / 'lib64'):
                    flags.extend(['-L' + str(libdir), '-Wl,-rpath,' + str(libdir)])
                break
        flags.append('-loqs')
    command = ['cc', '-std=c11', '-O2', '-fPIC', '-shared', str(source), '-o', str(output), *flags, '-lcrypto']
    subprocess.run(command, check=True)
    lib = ct.CDLL(str(output))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    lib.run_batch.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_size_t, ct.c_size_t, ct.c_size_t, ct.POINTER(ct.c_uint64)]
    lib.run_batch.restype = ct.c_int
    return lib, flags


def serialized_field(data):
    length = len(data)
    if length < 253:
        prefix = bytes([length])
    elif length <= 65535:
        prefix = b'\xfd' + struct.pack('<H', length)
    elif length <= 0xffffffff:
        prefix = b'\xfe' + struct.pack('<I', length)
    else:
        prefix = b'\xff' + struct.pack('<Q', length)
    return prefix + data


def make_fixture(name, slot):
    messages = [hashlib.sha256(b'Sitoshi/OV-key-format/v1' + struct.pack('>II', slot, index)).digest() for index in range(max(SIZES))]
    with oqs.Signature(name) as signer:
        pk = bytes(signer.generate_keypair())
        sigs = [bytes(signer.sign(message)) for message in messages]
        require(len(pk) == signer.details['length_public_key'], name + ' key width')
        require(all(len(sig) == signer.details['length_signature'] for sig in sigs), name + ' fixed signature width')
        require(signer.verify(messages[-1], sigs[-1], pk), name + ' binding verification')
    key_field = serialized_field(pk)
    fields = bytearray(key_field)
    wire = {}
    for count, sig in enumerate(sigs, 1):
        fields.extend(serialized_field(sig))
        if count in SIZES:
            wire[count] = len(fields)
    return {'pk': pk, 'expected': hashlib.sha256(pk).digest() * len(sigs), 'messages': b''.join(messages), 'sigs': b''.join(sigs), 'width': len(sigs[0]), 'key_field_B': len(key_field), 'wire': wire}


def invoke(lib, handle, fixture, count, repeats, expected_code=0):
    elapsed = ct.c_uint64()
    code = lib.run_batch(handle, fixture['pk'], len(fixture['pk']), fixture['expected'], fixture['messages'], fixture['sigs'], fixture['width'], count, repeats, ct.byref(elapsed))
    require(code == expected_code, f'native check returned {code}, expected {expected_code}')
    return elapsed.value


def flipped(data, pos):
    return data[:pos] + bytes([data[pos] ^ 1]) + data[pos + 1:]


def check_fixture(lib, handle, fixture):
    count = max(SIZES)
    invoke(lib, handle, fixture, count, 1)
    for field, stride, code in [('expected', 32, 1), ('messages', 32, 2), ('sigs', fixture['width'], 2)]:
        changed = dict(fixture)
        changed[field] = flipped(fixture[field], (count - 1) * stride)
        invoke(lib, handle, changed, count, 1, expected_code=code)


def measure(lib, handles, fixtures):
    rows = []
    for trial in range(ROUNDS):
        slot = trial % KEYS
        sizes = SIZES[trial % len(SIZES):] + SIZES[:trial % len(SIZES)]
        for count in sizes:
            order = list(SUITES)
            if trial % 2:
                order.reverse()
            repeats = (64 + count - 1) // count
            for position, name in enumerate(order):
                fixture = fixtures[name][slot]
                elapsed = invoke(lib, handles[name], fixture, count, repeats)
                rows.append({'suite': name, 'inputs': count, 'trial': trial, 'key_slot': slot, 'position': position, 'batch_repeats': repeats, 'total_thread_cpu_ns': elapsed, 'field_B': fixture['wire'][count]})
    return rows


def paired_results(rows):
    indexed = {(r['suite'], r['inputs'], r['trial']): r for r in rows}
    require(len(indexed) == len(rows) == len(SUITES) * len(SIZES) * ROUNDS, 'incomplete panel')
    results = []
    for expanded, compact in FAMILIES:
        for count in SIZES:
            savings_ns, extra_bytes, rates = [], [], []
            for trial in range(ROUNDS):
                a, b = (indexed[name, count, trial] for name in (expanded, compact))
                require(a['key_slot'] == b['key_slot'] and a['batch_repeats'] == b['batch_repeats'], 'unpaired observations')
                extra = a['field_B'] - b['field_B']
                saved = (b['total_thread_cpu_ns'] - a['total_thread_cpu_ns']) / a['batch_repeats']
                require(extra > 0, 'expanded format did not use additional bytes')
                extra_bytes.append(extra)
                savings_ns.append(saved)
                if saved > 0:
                    rates.append(extra * 8000 / saved)
            require(len(set(extra_bytes)) == 1, 'fixed-width wire delta varied across keys')
            if len(rates) == ROUNDS:
                decision = 'positive_crossover_in_every_pair'
            elif max(savings_ns) <= 0:
                decision = 'expanded_saved_no_cpu_in_any_pair'
            else:
                decision = 'no_consistent_positive_crossover'
            results.append({'expanded': expanded, 'compressed': compact, 'inputs': count, 'extra_expanded_field_B': extra_bytes[0], 'median_paired_cpu_ns_saved_by_expanded': statistics.median(savings_ns), 'pairs_with_cpu_saving': len(rates), 'pairs': ROUNDS, 'decision': decision, 'median_paired_break_even_Mbit_s': statistics.median(rates) if len(rates) == ROUNDS else None})
    return results


def main():
    allowed = sorted(os.sched_getaffinity(0))
    cpu = allowed[0]
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    for length, expected in [(252, 'fc'), (253, 'fdfd00'), (65535, 'fdffff'), (65536, 'fe00000100')]:
        field = serialized_field(bytes(length))
        require(field[:-length].hex() == expected, 'CompactSize boundary')
    with tempfile.TemporaryDirectory(prefix='sitoshi-ov-format-') as work:
        lib, flags = native_library(Path(work))
        handles = {}
        try:
            fixtures = {}
            for suite in SUITES:
                handle = lib.OQS_SIG_new(suite.encode())
                require(handle, suite + ' unavailable in linked liboqs')
                handles[suite] = handle
                fixtures[suite] = [make_fixture(suite, i) for i in range(KEYS)]
                for fixture in fixtures[suite]:
                    check_fixture(lib, handle, fixture)
            for slot in range(KEYS):
                require(len({fixtures[s][slot]['messages'] for s in SUITES}) == 1, 'digests differ between profiles')
            for suite in SUITES:
                require(len({f['pk'] for f in fixtures[suite]}) == KEYS, 'duplicate independent key')
            rows = measure(lib, handles, fixtures)
            pairs = paired_results(rows)
            shapes = {s: {'public_key_B': len(fs[0]['pk']), 'serialized_key_field_B': fs[0]['key_field_B'], 'signature_B': fs[0]['width'], 'key_sha256': [hashlib.sha256(f['pk']).hexdigest() for f in fs]} for s, fs in fixtures.items()}
            version = lib.OQS_version().decode()
        finally:
            for handle in handles.values():
                lib.OQS_SIG_free(handle)
    data = {'status': 'PASS', 'cpu': cpu, 'arch': platform.machine(), 'kernel': platform.release(), 'liboqs': version, 'link_flags': flags, 'cpu_model': next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), 'unknown'), 'profiles': shapes, 'paired_results': pairs, 'samples': rows, 'controls_per_key': ['all signatures accepted', 'last commitment rejected', 'last digest rejected', 'last signature rejected'], 'scope': 'Repeat verification on resident fixtures, one key hash per batch and one commitment comparison per input. Each profile signs the same synthetic payment digests with independently generated keys. CPU includes native key processing inside liboqs. Wire covers disclosed key and signature fields. Derived decimal Mbit/s assumes serial transfer plus one core of verification, without overlap. Peer goodput, full transaction admission, and the F5 forward timing gate are unmeasured.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DATASET.parent, delete=False) as target:
        temporary = Path(target.name)
        try:
            json.dump(data, target, indent=2, allow_nan=False)
            target.write('\n')
            target.flush()
            os.fsync(target.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temporary.read_text()) == data, 'dataset round trip')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'samples': len(rows), 'paired_results': pairs}, allow_nan=False))


if __name__ == '__main__':
    main()
