"""Measure warm single-thread TapSighash construction plus native PQ verification.

Run from the repository root with python3 implementation/consensus/pq_batch_signed_input_cpu.py.
The script-path fixtures use one key commitment per input and detached signatures.
Script execution, UTXO lookup and construction of the five transaction hashes are outside the timer.
"""
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import statistics
import struct
import subprocess
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_batch_signed_input_cpu.json'
ARMS = ('per_input', 'shared_prefix', 'precomputed_digest')
NATIVE = r'''
#include <openssl/sha.h>
#include <stddef.h>
#include <stdint.h>

typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

int run_inputs(const OQS_SIG *scheme, verify_fn verify, unsigned arm,
               unsigned repeats, unsigned count, const uint8_t *prefix,
               size_t prefix_len, const uint8_t *tails, const uint8_t *digests,
               const uint8_t *keys, size_t key_len, const uint8_t *signatures,
               size_t signature_len) {
    SHA256_CTX tag_state;
    if (arm > 2 || !count || !repeats) return -2;
    if (arm != 2) {
        uint8_t tag[32];
        SHA256((const uint8_t *)"TapSighash", 10, tag);
        SHA256_Init(&tag_state);
        SHA256_Update(&tag_state, tag, sizeof(tag));
        SHA256_Update(&tag_state, tag, sizeof(tag));
    }
    for (unsigned pass = 0; pass < repeats; ++pass) {
        SHA256_CTX shared;
        if (arm == 1) {
            shared = tag_state;
            SHA256_Update(&shared, prefix, prefix_len);
        }
        for (unsigned i = 0; i < count; ++i) {
            uint8_t computed[32];
            const uint8_t *message = digests + 32 * i;
            if (arm != 2) {
                SHA256_CTX local;
                if (arm == 0) {
                    local = tag_state;
                    SHA256_Update(&local, prefix, prefix_len);
                } else {
                    local = shared;
                }
                SHA256_Update(&local, tails + 41 * i, 41);
                SHA256_Final(computed, &local);
                message = computed;
            }
            if (verify(scheme, message, 32, signatures + signature_len * i,
                       signature_len, keys + key_len * i) != 0) return -1;
        }
    }
    return (int)(count * repeats);
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(name, data):
    tag = sha(name.encode('ascii'))
    return sha(tag + tag + data)


def u32(value):
    return struct.pack('<I', value)


def fixture(name, count):
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(name)) for _ in range(count)]
        keys = [signer.generate_keypair() for signer in signers]
        require(len(set(keys)) == count, 'duplicate fixture key')
        # Opaque single-leaf commitments for digest fixtures. This harness does not run a script VM.
        leaves = [tagged('TapLeaf', bytes([0xc0, 33, 32]) + sha(key)) for key in keys]
        scripts = [bytes([34, 0x52, 32]) + leaf for leaf in leaves]
        prevouts = b''.join(sha(b'fixture-prevout' + u32(i)) + u32(0) for i in range(count))
        amounts = struct.pack('<Q', 100000) * count
        sequences = u32(0xfffffffd) * count
        outputs = b''.join(struct.pack('<Q', 99000) + bytes([34, 0x51, 32]) + sha(b'dest' + u32(i)) for i in range(count))
        # Epoch, SIGHASH_DEFAULT, version, locktime, five BIP341 hashes, spend_type=2.
        prefix = bytes(2) + u32(2) + u32(0) + b''.join(map(sha, (prevouts, amounts, b''.join(scripts), sequences, outputs))) + bytes([2])
        tails = [u32(i) + leaf + bytes([0]) + u32(0xffffffff) for i, leaf in enumerate(leaves)]
        messages = [tagged('TapSighash', prefix + tail) for tail in tails]
        signatures = [signer.sign(message) for signer, message in zip(signers, messages)]
        require(all(signer.verify(msg, sig, key) for signer, msg, sig, key in zip(signers, messages, signatures, keys)), 'Python verification')
    require(len(prefix) == 171 and all(len(tail) == 41 for tail in tails), 'sighash field widths')
    require(len(set(messages)) == count, 'duplicate input digest')
    require(len(set(map(len, keys))) == len(set(map(len, signatures))) == 1, 'fixed-width native arrays required')
    return (prefix, len(prefix), b''.join(tails), b''.join(messages), b''.join(keys), len(keys[0]), b''.join(signatures), len(signatures[0]))


def load_oqs():
    # Bind the benchmark to the very same shared object that generated the keys.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs' and '.so' in fields[5]:
            paths.add(Path(fields[5]).resolve())
    require(len(paths) == 1, f'expected one mapped liboqs, got {paths}')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    return path, lib


def flip_last(data):
    return data[:-1] + bytes([data[-1] ^ 1])


def measure(native, lib, name, count):
    args = fixture(name, count)
    scheme = lib.OQS_SIG_new(name.encode())
    require(scheme, f'unavailable native scheme {name}')
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    try:
        def run(arm, repeats, fields=args):
            return native(scheme, verify, arm, repeats, count, *fields)

        for arm in range(3):
            require(run(arm, 1) == count, f'{name} native positive control {arm}')
            # Change only the last input's sighash extension or its precomputed digest.
            bad = list(args)
            field = 3 if arm == 2 else 2
            bad[field] = flip_last(bad[field])
            require(run(arm, 1, bad) == -1, f'{name} changed message accepted by arm {arm}')
        bad = list(args)
        bad[0] = flip_last(bad[0])
        require(all(run(arm, 1, bad) == -1 for arm in (0, 1)), 'changed common prefix accepted')
        repeats = 256 // count
        samples = []
        for order in list(itertools.permutations(range(3))) * 2:
            elapsed = {}
            for arm in order:
                start = time.thread_time_ns()
                verified = run(arm, repeats)
                delta = time.thread_time_ns() - start
                require(verified == count * repeats and delta > 0, 'timed verification failed')
                elapsed[ARMS[arm]] = delta
            samples.append({'order': [ARMS[i] for i in order], 'thread_cpu_ns': elapsed})
        times = [row['thread_cpu_ns'] for row in samples]
        ratios = [t['shared_prefix'] / t['per_input'] for t in times]
        savings = [(t['per_input'] - t['shared_prefix']) / (count * repeats) for t in times]
        return {'scheme': name, 'inputs': count, 'transactions_per_arm_per_round': repeats,
                'fixture_sha256': sha(b''.join(args[i] for i in (0, 2, 3, 4, 6))).hex(),
                'public_key_B': args[5], 'signature_B': args[7], 'samples': samples,
                'median_ns_per_input': {a: statistics.median(t[a] for t in times) / (count * repeats) for a in ARMS},
                'median_paired_shared_over_per_input': statistics.median(ratios),
                'median_paired_ns_saved_per_input': statistics.median(savings),
                'shared_faster_rounds': sum(r < 1 for r in ratios)}
    finally:
        lib.OQS_SIG_free(scheme)


def save(report):
    payload = (json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        temp = Path(out.name)
    try:
        temp.write_bytes(payload)
        require(json.loads(temp.read_bytes()) == report, 'dataset round trip failed')
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    return sha(payload).hex()


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'pin failed')
    oqs_path, lib = load_oqs()
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / 'signed_inputs.c'
        binary = Path(directory) / 'signed_inputs.so'
        source.write_text(NATIVE)
        flags = ['-O3', '-std=c11', '-fPIC', '-shared', '-Wno-deprecated-declarations']
        subprocess.run(['cc', *flags, str(source), '-o', str(binary), '-lcrypto'], check=True)
        module = ct.CDLL(str(binary))
        native = module.run_inputs
        ptr, buf, size, uint = ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_uint
        native.argtypes = [ptr, ptr, uint, uint, uint, buf, size, buf, buf, buf, size, buf, size]
        native.restype = ct.c_int
        cases = [measure(native, lib, name, count) for name in ('Falcon-padded-512', 'ML-DSA-44') for count in (1, 16, 64)]
    report = {'status': 'PASS', 'cpu_id': cpu, 'platform': platform.platform(),
              'cpu_model': next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), 'unreported'),
              'clock': 'thread_time_ns', 'liboqs_version': lib.OQS_version().decode(),
              'liboqs_sha256': sha(oqs_path.read_bytes()).hex(), 'compiler_flags': flags,
              'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
              'scope': 'Warm repeated signed fixtures, one distinct key per input, detached native verification. Tag state initialized once per timed call on both hashing paths. Shared prefix rebuilt per transaction. Five precomputed transaction hashes. Excludes script execution, transaction parsing, key lookup and relay.',
              'cases': cases}
    digest = save(report)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': digest,
                      'results': [{k: row[k] for k in ('scheme', 'inputs', 'median_paired_shared_over_per_input', 'median_paired_ns_saved_per_input', 'shared_faster_rounds')} for row in cases]}))


if __name__ == '__main__':
    main()
