"""Measure when a short MAYO signature repays one key disclosure per sweep.

Run from the repository root. Fixture generation uses liboqs-python. Timing
covers the native scalar liboqs verification loop, including its public-key
processing on every call. Each wallet represents a separate transaction. The
weight model counts inputs only and uses the adopted ML-DSA R6.8 framing as
its anchor. MAYO pricing is a sensitivity calculation for this host.
"""
import argparse
import ctypes as ct
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile

import oqs


NAMES = ('ML-DSA-44', 'Falcon-padded-512', 'MAYO-1', 'MAYO-2')
WALLETS = 16
STRIDE = 64
SIZES = (1, 2, 4, 8, 16, 32, 64)
ROUNDS = 8
ADOPTED = {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446}
NATIVE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <oqs/oqs.h>
#include <stdint.h>
#include <time.h>

const char *library_file(void) {
    Dl_info info;
    return dladdr((void *)OQS_SIG_verify, &info) ? info.dli_fname : 0;
}
const char *library_version(void) { return OQS_version(); }

int replay(const char *name, const unsigned char *pk, size_t pk_bytes,
           const unsigned char *messages, const unsigned char *signatures,
           size_t sig_bytes, size_t wallets, size_t stride, size_t take,
           uint64_t *elapsed) {
    struct timespec begin, end;
    OQS_SIG *method = OQS_SIG_new(name);
    if (!method) return -1;
    int result = -2;
    if (method->length_public_key != pk_bytes || method->length_signature != sig_bytes ||
        !take || take > stride || !wallets) goto done;
    result = -3;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &begin)) goto done;
    for (size_t w = 0; w < wallets; ++w) {
        const unsigned char *key = pk + w * pk_bytes;
        for (size_t i = 0; i < take; ++i) {
            size_t record = w * stride + i;
            if (OQS_SIG_verify(method, messages + record * 32, 32,
                               signatures + record * sig_bytes, sig_bytes, key) != OQS_SUCCESS) {
                result = 1;
                goto done;
            }
        }
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) goto done;
    *elapsed = (uint64_t)((int64_t)(end.tv_sec - begin.tv_sec) * 1000000000LL +
                          end.tv_nsec - begin.tv_nsec);
    result = 0;
done:
    OQS_SIG_free(method);
    return result;
}
'''


def build(directory):
    source = directory / 'replay.c'
    library = directory / 'replay.so'
    source.write_text(NATIVE)
    args = ['cc', '-std=c11', '-O3', '-Wall', '-Wextra', '-shared', '-fPIC', str(source),
            '-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib',
            '-loqs', '-ldl', '-pthread', '-o', str(library)]
    subprocess.run(args, check=True)
    native = ct.CDLL(str(library))
    native.library_file.restype = ct.c_char_p
    native.library_version.restype = ct.c_char_p
    p, n = ct.c_char_p, ct.c_size_t
    native.replay.argtypes = [p, p, n, p, p, n, n, n, n, ct.POINTER(ct.c_uint64)]
    native.replay.restype = ct.c_int
    return native


def field_size(size):
    if not 0 <= size <= 0xffffffffffffffff:
        raise ValueError('field size outside CompactSize range')
    for limit, prefix in ((253, 1), (65536, 3), (1 << 32, 5)):
        if size < limit:
            return prefix + size
    return 9 + size


def input_cost(pk_size, sig_size, take, floor):
    # The 235 WU include the input and common witness framing. The R6.8
    # fixtures differ by exactly one CompactSize-prefixed disclosed key.
    common = 2658 - field_size(2420)
    reference = common + field_size(sig_size)
    disclosure = reference + field_size(pk_size)
    return {'disclosure_raw_WU': disclosure, 'reference_raw_WU': reference,
            'sweep_input_raw_WU': disclosure + (take - 1) * reference,
            'sweep_input_charged_WU': max(disclosure, floor) + (take - 1) * max(reference, floor)}


def fixtures(name, messages):
    public_keys, signatures = [], []
    for wallet in range(WALLETS):
        with oqs.Signature(name) as signer:
            key = signer.generate_keypair()
            public_keys.append(key)
            for item in range(STRIDE):
                index = wallet * STRIDE + item
                signatures.append(signer.sign(messages[32 * index:32 * (index + 1)]))
    if len(set(public_keys)) != WALLETS:
        raise ValueError(f'{name}: duplicate fixture key')
    pk_lengths = {len(key) for key in public_keys}
    sig_lengths = {len(signature) for signature in signatures}
    if len(pk_lengths) != 1 or len(sig_lengths) != 1:
        raise ValueError(f'{name}: fixed-width replay requires fixed-width fixtures')
    return b''.join(public_keys), pk_lengths.pop(), b''.join(signatures), sig_lengths.pop()


def replay(native, name, corpus, messages, take, expected=0):
    keys, pk_size, signatures, sig_size = corpus
    elapsed = ct.c_uint64()
    result = native.replay(name.encode(), keys, pk_size, messages, signatures, sig_size,
                           WALLETS, STRIDE, take, ct.byref(elapsed))
    if result != expected or (expected == 0 and elapsed.value == 0):
        raise RuntimeError(f'{name}: replay returned {result}, expected {expected}, time {elapsed.value}')
    return elapsed.value


def median_ratio(candidate, baseline):
    return statistics.median([Fraction(a, b) for a, b in zip(candidate, baseline)])


def ceil_fraction(value):
    return -(-value.numerator // value.denominator)


def evaluate(native):
    if input_cost(1312, 2420, 2, 3256) != {
        'disclosure_raw_WU': 3973, 'reference_raw_WU': 2658,
        'sweep_input_raw_WU': 6631, 'sweep_input_charged_WU': 7229}:
        raise ValueError('R6.8 reference fixture mismatch')
    if [field_size(x) - x for x in (252, 253, 65535, 65536)] != [1, 3, 3, 5]:
        raise ValueError('CompactSize boundary mismatch')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    digests = [hashlib.sha256(b'Sitoshi/mayo-sweep/v1' + w.to_bytes(2, 'big') +
               i.to_bytes(2, 'big')).digest() for w in range(WALLETS) for i in range(STRIDE)]
    if len(set(digests)) != len(digests):
        raise ValueError('duplicate fixture message')
    messages = b''.join(digests)
    altered = bytes([messages[0] ^ 1]) + messages[1:]
    corpus = {name: fixtures(name, messages) for name in NAMES}
    for name, records in corpus.items():
        replay(native, name, records, messages, STRIDE)
        replay(native, name, records, altered, 1, expected=1)
        keys, pk_size, sigs, sig_size = records
        rotated = keys[pk_size:] + keys[:pk_size]
        replay(native, name, (rotated, pk_size, sigs, sig_size), messages, 1, expected=1)

    cells = []
    for take in SIZES:
        samples = {name: [] for name in NAMES}
        for name in NAMES:
            replay(native, name, corpus[name], messages, take)
        orders = []
        for trial in range(ROUNDS):
            shift = trial % len(NAMES)
            order = NAMES[shift:] + NAMES[:shift]
            if trial >= len(NAMES):
                order = order[::-1]
            orders.append(list(order))
            for name in order:
                samples[name].append(replay(native, name, corpus[name], messages, take))
        cells.append({'inputs_per_wallet': take, 'round_orders': orders, 'thread_ns': samples})

    # Each candidate gets ONE floor across the grid. A locally favorable
    # sweep size cannot independently lower its price. This is empirical.
    floors = dict(ADOPTED)
    ratios = {}
    for name in NAMES:
        series = [median_ratio(cell['thread_ns'][name], cell['thread_ns']['ML-DSA-44']) for cell in cells]
        ratios[name] = [float(value) for value in series]
        if name not in floors:
            floors[name] = ceil_fraction(ADOPTED['ML-DSA-44'] * max(series))
    for cell in cells:
        take = cell['inputs_per_wallet']
        cell['cost'] = {name: input_cost(corpus[name][1], corpus[name][3], take, floors[name]) for name in NAMES}
    wins = {}
    for candidate in ('MAYO-1', 'MAYO-2'):
        wins[candidate] = {}
        for stock in ADOPTED:
            winning = []
            for cell in cells:
                candidate_cost, stock_cost = cell['cost'][candidate], cell['cost'][stock]
                if all(candidate_cost[key] < stock_cost[key] for key in ('sweep_input_raw_WU', 'sweep_input_charged_WU')):
                    winning.append(cell['inputs_per_wallet'])
            wins[candidate][stock] = {'first_tested': min(winning, default=None), 'all_tested_wins': winning}
    lib = Path(os.fsdecode(native.library_file())).resolve(strict=True)
    return {'status': 'PASS', 'cpu': cpu, 'platform': platform.platform(), 'machine': platform.machine(),
            'cpu_model': next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), None),
            'liboqs': native.library_version().decode(), 'library_sha256': hashlib.sha256(lib.read_bytes()).hexdigest(),
            'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
            'wallets': WALLETS, 'sizes': list(SIZES), 'paired_rounds': ROUNDS,
            'fixture': 'Fresh independent keys per algorithm. Same synthetic 32-byte messages across algorithms. Each sweep uses one wallet key.',
            'coverage': 'Native warm scalar verification. R6.8 input-only weight model assumes identical framing for candidate rows. Transaction overhead, signer security, cold IBD and row admission are outside this measurement.',
            'pricing': 'ML-DSA and Falcon use adopted floors. Each candidate uses ceil(3256 times its largest per-size median paired CPU ratio to stock ML-DSA). This empirical floor is specific to this host and corpus.',
            'fixture_sizes': {n: {'pk_B': c[1], 'sig_B': c[3], 'signed_inputs': WALLETS * STRIDE,
                                  'public_fixture_sha256': hashlib.sha256(c[0] + messages + c[2]).hexdigest()} for n, c in corpus.items()},
            'median_paired_ratios_to_mldsa': ratios, 'per_input_floor_WU': floors,
            'strict_wins_over_adopted': wins, 'cells': cells}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    destination = parser.parse_args().output
    with tempfile.TemporaryDirectory(prefix='sitoshi-mayo-sweep-') as directory:
        result = evaluate(build(Path(directory)))
    destination.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=destination.parent, delete=False) as handle:
        temporary = Path(handle.name)
        try:
            json.dump(result, handle, indent=2, allow_nan=False)
            handle.write('\n')
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        if json.loads(temporary.read_text()) != result:
            raise ValueError('dataset readback mismatch')
        os.replace(temporary, destination)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(destination), 'floor_WU': result['per_input_floor_WU'],
                      'strict_wins': result['strict_wins_over_adopted']}))


if __name__ == '__main__':
    main()
