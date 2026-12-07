"""Measure Falcon signature repetition at fixed digest, key and slot addresses."""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'falcon_signature_repetition_controls.json'
SCHEME = 'Falcon-padded-512'
MODES = ('four_slots', 'replicated_64', 'distinct_64')
ORDERS = tuple(itertools.permutations(MODES))
INPUTS, VERSIONS, SLOTS = 4, 16, 64
SIG_BYTES, STRIDE, PASSES = 666, 704, 4
NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <stddef.h>
#include <stdint.h>
#include <time.h>
struct OQS_SIG;
extern int OQS_SIG_verify(const struct OQS_SIG *, const uint8_t *, size_t,
                          const uint8_t *, size_t, const uint8_t *);
static int sweep(const struct OQS_SIG *alg, const uint8_t *pk, const uint8_t *messages,
                 const uint8_t *bank, size_t stride, size_t siglen, const uint8_t *slot) {
    for (unsigned i = 0; i < 64; ++i) {
        const uint8_t *msg = messages + 32 * (i % 4);
        const uint8_t *sig = bank + stride * slot[i];
        if (OQS_SIG_verify(alg, msg, 32, sig, siglen, pk) != 0) return 0;
    }
    return 1;
}
uint64_t measure(const struct OQS_SIG *alg, const uint8_t *pk, const uint8_t *messages,
                 const uint8_t *bank, size_t stride, size_t siglen,
                 const uint8_t *slot, unsigned passes) {
    struct timespec start, end;
    if (!sweep(alg, pk, messages, bank, stride, siglen, slot)) return 0;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) return 0;
    for (unsigned p = 0; p < passes; ++p)
        if (!sweep(alg, pk, messages, bank, stride, siglen, slot)) return 0;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) return 0;
    int64_t ns = (int64_t)(end.tv_sec - start.tv_sec) * 1000000000LL + end.tv_nsec - start.tv_nsec;
    return ns > 0 ? (uint64_t)ns : 0;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def file_hash(path):
    with open(path, 'rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def digest(key_index, input_index):
    return hashlib.sha256(b'Sitoshi/Falcon/repetition/payment/v1\x00' + bytes((key_index, input_index))).digest()


def make_fixture(key_index):
    messages = [digest(key_index, i) for i in range(INPUTS)]
    with oqs.Signature(SCHEME) as signer:
        key = signer.generate_keypair()
        signatures = [signer.sign(message).hex() for _ in range(VERSIONS) for message in messages]
    return {'public_key': key.hex(), 'messages': [m.hex() for m in messages], 'signatures': signatures}


def validate_fixtures(fixtures):
    require(len(fixtures) == 2 and len({f['public_key'] for f in fixtures}) == 2, 'independent public keys')
    with oqs.Signature(SCHEME) as verifier:
        for k, fixture in enumerate(fixtures):
            key = bytes.fromhex(fixture['public_key'])
            messages = [digest(k, i) for i in range(INPUTS)]
            require(fixture['messages'] == [m.hex() for m in messages], 'input digest mismatch')
            sigs = [bytes.fromhex(s) for s in fixture['signatures']]
            require(len(key) == 897 and len(sigs) == len(set(sigs)) == SLOTS, 'fixture widths or repeated signature')
            for i, sig in enumerate(sigs):
                require(len(sig) == SIG_BYTES and verifier.verify(messages[i % INPUTS], sig, key), 'stock verification failed')
                require(not verifier.verify(messages[(i + 1) % INPUTS], sig, key), 'changed input verified')


def slot_trace(mode):
    return tuple(i % INPUTS if mode == 'four_slots' else i for i in range(SLOTS))


def contents(mode, panel):
    # Each consecutive quartet signs the same four digests with fresh randomness.
    if mode == 'distinct_64':
        return tuple((panel * INPUTS + i) % SLOTS for i in range(SLOTS))
    return tuple(panel * INPUTS + i % INPUTS for i in range(SLOTS))


def check_design():
    require(STRIDE >= SIG_BYTES and STRIDE % 64 == 0, 'slot alignment')
    require(slot_trace('replicated_64') == slot_trace('distinct_64'), 'wide address traces differ')
    for mode in MODES:
        counts = [0] * SLOTS
        trace = slot_trace(mode)
        for panel in range(VERSIONS):
            seen = [contents(mode, panel)[s] for s in trace]
            require(all(sig % INPUTS == i % INPUTS for i, sig in enumerate(seen)), 'digest order')
            require(len(set(seen)) == (SLOTS if mode == 'distinct_64' else INPUTS), 'panel diversity')
            for sig in seen:
                counts[sig] += 1
        require(counts == [VERSIONS] * SLOTS, 'unequal signature multiplicities')


def loaded_liboqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.name.split('.so')[0] == 'liboqs' and path.is_file():
                paths.add(path.resolve())
    require(len(paths) == 1, f'expected one loaded liboqs shared object, found {paths}')
    return paths.pop()


def native_handles(folder, oqs_path):
    source, binary = folder / 'measure.c', folder / 'measure.so'
    source.write_text(NATIVE)
    cc = shutil.which('cc') or shutil.which('gcc')
    require(cc, 'C compiler missing')
    subprocess.run([cc, '-O2', '-std=c11', '-fPIC', '-shared', str(source), str(oqs_path), '-o', str(binary)], check=True)
    library = ct.CDLL(str(oqs_path))
    library.OQS_SIG_new.argtypes = [ct.c_char_p]
    library.OQS_SIG_new.restype = ct.c_void_p
    library.OQS_SIG_free.argtypes = [ct.c_void_p]
    library.OQS_SIG_free.restype = None
    native = ct.CDLL(str(binary))
    native.measure.argtypes = [ct.c_void_p] * 4 + [ct.c_size_t, ct.c_size_t, ct.c_void_p, ct.c_uint]
    native.measure.restype = ct.c_uint64
    return library, native, subprocess.check_output([cc, '--version'], text=True).splitlines()[0]


def measure_key(native, algorithm, fixture, key_index):
    key = ct.create_string_buffer(bytes.fromhex(fixture['public_key']))
    messages = ct.create_string_buffer(bytes.fromhex(''.join(fixture['messages'])))
    sigs = [bytes.fromhex(s) for s in fixture['signatures']]
    storage = ct.create_string_buffer(STRIDE * SLOTS + 63)
    bank = (ct.addressof(storage) + 63) & ~63
    traces = {m: (ct.c_uint8 * SLOTS)(*slot_trace(m)) for m in MODES}
    rows = []
    for r in range(len(ORDERS)):
        for visit in range(VERSIONS):
            panel = (visit + 3 * r + key_index) % VERSIONS
            order = ORDERS[(r + panel + key_index) % len(ORDERS)]
            row = {'key': key_index, 'round': r, 'panel': panel, 'order': list(order), 'cpu_ns': {}}
            for mode in order:
                for slot, sig_index in enumerate(contents(mode, panel)):
                    ct.memmove(bank + slot * STRIDE, sigs[sig_index], SIG_BYTES)
                ns = native.measure(algorithm, key, messages, bank, STRIDE, SIG_BYTES, traces[mode], PASSES)
                require(ns > 0, 'native verification or CPU clock failed')
                row['cpu_ns'][mode] = ns
            rows.append(row)
    return rows


def summarize(rows):
    expected = {(k, r, p) for k in range(2) for r in range(len(ORDERS)) for p in range(VERSIONS)}
    by_round = {}
    for row in rows:
        k, r, p = row['key'], row['round'], row['panel']
        require((k, r, p) in expected, 'duplicate or out-of-range observation')
        expected.remove((k, r, p))
        require(row['order'] == list(ORDERS[(r + p + k) % len(ORDERS)]), 'timing order')
        times = row['cpu_ns']
        require(set(times) == set(MODES) and all(type(v) is int and v > 0 for v in times.values()), 'invalid timing')
        totals = by_round.setdefault((k, r), dict.fromkeys(MODES, 0))
        for mode in MODES:
            totals[mode] += times[mode]
    require(not expected, 'missing panels')
    output = []
    for k in range(2):
        rounds = [by_round[k, r] for r in range(len(ORDERS))]
        result = {'key': k, 'median_ns_per_verify': {m: statistics.median(t[m] for t in rounds) / (VERSIONS * SLOTS * PASSES) for m in MODES}, 'paired': {}}
        for numerator, denominator in [('replicated_64', 'four_slots'), ('distinct_64', 'replicated_64')]:
            ratios = [t[numerator] / t[denominator] for t in rounds]
            result['paired'][numerator + '_over_' + denominator] = {
                'round_ratios': ratios, 'median': statistics.median(ratios),
                'rounds_above_1_05': sum(20 * t[numerator] > 21 * t[denominator] for t in rounds),
                'rounds_below_20_over_21': sum(21 * t[numerator] < 20 * t[denominator] for t in rounds)}
        output.append(result)
    return output


def layout():
    return {'scheme': SCHEME, 'signature_bytes': SIG_BYTES, 'stride_bytes': STRIDE, 'bank_alignment': 64,
            'inputs': INPUTS, 'versions': VERSIONS, 'slots': SLOTS, 'warmup_sweeps': 1, 'timed_sweeps': PASSES}


def replay(path):
    data = json.loads(path.read_text())
    check_design()
    require(data['layout'] == layout(), 'layout mismatch')
    validate_fixtures(data['fixtures'])
    summary = summarize(data['raw'])
    require(data['summary'] == summary, 'stored summary disagrees with raw observations')
    return summary


def collect():
    check_design()
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    try:
        fixtures = [make_fixture(k) for k in range(2)]
        validate_fixtures(fixtures)
        oqs_path = loaded_liboqs()
        with tempfile.TemporaryDirectory() as tmp:
            library, native, compiler = native_handles(Path(tmp), oqs_path)
            algorithm = library.OQS_SIG_new(SCHEME.encode())
            require(algorithm, 'stock Falcon method unavailable')
            try:
                raw = [row for k, fixture in enumerate(fixtures) for row in measure_key(native, algorithm, fixture, k)]
            finally:
                library.OQS_SIG_free(algorithm)
        require(os.sched_getaffinity(0) == {cpu}, 'affinity changed')
        model = next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), platform.machine())
        data = {'layout': layout(), 'scope': 'Stock post-resolution verify on synthetic four-input digests. One host. No consensus pricing or physical peer evidence.',
                'host': {'machine': platform.machine(), 'model': model, 'kernel': platform.release(), 'cpu': cpu,
                         'compiler': compiler, 'liboqs_sha256': file_hash(oqs_path), 'source_sha256': file_hash(__file__)},
                'fixtures': fixtures, 'raw': raw, 'summary': summarize(raw)}
    finally:
        os.sched_setaffinity(0, allowed)
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATA.parent, suffix='.tmp', delete=False) as output:
        staged = Path(output.name)
    try:
        staged.write_text(json.dumps(data, sort_keys=True) + '\n')
        summary = replay(staged)
        os.replace(staged, DATA)
    finally:
        staged.unlink(missing_ok=True)
    return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path, metavar='DATASET')
    args = parser.parse_args()
    summary = replay(args.replay) if args.replay else collect()
    print(json.dumps({'status': 'PASS', 'dataset': str(args.replay or DATA.relative_to(ROOT)), 'summary': summary}))
