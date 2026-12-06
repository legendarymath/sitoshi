"""Measure the fixture working set of the W3 SLH-DSA reference on Linux."""

import argparse
import ctypes as ct
import hashlib
import itertools
import json
import multiprocessing
import os
from pathlib import Path
import platform
import random
import subprocess
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor


GROUP = 16
GROUPS = 31
COUNT = GROUP * GROUPS
PK = 32
MSG = 32
SIG = 7856
STRIDE = PK + MSG + SIG
MODES = ('cycle16', 'expanded16', 'distinct496')
DATA = Path(__file__).resolve().parents[2] / 'benchmarks/slh128s_reference_fixture_working_set.json'

NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
typedef struct {
    uint8_t pk[32];
    uint8_t msg[32];
    uint8_t sig[7856];
} record;
_Static_assert(sizeof(record) == 7920, "fixture stride");

int check_panel(verify_fn verify, const OQS_SIG *algorithm,
                const record *records, const uint16_t *indices, size_t count) {
    int accepted = 0;
    for (size_t i = 0; i < count; ++i) {
        const record *r = &records[indices[i]];
        accepted += verify(algorithm, r->msg, sizeof(r->msg), r->sig,
                           sizeof(r->sig), r->pk) == 0;
    }
    return accepted;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def choose_scheme():
    import oqs
    names = oqs.get_enabled_sig_mechanisms()
    for wanted in ('SLHDSAPURESHA2128S', 'SLHDSASHA2128S'):
        for name in names:
            if ''.join(c for c in name.upper() if c.isalnum()) == wanted:
                return name
    raise RuntimeError('The pure FIPS 205 SHA2-128s algorithm is required')


def make_group(job):
    import oqs
    scheme, group = job
    records = []
    for slot in range(GROUP):
        index = group * GROUP + slot
        message = hashlib.sha256(b'Sitoshi SLH reference working set v1' + index.to_bytes(4, 'big')).digest()
        with oqs.Signature(scheme) as signer:
            public_key = signer.generate_keypair()
            signature = signer.sign(message)
        require((len(public_key), len(message), len(signature)) == (PK, MSG, SIG), 'Unexpected fixture shape')
        records.append(public_key + message + signature)
    return b''.join(records)


def library_path():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and fields[5].startswith('/'):
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    require(len(paths) == 1, f'Expected one mapped liboqs shared object, found {paths}')
    return paths.pop()


def schedule():
    permutations = list(itertools.permutations(MODES))
    for sweep in range(2):
        groups = list(range(GROUPS))
        random.Random(1883 + sweep).shuffle(groups)
        for group in groups:
            order = permutations[group % len(permutations)]
            yield sweep, group, list(reversed(order) if sweep else order)


def measure(helper, lib, scheme, full):
    pointer = ct.c_void_p
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = pointer
    lib.OQS_SIG_free.argtypes = [pointer]
    lib.OQS_SIG_free.restype = None
    verify = ct.cast(lib.OQS_SIG_verify, pointer)
    run = helper.check_panel
    run.argtypes = [pointer, pointer, pointer, ct.POINTER(ct.c_uint16), ct.c_size_t]
    run.restype = ct.c_int
    slots = ct.c_uint16 * COUNT
    sequential = slots(*range(COUNT))
    cycling = slots(*(i % GROUP for i in range(COUNT)))
    arena = ct.create_string_buffer(len(full))
    algorithm = lib.OQS_SIG_new(scheme.encode('ascii'))
    require(algorithm, 'Native algorithm allocation failed')
    try:
        wrong = bytearray(full)
        for i in range(COUNT):
            wrong[i * STRIDE + PK] ^= 1
        ct.memmove(arena, bytes(wrong), len(full))
        negative = run(verify, algorithm, arena, sequential, COUNT)
        ct.memmove(arena, full, len(full))
        positive = run(verify, algorithm, arena, sequential, COUNT)
        require((positive, negative) == (COUNT, 0), 'Native signature controls failed')
        rows = []
        for sweep, group, order in schedule():
            start = group * GROUP * STRIDE
            repeated = full[start:start + GROUP * STRIDE] * GROUPS
            distinct = full[start:] + full[:start]
            samples = {}
            for mode in order:
                payload = distinct if mode == 'distinct496' else repeated
                indices = cycling if mode == 'cycle16' else sequential
                # Give every run the same destination address and full-size warm copy.
                ct.memmove(arena, payload, len(full))
                begin = time.thread_time_ns()
                accepted = run(verify, algorithm, arena, indices, COUNT)
                elapsed = time.thread_time_ns() - begin
                require(accepted == COUNT, f'Valid signature rejected in {mode}')
                samples[mode] = elapsed
            rows.append({'sweep': sweep, 'group': group, 'order': order, 'thread_ns': samples})
        return rows, {'valid_accepted': positive, 'changed_message_accepted': negative}
    finally:
        lib.OQS_SIG_free(algorithm)


def summarize(rows):
    totals = {mode: sum(row['thread_ns'][mode] for row in rows) for mode in MODES}
    return {
        'total_thread_ns': totals,
        'mean_ns_per_check': {mode: value / (COUNT * len(rows)) for mode, value in totals.items()},
        'expanded16_over_cycle16': totals['expanded16'] / totals['cycle16'],
        'distinct496_over_expanded16': totals['distinct496'] / totals['expanded16'],
        'distinct496_over_cycle16': totals['distinct496'] / totals['cycle16'],
    }


def validate(report):
    require(report['schema'] == 'sitoshi.slh128s.reference-working-set.v1', 'Wrong dataset schema')
    require(report['native_controls'] == {'valid_accepted': COUNT, 'changed_message_accepted': 0}, 'Invalid controls')
    hashes = report['record_sha256']
    require(len(hashes) == COUNT and len(set(hashes)) == COUNT, 'Fixture manifest count')
    require(all(len(bytes.fromhex(h)) == 32 for h in hashes), 'Invalid fixture digest')
    require(report['distinct_public_keys'] == COUNT, 'Repeated public key')
    require(len(report['timing_affinity']) == 1, 'Timing affinity was not singleton')
    require(report['source_sha256'] == digest(Path(__file__).read_bytes()), 'Dataset source mismatch')
    rows = report['rounds']
    expected = list(schedule())
    require(len(rows) == len(expected), 'Incomplete timing schedule')
    visits = {mode: [0] * COUNT for mode in MODES}
    for row, (sweep, group, order) in zip(rows, expected):
        require((row['sweep'], row['group'], row['order']) == (sweep, group, order), 'Timing order mismatch')
        sample = row['thread_ns']
        require(set(sample) == set(MODES) and all(type(x) is int and x > 0 for x in sample.values()), 'Invalid timer row')
        for i in range(COUNT):
            visits['distinct496'][(group * GROUP + i) % COUNT] += 1
            for mode in ('cycle16', 'expanded16'):
                visits[mode][group * GROUP + i % GROUP] += 1
    require(all(counts == [len(rows)] * COUNT for counts in visits.values()), 'Unbalanced fixture use')
    require(report['summary'] == summarize(rows), 'Raw samples disagree with summary')


def collect():
    scheme = choose_scheme()
    shared = library_path()
    cpus = sorted(os.sched_getaffinity(0))
    workers = min(8, len(cpus))
    with ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context('spawn')) as pool:
        full = b''.join(pool.map(make_group, ((scheme, g) for g in range(GROUPS))))
    require(len(full) == COUNT * STRIDE, 'Short fixture bank')
    public_keys = {full[i:i + PK] for i in range(0, len(full), STRIDE)}
    require(len(public_keys) == COUNT, 'Fixture bank contains repeated keys')
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'panel.c'
        binary = Path(tmp) / 'panel.so'
        source.write_text(NATIVE, encoding='ascii')
        subprocess.run(['cc', '-std=c11', '-O2', '-fPIC', '-shared', str(source), '-o', str(binary)], check=True)
        os.sched_setaffinity(0, {cpus[0]})
        try:
            affinity = sorted(os.sched_getaffinity(0))
            require(affinity == [cpus[0]], 'Could not pin timing thread')
            rows, controls = measure(ct.CDLL(str(binary)), ct.CDLL(str(shared)), scheme, full)
        finally:
            os.sched_setaffinity(0, cpus)
    cpu_model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
    return {
        'schema': 'sitoshi.slh128s.reference-working-set.v1',
        'reference': 'SIT-BIP-0001 W3.1 / W3.2, SLH-DSA homogeneous verification component',
        'scheme': scheme, 'cpu_model': cpu_model, 'machine': platform.machine(),
        'timing_affinity': affinity, 'fixture_workers': workers, 'clock': 'thread_time_ns',
        'liboqs_file': shared.name, 'liboqs_sha256': digest(shared.read_bytes()),
        'source_sha256': digest(Path(__file__).read_bytes()), 'distinct_public_keys': len(public_keys),
        'record_layout_bytes': {'public_key': PK, 'message': MSG, 'signature': SIG},
        'record_sha256': [digest(full[i:i + STRIDE]) for i in range(0, len(full), STRIDE)],
        'native_controls': controls, 'rounds': rows, 'summary': summarize(rows),
        'scope': 'Warm stock verification of 32-byte messages on one host. Each timed call includes one Python-to-C transition. Signing, buffer copies, transaction parsing and sighash construction are outside the timers. Ratios describe this corpus and do not qualify a W3 host.',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Validate the saved schedule and recompute its totals')
    args = parser.parse_args()
    if not args.check:
        report = collect()
        validate(report)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=DATA.parent, suffix='.tmp', delete=False) as out:
            temporary = Path(out.name)
        try:
            temporary.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
            validate(json.loads(temporary.read_bytes()))
            os.replace(temporary, DATA)
        finally:
            temporary.unlink(missing_ok=True)
    raw = DATA.read_bytes()
    saved = json.loads(raw)
    validate(saved)
    print(json.dumps({'status': 'PASS', 'action': 'dataset_check' if args.check else 'native_measurement',
                      'dataset': 'benchmarks/' + DATA.name, 'sha256': digest(raw), 'summary': saved['summary']}))


if __name__ == '__main__':
    main()
