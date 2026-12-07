"""Measure signed-input locality and transaction-scoped public-key storage.

Run from any directory with Python 3, a C compiler and shared liboqs.
Only public fixtures enter the dataset. --corpus-from reuses those exact bytes.
"""
import argparse
from collections import Counter
import ctypes as ct
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
DEFAULT = ROOT / 'benchmarks/pq_transaction_verifier_working_set.json'
SCHEMA = 'sitoshi.pq-transaction-working-set.v1'
TXS, INPUTS, REPEATS, ROUNDS = 16, 4, 8, 8
COUNT = TXS * INPUTS
SUITES = {
    'ML-DSA-44': (1312, 2420, ['ML-DSA-44']),
    'Falcon-padded-512': (897, 666, ['Falcon-padded-512']),
    'SLH-DSA-SHA2-128s': (32, 7856, ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s']),
}
CELLS = ('four/copied', 'four/shared', 'all/copied', 'all/shared')
ORDERS = ((0, 1, 3, 2), (1, 2, 0, 3), (2, 3, 1, 0), (3, 0, 2, 1))
C_SOURCE = r'''
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdlib.h>

void bench_init(void) { OQS_init(); }
const char *bench_version(void) { return OQS_version(); }
OQS_SIG *bench_open(const char *name) { return OQS_SIG_new(name); }
void bench_close(OQS_SIG *s) { OQS_SIG_free(s); }
size_t bench_pk(const OQS_SIG *s) { return s->length_public_key; }
size_t bench_sig(const OQS_SIG *s) { return s->length_signature; }

int bench_enroll(const OQS_SIG *s, uint8_t *pk, uint8_t *sigs, const uint8_t *messages) {
    uint8_t *sk = malloc(s->length_secret_key);
    if (!sk) return 0;
    int ok = OQS_SIG_keypair(s, pk, sk) == OQS_SUCCESS;
    for (size_t i = 0; ok && i < 4; ++i) {
        size_t used = 0;
        ok = OQS_SIG_sign(s, sigs + i * s->length_signature, &used,
                          messages + 32 * i, 32, sk) == OQS_SUCCESS;
        ok = ok && used == s->length_signature;
    }
    OQS_MEM_secure_free(sk, s->length_secret_key);
    return ok;
}

size_t bench_verify(const OQS_SIG *s, const uint8_t *keys, const uint8_t *key_index,
                    const uint8_t *sigs, const uint8_t *messages,
                    const uint8_t *visits, size_t n) {
    size_t accepted = 0;
    for (size_t i = 0; i < n; ++i) {
        size_t f = visits[i];
        const uint8_t *pk = keys + (size_t)key_index[f] * s->length_public_key;
        accepted += OQS_SIG_verify(s, messages + 32 * f, 32,
                                   sigs + f * s->length_signature, s->length_signature,
                                   pk) == OQS_SUCCESS;
    }
    return accepted;
}
'''


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def corpus_hash(panel):
    return digest(json.dumps(panel, sort_keys=True, separators=(',', ':')).encode())


def messages(suite):
    domain = b'Sitoshi/PQ-working-set/v1\0' + suite.encode() + b'\0'
    return b''.join(hashlib.sha256(domain + bytes((tx, vin))).digest()
                    for tx in range(TXS) for vin in range(INPUTS))


def build(directory):
    src = Path(directory) / 'bench.c'
    src.write_text(C_SOURCE, encoding='ascii')
    darwin = sys.platform == 'darwin'
    binary = Path(directory) / ('bench.dylib' if darwin else 'bench.so')
    flags = ['-loqs']
    if shutil.which('pkg-config'):
        probe = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if probe.returncode == 0:
            flags = shlex.split(probe.stdout)
    cc = shlex.split(os.environ.get('CC', 'cc'))
    subprocess.run(cc + ['-O2', '-std=c11', '-fPIC', '-dynamiclib' if darwin else '-shared',
                         str(src), '-o', str(binary)] + flags + ['-pthread'], check=True)
    lib = ct.CDLL(str(binary))
    ptr, buf, size = ct.c_void_p, ct.c_char_p, ct.c_size_t
    bindings = {
        'init': (None, []), 'version': (buf, []), 'open': (ptr, [buf]),
        'close': (None, [ptr]), 'pk': (size, [ptr]), 'sig': (size, [ptr]),
        'enroll': (ct.c_int, [ptr, buf, buf, buf]),
        'verify': (size, [ptr, buf, buf, buf, buf, buf, size]),
    }
    for name, (result, args) in bindings.items():
        fn = getattr(lib, 'bench_' + name)
        fn.restype, fn.argtypes = result, args
    lib.bench_init()
    return lib


def suite_open(lib, name, required):
    pk, sig, aliases = SUITES[name]
    for alias in aliases:
        if required is not None and alias != required:
            continue
        handle = lib.bench_open(alias.encode())
        if handle:
            if (lib.bench_pk(handle), lib.bench_sig(handle)) == (pk, sig):
                return handle, alias
            lib.bench_close(handle)
            raise ValueError(f'unexpected dimensions for {alias}')
    raise RuntimeError(f'liboqs lacks required suite {required or name}')


def enroll(lib, handle, name, alias):
    pk_size, sig_size, _ = SUITES[name]
    msg = messages(name)
    keys, signatures = [], []
    for tx in range(TXS):
        pk = ct.create_string_buffer(pk_size)
        sigs = ct.create_string_buffer(INPUTS * sig_size)
        start = tx * INPUTS * 32
        require(lib.bench_enroll(handle, pk, sigs, msg[start:start + INPUTS * 32]) == 1, 'enrollment failed')
        keys.append(pk.raw.hex())
        signatures.extend(sigs.raw[i:i + sig_size].hex() for i in range(0, len(sigs), sig_size))
    return {'algorithm': alias, 'keys': keys, 'signatures': signatures}


def decode(items, count, width):
    require(isinstance(items, list) and len(items) == count, 'wrong fixture count')
    require(all(isinstance(x, str) and len(x) == 2 * width for x in items), 'wrong hex width')
    values = [bytes.fromhex(x) for x in items]
    require(all(x.hex() == y for x, y in zip(values, items)), 'noncanonical hex')
    return values


def schedules(round_id):
    # Change traversal each round while retaining transaction locality in both arms.
    order = sorted(range(TXS), key=lambda tx: hashlib.sha256(bytes((round_id, tx))).digest())
    groups = [bytes(tx * INPUTS + (vin + round_id) % INPUTS for vin in range(INPUTS)) for tx in order]
    visits = {'four': b''.join(g * REPEATS for g in groups), 'all': b''.join(groups) * REPEATS}
    expected = Counter({i: REPEATS for i in range(COUNT)})
    require(all(Counter(v) == expected for v in visits.values()), 'unbalanced fixture visits')
    return visits


def runner(lib, handle, name, panel):
    pk_size, sig_size, _ = SUITES[name]
    keys = decode(panel['keys'], TXS, pk_size)
    require(len(set(keys)) == TXS, 'duplicate enrolled keys')
    signatures = b''.join(decode(panel['signatures'], COUNT, sig_size))
    msg = messages(name)
    layouts = {
        'shared': (b''.join(keys), bytes(i // INPUTS for i in range(COUNT))),
        'copied': (b''.join(k for k in keys for _ in range(INPUTS)), bytes(range(COUNT))),
    }
    def run(layout, visits, payload=msg):
        backing, index = layouts[layout]
        return lib.bench_verify(handle, backing, index, signatures, payload, visits, len(visits))
    linear = bytes(range(COUNT))
    changed = b''.join(bytes((msg[i] ^ 1,)) + msg[i + 1:i + 32] for i in range(0, len(msg), 32))
    for layout in layouts:
        require(run(layout, linear) == COUNT, 'valid signature rejected')
        require(run(layout, linear, changed) == 0, 'changed digest accepted')
    return run, {k: len(v[0]) for k, v in layouts.items()}


def measure(run):
    rows = []
    for r in range(ROUNDS):
        visits = schedules(r)
        cells = []
        for cell_id in ORDERS[r % len(ORDERS)]:
            cell = CELLS[cell_id]
            span, layout = cell.split('/')
            work = visits[span]
            require(run(layout, work) == len(work), 'warmup failed')
            start = time.thread_time_ns()
            accepted = run(layout, work)
            elapsed = time.thread_time_ns() - start
            require(accepted == len(work) and elapsed > 0, 'timed verification failed')
            cells.append({'cell': cell, 'thread_ns': elapsed, 'accepted': accepted})
        rows.append({'round': r, 'schedule_sha256': {k: digest(v) for k, v in visits.items()}, 'cells': cells})
    return rows


def summarize(rows, backing_bytes):
    require(len(rows) == ROUNDS, 'missing rounds')
    times = {cell: [] for cell in CELLS}
    n = COUNT * REPEATS
    for r, row in enumerate(rows):
        require(row['round'] == r, 'round order')
        require(row['schedule_sha256'] == {k: digest(v) for k, v in schedules(r).items()}, 'schedule digest')
        require([x['cell'] for x in row['cells']] == [CELLS[i] for i in ORDERS[r % len(ORDERS)]], 'condition order')
        for x in row['cells']:
            require(type(x['thread_ns']) is int and x['thread_ns'] > 0 and x['accepted'] == n, 'invalid timed row')
            times[x['cell']].append(x['thread_ns'])
    def compare(a, b):
        paired = [Fraction(x, y) for x, y in zip(times[a], times[b])]
        middle = statistics.median(paired)
        close = lambda x: Fraction(20, 21) <= x <= Fraction(21, 20)
        return {'median_paired_ratio': str(middle), 'rounds_within_5pct': sum(map(close, paired)),
                'median_within_5pct': close(middle)}
    return {'public_key_backing_bytes': backing_bytes,
            'median_ns_per_verify': {k: statistics.median(v) / n for k, v in times.items()},
            'all_over_four': {layout: compare('all/' + layout, 'four/' + layout) for layout in ('copied', 'shared')},
            'shared_over_copied': {span: compare(span + '/shared', span + '/copied') for span in ('four', 'all')}}


def host_info(cpu):
    affinity = None
    if hasattr(os, 'sched_getaffinity'):
        allowed = os.sched_getaffinity(0)
        target = min(allowed) if cpu is None else cpu
        require(target in allowed, 'requested CPU outside effective affinity')
        os.sched_setaffinity(0, {target})
        affinity = sorted(os.sched_getaffinity(0))
        require(affinity == [target], 'pin failed')
    else:
        require(cpu is None, 'explicit CPU pin unsupported')
    model = platform.processor() or None
    if sys.platform.startswith('linux'):
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            key, _, value = line.partition(':')
            if key.strip() in ('model name', 'Hardware') and value.strip():
                model = value.strip()
                break
    elif sys.platform == 'darwin':
        probe = subprocess.run(['sysctl', '-n', 'machdep.cpu.brand_string'], capture_output=True, text=True)
        if probe.returncode == 0:
            model = probe.stdout.strip()
    return {'machine': platform.machine(), 'system': platform.system(), 'kernel': platform.release(),
            'reported_cpu': model, 'effective_affinity': affinity, 'clock': 'thread_time_ns'}


def execute(args, lib):
    source = args.replay or args.corpus_from
    prior = None
    if source:
        prior = json.loads(source.read_text(encoding='utf-8'))
        require(prior['schema'] == SCHEMA and set(prior['panel']) == set(SUITES), 'unsupported corpus')
        require(corpus_hash(prior['panel']) == prior['corpus_sha256'], 'corpus hash mismatch')
    out = {'schema': SCHEMA, 'panel': {}, 'rounds': {}, 'summary': {}}
    if not args.replay:
        out['host'] = host_info(args.cpu)
        out['host']['liboqs_version'] = lib.bench_version().decode()
        out['host']['helper_source_sha256'] = digest(C_SOURCE.encode('ascii'))
    for name in SUITES:
        panel = prior['panel'][name] if prior else None
        handle, alias = suite_open(lib, name, panel['algorithm'] if panel else None)
        try:
            if panel is None:
                panel = enroll(lib, handle, name, alias)
            run, backing = runner(lib, handle, name, panel)
            rows = prior['rounds'][name] if args.replay else measure(run)
            out['panel'][name] = panel
            out['rounds'][name] = rows
            out['summary'][name] = summarize(rows, backing)
        finally:
            lib.bench_close(handle)
    out['corpus_sha256'] = corpus_hash(out['panel'])
    if args.replay:
        require(out['summary'] == prior['summary'], 'summary differs from raw timings')
    else:
        dest = args.output or DEFAULT
        require(not source or dest.resolve() != source.resolve(), 'use a separate output for the peer receipt')
        dest.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=dest.parent, delete=False) as f:
            tmp = Path(f.name)
        try:
            tmp.write_text(json.dumps(out, sort_keys=True) + '\n', encoding='utf-8')
            require(json.loads(tmp.read_text(encoding='utf-8')) == out, 'dataset round trip failed')
            os.replace(tmp, dest)
        finally:
            tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'replay': bool(args.replay), 'dataset': str(source if args.replay else dest),
                      'corpus_sha256': out['corpus_sha256'], 'summary': out['summary']}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay', type=Path)
    group.add_argument('--corpus-from', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--cpu', type=int)
    args = parser.parse_args()
    require(not args.replay or (args.output is None and args.cpu is None), 'replay reads an existing receipt')
    with tempfile.TemporaryDirectory(prefix='sitoshi-pq-working-set-') as directory:
        execute(args, build(directory))


if __name__ == '__main__':
    main()
