"""Measure valid W3.3 signature work at the reported shard-460 budget.

The reference is a separate corpus of 496 distinct SLH signatures. Each
round verifies the same public fixtures. Charge-only counts omit transaction
framing, script execution, hashing the transaction and all other node work.
"""
import argparse
import base64
import ctypes
import hashlib
import itertools
import json
import multiprocessing
import os
from pathlib import Path
import platform
import random
import re
import shlex
import shutil
import statistics
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor

BUDGET = 810_000
BLOCK = 4_000_000
FLOORS = {'ml': 3256, 'falcon': 1446, 'slh': 7859}
REFERENCE = 'reference'
GROUPS = (*FLOORS, REFERENCE)
WIDTHS = {'ml': (1312, 2420), 'falcon': (897, 666), 'slh': (32, 7856)}
ALIASES = {
    'ml': ('mldsa44',),
    'falcon': ('falconpadded512',),
    'slh': ('slhdsapuresha2128s', 'slhdsasha2128s', 'slhdsasha2128spure'),
}
DATA = Path(__file__).resolve().parents[2] / 'benchmarks' / 'pq_valid_work_at_shard460_budget.json'
C_SOURCE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <stdint.h>
#include <time.h>

/* Rows are fixed-width digest || public key || signature. Only the loop
   over OQS_SIG_verify is between the two thread CPU clock reads. */
int timed_verify(const char *name, const unsigned char *rows, size_t bytes,
                 size_t count, size_t pk, size_t sig, uint64_t *elapsed) {
    if (!count || !pk || !sig || pk > 8192 || sig > 16384) return -1;
    size_t width = 32 + pk + sig;
    if (bytes % width || bytes / width != count) return -1;
    OQS_SIG *ctx = OQS_SIG_new(name);
    if (!ctx) return -1;
    int result = -1;
    struct timespec start, end;
    if (ctx->length_public_key != pk || ctx->length_signature != sig) goto done;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) goto done;
    for (size_t i = 0; i < count; ++i) {
        const unsigned char *msg = rows + i * width;
        if (OQS_SIG_verify(ctx, msg, 32, msg + 32 + pk, sig, msg + 32) != OQS_SUCCESS) {
            result = 0;
            goto done;
        }
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) goto done;
    int64_t ns = (int64_t)(end.tv_sec - start.tv_sec) * 1000000000LL
                 + end.tv_nsec - start.tv_nsec;
    if (ns <= 0) goto done;
    *elapsed = (uint64_t)ns;
    result = 1;
done:
    OQS_SIG_free(ctx);
    return result;
}
const char *linked_version(void) { return OQS_version(); }
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def kind(group):
    return 'slh' if group == REFERENCE else group


def count(group):
    return 496 if group == REFERENCE else BUDGET // FLOORS[group]


def digest(group, index):
    return hashlib.sha256(f'Sitoshi/W33/shard460/valid/v1/{group}/{index}'.encode('ascii')).digest()


def normalized(name):
    return re.sub('[^a-z0-9]', '', name.lower())


def mechanisms():
    import oqs
    enabled = sorted(oqs.get_enabled_sig_mechanisms())
    selected = {}
    for scheme, allowed in ALIASES.items():
        matches = [name for token in allowed for name in enabled if normalized(name) == token]
        if not matches:
            related = [name for name in enabled if any(x in name.lower() for x in ('slh', 'sphincs', 'falcon', 'ml-dsa'))]
            raise RuntimeError(f'No enabled exact variant for {scheme}. Related mechanisms: {related}')
        name = matches[0]
        with oqs.Signature(name) as signer:
            sizes = (signer.details['length_public_key'], signer.details['length_signature'])
            require(sizes == WIDTHS[scheme], f'Unexpected sizes for {name}: {sizes}')
        selected[scheme] = name
    return selected


def make_chunk(job):
    import oqs
    group, name, start, stop = job
    pk_len, sig_len = WIDTHS[kind(group)]
    rows = bytearray()
    for index in range(start, stop):
        message = digest(group, index)
        with oqs.Signature(name) as signer:
            public = signer.generate_keypair()
            signature = signer.sign(message)
        require((len(public), len(signature)) == (pk_len, sig_len), f'Unexpected wire size for {group}')
        rows.extend(message + public + signature)
    return group, start, bytes(rows)


def make_corpora(names, workers):
    chunks = {g: {} for g in GROUPS}
    jobs = [(g, names[kind(g)], i, min(i + 8, count(g)))
            for g in (REFERENCE, 'slh', 'falcon', 'ml') for i in range(0, count(g), 8)]
    with ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context('spawn')) as pool:
        for group, start, data in pool.map(make_chunk, jobs):
            chunks[group][start] = data
    return {g: b''.join(chunks[g][i] for i in sorted(chunks[g])) for g in GROUPS}


class NativeVerifier:
    def __init__(self, folder):
        src = Path(folder) / 'valid_work.c'
        lib = Path(folder) / 'valid_work.so'
        src.write_text(C_SOURCE, encoding='ascii')
        flags = ['-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs']
        if shutil.which('pkg-config'):
            config = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
            if config.returncode == 0:
                flags = ['-Wl,-rpath,/usr/local/lib', *shlex.split(config.stdout)]
        subprocess.run(['cc', '-std=c99', '-O2', '-fPIC', '-shared', str(src), '-o', str(lib), *flags], check=True)
        self.lib = ctypes.CDLL(str(lib))
        self.lib.linked_version.restype = ctypes.c_char_p
        self.version = self.lib.linked_version().decode('ascii')
        self.run = self.lib.timed_verify
        self.run.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_size_t,
                             ctypes.c_size_t, ctypes.c_size_t, ctypes.POINTER(ctypes.c_uint64)]
        self.run.restype = ctypes.c_int

    def check(self, group, name, data, n, valid=True):
        pk, sig = WIDTHS[kind(group)]
        elapsed = ctypes.c_uint64()
        result = self.run(name.encode('ascii'), data, len(data), n, pk, sig, ctypes.byref(elapsed))
        require(result == int(valid), f'{group}: verifier returned {result}, expected {int(valid)}')
        return elapsed.value


def check_corpora(native, names, buffers):
    require(set(names) == set(ALIASES) and set(buffers) == set(GROUPS), 'Corpus labels differ')
    keys, messages = set(), set()
    for g in GROUPS:
        scheme = kind(g)
        name = names[scheme]
        require(normalized(name) in ALIASES[scheme], f'Unexpected archived mechanism: {name}')
        pk, sig = WIDTHS[scheme]
        width = 32 + pk + sig
        data = buffers[g]
        require(len(data) == width * count(g), f'Incomplete {g} corpus')
        for i in range(count(g)):
            pos = width * i
            message = data[pos:pos + 32]
            key = (scheme, data[pos + 32:pos + 32 + pk])
            require(message == digest(g, i) and message not in messages, f'Wrong or repeated digest in {g}')
            require(key not in keys, f'Repeated public key in {g}')
            keys.add(key)
            messages.add(message)
        native.check(g, name, data, count(g))
        changed = bytearray(data[:width])
        changed[0] ^= 1
        native.check(g, name, bytes(changed), 1, valid=False)


def summarize(rounds):
    expected = set(itertools.permutations(GROUPS))
    orders = [tuple(r['order']) for r in rounds]
    require(len(orders) == len(expected) and set(orders) == expected, 'Incomplete or repeated timing orders')
    for r in rounds:
        times = r['thread_cpu_ns']
        require(set(times) == set(GROUPS) and all(type(v) is int and v > 0 for v in times.values()), 'Bad timing row')
    result = {}
    for g, charge in FLOORS.items():
        pairs = [(r['thread_cpu_ns'][g], r['thread_cpu_ns'][REFERENCE]) for r in rounds]
        ratios = [a / b for a, b in pairs]
        result[g] = {'charge_wu': charge, 'checks': count(g), 'unspent_charge_wu': BUDGET % charge,
                     'median_batch_thread_ms': statistics.median(a for a, _ in pairs) / 1e6,
                     'median_paired_fraction_of_reference': statistics.median(ratios),
                     'observed_fraction_range': [min(ratios), max(ratios)],
                     'rounds_at_or_below_prorated_1p2': sum(5 * BLOCK * a <= 6 * BUDGET * b for a, b in pairs)}
    return {'schemes': result, 'reference_checks': count(REFERENCE),
            'median_reference_thread_ms': statistics.median(r['thread_cpu_ns'][REFERENCE] for r in rounds) / 1e6}


def cpu_model():
    for line in Path('/proc/cpuinfo').read_text().splitlines():
        if line.startswith('model name') and ':' in line:
            return line.split(':', 1)[1].strip()
    return platform.machine()


def measure(native):
    names = mechanisms()
    cpus = sorted(os.sched_getaffinity(0))
    workers = min(len(cpus), 24)
    print(json.dumps({'selected_mechanisms': names, 'fixture_workers': workers}), flush=True)
    buffers = make_corpora(names, workers)
    os.sched_setaffinity(0, {cpus[0]})
    require(os.sched_getaffinity(0) == {cpus[0]}, 'CPU pin failed')
    check_corpora(native, names, buffers)
    orders = list(itertools.permutations(GROUPS))
    random.Random(460).shuffle(orders)
    rounds = []
    for order in orders:
        times = {g: native.check(g, names[kind(g)], buffers[g], count(g)) for g in order}
        rounds.append({'order': list(order), 'thread_cpu_ns': times})
    return {'schema': 'sitoshi.w33.valid-signature-work.v1', 'reported_budget_wu': BUDGET,
            'scope': 'Warm, repeated valid signature batches. Each check receives a precomputed 32-byte digest. Charge-only budgets. No Core block or community submission executed.',
            'mechanisms': names, 'native_oqs_version': native.version, 'machine': platform.machine(),
            'cpu_model': cpu_model(), 'pinned_cpu': cpus[0], 'clock': 'CLOCK_THREAD_CPUTIME_ID',
            'row_encoding': 'base64 of concatenated digest[32] || public_key || signature rows',
            'widths_pk_sig': {k: list(v) for k, v in WIDTHS.items()},
            'public_corpora': {g: {'sha256': hashlib.sha256(data).hexdigest(),
                                   'rows_b64': base64.b64encode(data).decode('ascii')} for g, data in buffers.items()},
            'rounds': rounds, 'summary': summarize(rounds)}


def replay(native, path):
    record = json.loads(path.read_text(encoding='utf-8'))
    require(record['schema'] == 'sitoshi.w33.valid-signature-work.v1' and record['reported_budget_wu'] == BUDGET, 'Schema or budget mismatch')
    require(record['widths_pk_sig'] == {k: list(v) for k, v in WIDTHS.items()}, 'Wire layout mismatch')
    buffers = {}
    for g, row in record['public_corpora'].items():
        data = base64.b64decode(row['rows_b64'], validate=True)
        require(hashlib.sha256(data).hexdigest() == row['sha256'], f'{g} checksum mismatch')
        buffers[g] = data
    check_corpora(native, record['mechanisms'], buffers)
    summary = summarize(record['rounds'])
    require(summary == record['summary'], 'Paired statistics do not replay')
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='w33-valid-') as build:
        native = NativeVerifier(build)
        if args.replay:
            summary = replay(native, DATA)
        else:
            record = measure(native)
            DATA.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=DATA.parent, prefix='.w33-valid-') as stage:
                candidate = Path(stage) / DATA.name
                candidate.write_text(json.dumps(record, separators=(',', ':')) + '\n', encoding='utf-8')
                summary = replay(native, candidate)
                os.replace(candidate, DATA)
    print(json.dumps({'status': 'PASS', 'mode': 'archive replay' if args.replay else 'measurement',
                      'dataset': DATA.name, 'sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(), 'summary': summary}))


if __name__ == '__main__':
    main()
