"""Measure stock liboqs verification against the Turn 2123 charge table.

Run from the repository root on Linux. Each physical core sees the same signed
foreground corpus in every condition. The sibling has its own keys and native
verifier contexts. Raw times are emitted so either comparison can be recomputed.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import tempfile
import threading
import time
from fractions import Fraction

import oqs


NAMES = {'FA': 'Falcon-padded-512', 'ML': 'ML-DSA-44', 'SLH': 'SLH_DSA_PURE_SHA2_128S'}
PRICES = {'FA': 1471, 'ML': 3907, 'SLH': 28105}
PASSES = {'FA': 8, 'ML': 16, 'SLH': 1}
KEYS = 16
ROUNDS = 7
BLOCK_WU = 4_000_000
HONEST_FALCON_CHECKS = 2306
CAP = Fraction(6, 5)

# A single foreign-function call covers a whole batch. The caller owns every
# buffer and passes explicit lengths even when a byte string contains zeroes.
NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
struct row { const uint8_t *key, *message, *sig; size_t sig_len; };
int verify_panel(verify_fn verify, const OQS_SIG *ctx, const struct row *rows,
                 size_t count, size_t passes) {
    for (size_t pass = 0; pass < passes; ++pass) {
        for (size_t i = 0; i < count; ++i) {
            const struct row *r = &rows[i];
            if (verify(ctx, r->message, 32, r->sig, r->sig_len, r->key) != 0)
                return 1;
        }
    }
    return 0;
}
'''


class Row(ct.Structure):
    _fields_ = [('key', ct.c_char_p), ('message', ct.c_char_p),
                ('sig', ct.c_char_p), ('sig_len', ct.c_size_t)]


def physical_pairs():
    allowed = os.sched_getaffinity(0)
    groups = {}
    for cpu in sorted(allowed):
        base = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology')
        location = tuple(int((base / name).read_text()) for name in ('physical_package_id', 'core_id'))
        groups.setdefault(location, []).append(cpu)
    pairs = [group[:2] for group in groups.values() if len(group) >= 2]
    if len(pairs) < 4:
        raise RuntimeError(f'four SMT core pairs required, found {len(pairs)} in allowed affinity')
    return [pairs[i * (len(pairs) - 1) // 3] for i in range(4)]


def loaded_liboqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'expected one loaded liboqs shared object, found {paths}')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    return lib, path


def make_corpus(role, scheme, digest):
    retained = []
    for index in range(KEYS):
        message = hashlib.sha256(f'Sitoshi/price-panel/{role}/{index}'.encode()).digest()
        with oqs.Signature(NAMES[scheme]) as signer:
            key = signer.generate_keypair()
            sig = signer.sign(message)
            wrong = bytes([message[0] ^ 1]) + message[1:]
            if not signer.verify(message, sig, key) or signer.verify(wrong, sig, key):
                raise RuntimeError(f'fixture verification failed for {role}/{scheme}/{index}')
        for field in (role.encode(), scheme.encode(), key, message, sig):
            digest.update(len(field).to_bytes(4, 'big') + field)
        retained.append((key, message, sig, len(sig)))
    if len({row[0] for row in retained}) != KEYS:
        raise RuntimeError('duplicate key within corpus')
    return (Row * KEYS)(*(Row(*row) for row in retained)), retained


def measure_mode(core, sibling, mode, order, batch):
    ready = threading.Event()
    stop = threading.Event()
    failures = []
    completed = [0]

    def worker():
        try:
            os.sched_setaffinity(0, {sibling})
            while not stop.is_set():
                batch('sibling', mode)
                completed[0] += 1
                ready.set()
        except BaseException as exc:
            failures.append(exc)
            ready.set()

    if os.sched_getaffinity(0) != {core}:
        raise RuntimeError('foreground affinity mismatch')
    thread = None
    observations = {}
    try:
        if mode != 'no_helper':
            thread = threading.Thread(target=worker)
            thread.start()
            if not ready.wait(15) or failures:
                raise RuntimeError(f'sibling failed to start: {failures}')
        # Warm every foreground scheme in every condition, including control.
        for scheme in order:
            batch('foreground', scheme)
        before = completed[0]
        for scheme in order:
            wall_start = time.perf_counter_ns()
            cpu_start = time.thread_time_ns()
            batch('foreground', scheme)
            cpu = time.thread_time_ns() - cpu_start
            wall = time.perf_counter_ns() - wall_start
            if min(cpu, wall) <= 0:
                raise RuntimeError('invalid timer observation')
            observations[scheme] = {'cpu_ns': cpu, 'wall_ns': wall}
        advances = completed[0] - before
    finally:
        stop.set()
        if thread is not None:
            thread.join()
    if failures or (thread is not None and advances == 0):
        raise RuntimeError(f'sibling did not verify during panel: {mode}, {failures}')
    return {'times': observations, 'sibling_batches_during_timing': advances}


def per_check(sample, mode, scheme):
    return Fraction(sample[mode]['times'][scheme]['cpu_ns'], KEYS * PASSES[scheme])


def summarize(records, modes):
    summary = {}
    for mode in modes:
        summary[mode] = {}
        for scheme, price in PRICES.items():
            core_rows = []
            for core, rounds in records.items():
                densities = []
                block_work = []
                for sample in rounds:
                    cost = per_check(sample, mode, scheme)
                    same_mode_falcon = per_check(sample, mode, 'FA')
                    baseline_falcon = per_check(sample, 'no_helper', 'FA')
                    densities.append(cost * PRICES['FA'] / (price * same_mode_falcon))
                    block_work.append((BLOCK_WU // price) * cost / (HONEST_FALCON_CHECKS * baseline_falcon))
                density = statistics.median(densities)
                block = statistics.median(block_work)
                core_rows.append({'core': core, 'median_density_vs_falcon': round(float(density), 8),
                                  'median_charge_only_block_ratio': round(float(block), 8),
                                  'median_density_above_falcon': density > 1,
                                  'median_block_above_cap': block > CAP,
                                  'rounds_above_density': sum(x > 1 for x in densities),
                                  'rounds_above_cap': sum(x > CAP for x in block_work)})
            summary[mode][scheme] = core_rows
    return summary


def run(directory):
    pairs = physical_pairs()
    source = directory / 'panel.c'
    module = directory / 'panel.so'
    source.write_text(NATIVE, encoding='ascii')
    subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared', str(source), '-o', str(module)], check=True)
    native = ct.CDLL(str(module))
    native.verify_panel.argtypes = [ct.c_void_p, ct.c_void_p, ct.POINTER(Row), ct.c_size_t, ct.c_size_t]
    native.verify_panel.restype = ct.c_int
    lib, path = loaded_liboqs()
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    digest = hashlib.sha256()
    corpus = {}
    contexts = {}
    modes = ['no_helper', *NAMES]
    records = {}
    saved_affinity = os.sched_getaffinity(0)
    rng = random.Random(21232125)

    def batch(role, scheme):
        identity = (role, scheme)
        if native.verify_panel(verify, contexts[identity], corpus[identity][0], KEYS, PASSES[scheme]):
            raise RuntimeError(f'native verification failed: {identity}')

    try:
        for scheme, name in NAMES.items():
            for role in ('foreground', 'sibling'):
                identity = (role, scheme)
                corpus[identity] = make_corpus(role, scheme, digest)
                ctx = lib.OQS_SIG_new(name.encode())
                if not ctx:
                    raise RuntimeError(f'liboqs could not create {name}')
                contexts[identity] = ctx
                batch(role, scheme)
            front_keys = {row[0] for row in corpus['foreground', scheme][1]}
            sibling_keys = {row[0] for row in corpus['sibling', scheme][1]}
            if front_keys & sibling_keys:
                raise RuntimeError('foreground and sibling share a key')
        for core, sibling in pairs:
            os.sched_setaffinity(0, {core})
            rounds = []
            for ordinal in range(ROUNDS):
                mode_order = rng.sample(modes, len(modes))
                scheme_order = rng.sample(list(NAMES), len(NAMES))
                sample = {mode: measure_mode(core, sibling, mode, scheme_order, batch) for mode in mode_order}
                rounds.append(sample)
                print(json.dumps({'core': core, 'sibling': sibling, 'round': ordinal,
                                  'mode_order': mode_order, 'scheme_order': scheme_order, 'raw': sample}), flush=True)
            records[core] = rounds
    finally:
        os.sched_setaffinity(0, saved_affinity)
        for ctx in contexts.values():
            lib.OQS_SIG_free(ctx)

    results = summarize(records, modes)
    cells = [cell for by_scheme in results.values() for by_core in by_scheme.values() for cell in by_core]
    for mode, by_scheme in results.items():
        if any(row['median_density_vs_falcon'] != 1.0 or row['rounds_above_density'] for row in by_scheme['FA']):
            raise RuntimeError(f'Falcon density normalization failed in {mode}')
    print(json.dumps({'per_core': results}, sort_keys=True))
    print(json.dumps({'execution': 'PASS', 'prices_wu': PRICES, 'physical_pairs': pairs, 'rounds_per_core': ROUNDS,
                      'checks_per_foreground_sample': {s: KEYS * PASSES[s] for s in NAMES},
                      'fixture_sha256': digest.hexdigest(), 'liboqs_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                      'median_density_exceedances': sum(row['median_density_above_falcon'] for row in cells),
                      'median_block_cap_exceedances': sum(row['median_block_above_cap'] for row in cells),
                      'max_core_median_block_ratio': max(row['median_charge_only_block_ratio'] for row in cells),
                      'scope': 'One host, valid signatures on synthetic 32-byte digests, stock native verifier, rotating keys. No-helper means no load launched by this harness. The block projection ignores transaction overhead and uses 2306 no-helper Falcon checks as its denominator. Round and core medians describe this corpus; they provide no hardware-wide prediction bound.'}, sort_keys=True))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as temp:
        run(Path(temp))
