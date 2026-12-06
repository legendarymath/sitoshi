"""Measure native signature batches against the SIT-BIP-0002 S1 timing budget."""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sqisign_native_block_budget_pairs.json'
ML = 'ML-DSA-44'
SQ = 'SQIsign-p324-3'
BLOCK_WU = 4_000_000
ML_CHARGE = 3907
ML_COUNT = BLOCK_WU // ML_CHARGE
SQ_KEYS = 64
ROUNDS = 12
SIZES = tuple(range(1, 9))
ANCHOR_NS = 15691
SEED = 225703

# The callback is OQS_SIG_verify from the same shared object used to create ctx.
# Rows contain a 32-byte message, public key, then fixed-length signature.
NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
int check_rows(verify_fn verify, const OQS_SIG *ctx, const uint8_t *rows,
               size_t n, size_t pklen, size_t siglen, size_t start, size_t count) {
    if (!n || start >= n || count > n) return -1;
    size_t stride = 32 + pklen + siglen;
    size_t index = start;
    for (size_t i = 0; i < count; ++i) {
        const uint8_t *msg = rows + index * stride;
        const uint8_t *pk = msg + 32;
        if (verify(ctx, msg, 32, pk + pklen, siglen, pk) != 0) return 0;
        if (++index == n) index = 0;
    }
    return 1;
}
'''


def require(test, message):
    if not test:
        raise ValueError(message)


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) == 6 and Path(parts[5]).name.startswith('liboqs.so'):
            paths.add(Path(parts[5]).resolve())
    require(len(paths) == 1, f'expected one mapped liboqs shared object, found {paths}')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    return lib, path


def compile_loop(directory):
    source = directory / 'batch.c'
    library = directory / 'batch.so'
    source.write_text(NATIVE)
    subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
    fn = ct.CDLL(str(library)).check_rows
    fn.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p] + [ct.c_size_t] * 5
    fn.restype = ct.c_int
    return fn


def fixtures(oqs, algorithm, count):
    rows = bytearray()
    widths = None
    for i in range(count):
        msg = hashlib.sha256(b'Sitoshi/native-block-budget/v1' + i.to_bytes(4, 'little')).digest()
        with oqs.Signature(algorithm) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            sizes = len(pk), len(sig)
            if widths is None:
                widths = sizes
            require(sizes == widths, f'{algorithm} requires a variable-length fixture reader')
            require(signer.verify(msg, sig, pk), f'{algorithm} fixture {i} failed verification')
            rows.extend(msg + pk + sig)
    return bytes(rows), count, *widths


def schedule():
    rng = random.Random(SEED)
    for trial in range(ROUNDS):
        order = list(SIZES)
        rng.shuffle(order)
        for size in order:
            yield trial, size, (ML, SQ) if (trial + size) % 2 == 0 else (SQ, ML), rng.randrange(ML_COUNT), rng.randrange(SQ_KEYS)


def analyze(report):
    require(report['schema'] == 1, 'unexpected receipt schema')
    require(report['ml_inputs'] == ML_COUNT and report['anchor_ns_per_input'] == ANCHOR_NS, 'budget mismatch')
    require(report['historical_inputs_at_charge'] == {'800001': 4, '1333334': 2}, 'historical control mismatch')
    require(report['affinity'] == [report['pinned_cpu']], 'unverified CPU affinity')
    for alg, n in ((ML, ML_COUNT), (SQ, SQ_KEYS)):
        meta = report['fixtures'][alg]
        require(meta['keys'] == n and meta['pk_B'] > 0 and meta['sig_B'] > 0, 'fixture metadata')
        require(meta['total_B'] == n * (32 + meta['pk_B'] + meta['sig_B']), 'fixture byte count')
        require(len(bytes.fromhex(meta['sha256'])) == 32, 'fixture fingerprint')
        require(meta['native_controls'] == ['valid', 'changed_digest_rejected', 'swapped_key_rejected'], 'native controls')
    groups = {k: [] for k in SIZES}
    pairs = report['pairs']
    expected = list(schedule())
    require(len(pairs) == len(expected), 'incomplete panel')
    for row, (trial, k, order, ml_start, sq_start) in zip(pairs, expected):
        require((row['trial'], row['sq_checks'], tuple(row['order']), row['ml_start'], row['sq_start']) == (trial, k, order, ml_start, sq_start), 'pair schedule mismatch')
        for alg in order:
            timing = row[alg]
            require(timing['checks'] == (k if alg == SQ else ML_COUNT), 'timed batch width')
            require(all(isinstance(timing[clock], int) and timing[clock] > 0 for clock in ('wall_ns', 'thread_ns')), 'invalid timing')
        groups[k].append(row)
    result = {}
    for k, group in groups.items():
        require(sum(r['order'][0] == ML for r in group) == ROUNDS // 2, 'unbalanced order')
        cell = {}
        for clock in ('thread_ns', 'wall_ns'):
            ratios = [r[SQ][clock] / r[ML][clock] for r in group]
            cell[clock] = {'within_paired_budget': sum(r[SQ][clock] <= r[ML][clock] for r in group), 'median_ratio': round(statistics.median(ratios), 6), 'max_ratio': round(max(ratios), 6)}
        cell['within_anchored_wall_budget'] = sum(r[SQ]['wall_ns'] <= min(r[ML]['wall_ns'], ANCHOR_NS * ML_COUNT) for r in group)
        result[str(k)] = cell
    return result


def measure():
    import oqs
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'pinning failed')
    panels = {ML: fixtures(oqs, ML, ML_COUNT), SQ: fixtures(oqs, SQ, SQ_KEYS)}
    lib, path = loaded_oqs()
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    report = {'schema': 1, 'scope': 'Warm native liboqs signature verification. Each sample contains one Python-to-C batch call. Excludes Core script execution, key commitment checks, serialization and IBD.', 'ml_inputs': ML_COUNT, 'anchor_ns_per_input': ANCHOR_NS, 'historical_inputs_at_charge': {str(c): BLOCK_WU // c for c in (800001, 1333334)}, 'pinned_cpu': cpu, 'affinity': sorted(os.sched_getaffinity(0)), 'machine': platform.machine(), 'kernel': platform.release(), 'liboqs_version': lib.OQS_version().decode(), 'library_sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'fixtures': {}, 'pairs': []}
    contexts = {}
    try:
        with tempfile.TemporaryDirectory() as tmp:
            batch = compile_loop(Path(tmp))
            for alg, (blob, n, pk, sig) in panels.items():
                ctx = lib.OQS_SIG_new(alg.encode())
                require(ctx, f'cannot open native {alg}')
                contexts[alg] = ctx
                require(batch(verify, ctx, blob, n, pk, sig, 0, n) == 1, 'native fixture verification failed')
                stride = 32 + pk + sig
                bad_msg = bytes([blob[0] ^ 1]) + blob[1:stride]
                bad_key = blob[:32] + blob[stride + 32:stride + 32 + pk] + blob[32 + pk:stride]
                for bad in (bad_msg, bad_key):
                    require(batch(verify, ctx, bad, 1, pk, sig, 0, 1) == 0, 'native negative control accepted')
                report['fixtures'][alg] = {'keys': n, 'pk_B': pk, 'sig_B': sig, 'total_B': len(blob), 'sha256': hashlib.sha256(blob).hexdigest(), 'native_controls': ['valid', 'changed_digest_rejected', 'swapped_key_rejected']}
            for trial, k, order, ml_start, sq_start in schedule():
                row = {'trial': trial, 'sq_checks': k, 'order': list(order), 'ml_start': ml_start, 'sq_start': sq_start}
                for alg in order:
                    blob, n, pk, sig = panels[alg]
                    start, count = (ml_start, ML_COUNT) if alg == ML else (sq_start, k)
                    args = (verify, contexts[alg], blob, n, pk, sig, start, count)
                    w0 = time.perf_counter_ns()
                    c0 = time.thread_time_ns()
                    accepted = batch(*args)
                    cpu_ns = time.thread_time_ns() - c0
                    wall_ns = time.perf_counter_ns() - w0
                    require(accepted == 1, 'timed signature batch failed')
                    row[alg] = {'checks': count, 'thread_ns': cpu_ns, 'wall_ns': wall_ns}
                report['pairs'].append(row)
    finally:
        for ctx in contexts.values():
            lib.OQS_SIG_free(ctx)
    report['summary'] = analyze(report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true', help='validate raw timings and recompute all budget comparisons')
    args = parser.parse_args()
    if not args.replay:
        report = measure()
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
            tmp = Path(out.name)
            try:
                json.dump(report, out, indent=2, allow_nan=False)
                out.write('\n')
            except BaseException:
                out.close()
                tmp.unlink(missing_ok=True)
                raise
        try:
            archived = json.loads(tmp.read_bytes())
            require(archived['summary'] == analyze(archived), 'archive summary mismatch')
            os.replace(tmp, DATA)
        finally:
            tmp.unlink(missing_ok=True)
    raw = DATA.read_bytes()
    saved = json.loads(raw)
    require(saved['summary'] == analyze(saved), 'receipt replay mismatch')
    print(json.dumps({'status': 'PASS', 'mode': 'receipt_replay' if args.replay else 'live_native', 'dataset': str(DATA.relative_to(ROOT)), 'sha256': hashlib.sha256(raw).hexdigest(), 'pairs_per_size': ROUNDS, 'sizes': saved['summary']}, sort_keys=True))


if __name__ == '__main__':
    main()
