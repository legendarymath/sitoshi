"""Measure the OV-Ip / QRUOV-q31-AES first-spend price frontier on one CPU.

Run with python3 on the Sitoshi Linux pod. The panel budget covers the two
F10 first-spend charges only. Messages are synthetic 32-byte digests.
"""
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
from contextlib import ExitStack

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'ovip_q31_mixed_first_spend_frontier.json'
BUDGET = 4_000_000
PRICES = (321_441, 23_802)
ALG_NAMES = ('OV-Ip', 'QRUOV-1q31L3-aes')
ROUNDS = 12
SEED = 240603
DIGEST = ct.c_ubyte * 32


class Row(ct.Structure):
    _fields_ = [('scheme', ct.c_void_p), ('key', ct.c_void_p),
                ('key_len', ct.c_size_t), ('sig', ct.c_void_p),
                ('sig_len', ct.c_size_t), ('msg', DIGEST), ('commit', DIGEST)]


NATIVE = r'''
#include <openssl/sha.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

struct OQS_SIG;
typedef int (*verify_fn)(const struct OQS_SIG *, const unsigned char *, size_t,
                         const unsigned char *, size_t, const unsigned char *);
struct row {
    const struct OQS_SIG *scheme;
    const unsigned char *key;
    size_t key_len;
    const unsigned char *sig;
    size_t sig_len;
    unsigned char msg[32], commit[32];
};
size_t row_size(void) { return sizeof(struct row); }
int run_panel(verify_fn verify, const struct row *rows, const uint32_t *order, size_t n) {
    unsigned char digest[SHA256_DIGEST_LENGTH];
    for (size_t i = 0; i < n; ++i) {
        const struct row *r = &rows[order[i]];
        if (!SHA256(r->key, r->key_len, digest)) return 3;
        if (memcmp(digest, r->commit, sizeof(digest)) != 0) return 1;
        if (verify(r->scheme, r->msg, sizeof(r->msg), r->sig, r->sig_len, r->key) != 0)
            return 2;
    }
    return 0;
}
'''


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def fixture_name(wanted, enabled):
    def normalized(name):
        return ''.join(ch for ch in name.casefold() if ch.isalnum())
    matches = [name for name in enabled if normalized(name) == normalized(wanted)]
    require(len(matches) == 1, f'Expected one enabled implementation of {wanted}, got {matches}')
    return matches[0]


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        columns = line.split(maxsplit=5)
        if len(columns) == 6:
            path = Path(columns[5])
            if path.is_absolute() and path.name.startswith('liboqs.so') and path.is_file():
                paths.add(path.resolve())
    require(len(paths) == 1, f'Expected one mapped liboqs, found {paths}')
    lib = ct.CDLL(str(paths.pop()))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.restype = ct.c_char_p
    return lib


def build_bridge(directory):
    src = Path(directory) / 'panel.c'
    obj = Path(directory) / 'panel.so'
    src.write_text(NATIVE)
    subprocess.run(['cc', '-std=c11', '-O3', '-fPIC', '-shared', str(src), '-o', str(obj), '-lcrypto'], check=True)
    bridge = ct.CDLL(str(obj))
    bridge.row_size.restype = ct.c_size_t
    require(bridge.row_size() == ct.sizeof(Row), 'native row ABI mismatch')
    bridge.run_panel.argtypes = [ct.c_void_p, ct.POINTER(Row), ct.POINTER(ct.c_uint32), ct.c_size_t]
    bridge.run_panel.restype = ct.c_int
    return bridge


def prices_grid():
    grid = [(ov, (BUDGET - ov * PRICES[0]) // PRICES[1]) for ov in range(BUDGET // PRICES[0] + 1)]
    require((10, 33) in grid and len(grid) == 13, 'Turn 2406 grid mismatch')
    for ov, qr in grid:
        used = ov * PRICES[0] + qr * PRICES[1]
        require(used <= BUDGET < used + PRICES[1], 'QRUOV fill is not maximal')
    return grid


def corpus(names, handles, counts):
    rows = (Row * sum(counts))()
    backing = []
    families = [[], []]
    key_hashes = set()
    fingerprint = hashlib.sha256()
    sizes = []
    for family, (name, handle, count) in enumerate(zip(names, handles, counts)):
        lengths = set()
        for index in range(count):
            msg = hashlib.sha256(f'Sitoshi/mixed-first-spend/{name}/{index}'.encode()).digest()
            with oqs.Signature(name) as signer:
                key = signer.generate_keypair()
                sig = signer.sign(msg)
                require(signer.verify(msg, sig, key), 'fresh signature failed independent API check')
            commit = hashlib.sha256(key).digest()
            require(commit not in key_hashes, 'repeated first-disclosure key')
            key_hashes.add(commit)
            key_buf, sig_buf = ct.create_string_buffer(key), ct.create_string_buffer(sig)
            ordinal = len(backing)
            rows[ordinal] = Row(handle, ct.addressof(key_buf), len(key), ct.addressof(sig_buf), len(sig), DIGEST.from_buffer_copy(msg), DIGEST.from_buffer_copy(commit))
            backing.append((key_buf, sig_buf))
            families[family].append(ordinal)
            lengths.add((len(key), len(sig)))
            for field in (name.encode(), msg, key, sig):
                fingerprint.update(len(field).to_bytes(8, 'big'))
                fingerprint.update(field)
        sizes.append(sorted(lengths))
    return rows, backing, families, fingerprint.hexdigest(), sizes


def indices(order):
    return (ct.c_uint32 * len(order))(*order)


def check_inputs(run, rows, families):
    require(run(rows, indices(range(len(rows)))) == 0, 'whole corpus failed native verification')
    checked = 0
    for group in families:
        for field, expected in [('commit', 1), ('msg', 2), ('sig', 2), ('other_key', 2)]:
            pair = (Row * 2)(rows[group[0]], rows[group[1]])
            # Flip the second record after an accepted first record. The ctypes
            # struct copies inline arrays, while signature storage is borrowed.
            if field == 'sig':
                copy = ct.create_string_buffer(ct.string_at(pair[1].sig, pair[1].sig_len))
                ct.c_ubyte.from_buffer(copy).value ^= 1
                pair[1].sig = ct.addressof(copy)
            elif field == 'other_key':
                pair[1].key, pair[1].key_len = pair[0].key, pair[0].key_len
                pair[1].commit[:] = pair[0].commit[:]
            else:
                getattr(pair[1], field)[0] ^= 1
            require(run(pair, indices([0, 1])) == expected, f'wrong disposition for {field}')
            checked += 1
    return checked


def design_round(families, grid, trial, rng):
    ov_ids, qr_ids = [rng.sample(group, len(group)) for group in families]
    tasks = [('pure_ov', -1, ov_ids), ('pure_qr', -1, qr_ids)]
    for ov, qr in grid:
        # Keep the within-family order identical across paired layouts.
        if ov == 0:
            continue  # The pure QR panel is already exactly this grid point.
        left, right = ov_ids[:ov], qr_ids[:qr]
        grouped = left + right if trial % 2 == 0 else right + left
        labels = [0] * ov + [1] * qr
        rng.shuffle(labels)
        streams = [iter(left), iter(right)]
        mixed = [next(streams[label]) for label in labels]
        require(sorted(grouped) == sorted(mixed) and len(set(mixed)) == ov + qr, 'paired corpus mismatch')
        tasks.extend([('grouped', ov, grouped), ('shuffled', ov, mixed)])
    rng.shuffle(tasks)
    return tasks


def measure(run, rows, families, grid):
    rng = random.Random(SEED)
    rounds = []
    for trial in range(ROUNDS):
        tasks = design_round(families, grid, trial, rng)
        samples = []
        for layout, ov, order in tasks:
            native_order = indices(order)
            start = time.thread_time_ns()
            rc = run(rows, native_order)
            elapsed = time.thread_time_ns() - start
            require(rc == 0 and elapsed > 0, f'timed panel failed: {layout}, {ov}, rc={rc}')
            samples.append({'layout': layout, 'grid_ov': ov, 'order': order, 'thread_ns': elapsed})
        rounds.append(samples)
    return rounds


def summarize(rounds, families, grid):
    summary = []
    for ov, qr in grid:
        grouped_ns, shuffled_ns, predictions = [], [], []
        for samples in rounds:
            t = {(s['layout'], s['grid_ov']): s['thread_ns'] for s in samples}
            pure_qr = t['pure_qr', -1]
            predictions.append(ov * t['pure_ov', -1] / len(families[0]) + qr * pure_qr / len(families[1]))
            grouped_ns.append(t['grouped', ov] if ov else pure_qr)
            shuffled_ns.append(t['shuffled', ov] if ov else pure_qr)
        summary.append({'ov_count': ov, 'qr_count': qr, 'charge_wu': ov * PRICES[0] + qr * PRICES[1],
                        'median_grouped_ms': statistics.median(grouped_ns) / 1e6,
                        'median_shuffled_ms': statistics.median(shuffled_ns) / 1e6,
                        'median_predicted_ms': statistics.median(predictions) / 1e6,
                        'median_paired_shuffled_over_prediction': statistics.median(a / b for a, b in zip(shuffled_ns, predictions)),
                        'median_paired_shuffled_over_grouped': statistics.median(a / b for a, b in zip(shuffled_ns, grouped_ns)),
                        'grouped_faster_rounds': sum(b < a for a, b in zip(shuffled_ns, grouped_ns)) if ov else None})
    return summary


def persist(report):
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    path = None
    try:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
            path = Path(out.name)
            json.dump(report, out, allow_nan=False, separators=(',', ':'))
            out.write('\n')
        require(json.loads(path.read_text())['corpus_sha256'] == report['corpus_sha256'], 'dataset readback failed')
        os.replace(path, DATASET)
    finally:
        if path is not None:
            path.unlink(missing_ok=True)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    grid = prices_grid()
    # Pure OV is a separate control at 12/0. The maximal-fill row at 12
    # OV still contains QRUOV payments and gets its own two measurements.
    counts = [BUDGET // cost for cost in PRICES]
    enabled = oqs.get_enabled_sig_mechanisms()
    names = [fixture_name(name, enabled) for name in ALG_NAMES]
    lib = loaded_oqs()
    with ExitStack() as stack:
        handles = []
        for name in names:
            handle = lib.OQS_SIG_new(name.encode())
            require(handle, f'liboqs could not initialize {name}')
            stack.callback(lib.OQS_SIG_free, handle)
            handles.append(handle)
        bridge = build_bridge(stack.enter_context(tempfile.TemporaryDirectory()))
        verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
        def run(rows, order):
            return bridge.run_panel(verify, rows, order, len(order))
        rows, backing, families, fingerprint, sizes = corpus(names, handles, counts)
        require(len(backing) == sum(counts), 'incomplete resident corpus')
        controls = check_inputs(run, rows, families)
        rounds = measure(run, rows, families, grid)
        summary = summarize(rounds, families, grid)
    cpu_model = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
    report = {'status': 'PASS', 'algorithms': names, 'price_wu': PRICES, 'budget_wu': BUDGET,
              'independent_keys': counts, 'key_and_sig_bytes_observed': sizes, 'negative_controls': controls,
              'corpus_sha256': fingerprint, 'schedule_seed': SEED, 'cpu': cpu, 'cpu_model': cpu_model,
              'architecture': platform.machine(), 'liboqs': lib.OQS_version().decode(),
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'round_count': ROUNDS, 'summary': summary, 'rounds_in_execution_order': rounds,
              'method': 'Each round measures fresh orders of the same resident corpus. Predictor weights the round-specific pure means by mixed counts. Grouped and shuffled panels use the same subset and preserve within-family order. The all-QR grid row reuses its pure control.',
              'scope': 'Thread CPU for SHA256(public key), commitment comparison and OQS_SIG_verify over synthetic digests on one host. The grid omits transaction and block framing. Absolute normalized work, Core validation, disk I/O and other CPU classes require separate measurements.'}
    persist(report)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'corpus_sha256': fingerprint,
                      'negative_controls': controls, 'cpu_model': cpu_model, 'summary': summary}, allow_nan=False))


if __name__ == '__main__':
    main()
