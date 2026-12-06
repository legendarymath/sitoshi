"""Measure the signature-byte frontier for the independent-key T2317 payment model."""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time

import numpy as np

N = 256
PAYMENT_LIMIT = 3987924
BYTE_TARGET = 50000
FALCON_COUNT = 2719
ROUNDS = 7
E4 = ('MAYO-1', 'MAYO-2', 'MAYO-3', 'OV-Ip', 'OV-Ip-pkc',
      'OV-Ip-pkc-skc', 'OV-Is', 'OV-Is-pkc', 'OV-Is-pkc-skc', 'QRUOV-1q127L3-aes')
SQI = 'SQIsign-p324-3'
FALCON = 'Falcon-padded-512'

NATIVE = r'''
#include <oqs/oqs.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef struct {
    const OQS_SIG *alg;
    const uint8_t *pk, *sig, *msg;
} payment;

const char *version(void) { return OQS_version(); }
size_t pk_bytes(const OQS_SIG *alg) { return alg->length_public_key; }
size_t sig_bytes(const OQS_SIG *alg) { return alg->length_signature; }

int make_payment(const OQS_SIG *alg, uint8_t *pk, uint8_t *sig, const uint8_t *msg) {
    uint8_t *sk = OQS_MEM_malloc(alg->length_secret_key);
    if (!sk) return -1;
    size_t written = 0;
    int rc = OQS_SIG_keypair(alg, pk, sk);
    if (rc == OQS_SUCCESS) rc = OQS_SIG_sign(alg, sig, &written, msg, 32, sk);
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    return rc == OQS_SUCCESS && written == alg->length_signature ? 0 : -1;
}

int check_batch(const payment *rows, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        const payment *p = rows + i;
        if (OQS_SIG_verify(p->alg, p->msg, 32, p->sig,
                           p->alg->length_signature, p->pk) != OQS_SUCCESS) return -1;
    }
    return 0;
}
'''

class Payment(ct.Structure):
    _fields_ = [(name, ct.c_void_p) for name in ('alg', 'pk', 'sig', 'msg')]


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    return b'\xfe' + n.to_bytes(4, 'little')


def load_native(directory):
    src = Path(directory) / 'panel.c'
    obj = src.with_suffix('.so')
    src.write_text(NATIVE, encoding='utf-8')
    flags = ['-loqs']
    if shutil.which('pkg-config'):
        pc = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if pc.returncode == 0:
            flags = shlex.split(pc.stdout)
    subprocess.run(['cc', '-std=c11', '-O2', '-shared', '-fPIC', str(src), '-o', str(obj), *flags], check=True)
    lib = ct.CDLL(str(obj))
    ptr = ct.c_void_p
    for name, args, result in (
        ('OQS_init', [], None), ('OQS_SIG_new', [ct.c_char_p], ptr),
        ('OQS_SIG_free', [ptr], None), ('version', [], ct.c_char_p),
        ('pk_bytes', [ptr], ct.c_size_t), ('sig_bytes', [ptr], ct.c_size_t),
        ('make_payment', [ptr, ptr, ptr, ptr], ct.c_int),
        ('check_batch', [ct.POINTER(Payment), ct.c_size_t], ct.c_int)):
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = args, result
    lib.OQS_init()
    return lib


def byte_frontier(item, weight):
    # Replacing any number of MAYO-2 payments with SQIsign preserves this search ceiling.
    ceiling = N * item['MAYO-2']
    assert item[SQI] <= item['MAYO-2'] and N * max(weight[SQI], weight['MAYO-2']) <= PAYMENT_LIMIT
    infinity = 1000000000
    assert infinity + max(weight.values()) < np.iinfo(np.int32).max
    # dp[k,b] is the least modeled weight for exactly k E4 payments in b framed item bytes.
    dp = np.full((N + 1, ceiling + 1), infinity, dtype=np.int32)
    dp[0, 0] = 0
    for k in range(1, N + 1):
        for name in E4:
            b = item[name]
            dest = dp[k, b:]
            np.minimum(dest, dp[k - 1, :-b] + weight[name], out=dest)
    frontier = {}
    for sq_count in range(N + 1):
        k = N - sq_count
        feasible = np.flatnonzero(dp[k] <= PAYMENT_LIMIT - sq_count * weight[SQI])
        assert feasible.size
        b = int(feasible[0])
        vector_bytes = len(compact(N)) + b + sq_count * item[SQI]
        total_weight = int(dp[k, b]) + sq_count * weight[SQI]
        counts = {SQI: sq_count} if sq_count else {}
        while k:
            name = next(name for name in E4 if b >= item[name] and
                        int(dp[k - 1, b - item[name]]) + weight[name] == int(dp[k, b]))
            counts[name] = counts.get(name, 0) + 1
            b -= item[name]
            k -= 1
        assert b == 0 and sum(counts.values()) == N
        assert sum(weight[name] * count for name, count in counts.items()) == total_weight <= PAYMENT_LIMIT
        assert len(compact(N)) + sum(item[name] * count for name, count in counts.items()) == vector_bytes
        frontier[sq_count] = (vector_bytes, total_weight, counts)
    return frontier


def make_fixtures(lib, alg, name, pk_len, sig_len, count):
    fixtures = []
    key_ids = set()
    for i in range(count):
        seed = b'Sitoshi/survey/payment-frontier/v1\x00' + name.encode() + b'\x00' + i.to_bytes(4, 'little')
        msg = ct.create_string_buffer(hashlib.sha256(seed).digest(), 32)
        pk, sig = ct.create_string_buffer(pk_len), ct.create_string_buffer(sig_len)
        assert lib.make_payment(alg, pk, sig, msg) == 0, name
        key_ids.add(hashlib.sha256(pk.raw).digest())
        row = Payment(alg, ct.addressof(pk), ct.addressof(sig), ct.addressof(msg))
        fixtures.append((row, pk, sig, msg))
    assert len(key_ids) == count
    if fixtures:
        row, pk, sig, msg = fixtures[0]
        assert lib.check_batch(ct.byref(row), 1) == 0
        other = ct.create_string_buffer(hashlib.sha256(msg.raw).digest(), 32)
        altered = Payment(alg, ct.addressof(pk), ct.addressof(sig), ct.addressof(other))
        assert lib.check_batch(ct.byref(altered), 1) != 0
    return fixtures


def ordered_batch(fixtures, seed):
    order = list(range(len(fixtures)))
    random.Random(seed).shuffle(order)
    return (Payment * len(order))(*(fixtures[i][0] for i in order))


def timed(lib, rows):
    start = time.thread_time_ns()
    rc = lib.check_batch(rows, len(rows))
    elapsed = time.thread_time_ns() - start
    assert rc == 0 and elapsed > 0
    return elapsed


def measure(lib, handles):
    names = (*E4, SQI, FALCON)
    pk = {name: lib.pk_bytes(handles[name]) for name in names}
    sig = {name: lib.sig_bytes(handles[name]) for name in names}
    item = {name: sig[name] + len(compact(sig[name])) for name in names}
    # T2317's calibrated first-disclosure payment template, including key and signature length prefixes.
    weight = {name: 335 + pk[name] + len(compact(pk[name])) + item[name] for name in names}
    assert weight['MAYO-2'] == 3506 and weight[SQI] == 620 and item[FALCON] == 669
    frontier = byte_frontier(item, weight)
    first_fit = min(s for s, (b, _, _) in frontier.items() if b <= BYTE_TARGET)
    assert first_fit == 90, ('T2317 profile or template mismatch', first_fit)
    panel = sorted({0, 8, 16, 24, 28, 32, 36, 48, first_fit})
    needed = {name: max(frontier[s][2].get(name, 0) for s in panel) for name in names}
    needed[FALCON] = FALCON_COUNT
    pool = {name: make_fixtures(lib, handles[name], name, pk[name], sig[name], count)
            for name, count in needed.items() if count}
    cases, results = {}, {}
    for s in panel:
        b, w, counts = frontier[s]
        fixtures = [f for name, count in counts.items() for f in pool[name][:count]]
        assert len({hashlib.sha256(f[1].raw).digest() for f in fixtures}) == N
        wire = compact(N) + b''.join(compact(len(f[2].raw)) + f[2].raw for f in fixtures)
        assert len(wire) == b
        cases[s] = fixtures
        results[s] = dict(counts=counts, framed_signature_B=b, modeled_payment_WU=w, paired_ns=[])
    # Warm all native verification paths. Generate keys and shuffle rows outside the timed region.
    for name, fixtures in pool.items():
        timed(lib, ordered_batch(fixtures, 1))
    for r in range(ROUNDS):
        order = panel.copy()
        random.Random(8219 + r).shuffle(order)
        for s in order:
            target = ordered_batch(cases[s], 71000 + r * 257 + s)
            control = ordered_batch(pool[FALCON], 41000 + r * 257 + s)
            if (r + panel.index(s)) % 2:
                base, mix = timed(lib, control), timed(lib, target)
            else:
                mix, base = timed(lib, target), timed(lib, control)
            results[s]['paired_ns'].append([mix, base])
    for data in results.values():
        pairs = data['paired_ns']
        ratios = [a / b for a, b in pairs]
        data.update(median_ratio=statistics.median(ratios), max_ratio=max(ratios),
                    passes_all_pairs=all(5 * a <= 6 * b for a, b in pairs))
    passing = [s for s in panel if results[s]['passes_all_pairs']]
    best = min(passing, key=lambda s: (results[s]['framed_signature_B'], s)) if passing else None
    return dict(status='PASS', liboqs=lib.version().decode(), architecture=platform.machine(),
                pinned_cpu=next(iter(os.sched_getaffinity(0))), source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                profile_pk_sig_B={n: [pk[n], sig[n]] for n in names},
                byte_min_by_exact_sqisign_count=[frontier[s][0] for s in range(N + 1)],
                minimum_sqisign_at_50000_B=first_fit, timed_panels=results,
                best_passing_sqisign_count=best,
                best_passing_vector_B=results[best]['framed_signature_B'] if best is not None else None,
                best_passing_bytes_minus_target=results[best]['framed_signature_B']-BYTE_TARGET if best is not None else None,
                scope='Minimum framed bytes are exact within the named suite list and T2317 modeled payment weights. Timing covers valid native signature checks on synthetic digests. Each timed SQIsign count uses one byte-minimizing composition, breaking ties by least weight then E4 list order. The Falcon denominator is a CPU reference. Keys, messages, suite assignments, commitment hashing, full relay and consensus pricing are outside the signature vector and timing result.')


def main():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory() as directory:
        lib = load_native(directory)
        handles = {}
        try:
            for name in (*E4, SQI, FALCON):
                handles[name] = lib.OQS_SIG_new(name.encode())
                if not handles[name]:
                    raise RuntimeError('Missing liboqs profile ' + name)
            print(json.dumps(measure(lib, handles), sort_keys=True), flush=True)
        finally:
            for handle in handles.values():
                if handle:
                    lib.OQS_SIG_free(handle)


if __name__ == '__main__':
    main()
