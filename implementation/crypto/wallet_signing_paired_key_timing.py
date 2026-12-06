"""Paired signing-time screen on ephemeral wallet keys. Run with --raw for replay data."""
import argparse
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
import platform
import random
import re
import statistics
import time
from contextlib import ExitStack

import numpy as np
import oqs


SCHEMES = ('Falcon-padded-512', 'ML-DSA-44', 'SLH-DSA-SHA2-128s', 'MAYO-2')
COHORTS = 4
DRAWS = 8191
ORDER_SEED = 143501
BYTE = ct.c_ubyte
PTR = ct.POINTER(BYTE)
CLOCK = time.thread_time_ns


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def mechanism(label, enabled):
    def norm(name):
        return re.sub('[^a-z0-9]', '', name.lower())
    aliases = {norm(label)}
    if label == 'SLH-DSA-SHA2-128s':
        aliases.add('slhdsapuresha2128s')
    hits = [name for name in enabled if norm(name) in aliases]
    require(len(hits) == 1, f'{label}: expected one enabled mechanism, got {hits}')
    return hits[0]


def load_native():
    candidates = [ctypes.util.find_library('oqs'), '/usr/local/lib/liboqs.so', 'liboqs.so']
    errors = []
    for path in dict.fromkeys(filter(None, candidates)):
        try:
            lib = ct.CDLL(path)
            break
        except OSError as exc:
            errors.append(str(exc))
    else:
        raise RuntimeError(str(errors))
    prototypes = {
        'OQS_version': (ct.c_char_p, []),
        'OQS_SIG_new': (ct.c_void_p, [ct.c_char_p]),
        'OQS_SIG_free': (None, [ct.c_void_p]),
        'OQS_SIG_sign': (ct.c_int, [ct.c_void_p, PTR, ct.POINTER(ct.c_size_t), PTR, ct.c_size_t, PTR]),
        'OQS_SIG_verify': (ct.c_int, [ct.c_void_p, PTR, ct.c_size_t, PTR, ct.c_size_t, PTR]),
    }
    for name, (result, args) in prototypes.items():
        function = getattr(lib, name)
        function.restype = result
        function.argtypes = args
    return lib


def digest(label):
    return (BYTE * 32).from_buffer_copy(hashlib.sha256(b'Sitoshi/wallet-timing/v1/' + label.encode()).digest())


def new_key(name):
    with oqs.Signature(name) as signer:
        public = signer.generate_keypair()
        secret = signer.export_secret_key()
        require(len(secret) == signer.details['length_secret_key'], 'secret length mismatch')
        require(len(public) == signer.details['length_public_key'], 'public length mismatch')
        return (public, secret), int(signer.details['length_signature'])


def screen(differences, seed):
    # Under the sharp null, independently reversing the random A/B order of a
    # pair reverses its difference. RMS scaling is invariant to those reversals.
    # Taking the maximum avoids cancellation when keys differ in opposite directions.
    data = np.asarray(differences, dtype=np.float64)
    rms = np.sqrt(np.mean(data * data, axis=1))
    scaled = data / np.maximum(rms[:, None], 1.0)
    observed = float(np.max(np.abs(np.mean(scaled, axis=1))))
    rng = np.random.default_rng(seed)
    exceed = 0
    for start in range(0, DRAWS, 128):
        count = min(128, DRAWS - start)
        signs = 2 * rng.integers(0, 2, size=(count, *scaled.shape), dtype=np.int8) - 1
        permuted = np.max(np.abs(np.mean(signs * scaled, axis=2)), axis=1)
        exceed += int(np.count_nonzero(permuted >= observed - 1e-12))
    return (1 + exceed) / (1 + DRAWS)


def measure(lib, name, index, raw):
    cohorts = []
    capacities = set()
    for _ in range(COHORTS):
        pair = []
        for _ in range(2):
            material, cap = new_key(name)
            pair.append(material)
            capacities.add(cap)
        cohorts.append(pair)
    require(len(capacities) == 1, 'signature capacity changed')
    require(len({key[0] for pair in cohorts for key in pair}) == 2 * COHORTS, 'duplicate public key')
    capacity = capacities.pop()
    public_buf = (BYTE * len(cohorts[0][0][0]))()
    secret_buf = (BYTE * len(cohorts[0][0][1]))()
    sig = (BYTE * capacity)()
    size = ct.c_size_t()
    size_ptr = ct.pointer(size)
    handle = lib.OQS_SIG_new(name.encode())
    require(handle, f'native library does not expose {name}')
    with ExitStack() as cleanup:
        cleanup.callback(lib.OQS_SIG_free, handle)
        cleanup.callback(ct.memset, secret_buf, 0, ct.sizeof(secret_buf))
        def sign(key, msg):
            public, secret = key
            ct.memmove(secret_buf, secret, len(secret))
            ct.memmove(public_buf, public, len(public))
            ct.memset(sig, 0, capacity)
            size.value = 0
            start = CLOCK()
            status = lib.OQS_SIG_sign(handle, sig, size_ptr, msg, 32, secret_buf)
            elapsed = CLOCK() - start
            require(status == 0 and 0 < size.value <= capacity, 'signing failed')
            require(lib.OQS_SIG_verify(handle, msg, 32, sig, size.value, public_buf) == 0, 'verification failed')
            return elapsed

        # Measure the whole sign/verify cycle once per key to budget the slowest
        # algorithms. Sample count is frozen before drawing any experimental pairs.
        pilot = []
        for pair in cohorts:
            for key in pair:
                start = time.monotonic_ns()
                sign(key, digest('pilot'))
                pilot.append(time.monotonic_ns() - start)
        wrong_msg = digest('wrong-message')
        require(lib.OQS_SIG_verify(handle, wrong_msg, 32, sig, size.value, public_buf) != 0, 'wrong-message control accepted')
        pairs = max(4, min(128, int(12_000_000_000 / (4 * COHORTS * max(pilot)))))
        order = random.Random(ORDER_SEED + index)
        results = {mode: [[] for _ in cohorts] for mode in ('real', 'sham')}
        for repetition in range(pairs):
            blocks = [(i, mode) for i in range(COHORTS) for mode in results]
            order.shuffle(blocks)
            for i, mode in blocks:
                a, b = cohorts[i]
                msg = digest(f'{index}/{i}/{repetition}')
                # Balance which physical key supplies both sham calls over time.
                keys = (a, b) if mode == 'real' else (cohorts[i][repetition % 2],) * 2
                labels = [0, 1]
                order.shuffle(labels)
                timings = [0, 0]
                for side in labels:
                    timings[side] = sign(keys[side], msg)
                results[mode][i].append(timings)

    values = {m: np.asarray(rows, dtype=np.int64) for m, rows in results.items()}
    differences = {m: x[:, :, 1] - x[:, :, 0] for m, x in values.items()}
    sham_medians = np.median(values['sham'], axis=(1, 2))
    injected = differences['sham'] + np.rint(.05 * sham_medians).astype(np.int64)[:, None]
    base_seed = ORDER_SEED + 100 * index
    report = {
        'mechanism': name, 'pairs_per_cohort_per_arm': pairs,
        'verified_experimental_signatures': 4 * COHORTS * pairs,
        'real_median_sign_us_by_key': (np.median(values['real'], axis=1) / 1000).round(3).tolist(),
        'real_mean_paired_B_minus_A_ns': np.mean(differences['real'], axis=1).round(1).tolist(),
        'sham_mean_paired_B_minus_A_ns': np.mean(differences['sham'], axis=1).round(1).tolist(),
        'real_p': screen(differences['real'], base_seed),
        'sham_p': screen(differences['sham'], base_seed + 1),
        'synthetic_5pct_p': screen(injected, base_seed + 1),
    }
    if raw:
        report['paired_ns_in_AB_order'] = results
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--raw', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU pin failed')
    # Test inference independently of timings. The no-effect tie must give 1.
    zero = np.zeros((COHORTS, 32))
    require(screen(zero, 1) == 1 and screen(zero + 100, 2) < .01, 'randomization self-test failed')
    lib = load_native()
    enabled = oqs.get_enabled_sig_mechanisms()
    names = [mechanism(s, enabled) for s in SCHEMES]
    rows = [measure(lib, name, i, args.raw) for i, name in enumerate(names)]
    previous = 0.0
    for rank, row in enumerate(sorted(rows, key=lambda x: x['real_p'])):
        previous = max(previous, min(1., (len(rows) - rank) * row['real_p']))
        row['real_holm_p'] = previous
    print(json.dumps({'liboqs': lib.OQS_version().decode(), 'machine': platform.machine(), 'pinned_cpu': cpu,
        'clock': 'sign call thread CPU time, ns, includes ctypes entry and native RNG CPU',
        'order_seed': ORDER_SEED, 'randomization_draws': DRAWS, 'rows': rows,
        'interpretation': 'A small adjusted p flags a repeatable timing question for the sampled keys. Inspect sham and synthetic controls. A large p has limited meaning when the 5% synthetic shift also goes undetected. This experiment measures host CPU timing only. Physical power, EM, memory-bus traces and device latency require device measurements.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
