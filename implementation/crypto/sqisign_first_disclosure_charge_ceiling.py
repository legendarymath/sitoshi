"""Find the largest integral SQIsign first-payment weight compatible with both limits.

Each payment independently discloses its key. The signature vector carries its
count and an item length per signature. Its receiver already has the suite order,
keys and messages. The payment model carries forward T2322's 335 WU overhead.
F2 supplies the other suites' first-disclosure charges. SQIsign's charge varies.
"""
import json
import os
import platform
import shlex
import shutil
import subprocess
import tempfile
from pathlib import Path

import numpy as np
import oqs


PAYMENTS = 256
VECTOR_LIMIT = 50000
PAYMENT_LIMIT = 3987924
OVERHEAD = 335
INF = 1 << 50
SQ = 'SQIsign-p324-3'
# F2 found two reference-bound first spends. The other eight bind at item size.
F2_REFERENCE_BOUND = {'MAYO-1': 1997, 'MAYO-3': 4629}
WIDTHS = {
    'MAYO-1': (1456, 464), 'MAYO-2': (2928, 239), 'MAYO-3': (2986, 681),
    'OV-Ip': (321300, 135), 'OV-Ip-pkc': (46591, 135),
    'OV-Ip-pkc-skc': (46591, 135), 'OV-Is': (412160, 96),
    'OV-Is-pkc': (66576, 96), 'OV-Is-pkc-skc': (66576, 96),
    'QRUOV-1q127L3-aes': (24256, 200), SQ: (83, 200),
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def compact_size(n):
    if n < 253:
        return 1
    if n <= 65535:
        return 3
    if n <= 4294967295:
        return 5
    return 9


def profile_rows():
    rows = {}
    for name, expected in WIDTHS.items():
        with oqs.Signature(name) as alg:
            public = alg.details['length_public_key']
            signature = alg.details['length_signature']
        require((public, signature) == expected, f'Profile width changed for {name}')
        item = compact_size(signature) + signature
        key_item = compact_size(public) + public
        charge = max(item + key_item, F2_REFERENCE_BOUND.get(name, 0))
        rows[name] = (item, OVERHEAD + charge)
    return rows


def totals(counts, rows, sq_weight):
    count = sum(counts.values())
    size = compact_size(count) + sum(n * rows[s][0] for s, n in counts.items())
    weight = sum(n * (sq_weight if s == SQ else rows[s][1]) for s, n in counts.items())
    return size, weight


def search(rows):
    sq_bytes, bare_sq = rows[SQ]
    capacity = VECTOR_LIMIT - compact_size(PAYMENTS)
    regular = {s: row for s, row in rows.items() if s != SQ}
    # dp[n,b] is the minimum WU for exactly n non-SQ payments using at most b
    # framed item bytes. Removing the last payment proves the recurrence.
    dp = np.full((PAYMENTS + 1, capacity + 1), INF, dtype=np.int64)
    dp[0, :] = 0
    for n in range(1, PAYMENTS + 1):
        for item, weight in regular.values():
            dest = dp[n, item:]
            np.minimum(dest, dp[n - 1, :-item] + weight, out=dest)
    require(int(dp[PAYMENTS, capacity]) > PAYMENT_LIMIT, 'A no-SQ mix fits; the SQ ceiling is unbounded')
    ceilings = {}
    for k in range(1, PAYMENTS + 1):
        room = capacity - k * sq_bytes
        if room < 0:
            continue
        other_weight = int(dp[PAYMENTS - k, room])
        limit = (PAYMENT_LIMIT - other_weight) // k
        if limit >= bare_sq:
            ceilings[k] = limit
    require(bool(ceilings), 'No mix fits at the serialized SQ floor')
    best = max(ceilings.values())
    k = min(n for n, value in ceilings.items() if value == best)
    room = capacity - k * sq_bytes
    counts = {SQ: k}
    for n in range(PAYMENTS - k, 0, -1):
        current = int(dp[n, room])
        for s, (item, weight) in regular.items():
            if room >= item and int(dp[n - 1, room - item]) + weight == current:
                counts[s] = counts.get(s, 0) + 1
                room -= item
                break
        else:
            raise RuntimeError('Failed to reconstruct an optimum')
    size, weight = totals(counts, rows, best)
    require(sum(counts.values()) == PAYMENTS and size <= VECTOR_LIMIT and weight <= PAYMENT_LIMIT,
            'Reconstructed payment vector exceeds a limit')
    # Cheapest payment weight at best+1, including the no-SQ alternative.
    next_options = []
    for j in range(PAYMENTS + 1):
        room = capacity - j * sq_bytes
        if room >= 0 and int(dp[PAYMENTS - j, room]) < INF:
            next_options.append(int(dp[PAYMENTS - j, room]) + j * (best + 1))
    next_weight = min(next_options)
    require(next_weight > PAYMENT_LIMIT, 'A composition still fits one WU higher')
    return {'highest_total_sq_payment_WU': best, 'highest_sq_item_charge_WU': best - OVERHEAD,
            'minimum_sq_count_at_serialized_floor': min(ceilings), 'witness_counts': counts,
            'witness_framed_signature_B': size, 'witness_payment_WU': weight,
            'lightest_payment_WU_at_ceiling_plus_one': next_weight,
            'excess_WU_at_ceiling_plus_one': next_weight - PAYMENT_LIMIT}


NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

struct pool {
    OQS_SIG *alg;
    size_t count;
    uint8_t *keys, *signatures, *messages;
};

static void fail(const char *message) { fprintf(stderr, "%s\n", message); exit(2); }

static struct pool prepare(const char *name, size_t count, size_t pk, size_t sig) {
    struct pool p = {0};
    p.alg = OQS_SIG_new(name);
    if (!p.alg || p.alg->length_public_key != pk || p.alg->length_signature != sig)
        fail("Native suite identity or width mismatch");
    p.count = count;
    p.keys = calloc(count, pk);
    p.signatures = calloc(count, sig);
    p.messages = calloc(count, 32);
    uint8_t *secret = malloc(p.alg->length_secret_key);
    if (!p.keys || !p.signatures || !p.messages || !secret) fail("Pool allocation failed");
    for (size_t i = 0; i < count; ++i) {
        size_t actual = 0;
        uint8_t *msg = p.messages + 32*i;
        memcpy(msg, "Sitoshi-charge-ceiling", 22);
        msg[28] = (uint8_t)name[0]; msg[30] = (uint8_t)(i >> 8); msg[31] = (uint8_t)i;
        if (OQS_SIG_keypair(p.alg, p.keys + pk*i, secret) != OQS_SUCCESS ||
            OQS_SIG_sign(p.alg, p.signatures + sig*i, &actual, msg, 32, secret) != OQS_SUCCESS ||
            actual != sig) fail("Native signature preparation failed");
    }
    OQS_MEM_secure_free(secret, p.alg->length_secret_key);
    return p;
}

static uint64_t now_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) fail("Thread clock unavailable");
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}

static uint64_t measure(const struct pool *p, size_t start) {
    uint64_t before = now_ns();
    size_t i = start % p->count;
    for (size_t j = 0; j < p->count; ++j) {
        if (OQS_SIG_verify(p->alg, p->messages + 32*i, 32,
                           p->signatures + p->alg->length_signature*i, p->alg->length_signature,
                           p->keys + p->alg->length_public_key*i) != OQS_SUCCESS)
            fail("Payment signature verification failed");
        if (++i == p->count) i = 0;
    }
    return now_ns() - before;
}

static void release(struct pool *p) {
    free(p->keys); free(p->signatures); free(p->messages); OQS_SIG_free(p->alg);
}

int main(int argc, char **argv) {
    int count = argc == 2 ? atoi(argv[1]) : 0;
    if (count < 1 || count > 64) fail("Invalid SQIsign sample count");
    OQS_init();
    struct pool sq = prepare("SQIsign-p324-3", (size_t)count, 83, 200);
    struct pool falcon = prepare("Falcon-padded-512", 2719, 897, 666);
    measure(&sq, 0); measure(&falcon, 0);
    printf("%s\n", OQS_version());
    for (size_t r = 0; r < 7; ++r) {
        uint64_t s, f;
        if (r % 2 == 0) { s = measure(&sq, 13*r); f = measure(&falcon, 257*r); }
        else { f = measure(&falcon, 257*r); s = measure(&sq, 13*r); }
        printf("%llu %llu\n", (unsigned long long)s, (unsigned long long)f);
    }
    release(&sq); release(&falcon); OQS_destroy(); return 0;
}
'''


def time_checks(count):
    allowed = os.sched_getaffinity(0)
    cpu = 8 if 8 in allowed else min(allowed)
    os.sched_setaffinity(0, {cpu})
    flags = ['-loqs']
    if shutil.which('pkg-config'):
        config = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if config.returncode == 0:
            flags = shlex.split(config.stdout)
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'time.c'
        exe = Path(tmp) / 'time_checks'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['cc', '-std=c11', '-O2', str(src), '-o', str(exe), *flags, '-pthread'], check=True)
        lines = subprocess.check_output([str(exe), str(count)], text=True).strip().splitlines()
    require(len(lines) == 8, 'Missing native timing pairs')
    pairs = [list(map(int, line.split())) for line in lines[1:]]
    require(all(len(p) == 2 and min(p) > 0 for p in pairs), 'Invalid times')
    over = sum(5*s > 6*f for s, f in pairs)
    return {'liboqs': lines[0], 'cpu': cpu, 'architecture': platform.machine(),
            'sq_checks': count, 'falcon_checks': 2719, 'paired_thread_ns_sq_falcon': pairs,
            'rounds_above_1_2x': over, 'smallest_observed_ratio': min(s/f for s, f in pairs),
            'outcome': 'SQ_SAMPLE_ALONE_OVER_IN_ALL_PAIRS' if over == 7 else 'SQ_SAMPLE_OVER_IN_SOME_PAIRS' if over else 'SQ_SAMPLE_WITHIN_ALL_PAIRS'}


def main():
    rows = profile_rows()
    control = {'MAYO-2': 91, 'OV-Ip-pkc': 71, 'OV-Is-pkc': 4, SQ: 90}
    require(totals(control, rows, rows[SQ][1]) == (49977, 3984513), 'T2322 anchor mismatch')
    result = search(rows)
    probe = min(64, result['minimum_sq_count_at_serialized_floor'],
                PAYMENT_LIMIT // result['highest_total_sq_payment_WU'])
    require(probe > 0, 'No admissible timing sample')
    timing = time_checks(probe)
    print(json.dumps({'status': 'PASS', 'payment_limit_WU': PAYMENT_LIMIT, 'vector_limit_B': VECTOR_LIMIT,
                      'ceiling': result, 'timing': timing,
                      'scope': 'The integer ceiling is exact for the named fixed-width first-disclosure model. Timing covers independently generated valid signatures on one pinned host core and excludes transaction processing. The sample provides an empirical comparison for these keys. Candidate activation and cross-device timing require separate evidence.'}, sort_keys=True))


if __name__ == '__main__':
    main()
