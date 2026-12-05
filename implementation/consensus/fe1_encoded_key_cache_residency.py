"""Measure first-reference Falcon verification with materialized, encoded keys.

Run from any directory with Python 3, a C99 compiler, Linux x86-64 and liboqs.
The native timer includes slot selection and OQS_SIG_verify. Fixture generation,
cache preparation, parsing FE-1 and the disclosure that populated the table are
outside the timer. Each payment visits its key once per pass. CLFLUSH operates
on the selected key buffers before a batch. Hardware can prefetch during it.
"""

import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import shlex
import statistics
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'benchmarks' / 'fe1_encoded_key_cache_residency.json'
SIZES = (32, 256, 1024)
MODES = ('direct_touch', 'table_touch', 'direct_flush', 'table_flush')
ORDERS = ((0, 1, 3, 2), (1, 2, 0, 3), (2, 3, 1, 0), (3, 0, 2, 1))

NATIVE = r'''
#define _GNU_SOURCE
#include <cpuid.h>
#include <emmintrin.h>
#include <inttypes.h>
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void require(int ok, const char *reason) {
    if (!ok) { fprintf(stderr, "%s\n", reason); exit(1); }
}

static uint64_t thread_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static uint8_t *allocate(size_t bytes) {
    void *p = NULL;
    require(posix_memalign(&p, 64, bytes) == 0, "aligned allocation");
    memset(p, 0, bytes);
    return p;
}

static uint32_t step_rng(uint32_t *state) {
    uint32_t x = *state;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    return *state = x;
}

static void touch(const uint8_t *p, size_t bytes) {
    const volatile uint8_t *v = p;
    for (size_t i = 0; i < bytes; i += 64) (void)v[i];
}

static void flush(const uint8_t *p, size_t bytes) {
    for (size_t i = 0; i < bytes; i += 64) _mm_clflush(p + i);
}

static void profile(const OQS_SIG *alg, size_t n, int cpu) {
    const size_t pk_len = alg->length_public_key;
    const size_t stride = (pk_len + 63) / 64 * 64;
    const size_t sig_len = alg->length_signature;
    const size_t slab = n * stride;
    uint8_t *direct = allocate(slab), *table = allocate(slab);
    uint8_t *messages = allocate(n * 32), *sigs = allocate(n * sig_len);
    uint8_t *sk = allocate(alg->length_secret_key);
    uint16_t *slots = (uint16_t *)allocate(n * sizeof(*slots));
    uint32_t seed = 0x03040001u ^ (uint32_t)n;
    for (size_t i = 0; i < n; ++i) slots[i] = (uint16_t)i;
    for (size_t i = n - 1; i > 0; --i) {
        size_t j = step_rng(&seed) % (i + 1);
        uint16_t t = slots[i]; slots[i] = slots[j]; slots[j] = t;
    }
    for (size_t i = 0; i < n; ++i) {
        uint8_t *msg = messages + i * 32, *pk = direct + i * stride;
        memcpy(msg, "Sitoshi/FE1/cache", 17);
        msg[28] = (uint8_t)(n >> 8); msg[29] = (uint8_t)n;
        msg[30] = (uint8_t)(i >> 8); msg[31] = (uint8_t)i;
        size_t written = 0;
        require(OQS_SIG_keypair(alg, pk, sk) == OQS_SUCCESS, "keypair");
        require(OQS_SIG_sign(alg, sigs + i * sig_len, &written, msg, 32, sk) == OQS_SUCCESS, "sign");
        require(written == sig_len, "padded signature size");
        memcpy(table + slots[i] * stride, pk, pk_len);
    }
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    for (size_t i = 0; i < n; ++i) {
        uint8_t *msg = messages + 32 * i;
        const uint8_t *sig = sigs + sig_len * i;
        const uint8_t *pk = table + stride * slots[i];
        require(memcmp(pk, direct + stride * i, pk_len) == 0, "slot mapping");
        require(OQS_SIG_verify(alg, msg, 32, sig, sig_len, pk) == OQS_SUCCESS, "positive control");
        msg[0] ^= 1;
        require(OQS_SIG_verify(alg, msg, 32, sig, sig_len, pk) != OQS_SUCCESS, "changed message accepted");
        msg[0] ^= 1;
        const uint8_t *other = table + stride * slots[(i + 1) % n];
        require(OQS_SIG_verify(alg, msg, 32, sig, sig_len, other) != OQS_SUCCESS, "wrong slot accepted");
    }
    const int orders[4][4] = {{0,1,3,2}, {1,2,0,3}, {2,3,1,0}, {3,0,2,1}};
    for (int pass = 0; pass < 16; ++pass) {
        for (int pos = 0; pos < 4; ++pos) {
            int mode = orders[pass % 4][pos];
            int indexed = mode & 1;
            const uint8_t *keys = indexed ? table : direct;
            flush(direct, slab); flush(table, slab); _mm_mfence();
            touch(messages, n * 32); touch(sigs, n * sig_len);
            touch((const uint8_t *)slots, n * sizeof(*slots));
            if (mode < 2) touch(keys, slab);
            _mm_mfence();
            require(sched_getcpu() == cpu, "affinity before batch");
            uint64_t begin = thread_ns();
            size_t accepted = 0;
            for (size_t i = 0; i < n; ++i) {
                size_t slot = indexed ? slots[i] : i;
                accepted += OQS_SIG_verify(alg, messages + 32*i, 32,
                    sigs + sig_len*i, sig_len, keys + stride*slot) == OQS_SUCCESS;
            }
            uint64_t end = thread_ns();
            require(accepted == n && end > begin && sched_getcpu() == cpu, "timed batch");
            printf("%zu %d %d %d %zu %" PRIu64 "\n", n, pass, pos, mode, accepted, end - begin);
        }
    }
    free(slots); free(sigs); free(messages); free(table); free(direct);
}

int main(void) {
    unsigned a, b, c, d;
    require(__get_cpuid(1, &a, &b, &c, &d) && (d & (1u << 19)) &&
        (((b >> 8) & 255u) * 8u == 64u), "requires 64-byte x86 CLFLUSH");
    cpu_set_t allowed, pinned;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "get affinity");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "no allowed CPU");
    CPU_ZERO(&pinned); CPU_SET(cpu, &pinned);
    require(sched_setaffinity(0, sizeof(pinned), &pinned) == 0, "pin CPU");
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512");
    require(alg && alg->length_public_key == 897 && alg->length_signature == 666, "Falcon-padded-512 profile");
    printf("meta %d %s\n", cpu, OQS_version());
    const size_t sizes[] = {32, 256, 1024};
    for (size_t i = 0; i < sizeof(sizes)/sizeof(sizes[0]); ++i) profile(alg, sizes[i], cpu);
    OQS_SIG_free(alg); OQS_destroy();
    return 0;
}
'''


def build_run():
    compiler = shlex.split(os.environ.get('CC', 'cc'))
    flags = ['-O3', '-std=c99', '-Wall', '-Wextra', '-I/usr/local/include']
    libs = ['-L/usr/local/lib', '-L/usr/local/lib64', '-Wl,-rpath,/usr/local/lib',
            '-Wl,-rpath,/usr/local/lib64', '-loqs', '-lcrypto', '-pthread']
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp) / 'bench.c', Path(tmp) / 'bench'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run([*compiler, *flags, str(src), '-o', str(exe), *libs], check=True)
        output = subprocess.check_output([str(exe)], text=True).splitlines()
    version = subprocess.check_output([*compiler, '--version'], text=True).splitlines()[0]
    return output, {'compiler': version, 'flags': flags + libs}


def summarize(rows, n):
    samples = []
    for p in range(16):
        batch = {}
        for pos, mode in enumerate(ORDERS[p % 4]):
            size, run, place, path, accepted, ns = next(rows)
            if (size, run, place, path, accepted) != (n, p, pos, mode, n) or ns <= 0:
                raise ValueError('incomplete or out-of-order timing record')
            batch[MODES[mode]] = ns
        samples.append(batch)
    comparisons = {}
    for left, right in [('table_touch', 'direct_touch'), ('table_flush', 'direct_flush'),
                        ('table_flush', 'direct_touch'), ('table_flush', 'table_touch')]:
        ratios = [b[left] / b[right] for b in samples]
        comparisons[f'{left}_over_{right}'] = {
            'paired_median': statistics.median(ratios), 'paired_max': max(ratios),
            'pairs_above_1p10': sum(10*b[left] > 11*b[right] for b in samples)}
    return {'keys': n, 'payments_per_batch': n, 'encoded_key_bytes': n * 897,
            'aligned_bytes_per_key_slab': n * 960, 'permutation_seed': 0x03040001 ^ n,
            'changed_messages_rejected': n, 'wrong_slots_rejected': n,
            'execution_order_by_pass': [[MODES[i] for i in ORDERS[p % 4]] for p in range(16)],
            'batch_thread_ns': samples, 'median_thread_ns_per_payment': {
                m: statistics.median(b[m] for b in samples) / n for m in MODES},
            'comparisons': comparisons}


def main():
    transitions = [pair for order in ORDERS for pair in zip(order, order[1:])]
    if sorted(transitions) != sorted(itertools.permutations(range(4), 2)):
        raise ValueError('order schedule lost its carryover balance')
    lines, build = build_run()
    label, cpu, oqs = lines[0].split(maxsplit=2)
    if label != 'meta':
        raise ValueError('missing native build metadata')
    rows = (list(map(int, line.split())) for line in lines[1:])
    profiles = [summarize(rows, n) for n in SIZES]
    if next(rows, None) is not None:
        raise ValueError('unexpected trailing samples')
    cpu_model = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                      if line.startswith('model name')), 'unreported')
    data = {'instrument_status': 'PASS', 'proposal': 'SIT-BIP-0304 R5.1',
            'algorithm': 'Falcon-padded-512', 'liboqs': oqs, 'platform': platform.platform(),
            'cpu_model': cpu_model, 'logical_cpu': int(cpu), 'build': build,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'clock': 'CLOCK_THREAD_CPUTIME_ID', 'cache_line_bytes': 64,
            'scope': 'Fresh signed fixtures. Resolved slots with encoded public keys. Both key slabs flushed before each batch. Touch paths then read one byte per selected cache line. Shared payment inputs pre-touched in all paths. No eviction between checks. Ratios describe this host and workload.',
            'profiles': profiles}
    payload = json.dumps(data, indent=2, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUT.parent,
                                     prefix=OUT.stem + '.', delete=False) as f:
        pending = Path(f.name)
    try:
        pending.write_text(payload, encoding='utf-8')
        if json.loads(pending.read_text(encoding='utf-8')) != data:
            raise ValueError('dataset round-trip mismatch')
        os.replace(pending, OUT)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'instrument_status': 'PASS', 'dataset': str(OUT.relative_to(ROOT)),
                      'sha256': hashlib.sha256(OUT.read_bytes()).hexdigest(),
                      'profiles': [{'keys': p['keys'], 'comparisons': p['comparisons']} for p in profiles]}))


if __name__ == '__main__':
    main()
