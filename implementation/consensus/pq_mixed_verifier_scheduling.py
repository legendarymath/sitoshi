"""Measure stable algorithm grouping on one immutable corpus of signed digests."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import statistics
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_mixed_verifier_scheduling.json'
WINDOWS = (1, 16, 64, 256)
SUITES = ('QRUOV-1q31L3-shake', 'MAYO-2')

NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { JOBS = 256, SUITES = 2, ROUNDS = 16 };
static const char *const names[SUITES] = {"QRUOV-1q31L3-shake", "MAYO-2"};
static const unsigned windows[4] = {1, 16, 64, 256};
/* Each arm occupies each position once and precedes every other arm once. */
static const unsigned order[4][4] = {
    {0, 1, 3, 2}, {1, 2, 0, 3}, {2, 3, 1, 0}, {3, 0, 2, 1}
};

typedef struct {
    unsigned suite;
    uint8_t digest[32];
    uint8_t *pk;
    uint8_t *signature;
    size_t signature_len;
} Job;

static OQS_SIG *alg[SUITES];
static Job jobs[JOBS];
static uint8_t corpus_hash[32];
static size_t key_bytes[SUITES], sig_bytes[SUITES];
static unsigned counts[SUITES];

static void require(int condition, const char *message) {
    if (!condition) {
        fprintf(stderr, "%s\n", message);
        exit(EXIT_FAILURE);
    }
}

static uint8_t *allocate(size_t size) {
    uint8_t *p = malloc(size);
    require(p != NULL, "allocation failed");
    return p;
}

static void build_corpus(void) {
    for (unsigned s = 0; s < SUITES; ++s) {
        alg[s] = OQS_SIG_new(names[s]);
        require(alg[s] != NULL, names[s]);
    }
    for (unsigned i = 0; i < JOBS; ++i) {
        Job *j = &jobs[i];
        j->suite = (i % 4 != 0);
        OQS_SIG *a = alg[j->suite];
        uint8_t *sk = allocate(a->length_secret_key);
        j->pk = allocate(a->length_public_key);
        j->signature = allocate(a->length_signature);
        char fixture[128];
        int len = snprintf(fixture, sizeof(fixture), "Sitoshi/mixed-verify/v1/%s/output/%u/value/%u", names[j->suite], i, 10000U + i);
        require(len > 0 && (size_t)len < sizeof(fixture), "fixture encoding failed");
        require(SHA256((const uint8_t *)fixture, (size_t)len, j->digest) != NULL, "fixture hash failed");
        require(OQS_SIG_keypair(a, j->pk, sk) == OQS_SUCCESS, "key generation failed");
        require(OQS_SIG_sign(a, j->signature, &j->signature_len, j->digest, sizeof(j->digest), sk) == OQS_SUCCESS, "signing failed");
        OQS_MEM_cleanse(sk, a->length_secret_key);
        free(sk);
        require(j->signature_len > 0 && j->signature_len <= a->length_signature, "unexpected signature length");
        uint8_t record[128];
        memcpy(record, corpus_hash, 32);
        memcpy(record + 32, j->digest, 32);
        require(SHA256(j->pk, a->length_public_key, record + 64) != NULL, "public key hash failed");
        require(SHA256(j->signature, j->signature_len, record + 96) != NULL, "signature hash failed");
        require(SHA256(record, sizeof(record), corpus_hash) != NULL, "corpus hash failed");
        ++counts[j->suite];
        key_bytes[j->suite] += a->length_public_key;
        sig_bytes[j->suite] += j->signature_len;
    }
}

static uint8_t verify_one(const Job *j) {
    return OQS_SIG_verify(alg[j->suite], j->digest, sizeof(j->digest), j->signature, j->signature_len, j->pk) == OQS_SUCCESS;
}

static void verify_window(unsigned width, uint8_t result[JOBS]) {
    if (width == 1) {
        for (unsigned i = 0; i < JOBS; ++i) result[i] = verify_one(&jobs[i]);
        return;
    }
    for (unsigned start = 0; start < JOBS; start += width) {
        unsigned end = start + width;
        if (end > JOBS) end = JOBS;
        for (unsigned s = 0; s < SUITES; ++s) {
            for (unsigned i = start; i < end; ++i) {
                if (jobs[i].suite == s) result[i] = verify_one(&jobs[i]);
            }
        }
    }
}

static void check_results(const uint8_t result[JOBS], const uint8_t expected[JOBS]) {
    for (unsigned i = 0; i < JOBS; ++i) {
        if (result[i] != expected[i]) {
            fprintf(stderr, "verdict mismatch at input %u: %u versus %u\n", i, (unsigned)result[i], (unsigned)expected[i]);
            exit(EXIT_FAILURE);
        }
    }
}

static unsigned long long now_ns(clockid_t clock_id) {
    struct timespec t;
    require(clock_gettime(clock_id, &t) == 0, "clock_gettime failed");
    return (unsigned long long)t.tv_sec * 1000000000ULL + (unsigned long long)t.tv_nsec;
}

int main(void) {
    OQS_init();
    build_corpus();
    printf("version %s\n", OQS_version());
    for (unsigned s = 0; s < SUITES; ++s) {
        printf("suite %s %u %zu %zu\n", names[s], counts[s], key_bytes[s], sig_bytes[s]);
    }
    printf("hash ");
    for (size_t i = 0; i < sizeof(corpus_hash); ++i) printf("%02x", (unsigned)corpus_hash[i]);
    putchar('\n');

    uint8_t expected[JOBS], result[JOBS];
    memset(expected, 1, sizeof(expected));
    /* Each changed digest belongs to a different algorithm and grouping window. */
    const unsigned changed[2] = {63, 192};
    require(jobs[changed[0]].suite != jobs[changed[1]].suite, "negative controls cover only one suite");
    for (unsigned k = 0; k < 2; ++k) {
        jobs[changed[k]].digest[0] ^= 1;
        expected[changed[k]] = 0;
    }
    for (unsigned arm = 0; arm < 4; ++arm) {
        memset(result, 0xff, sizeof(result));
        verify_window(windows[arm], result);
        check_results(result, expected);
    }
    printf("negative %u %u\n", changed[0], changed[1]);
    for (unsigned k = 0; k < 2; ++k) jobs[changed[k]].digest[0] ^= 1;
    memset(expected, 1, sizeof(expected));
    for (unsigned arm = 0; arm < 4; ++arm) {
        memset(result, 0xff, sizeof(result));
        verify_window(windows[arm], result);
        check_results(result, expected);
    }
    for (unsigned round = 0; round < ROUNDS; ++round) {
        for (unsigned position = 0; position < 4; ++position) {
            unsigned width = windows[order[round % 4][position]];
            memset(result, 0xff, sizeof(result));
            unsigned long long wall_start = now_ns(CLOCK_MONOTONIC);
            unsigned long long cpu_start = now_ns(CLOCK_THREAD_CPUTIME_ID);
            verify_window(width, result);
            unsigned long long cpu_end = now_ns(CLOCK_THREAD_CPUTIME_ID);
            unsigned long long wall_end = now_ns(CLOCK_MONOTONIC);
            check_results(result, expected);
            require(cpu_end > cpu_start && wall_end > wall_start, "nonpositive timing");
            printf("sample %u %u %u %llu %llu\n", round, position, width, cpu_end - cpu_start, wall_end - wall_start);
        }
    }
    for (unsigned i = 0; i < JOBS; ++i) {
        free(jobs[i].pk);
        free(jobs[i].signature);
    }
    for (unsigned s = 0; s < SUITES; ++s) OQS_SIG_free(alg[s]);
    OQS_destroy();
    return EXIT_SUCCESS;
}
'''


def build_worker(directory):
    source = directory / 'worker.c'
    binary = directory / 'worker'
    source.write_text(NATIVE, encoding='utf-8')
    cc = shlex.split(os.environ.get('CC', 'cc'))
    flags = ['-O3', '-std=c11', '-Wall', '-Wextra', '-Werror']
    oqs_flags = ['-loqs']
    if shutil.which('pkg-config'):
        pkg = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if pkg.returncode == 0:
            oqs_flags = shlex.split(pkg.stdout)
    subprocess.run([*cc, *flags, str(source), *oqs_flags, '-lcrypto', '-o', str(binary)], check=True)
    version = subprocess.check_output([*cc, '--version'], text=True).splitlines()[0]
    return binary, {'command': cc, 'version': version, 'flags': flags + oqs_flags + ['-lcrypto']}


def parse_receipt(output):
    meta = {}
    suites = {}
    samples = []
    for line in output.splitlines():
        kind, *values = line.split()
        if kind == 'sample':
            r, pos, window, cpu, wall = map(int, values)
            samples.append(dict(round=r, position=pos, window=window, thread_cpu_ns=cpu, elapsed_ns=wall))
        elif kind == 'suite':
            name, count, pk, sig = values
            suites[name] = dict(jobs=int(count), public_key_bytes=int(pk), signature_bytes=int(sig))
        elif kind == 'negative':
            meta['changed_digest_indices_rejected_by_all_arms'] = list(map(int, values))
        elif kind == 'version':
            meta['liboqs'] = ' '.join(values)
        elif kind == 'hash':
            meta['corpus_sha256'] = values[0]
        else:
            raise ValueError(f'Unexpected worker record {kind!r}')
    if {name: s['jobs'] for name, s in suites.items()} != dict(zip(SUITES, (64, 192))):
        raise ValueError('Incomplete algorithm corpus')
    if not meta.get('liboqs') or len(bytes.fromhex(meta['corpus_sha256'])) != 32:
        raise ValueError('Incomplete library or corpus identity')
    if meta.get('changed_digest_indices_rejected_by_all_arms') != [63, 192]:
        raise ValueError('Missing indexed negative controls')
    if len(samples) != 64 or any(min(s['thread_cpu_ns'], s['elapsed_ns']) <= 0 for s in samples):
        raise ValueError('Incomplete timing samples')
    orders = []
    for r in range(16):
        rows = [s for s in samples if s['round'] == r]
        if [s['position'] for s in rows] != list(range(4)) or sorted(s['window'] for s in rows) != list(WINDOWS):
            raise ValueError(f'Incomplete timing round {r}')
        orders.append([s['window'] for s in rows])
    for w in WINDOWS:
        if any(sum(o[p] == w for o in orders) != 4 for p in range(4)):
            raise ValueError('Unbalanced arm positions')
        for other in WINDOWS:
            if other != w and sum((w, other) in zip(o, o[1:]) for o in orders) != 4:
                raise ValueError('Unbalanced within-round transitions')
    baseline = {s['round']: s['thread_cpu_ns'] for s in samples if s['window'] == 1}
    summaries = []
    for w in WINDOWS:
        rows = [s for s in samples if s['window'] == w]
        savings = [baseline[s['round']] - s['thread_cpu_ns'] for s in rows]
        summaries.append({'window': w,
                          'median_thread_cpu_ns': statistics.median(s['thread_cpu_ns'] for s in rows),
                          'median_elapsed_ns': statistics.median(s['elapsed_ns'] for s in rows),
                          'median_paired_cpu_ns_saved_vs_input_order': statistics.median(savings),
                          'rounds_using_less_cpu_than_input_order': sum(v > 0 for v in savings)})
    return {**meta, 'suites': suites, 'samples': samples, 'summary': summaries}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=DATASET)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='pq-schedule-') as temp:
        binary, compiler = build_worker(Path(temp))
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        if os.sched_getaffinity(0) != {cpu}:
            raise RuntimeError('Single-CPU affinity failed')
        output = subprocess.check_output([str(binary)], text=True)
    report = parse_receipt(output)
    info = Path('/proc/cpuinfo').read_text().splitlines()
    model = next((line.partition(':')[2].strip() for line in info if line.startswith('model name')), None)
    report.update(status='PASS', benchmark='pq_mixed_verifier_scheduling_v1', machine=platform.machine(),
                  cpu_model=model, kernel=platform.release(), pinned_cpu=cpu, compiler=compiler,
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  corpus_order='One QRUOV job followed by three MAYO jobs, repeated 64 times. Fresh key and signature per input.',
                  scope='Warm repeated verification of one resident corpus of synthetic payment digests on one logical CPU. Grouped arms scan each window once per suite and store each verdict by input index. Thread CPU time includes scanning, dispatch, verification and result writes. Key generation, signing, sighash construction, script execution, failure short-circuiting and cold IBD are outside the timing. Consensus charges require separate evidence.')
    payload = json.dumps(report, indent=2, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=args.output.parent, delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_text(payload, encoding='utf-8')
        if json.loads(tmp.read_text(encoding='utf-8')) != report:
            raise ValueError('Dataset readback failed')
        os.replace(tmp, args.output)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': report['status'], 'dataset': str(args.output), 'corpus_sha256': report['corpus_sha256'],
                      'pinned_cpu': cpu, 'summary': report['summary']}))


if __name__ == '__main__':
    main()
