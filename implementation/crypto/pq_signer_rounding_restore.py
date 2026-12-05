"""Check reproducibility of two liboqs wallet operations under a changed floating-point environment.

Every seed and message is public. The entropy callback is a reproducible lab fixture.
This exercises the installed liboqs dispatch on the reported CPUs. It measures neither
power leakage nor the peak RAM of a physical wallet. Run with python3 on Linux.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import platform
import shlex
import shutil
import statistics
import subprocess
import tempfile
from pathlib import Path


NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <openssl/sha.h>
#include <oqs/oqs.h>
#pragma STDC FENV_ACCESS ON

static const int modes[] = {FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
static const unsigned probe_masks[] = {12, 5, 10, 0};
static uint8_t entropy_block[32], entropy_seed, entropy_domain;
static size_t cursor;
static uint64_t counter, consumed;

static void require(int condition, const char *reason) {
    if (!condition) { fprintf(stderr, "fixture error: %s\n", reason); exit(2); }
}

static void reset_entropy(uint8_t seed, uint8_t domain) {
    entropy_seed = seed;
    entropy_domain = domain;
    cursor = sizeof(entropy_block);
    counter = consumed = 0;
}

/* Reads of different sizes consume the same byte stream. Each operation starts afresh. */
static void public_entropy(uint8_t *out, size_t count) {
    consumed += count;
    while (count) {
        if (cursor == sizeof(entropy_block)) {
            uint8_t input[18] = {'S','I','T','-','F','P','0','1',0,0};
            input[8] = entropy_seed;
            input[9] = entropy_domain;
            for (int i = 0; i < 8; ++i) input[17-i] = (uint8_t)(counter >> (8*i));
            require(SHA256(input, sizeof(input), entropy_block) != NULL, "entropy digest");
            ++counter;
            cursor = 0;
        }
        size_t take = sizeof(entropy_block) - cursor;
        if (take > count) take = count;
        memcpy(out, entropy_block + cursor, take);
        out += take;
        cursor += take;
        count -= take;
    }
}

/* Both signs and two distances distinguish all four modes, including toward zero. */
static unsigned probe(void) {
    volatile double one = 1.0, half = 0x1p-53, three_quarters = 0x1.8p-53;
    volatile double a = one + half, b = -one - half;
    volatile double c = one + three_quarters, d = -one - three_quarters;
    return (a > one) | ((b < -one) << 1) | ((c > one) << 2) | ((d < -one) << 3);
}

static void enter_mode(int m) {
    require(fesetround(modes[m]) == 0 && fegetround() == modes[m], "set rounding mode");
    require(probe() == probe_masks[m], "arithmetic probe did not observe requested mode");
    require(feclearexcept(FE_ALL_EXCEPT) == 0, "clear probe exception flags");
}

static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static void hex_digest(const uint8_t *data, size_t len, char out[65]) {
    uint8_t digest[32];
    require(SHA256(data, len, digest) != NULL, "transcript digest");
    for (size_t i = 0; i < sizeof(digest); ++i) sprintf(out + 2*i, "%02x", digest[i]);
}

static uint8_t *buffer(size_t n) {
    uint8_t *p = calloc(n, 1);
    require(p != NULL, "allocate operation buffer");
    return p;
}

typedef struct { uint64_t ns, entropy; int preserved, ok; } observation;

static observation keygen(const OQS_SIG *alg, int m, uint8_t seed, uint8_t *pk, uint8_t *sk) {
    reset_entropy(seed, 1);
    enter_mode(m);
    uint64_t start = cpu_ns();
    OQS_STATUS rc = OQS_SIG_keypair(alg, pk, sk);
    observation o = {cpu_ns() - start, consumed, fegetround() == modes[m], rc == OQS_SUCCESS};
    enter_mode(0);
    return o;
}

static observation sign_msg(const OQS_SIG *alg, int m, uint8_t seed, const uint8_t *sk,
                            const uint8_t msg[32], uint8_t *sig, size_t *len) {
    reset_entropy(seed, 2);
    enter_mode(m);
    uint64_t start = cpu_ns();
    OQS_STATUS rc = OQS_SIG_sign(alg, sig, len, msg, 32, sk);
    observation o = {cpu_ns() - start, consumed, fegetround() == modes[m], rc == OQS_SUCCESS};
    enter_mode(0);
    if (o.ok) require(*len > 0 && *len <= alg->length_signature, "signature length");
    return o;
}

static int valid(const OQS_SIG *alg, const uint8_t *pk, const uint8_t msg[32],
                 const uint8_t *sig, size_t len) {
    return OQS_SIG_verify(alg, msg, 32, sig, len, pk) == OQS_SUCCESS;
}

static void phase(const char *name) { fprintf(stderr, "stage=%s\n", name); fflush(stderr); }

int main(int argc, char **argv) {
    require(argc == 4, "arguments");
    int seed = atoi(argv[2]), m = atoi(argv[3]);
    require(seed >= 0 && seed < 256 && m >= 0 && m < 4, "seed or mode");
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new(argv[1]);
    require(alg != NULL, "algorithm unavailable");
    OQS_randombytes_custom_algorithm(public_entropy);
    uint8_t msg[32] = "Sitoshi public rounding fixture", wrong[32];
    msg[31] = (uint8_t)seed;
    memcpy(wrong, msg, sizeof(wrong));
    wrong[0] ^= 1;
    uint8_t *pk = buffer(alg->length_public_key), *sk = buffer(alg->length_secret_key);
    uint8_t *pk2 = buffer(alg->length_public_key), *sk2 = buffer(alg->length_secret_key);
    uint8_t *ref = buffer(alg->length_signature), *trial = buffer(alg->length_signature);
    size_t nr = 0, nt = 0;
    phase("nearest_baseline");
    observation bk = keygen(alg, 0, seed, pk, sk);
    require(bk.ok && bk.entropy > 0, "nearest key generation and entropy");
    observation bs = sign_msg(alg, 0, seed, sk, msg, ref, &nr);
    require(bs.ok && valid(alg, pk, msg, ref, nr) && !valid(alg, pk, wrong, ref, nr), "nearest controls");
    char refpk[65], refsig[65], trialpk[65] = "", trialsig[65] = "";
    hex_digest(pk, alg->length_public_key, refpk);
    hex_digest(ref, nr, refsig);

    phase("restore_key");
    observation k = keygen(alg, m, seed, pk2, sk2);
    int same_key = -1, restored_valid = -1;
    if (k.ok) {
        hex_digest(pk2, alg->length_public_key, trialpk);
        same_key = memcmp(pk, pk2, alg->length_public_key) == 0;
        /* Check that the restored secret can actually authorize the original key. */
        phase("sign_with_restored_secret_at_nearest");
        observation rs = sign_msg(alg, 0, seed, sk2, msg, trial, &nt);
        restored_valid = rs.ok && valid(alg, pk, msg, trial, nt);
    }

    phase("sign_with_fixed_secret");
    nt = 0;
    observation s = sign_msg(alg, m, seed, sk, msg, trial, &nt);
    int same_sig = -1, accepted = -1, changed_rejected = -1;
    if (s.ok) {
        hex_digest(trial, nt, trialsig);
        same_sig = nt == nr && memcmp(ref, trial, nr) == 0;
        phase("independent_nearest_verification");
        accepted = valid(alg, pk, msg, trial, nt);
        changed_rejected = !valid(alg, pk, wrong, trial, nt);
    }
    printf("{\"liboqs\":\"%s\",\"baseline_pk\":\"%s\",\"baseline_sig\":\"%s\","
           "\"trial_pk\":\"%s\",\"trial_sig\":\"%s\",\"same_key\":%d,\"restored_can_spend\":%d,"
           "\"same_sig\":%d,\"sig_valid\":%d,\"changed_msg_rejected\":%d,"
           "\"keygen_ok\":%d,\"sign_ok\":%d,\"keygen_preserved_mode\":%d,\"sign_preserved_mode\":%d,"
           "\"keygen_cpu_ns\":%" PRIu64 ",\"sign_cpu_ns\":%" PRIu64 ","
           "\"baseline_key_entropy_bytes\":%" PRIu64 ",\"key_entropy_bytes\":%" PRIu64 ","
           "\"baseline_sign_entropy_bytes\":%" PRIu64 ",\"sign_entropy_bytes\":%" PRIu64 "}\n",
           OQS_version(), refpk, refsig, trialpk, trialsig, same_key, restored_valid,
           same_sig, accepted, changed_rejected, k.ok, s.ok, k.preserved, s.preserved,
           k.ns, s.ns, bk.entropy, k.entropy, bs.entropy, s.entropy);
    free(pk); free(sk); free(pk2); free(sk2); free(ref); free(trial);
    OQS_SIG_free(alg);
    OQS_destroy();
    return 0;
}
'''

ALGORITHMS = ('Falcon-padded-512', 'ML-DSA-44')
MODES = ('nearest', 'upward', 'downward', 'toward_zero')
SEEDS = range(8)


def build(directory):
    src = directory / 'rounding.c'
    exe = directory / 'rounding'
    src.write_text(NATIVE)
    compiler = os.environ.get('CC', 'cc')
    flags = ['-std=c11', '-O2', '-frounding-math', '-fno-fast-math', '-ffp-contract=off']
    libs = ['-loqs']
    if shutil.which('pkg-config'):
        probe = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'],
                               capture_output=True, text=True, timeout=5)
        if probe.returncode == 0:
            libs = shlex.split(probe.stdout)
    subprocess.run([compiler, *flags, str(src), '-o', str(exe), *libs, '-lcrypto', '-lm'],
                   check=True, timeout=30)
    version = subprocess.check_output([compiler, '--version'], text=True, timeout=5).splitlines()[0]
    return exe, version, flags, libs


def trial(exe, alg, seed, mode, timeout):
    row = {'algorithm': alg, 'seed': seed, 'mode': MODES[mode]}
    try:
        result = subprocess.run([str(exe), alg, str(seed), str(mode)], capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired as error:
        return dict(row, outcome='timeout', diagnostic=(error.stderr or b'').decode(errors='replace')[-400:])
    if result.returncode:
        return dict(row, outcome='worker_failure', exit_code=result.returncode,
                    diagnostic=result.stderr.decode(errors='replace')[-400:])
    return dict(row, outcome='measured', **json.loads(result.stdout))


def run_seed(exe, seed, core, timeout):
    # On Linux, pid 0 sets the calling thread's affinity. Each child inherits it.
    os.sched_setaffinity(0, {core})
    rows = []
    for alg in ALGORITHMS:
        for offset in range(len(MODES)):
            mode = (seed + offset) % len(MODES)
            row = trial(exe, alg, seed, mode, timeout)
            row['pinned_cpu'] = core
            rows.append(row)
    return rows


def summarize(rows):
    measured = [r for r in rows if r['outcome'] == 'measured']
    checks = ('same_key', 'restored_can_spend', 'same_sig', 'sig_valid', 'changed_msg_rejected',
              'keygen_preserved_mode', 'sign_preserved_mode')
    out = {'scheduled': len(rows), 'measured': len(measured)}
    for key in checks:
        out[key] = {'yes': sum(r[key] == 1 for r in measured), 'no': sum(r[key] == 0 for r in measured),
                    'unavailable': len(rows) - sum(r[key] in (0, 1) for r in measured)}
    for op in ('keygen', 'sign'):
        samples = [r[op + '_cpu_ns'] for r in measured if r[op + '_ok']]
        out[op + '_median_us_with_fixture_rng'] = statistics.median(samples) / 1000 if samples else None
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--timeout', type=int, default=10, help='wall seconds per fresh worker')
    args = parser.parse_args()
    if args.timeout < 1:
        parser.error('timeout must be positive')
    cores = sorted(os.sched_getaffinity(0))[:len(SEEDS)]
    with tempfile.TemporaryDirectory() as tmp:
        exe, compiler, flags, libs = build(Path(tmp))
        with ThreadPoolExecutor(max_workers=len(SEEDS)) as pool:
            futures = [pool.submit(run_seed, exe, seed, cores[seed % len(cores)], args.timeout)
                       for seed in SEEDS]
            rows = [row for future in futures for row in future.result()]
    # Keep the original algorithm, seed, and rotated mode order in the report.
    rows.sort(key=lambda row: ALGORITHMS.index(row['algorithm']))
    controls = []
    for alg in ALGORITHMS:
        for seed in SEEDS:
            group = [r for r in rows if (r['algorithm'], r['seed']) == (alg, seed)]
            near = next(r for r in group if r['mode'] == 'nearest')
            measured = [r for r in group if r['outcome'] == 'measured']
            replay = len({(r['baseline_pk'], r['baseline_sig']) for r in measured}) == 1
            controls.append(near['outcome'] == 'measured' and replay and all(near[k] == 1 for k in
                            ('same_key', 'restored_can_spend', 'same_sig', 'sig_valid', 'changed_msg_rejected')))
    # Only a timed-out trial that finished its nearest baseline is eligible for PARTIAL.
    setup_error = any(r['outcome'] != 'measured' and (r['outcome'] != 'timeout' or
                      'fixture error:' in r['diagnostic'] or 'stage=restore_key' not in r['diagnostic'])
                      for r in rows)
    usable = all(controls) and not setup_error
    complete = all(r['outcome'] == 'measured' for r in rows)
    model_lines = Path('/proc/cpuinfo').read_text().splitlines()
    cpu_model = next((line.partition(':')[2].strip() for line in model_lines
                      if line.partition(':')[0].strip() in ('model name', 'Hardware', 'uarch')), 'unreported')
    report = {'status': 'MEASURED' if usable and complete else 'PARTIAL' if usable else 'INVALID_CONTROLS',
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'native_sha256': hashlib.sha256(NATIVE.encode()).hexdigest(), 'architecture': platform.machine(),
              'cpu_model': cpu_model, 'pinned_cpu': cores[0] if len(cores) == 1 else None,
              'pinned_cpus': cores, 'concurrent_seed_lanes': len(SEEDS),
              'compiler': compiler, 'flags': flags, 'libs': libs,
              'timeout_s': args.timeout, 'nearest_replay_controls_passed': sum(controls),
              'summary': {alg: {mode: summarize([r for r in rows if r['algorithm'] == alg and r['mode'] == mode])
                                for mode in MODES} for alg in ALGORITHMS}, 'rows': rows,
              'scope': 'Public fixture entropy, installed library dispatch, CPU thread times. Each seed uses one CPU across modes and algorithms. Concurrent trials can share CPU time. Signature equality is a replay diagnostic. Restored authorization is checked against the original key. Cross-version compatibility, constant-time execution and physical wallet behavior require separate evidence.'}
    print(json.dumps(report, sort_keys=True), flush=True)
    if not usable:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
