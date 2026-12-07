"""Check stock liboqs signing across host rounding modes on public test fixtures.

Run on Linux with Python, liboqs-python, and a C compiler. A fresh native child
owns each fixture and its deterministic RNG. Never use the public tapes for funds.
"""
import hashlib
import json
import os
import platform
import shutil
import statistics
import subprocess
import tempfile
from pathlib import Path

import oqs


SUITES = ('Falcon-padded-512', 'MAYO-1', 'SQIsign-p324-3', 'ML-DSA-44')
MODES = ('nearest', 'downward', 'upward', 'toward_zero')
TAPE_BYTES = 1 << 20

NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#pragma STDC FENV_ACCESS ON

#define TAPE_BYTES (1u << 20)
typedef unsigned char byte;
typedef void (*rng_fn)(byte *, size_t);
typedef int (*sign_fn)(const void *, byte *, size_t *, const byte *, size_t, const byte *);
typedef int (*verify_fn)(const void *, const byte *, size_t, const byte *, size_t, const byte *);
static const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static byte key_tape[TAPE_BYTES], sign_tape[TAPE_BYTES];
static const byte *tape;
static size_t cursor, draws;

static void fail(const char *s) {
    fprintf(stderr, "%s\n", s);
    exit(2);
}
static void *symbol(void *lib, const char *name) {
    void *p = dlsym(lib, name);
    if (!p) fail(name);
    return p;
}
static void *alloc(size_t n) {
    void *p = calloc(1, n);
    if (!p) fail("allocation failed");
    return p;
}
static void reset_tape(const byte *source) {
    tape = source;
    cursor = 0;
    draws = 0;
}
static void public_random(byte *out, size_t n) {
    if (n > TAPE_BYTES - cursor) fail("public randomness tape exhausted");
    memcpy(out, tape + cursor, n);
    cursor += n;
    draws++;
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) fail("thread clock failed");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static void enter_mode(int m) {
    if (fesetround(modes[m]) || feclearexcept(FE_ALL_EXCEPT) || fegetround() != modes[m])
        fail("rounding mode setup failed");
}
static uint64_t bits(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    return u;
}
static void arithmetic_control(void) {
    _Static_assert(sizeof(double) == 8 && DBL_MANT_DIG == 53 && FLT_RADIX == 2,
                   "binary64 needed for arithmetic control");
    const unsigned pos_ulp[] = {2, 1, 2, 1}, neg_ulp[] = {2, 2, 1, 1};
    volatile double pos = 1.0, neg = -1.0, step = 0x1.8p-52;
    for (int m = 0; m < 4; m++) {
        enter_mode(m);
        volatile double a = pos + step, b = neg - step;
        if (bits(a) != bits(1.0) + pos_ulp[m] || bits(b) != bits(-1.0) + neg_ulp[m]
            || !(fetestexcept(FE_INEXACT) & FE_INEXACT)) fail("arithmetic control failed");
    }
    enter_mode(0);
}
int main(int argc, char **argv) {
    if (argc != 6) fail("expected library, suite, public-key, secret-key and signature sizes");
    const size_t pklen = strtoul(argv[3], NULL, 10), sklen = strtoul(argv[4], NULL, 10);
    const size_t capacity = strtoul(argv[5], NULL, 10);
    if (!pklen || !sklen || !capacity) fail("invalid suite size");
    byte message[32], changed[32];
    if (fread(key_tape, 1, TAPE_BYTES, stdin) != TAPE_BYTES ||
        fread(sign_tape, 1, TAPE_BYTES, stdin) != TAPE_BYTES ||
        fread(message, 1, sizeof(message), stdin) != sizeof(message)) fail("short fixture");
    memcpy(changed, message, sizeof(message));
    changed[31] ^= 1;
    arithmetic_control();
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!lib) fail(dlerror());
    void (*init)(void) = symbol(lib, "OQS_init");
    void *(*make)(const char *) = symbol(lib, "OQS_SIG_new");
    void (*release)(void *) = symbol(lib, "OQS_SIG_free");
    void (*set_rng)(rng_fn) = symbol(lib, "OQS_randombytes_custom_algorithm");
    int (*keypair)(const void *, byte *, byte *) = symbol(lib, "OQS_SIG_keypair");
    sign_fn sign = symbol(lib, "OQS_SIG_sign");
    verify_fn verify = symbol(lib, "OQS_SIG_verify");
    init();
    void *suite = make(argv[2]);
    if (!suite) fail("suite unavailable");
    byte *pk = alloc(pklen), *sk = alloc(sklen), *sig[8];
    size_t lengths[8] = {0};
    int valid[8] = {0};
    reset_tape(key_tape);
    set_rng(public_random);
    enter_mode(0);
    if (keypair(suite, pk, sk)) fail("stock key generation failed");
    printf("{\"key_rng_bytes\":%zu,\"native_flags\":{\"invalid\":%d,\"divide_by_zero\":%d,\"overflow\":%d,\"underflow\":%d,\"inexact\":%d}}\n",
           cursor, FE_INVALID, FE_DIVBYZERO, FE_OVERFLOW, FE_UNDERFLOW, FE_INEXACT);
    const int order[] = {0,1,2,3,3,2,1,0};
    for (int visit = 0; visit < 8; visit++) {
        int m = order[visit];
        sig[visit] = alloc(capacity);
        reset_tape(sign_tape);
        enter_mode(m);
        uint64_t start = cpu_ns();
        int rc = sign(suite, sig[visit], &lengths[visit], message, sizeof(message), sk);
        int flags = fetestexcept(FE_ALL_EXCEPT), preserved = (fegetround() == modes[m]);
        uint64_t elapsed = cpu_ns() - start;
        size_t sign_draws = draws, sign_bytes = cursor;
        if (!rc && (!lengths[visit] || lengths[visit] > capacity)) fail("invalid stock signature length");
        valid[visit] = (rc == 0);
        int first_equal = -1, accept_mask = 0, changed_mask = 0, verify_mode_drift = 0;
        if (valid[visit]) {
            first_equal = visit;
            for (int j = 0; j < visit; j++) {
                if (valid[j] && lengths[j] == lengths[visit] && !memcmp(sig[j], sig[visit], lengths[j])) {
                    first_equal = j;
                    break;
                }
            }
            for (int v = 0; v < 4; v++) {
                enter_mode(v);
                if (!verify(suite, message, sizeof(message), sig[visit], lengths[visit], pk)) accept_mask |= 1 << v;
                if (fegetround() != modes[v]) verify_mode_drift |= 1 << v;
                enter_mode(v);
                if (!verify(suite, changed, sizeof(changed), sig[visit], lengths[visit], pk)) changed_mask |= 1 << v;
                if (fegetround() != modes[v]) verify_mode_drift |= 1 << v;
            }
        }
        printf("{\"visit\":%d,\"mode\":%d,\"sign_rc\":%d,\"sig_B\":%zu,\"first_equal_visit\":%d,\"rng_calls\":%zu,\"rng_B\":%zu,\"sign_cpu_ns\":%" PRIu64 ",\"sign_fp_flags\":%d,\"sign_mode_preserved\":%d,\"verify_accept_mask\":%d,\"changed_accept_mask\":%d,\"verify_mode_drift_mask\":%d}\n",
               visit,m,rc,valid[visit] ? lengths[visit] : 0,first_equal,sign_draws,sign_bytes,elapsed,flags,
               preserved,accept_mask,changed_mask,verify_mode_drift);
    }
    for (int i = 0; i < 8; i++) free(sig[i]);
    release(suite);
    free(pk);
    free(sk);
    return 0;
}
'''


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'expected one mapped liboqs shared object, found {paths}')
    return paths.pop()


def fixture(suite, index):
    prefix = f'Sitoshi public rounding experiment v1/{suite}/{index}/'.encode()
    return b''.join(hashlib.shake_256(prefix + label).digest(n) for label, n in
                    ((b'key', TAPE_BYTES), (b'sign', TAPE_BYTES), (b'payment', 32)))


def trial(binary, library, suite, sizes, index):
    run = subprocess.run([str(binary), str(library), suite, *map(str, sizes)],
                         input=fixture(suite, index), capture_output=True, timeout=120)
    if run.returncode:
        raise RuntimeError(f'{suite} fixture {index}: {run.returncode}: {run.stderr.decode(errors="replace")}')
    header, *rows = map(json.loads, run.stdout.splitlines())
    if [r['mode'] for r in rows] != [0, 1, 2, 3, 3, 2, 1, 0]:
        raise RuntimeError('incomplete visit order')
    baseline = rows[0]
    if baseline['sign_rc'] or not baseline['verify_accept_mask'] & 1 or baseline['changed_accept_mask'] & 1:
        raise RuntimeError(f'{suite}: nearest-mode stock positive or negative control failed: {baseline}')
    pairs = [[r for r in rows if r['mode'] == m] for m in range(4)]
    all_signed = all(r['sign_rc'] == 0 for r in rows)
    repeatable = all_signed and all(
        (a['first_equal_visit'], a['rng_calls'], a['rng_B']) ==
        (b['first_equal_visit'], b['rng_calls'], b['rng_B']) for a, b in pairs)
    if not all_signed:
        observation = 'signing_failed_in_at_least_one_visit'
    elif not repeatable:
        observation = 'same_mode_repeats_differ'
    elif len({r['first_equal_visit'] for r in rows}) == 1:
        observation = 'identical_signature_bytes_across_modes'
    else:
        observation = 'repeatable_within_mode_but_bytes_differ_across_modes'
    return {'fixture': index, 'key_rng_B': header['key_rng_bytes'], 'flag_bits': header['native_flags'],
            'observation': observation, 'signatures_accepted_in_all_modes': sum(r['verify_accept_mask'] == 15 for r in rows),
            'changed_payment_acceptances': sum(r['changed_accept_mask'].bit_count() for r in rows), 'visits': rows}


def main():
    available = {s.casefold(): s for s in oqs.get_enabled_sig_mechanisms()}
    suites = [available[s.casefold()] for s in SUITES]
    library = loaded_library()
    compiler = shutil.which('cc') or shutil.which('gcc')
    if compiler is None:
        raise RuntimeError('native C compiler required')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    report = {'architecture': platform.machine(), 'logical_cpu': core,
              'liboqs_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
              'mode_order_for_masks': MODES, 'suites': {}}
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / 'rounding.c'
        binary = source.with_suffix('')
        source.write_text(NATIVE)
        # Only the dlopened liboqs references pthread_once, so an as-needed link can drop libpthread.
        subprocess.run([compiler, '-std=c11', '-O2', '-frounding-math', '-fno-fast-math',
                        str(source), '-o', str(binary), '-Wl,--push-state,--no-as-needed',
                        '-lpthread', '-Wl,--pop-state', '-ldl', '-lm'], check=True)
        for suite in suites:
            with oqs.Signature(suite) as signer:
                sizes = [signer.details[k] for k in ('length_public_key', 'length_secret_key', 'length_signature')]
            results = [trial(binary, library, suite, sizes, i) for i in range(3)]
            times = [r['sign_cpu_ns'] for t in results for r in t['visits'] if r['mode'] == 0 and not r['sign_rc']]
            report['suites'][suite] = {'public_key_B': sizes[0], 'stock_secret_key_B': sizes[1],
                                       'signature_capacity_B': sizes[2], 'fixtures': results,
                                       'nearest_median_sign_cpu_ns_with_tape_rng': statistics.median(times)}
    print(json.dumps(report, separators=(',', ':')), flush=True)
    print(json.dumps({'status': 'MEASUREMENT_COMPLETE', 'observations': {
        s: [t['observation'] for t in report['suites'][s]['fixtures']] for s in suites},
        'scope': 'Signing uses an in-memory test RNG. Flags cover the calling thread. Byte agreement does not prove integer-only execution, constant-time behavior or physical-signer compatibility.'}))


if __name__ == '__main__':
    main()
