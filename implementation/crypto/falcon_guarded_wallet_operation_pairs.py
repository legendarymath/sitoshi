"""Run public-fixture wallet regressions against the liboqs loaded by liboqs-python.

The deterministic entropy callback is process-local and exclusively for test keys.
Each child compares a stock baseline with one guarded caller configuration. Signing
always uses the baseline secret key, so a keygen difference cannot explain a
signing difference. Timings cover individual native calls on the selected host.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile

import oqs


SCHEMES = ('Falcon-padded-512', 'ML-DSA-44')
MODES = ('nearest', 'downward', 'upward', 'towardzero')
TAPE_SIZE = 65536

NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#pragma STDC FENV_ACCESS ON

static unsigned char tape[2][65536];
static unsigned char digest[32];
static size_t used;
static int phase;
static const char *modes[] = {"nearest", "downward", "upward", "towardzero"};
static const int rounding[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};

static void require(int ok, const char *why) {
    if (!ok) { fprintf(stderr, "failure: %s\n", why); exit(2); }
}
static void public_random(uint8_t *out, size_t n) {
    require(n <= sizeof(tape[0]) - used, "public entropy tape exhausted");
    memcpy(out, tape[phase] + used, n);
    used += n;
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
struct result { size_t entropy; uint64_t ns; int restored; };

static struct result wallet_op(const OQS_SIG *alg, int which, int guarded, int mode,
                              uint8_t *pk, uint8_t *sk, uint8_t *sig, size_t *siglen) {
    const char *name = which ? "sign" : "keygen";
    fprintf(stderr, "BEGIN %s %s %s\n", guarded ? "guarded" : "stock", modes[mode], name);
    fflush(stderr);
    phase = which;
    used = 0;
    require(fesetenv(FE_DFL_ENV) == 0, "default floating-point environment");
    require(fesetround(rounding[guarded ? mode : 0]) == 0, "set caller rounding");
    if (guarded) require(feraiseexcept(FE_INVALID | FE_INEXACT) == 0, "seed caller flags");
    const int caller_round = fegetround();
    const int caller_flags = fetestexcept(FE_ALL_EXCEPT);
    require(caller_round == rounding[guarded ? mode : 0], "caller mode readback");
    if (guarded) require((caller_flags & (FE_INVALID | FE_INEXACT)) == (FE_INVALID | FE_INEXACT), "caller flag readback");
    fenv_t saved;
    if (guarded) {
        require(feholdexcept(&saved) == 0, "save caller and clear flags");
        require(fesetround(FE_TONEAREST) == 0, "enter nearest");
    }
    require(fegetround() == FE_TONEAREST && fetestexcept(FE_ALL_EXCEPT) == 0, "native entry state");
    uint64_t start = cpu_ns();
    OQS_STATUS rc;
    if (which == 0) rc = OQS_SIG_keypair(alg, pk, sk);
    else rc = OQS_SIG_sign(alg, sig, siglen, digest, sizeof(digest), sk);
    uint64_t elapsed = cpu_ns() - start;
    if (guarded) require(fesetenv(&saved) == 0, "restore caller environment");
    int restored = !guarded || (fegetround() == caller_round && fetestexcept(FE_ALL_EXCEPT) == caller_flags);
    require(rc == OQS_SUCCESS, name);
    return (struct result){used, elapsed, restored};
}

int main(int argc, char **argv) {
    require(argc == 3, "usage: probe scheme mode");
    int mode = 0;
    while (mode < 4 && strcmp(argv[2], modes[mode]) != 0) ++mode;
    require(mode < 4, "unknown rounding mode");
    require(fread(tape, 1, sizeof(tape), stdin) == sizeof(tape), "read test entropy");
    require(fread(digest, 1, sizeof(digest), stdin) == sizeof(digest), "read test digest");
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new(argv[1]);
    require(alg != NULL, "requested liboqs mechanism unavailable");
    OQS_randombytes_custom_algorithm(public_random);
    uint8_t *pk[2], *sk[2], *sig[2];
    size_t n[2] = {0, 0};
    struct result key[2], sign[2];
    int verified[2], changed_rejected[2];
    for (int row = 0; row < 2; ++row) {
        pk[row] = calloc(1, alg->length_public_key);
        sk[row] = calloc(1, alg->length_secret_key);
        sig[row] = calloc(1, alg->length_signature);
        require(pk[row] && sk[row] && sig[row], "allocate fixture");
        key[row] = wallet_op(alg, 0, row, mode, pk[row], sk[row], sig[row], &n[row]);
        sign[row] = wallet_op(alg, 1, row, mode, pk[0], sk[0], sig[row], &n[row]);
        require(n[row] > 0 && n[row] <= alg->length_signature, "signature length");
        fprintf(stderr, "BEGIN %s stock_verify\n", row ? "guarded-result" : "stock-result");
        require(fesetenv(FE_DFL_ENV) == 0, "stock verifier environment");
        verified[row] = OQS_SIG_verify(alg, digest, sizeof(digest), sig[row], n[row], pk[0]) == OQS_SUCCESS;
        uint8_t changed[sizeof(digest)];
        memcpy(changed, digest, sizeof(digest));
        changed[0] ^= 1;
        changed_rejected[row] = OQS_SIG_verify(alg, changed, sizeof(changed), sig[row], n[row], pk[0]) != OQS_SUCCESS;
    }
    int pk_equal = memcmp(pk[0], pk[1], alg->length_public_key) == 0;
    int sk_equal = memcmp(sk[0], sk[1], alg->length_secret_key) == 0;
    int sig_equal = n[0] == n[1] && memcmp(sig[0], sig[1], n[0]) == 0;
    printf("{\"pk_equal\":%d,\"sk_equal\":%d,\"sig_equal\":%d,", pk_equal, sk_equal, sig_equal);
    printf("\"restored\":[%d,%d],\"verified\":[%d,%d],\"changed_rejected\":[%d,%d],", key[1].restored, sign[1].restored, verified[0], verified[1], changed_rejected[0], changed_rejected[1]);
    printf("\"key_rng_bytes\":[%zu,%zu],\"sign_rng_bytes\":[%zu,%zu],", key[0].entropy, key[1].entropy, sign[0].entropy, sign[1].entropy);
    printf("\"signature_bytes\":[%zu,%zu],\"key_cpu_ns\":[%llu,%llu],\"sign_cpu_ns\":[%llu,%llu]}\n", n[0], n[1], (unsigned long long)key[0].ns, (unsigned long long)key[1].ns, (unsigned long long)sign[0].ns, (unsigned long long)sign[1].ns);
    for (int row = 0; row < 2; ++row) { free(pk[row]); free(sk[row]); free(sig[row]); }
    OQS_SIG_free(alg);
    OQS_destroy();
    return 0;
}
'''


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    if len(paths) != 1:
        raise RuntimeError(f'Expected one mapped liboqs, found {paths}')
    return paths.pop()


def build(directory, library):
    source = directory / 'wallet.c'
    binary = directory / 'wallet'
    source.write_text(NATIVE)
    compiler = shutil.which('cc') or shutil.which('gcc')
    if not compiler:
        raise RuntimeError('C compiler unavailable')
    includes = []
    for parent in library.parents:
        candidate = parent / 'include'
        if (candidate / 'oqs/oqs.h').is_file():
            includes = ['-I', str(candidate)]
            break
    if not includes and shutil.which('pkg-config'):
        flags = subprocess.run(['pkg-config', '--cflags-only-I', 'liboqs'], capture_output=True, text=True)
        if flags.returncode == 0:
            includes = shlex.split(flags.stdout)
    subprocess.run([compiler, '-O2', '-std=c11', '-fno-fast-math', '-frounding-math', *includes,
                    str(source), str(library), '-Wl,-rpath,' + str(library.parent), '-pthread', '-lm',
                    '-o', str(binary)], check=True)
    return binary


def fixture_input(scheme, index):
    label = f'Sitoshi public wallet fenv replay v1/{scheme}/{index}/'.encode()
    return b''.join(hashlib.shake_256(label + role).digest(TAPE_SIZE) for role in (b'keygen', b'sign')) + hashlib.sha256(label + b'payment').digest()


def check(row, scheme):
    if not all(row[key] for key in ('pk_equal', 'sk_equal', 'sig_equal')):
        return False
    if not all(all(row[key]) for key in ('verified', 'changed_rejected', 'restored')):
        return False
    if not all(row[key][0] == row[key][1] for key in ('key_rng_bytes', 'sign_rng_bytes')):
        return False
    return row['key_rng_bytes'][0] > 0 and (scheme != 'Falcon-padded-512' or row['sign_rng_bytes'][0] > 0)


def main():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    library = loaded_library()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    print(json.dumps({'machine': platform.machine(), 'cpu': core, 'library': str(library),
                      'liboqs_version': oqs.oqs_version(), 'pair_order': ['stock', 'guarded'],
                      'timing_scope': 'individual calls, fixed order, host thread CPU only'}), flush=True)
    passed = True
    with tempfile.TemporaryDirectory() as temp:
        binary = build(Path(temp), library)
        for scheme in SCHEMES:
            if scheme not in enabled:
                print(json.dumps({'scheme': scheme, 'status': 'UNAVAILABLE'}), flush=True)
                passed = False
                continue
            rows = []
            for index in range(4):
                data = fixture_input(scheme, index)
                for mode in MODES:
                    ident = {'scheme': scheme, 'fixture': index, 'caller': mode}
                    try:
                        child = subprocess.run([str(binary), scheme, mode], input=data, capture_output=True, timeout=15)
                    except subprocess.TimeoutExpired as error:
                        last = (error.stderr or b'').decode(errors='replace').splitlines()[-2:]
                        print(json.dumps(dict(ident, status='TIMEOUT', phase_log=last)), flush=True)
                        return 1
                    if child.returncode:
                        print(json.dumps(dict(ident, status='ERROR', rc=child.returncode,
                                              phase_log=child.stderr.decode(errors='replace').splitlines()[-3:])), flush=True)
                        return 1
                    row = json.loads(child.stdout)
                    row['pass'] = check(row, scheme)
                    rows.append(row)
                    print(json.dumps(dict(ident, **row)), flush=True)
            count = sum(row['pass'] for row in rows)
            passed = passed and count == len(rows)
            print(json.dumps({'scheme': scheme, 'passed': count, 'rows': len(rows),
                              'guarded_keygen_median_cpu_ns': statistics.median(r['key_cpu_ns'][1] for r in rows),
                              'guarded_sign_median_cpu_ns': statistics.median(r['sign_cpu_ns'][1] for r in rows)}), flush=True)
    print(json.dumps({'status': 'PASS' if passed else 'FAIL', 'scope': 'host fenv regression on public fixtures'}))
    return 0 if passed else 1


if __name__ == '__main__':
    sys.exit(main())
