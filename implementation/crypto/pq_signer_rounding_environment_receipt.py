"""Test liboqs signing under caller-selected floating-point environments on Linux.

Every worker is a fresh native process. The reproducible entropy tape and keys
are public test fixtures. CPU time covers the signing call and, in the wrapped
arm, its environment handling. This is a software portability measurement.
"""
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


NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <oqs/oqs.h>
#include <openssl/evp.h>
#include <openssl/sha.h>

#pragma STDC FENV_ACCESS ON
static unsigned char tape[65536];
static size_t offset;

static void fixture_random(uint8_t *dst, size_t count) {
    if (count > sizeof(tape) - offset) {
        fputs("fixture entropy tape exhausted\n", stderr);
        exit(70);
    }
    memcpy(dst, tape + offset, count);
    offset += count;
}

static int load_tape(const char *suite, const char *fixture, const char *phase) {
    char label[256];
    int n = snprintf(label, sizeof(label), "Sitoshi/fenv-test/v1/%s/%s/%s", suite, fixture, phase);
    if (n < 0 || (size_t)n >= sizeof(label)) return 0;
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    if (!ctx) return 0;
    int ok = EVP_DigestInit_ex(ctx, EVP_shake256(), NULL) == 1 &&
             EVP_DigestUpdate(ctx, label, (size_t)n) == 1 &&
             EVP_DigestFinalXOF(ctx, tape, sizeof(tape)) == 1;
    EVP_MD_CTX_free(ctx);
    offset = 0;
    return ok;
}

static void digest_hex(const unsigned char *src, size_t len, char out[65]) {
    static const char hex[] = "0123456789abcdef";
    unsigned char hash[SHA256_DIGEST_LENGTH];
    SHA256(src, len, hash);
    for (size_t i = 0; i < sizeof(hash); ++i) {
        out[2*i] = hex[hash[i] >> 4];
        out[2*i+1] = hex[hash[i] & 15];
    }
    out[64] = 0;
}

static uint64_t thread_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) != 0) exit(71);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

static OQS_STATUS sign_in_nearest(OQS_SIG *alg, uint8_t *sig, size_t *len,
                                  const uint8_t msg[32], const uint8_t *sk) {
    fenv_t saved;
    if (feholdexcept(&saved) != 0) exit(72);
    OQS_STATUS result = OQS_ERROR;
    if (fesetround(FE_TONEAREST) == 0)
        result = OQS_SIG_sign(alg, sig, len, msg, 32, sk);
    if (fesetenv(&saved) != 0) exit(73);
    return result;
}

int main(int argc, char **argv) {
    OQS_init();
    if (argc == 2 && strcmp(argv[1], "--list") == 0) {
        for (size_t i = 0; i < OQS_SIG_alg_count(); ++i) {
            const char *name = OQS_SIG_alg_identifier(i);
            if (name && OQS_SIG_alg_is_enabled(name)) puts(name);
        }
        return 0;
    }
    if (argc != 5) return 64;
    const int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
    int mode = atoi(argv[3]), wrapped = atoi(argv[4]);
    if (mode < 0 || mode > 3 || (wrapped != 0 && wrapped != 1)) return 64;
    if (fesetenv(FE_DFL_ENV) != 0 || fesetround(FE_TONEAREST) != 0) return 65;
    OQS_SIG *alg = OQS_SIG_new(argv[1]);
    if (!alg) return 66;
    uint8_t *pk = malloc(alg->length_public_key), *sk = malloc(alg->length_secret_key);
    uint8_t *sig = malloc(alg->length_signature);
    if (!pk || !sk || !sig) return 67;
    OQS_randombytes_custom_algorithm(fixture_random);
    if (!load_tape(argv[1], argv[2], "keygen")) return 68;
    if (OQS_SIG_keypair(alg, pk, sk) != OQS_SUCCESS) return 69;
    size_t key_rng = offset;
    if (!load_tape(argv[1], argv[2], "payment-digest")) return 68;
    uint8_t msg[32];
    memcpy(msg, tape, sizeof(msg));
    if (!load_tape(argv[1], argv[2], "sign")) return 68;
    if (fesetenv(FE_DFL_ENV) != 0 || fesetround(modes[mode]) != 0 ||
        feclearexcept(FE_ALL_EXCEPT) != 0 || feraiseexcept(FE_DIVBYZERO) != 0) return 74;
    int before_flags = fetestexcept(FE_ALL_EXCEPT);
    if (fegetround() != modes[mode] || !(before_flags & FE_DIVBYZERO)) return 75;
    size_t len = 0;
    uint64_t start = thread_ns();
    OQS_STATUS rc = wrapped ? sign_in_nearest(alg, sig, &len, msg, sk)
                            : OQS_SIG_sign(alg, sig, &len, msg, sizeof(msg), sk);
    int after_round = fegetround(), after_flags = fetestexcept(FE_ALL_EXCEPT);
    uint64_t elapsed = thread_ns() - start;
    size_t sign_rng = offset;
    if (fesetenv(FE_DFL_ENV) != 0 || fesetround(FE_TONEAREST) != 0) return 76;
    int signed_ok = rc == OQS_SUCCESS && len > 0 && len <= alg->length_signature;
    int verified = 0, changed_rejected = 0;
    char pkh[65], sigh[65] = "";
    digest_hex(pk, alg->length_public_key, pkh);
    if (signed_ok) {
        digest_hex(sig, len, sigh);
        verified = OQS_SIG_verify(alg, msg, sizeof(msg), sig, len, pk) == OQS_SUCCESS;
        msg[0] ^= 1;
        changed_rejected = OQS_SIG_verify(alg, msg, sizeof(msg), sig, len, pk) != OQS_SUCCESS;
    }
    printf("{\"liboqs\":\"%s\",\"pk_sha256\":\"%s\",\"sig_sha256\":\"%s\","
           "\"key_rng_B\":%zu,\"sign_rng_B\":%zu,\"pk_B\":%zu,\"sig_B\":%zu,"
           "\"signed\":%d,\"verified\":%d,\"changed_rejected\":%d,"
           "\"round_preserved\":%d,\"flags_before\":%d,\"flags_after\":%d,\"cpu_ns\":%llu}\n",
           OQS_version(), pkh, sigh, key_rng, sign_rng, alg->length_public_key,
           signed_ok ? len : 0, signed_ok, verified, changed_rejected,
           after_round == modes[mode], before_flags, after_flags, (unsigned long long)elapsed);
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    free(pk); free(sig); OQS_SIG_free(alg); OQS_destroy();
    return 0;
}
'''

MODES = ('nearest', 'downward', 'upward', 'toward_zero')


def normalized(name):
    return ''.join(c.lower() for c in name if c.isalnum())


def resolve(enabled, aliases):
    matches = [s for s in enabled if normalized(s) in aliases]
    if len(matches) != 1:
        raise RuntimeError(f'Expected one enabled suite for {sorted(aliases)}, found {matches}')
    return matches[0]


def worker(binary, suite, fixture, mode, wrapped):
    command = [str(binary), suite, str(fixture), str(mode), str(int(wrapped))]
    try:
        result = subprocess.run(command, capture_output=True, text=True, timeout=12)
    except subprocess.TimeoutExpired:
        return {'worker_error': '12-second wall timeout'}
    if result.returncode:
        return {'worker_error': result.returncode, 'stderr': result.stderr[-300:]}
    return json.loads(result.stdout)


def verified(row):
    return all(row.get(k) == 1 for k in ('signed', 'verified', 'changed_rejected'))


def fixture_result(row):
    return tuple(row[k] for k in ('pk_sha256', 'sig_sha256', 'pk_B', 'sig_B', 'key_rng_B', 'sign_rng_B'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--shard', type=int, choices=range(100), default=0, metavar='0..99')
    shard = parser.parse_args().shard
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    compiler = os.environ.get('CC', 'cc')
    flags = ['-loqs']
    if shutil.which('pkg-config'):
        pkg = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if pkg.returncode == 0:
            flags = shlex.split(pkg.stdout)
    rows, failures = [], []
    with tempfile.TemporaryDirectory() as temp:
        source, binary = Path(temp) / 'receipt.c', Path(temp) / 'receipt'
        source.write_text(NATIVE, encoding='utf-8')
        subprocess.run([*shlex.split(compiler), '-std=c11', '-O2', '-fno-fast-math', '-frounding-math', str(source), '-o', str(binary), *flags, '-lcrypto', '-lm'], check=True)
        enabled = subprocess.check_output([str(binary), '--list'], text=True).splitlines()
        suites = [resolve(enabled, a) for a in ({'falconpadded512'}, {'mldsa44'}, {'slhdsasha2128s', 'slhdsapuresha2128s'})]
        for suite in suites:
            for fixture in (0, shard + 1):
                base = worker(binary, suite, fixture, 0, False)
                repeat = worker(binary, suite, fixture, 0, False)
                if not (verified(base) and verified(repeat) and fixture_result(base) == fixture_result(repeat)):
                    failures.append({'suite': suite, 'fixture': fixture, 'reason': 'nearest baseline failed reproducibility', 'runs': [base, repeat]})
                    continue
                for mode, name in enumerate(MODES):
                    for wrapped in (False, True):
                        row = worker(binary, suite, fixture, mode, wrapped)
                        comparable = 'worker_error' not in row
                        same = comparable and fixture_result(row) == fixture_result(base)
                        flags_ok = comparable and row['flags_before'] == row['flags_after']
                        row.update(suite=suite, fixture=fixture, mode=name, wrapped=wrapped, matches_nearest=same, flags_preserved=flags_ok)
                        rows.append(row)
                        if comparable and row['pk_sha256'] != base['pk_sha256']:
                            failures.append({'suite': suite, 'fixture': fixture, 'mode': name, 'reason': 'key fixture drift'})
                        if wrapped and not (verified(row) and same and flags_ok and row.get('round_preserved') == 1):
                            failures.append({'suite': suite, 'fixture': fixture, 'mode': name, 'reason': 'wrapped gate failed'})
                        if not comparable and isinstance(row.get('worker_error'), int) and row['worker_error'] >= 64:
                            failures.append({'suite': suite, 'fixture': fixture, 'mode': name, 'reason': 'native harness error', 'code': row['worker_error']})
        binary_hash = hashlib.sha256(binary.read_bytes()).hexdigest()
    summary = []
    for suite in suites:
        for wrapped in (False, True):
            arm = [r for r in rows if r['suite'] == suite and r['wrapped'] == wrapped]
            samples = [r['cpu_ns'] for r in arm if verified(r)]
            summary.append({'suite': suite, 'wrapped': wrapped, 'cells': len(arm), 'valid': sum(verified(r) for r in arm), 'exact_nearest_matches': sum(r['matches_nearest'] for r in arm), 'caller_flags_and_round_preserved': sum(r['flags_preserved'] and r.get('round_preserved') == 1 for r in arm), 'median_valid_fixture_cpu_ns': statistics.median(samples) if samples else None})
    print(json.dumps({'status': 'FAIL' if failures else 'PASS', 'shard': shard, 'machine': platform.machine(), 'kernel': platform.release(), 'cpu_affinity': cpu, 'compiler': subprocess.check_output([*shlex.split(compiler), '--version'], text=True).splitlines()[0], 'binary_sha256': binary_hash, 'rows': rows, 'summary': summary, 'failures': failures, 'scope': 'Signing only. Key generation and verification use nearest rounding. Raw-arm deviations are observations. The wrapped arm must reproduce the nearest signature and entropy count, verify the payment, reject its mutation and preserve the tested rounding mode and sticky flags. CPU times use a public fixture entropy tape. Device RAM, trap-enabled operation and leakage require separate measurements.'}, sort_keys=True))
    return int(bool(failures))


if __name__ == '__main__':
    raise SystemExit(main())
