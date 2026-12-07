"""Measure Falcon software key recovery on an explicitly bounded Linux worker stack.

All entropy tapes are public test fixtures. They are unsuitable for wallet use.
The enrollment fingerprint covers the liboqs public key. No address derivation
or HD wallet format is assumed. Run from the activated Sitoshi pod environment.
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
import tempfile

import oqs


SUITE = 'Falcon-padded-512'
TAPE_BYTES = 65536
BUDGETS_KIB = (32, 64, 128, 256)
MODES = ('nearest', 'downward', 'upward', 'toward_zero')

NATIVE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <limits.h>
#include <oqs/oqs.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define TAPE_BYTES 65536u
#define COLOR 0xa5

/* Each executable runs one worker. Key generation and signing have distinct
   tapes so a change in key-generation consumption cannot shift signing input. */
static uint8_t tape[2][TAPE_BYTES], message[32];
static size_t consumed[2];
static unsigned phase;
static OQS_SIG *alg;
static uint8_t *pk, *sk, *sig;
static size_t sig_len;
static uint64_t key_ns, sign_ns, verify_ns;
static int wrapped, caller_mode, round_preserved, flags_preserved, worker_ok;

static void fixture_bytes(uint8_t *out, size_t count) {
    if (phase > 1 || count > TAPE_BYTES - consumed[phase]) {
        fputs("public fixture entropy tape exhausted\n", stderr);
        _Exit(22);
    }
    memcpy(out, tape[phase] + consumed[phase], count);
    consumed[phase] += count;
}

static uint64_t cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) _Exit(23);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static void *recover(void *unused) {
    (void)unused;
    fenv_t saved;
    if (fesetround(caller_mode) || feclearexcept(FE_ALL_EXCEPT)) return NULL;
    if (wrapped && feraiseexcept(FE_DIVBYZERO)) return NULL;
    int before = fetestexcept(FE_ALL_EXCEPT);
    if (wrapped && !(before & FE_DIVBYZERO)) return NULL;
    if (wrapped && feholdexcept(&saved)) return NULL;
    if (wrapped && fesetround(FE_TONEAREST)) {
        fesetenv(&saved);
        return NULL;
    }
    phase = 0;
    uint64_t start = cpu_ns();
    OQS_STATUS key_status = OQS_SIG_keypair(alg, pk, sk);
    key_ns = cpu_ns() - start;
    phase = 1;
    OQS_STATUS sign_status = OQS_ERROR, verify_status = OQS_ERROR;
    if (key_status == OQS_SUCCESS) {
        start = cpu_ns();
        sign_status = OQS_SIG_sign(alg, sig, &sig_len, message, sizeof(message), sk);
        sign_ns = cpu_ns() - start;
    }
    if (sign_status == OQS_SUCCESS && sig_len <= alg->length_signature) {
        start = cpu_ns();
        verify_status = OQS_SIG_verify(alg, message, sizeof(message), sig, sig_len, pk);
        verify_ns = cpu_ns() - start;
    }
    if (wrapped && fesetenv(&saved)) return NULL;
    round_preserved = fegetround() == caller_mode;
    flags_preserved = fetestexcept(FE_ALL_EXCEPT) == before;
    worker_ok = verify_status == OQS_SUCCESS && (!wrapped || (round_preserved && flags_preserved));
    return NULL;
}

static void hex_line(const uint8_t *data, size_t size) {
    for (size_t i = 0; i < size; ++i) printf("%02x", (unsigned)data[i]);
    putchar('\n');
}

int main(int argc, char **argv) {
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    if (argc != 4) return 2;
    long kib = strtol(argv[1], NULL, 10);
    int mode = atoi(argv[2]);
    wrapped = atoi(argv[3]);
    if (kib < 32 || kib > 256 || mode < 0 || mode > 3 || (wrapped != 0 && wrapped != 1)) return 2;
    caller_mode = modes[mode];
    if (fread(tape, 1, sizeof(tape), stdin) != sizeof(tape) ||
        fread(message, 1, sizeof(message), stdin) != sizeof(message)) return 3;
    OQS_init();
    alg = OQS_SIG_new("Falcon-padded-512");
    if (!alg) return 4;
    pk = malloc(alg->length_public_key);
    sk = malloc(alg->length_secret_key);
    sig = malloc(alg->length_signature);
    if (!pk || !sk || !sig) return 5;
    OQS_randombytes_custom_algorithm(fixture_bytes);
    long page_value = sysconf(_SC_PAGESIZE);
    if (page_value <= 0) return 6;
    size_t page = (size_t)page_value, cap = (size_t)kib * 1024;
    if (cap % page || cap < (size_t)PTHREAD_STACK_MIN) return 6;
    uint8_t *mapping = mmap(NULL, cap + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED) return 7;
    uint8_t *stack = mapping + page;
    if (mprotect(stack, cap, PROT_READ | PROT_WRITE)) return 7;
    memset(stack, COLOR, cap);
    pthread_attr_t attr;
    pthread_t thread;
    if (pthread_attr_init(&attr) || pthread_attr_setstack(&attr, stack, cap)) return 8;
    int err = pthread_create(&thread, &attr, recover, NULL);
    if (err) { fprintf(stderr, "pthread_create: %s\n", strerror(err)); return 8; }
    pthread_attr_destroy(&attr);
    if (pthread_join(thread, NULL) || !worker_ok) return 9;
    size_t first = 0;
    while (first < cap && stack[first] == COLOR) ++first;
    printf("%zu %zu %zu %zu %zu %zu %" PRIu64 " %" PRIu64 " %" PRIu64 " %d %d\n",
           cap - first, alg->length_public_key, alg->length_secret_key, sig_len,
           consumed[0], consumed[1], key_ns, sign_ns, verify_ns, round_preserved, flags_preserved);
    hex_line(pk, alg->length_public_key);
    hex_line(sig, sig_len);
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    free(pk); free(sig);
    OQS_SIG_free(alg);
    OQS_destroy();
    return munmap(mapping, cap + 2 * page) ? 10 : 0;
}
'''


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def build(directory):
    source = directory / 'worker.c'
    binary = directory / 'worker'
    source.write_text(NATIVE)
    flags = ['-loqs']
    if shutil.which('pkg-config'):
        pc = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if pc.returncode == 0:
            flags = shlex.split(pc.stdout)
    cc = shlex.split(os.environ.get('CC', 'cc'))
    command = [*cc, '-O2', '-std=c11', '-frounding-math', '-pthread', str(source), '-o', str(binary), *flags, '-lm']
    subprocess.run(command, check=True)
    return binary


def fixture(index):
    domain = b'Sitoshi public Falcon restore fixture v1/' + index.to_bytes(4, 'big')
    tapes = [hashlib.shake_256(domain + label).digest(TAPE_BYTES) for label in (b'/key', b'/sign')]
    message = hashlib.sha256(domain + b'/payment').digest()
    return b''.join(tapes) + message, message


def run_worker(binary, payload, budget, mode, wrapped):
    proc = subprocess.run([str(binary), str(budget), str(mode), str(int(wrapped))], input=payload,
                          capture_output=True, timeout=30)
    require(proc.returncode == 0, f'worker rc={proc.returncode}, budget={budget} KiB, mode={MODES[mode]}, wrapped={wrapped}: {proc.stderr.decode(errors="replace")}')
    lines = proc.stdout.decode('ascii').splitlines()
    require(len(lines) == 3, 'invalid worker record')
    names = ('colored_span_B', 'pk_B', 'sk_B', 'sig_B', 'key_rng_B', 'sign_rng_B',
             'keygen_cpu_ns', 'sign_cpu_ns', 'selfcheck_cpu_ns', 'round_preserved', 'flags_preserved')
    row = dict(zip(names, map(int, lines[0].split()), strict=True))
    pk, signature = bytes.fromhex(lines[1]), bytes.fromhex(lines[2])
    require(len(pk) == row['pk_B'] == 897 and len(signature) == row['sig_B'] == 666, 'unexpected Falcon profile')
    require(0 < row['colored_span_B'] <= budget * 1024, 'invalid stack coloring result')
    require(min(row['key_rng_B'], row['sign_rng_B']) > 0, 'fixture entropy callback unused')
    return pk, signature, row


def main():
    arch = platform.machine().lower()
    require(platform.system() == 'Linux' and arch in ('x86_64', 'aarch64', 'riscv64'), 'requires supported descending Linux pthread stack')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    fixtures = []
    rows = []
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature(SUITE) as verifier:
        binary = build(Path(tmp))
        for index in range(2):
            payload, message = fixture(index)
            enrolled, baseline_sig, base = run_worker(binary, payload, max(BUDGETS_KIB), 0, False)
            require(verifier.verify(message, baseline_sig, enrolled), 'enrollment signature failed')
            pilot_pk, pilot_sig, pilot = run_worker(binary, payload, max(BUDGETS_KIB), 0, True)
            require((pilot_pk, pilot_sig) == (enrolled, baseline_sig), 'protected nearest pilot differed from enrollment')
            # The extra 8 KiB selects a budget for replay. Successful execution
            # inside its guards establishes fit for this fixture and host.
            target = max(base['colored_span_B'], pilot['colored_span_B']) + 8192
            budget = next((k for k in BUDGETS_KIB if k * 1024 >= target), max(BUDGETS_KIB))
            changed = bytes([message[0] ^ 1]) + message[1:]
            for mode in range(len(MODES)):
                restored, signature, row = run_worker(binary, payload, budget, mode, True)
                require(restored == enrolled and signature == baseline_sig, 'restored key or signature differs')
                require((row['key_rng_B'], row['sign_rng_B']) == (base['key_rng_B'], base['sign_rng_B']), 'entropy consumption differs')
                require(row['round_preserved'] == row['flags_preserved'] == 1, 'caller environment differs')
                require(verifier.verify(message, signature, enrolled), 'enrolled key rejected recovered signature')
                require(not verifier.verify(changed, signature, enrolled), 'changed payment accepted')
                rows.append(dict(row, fixture=index, caller_mode=MODES[mode], stack_budget_KiB=budget))
            fixtures.append({'fixture': index, 'enrollment_pk_sha256': hashlib.sha256(enrolled).hexdigest(),
                             'baseline_sig_sha256': hashlib.sha256(baseline_sig).hexdigest(),
                             'unwrapped_nearest_span_B': base['colored_span_B'],
                             'wrapped_nearest_pilot_span_B': pilot['colored_span_B'], 'replay_budget_KiB': budget})
    require(len({f['enrollment_pk_sha256'] for f in fixtures}) == len(fixtures), 'duplicate enrollment keys')
    print(json.dumps({'status': 'PASS', 'suite': SUITE, 'arch': arch, 'pinned_cpu': cpu,
                      'liboqs_python_backend': oqs.oqs_version(), 'worker_source_sha256': hashlib.sha256(NATIVE.encode()).hexdigest(),
                      'fixtures': fixtures, 'restores_verified': len(rows), 'changed_payment_rejections': len(rows),
                      'median_worker_cpu_ns': {k: statistics.median(r[k] for r in rows) for k in ('keygen_cpu_ns', 'sign_cpu_ns', 'selfcheck_cpu_ns')},
                      'rows': rows, 'scope': 'Fresh Linux processes using public test tapes. The budget bounds the worker stack mapping. Coloring measures the changed span after pthread exit and includes runtime overhead. Allocator peaks, total device RAM, interrupt stacks, leakage, physical signer behavior and FIPS 206 conformance remain unmeasured. The parent verifier is a separate invocation of liboqs.'}, sort_keys=True))


if __name__ == '__main__':
    main()
