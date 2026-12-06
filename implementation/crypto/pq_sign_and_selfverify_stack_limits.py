"""Measure enforced native call-stack budgets for wallet signing and self-verification.

Linux/glibc RunPod harness. Each native process receives one ephemeral test fixture
on stdin. Only public fixture fingerprints, measurements and build metadata leave it.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile

import oqs


NATIVE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

/* The three stable liboqs operations used below take an opaque scheme handle. */
typedef struct OQS_SIG OQS_SIG;
extern OQS_SIG *OQS_SIG_new(const char *);
extern void OQS_SIG_free(OQS_SIG *);
extern int OQS_SIG_sign(const OQS_SIG *, uint8_t *, size_t *, const uint8_t *, size_t, const uint8_t *);
extern int OQS_SIG_verify(const OQS_SIG *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);

enum operation { PROBE, SIGN, VERIFY };
static enum operation op;
static OQS_SIG *scheme;
static uint8_t *pk, *sk, *signature, digest[32];
static size_t signature_len;
static int operation_result = -1;
static uintptr_t reservation, stack_bottom, stack_top, reservation_end;
static ucontext_t caller, callee;

static void die(const char *message) {
    fprintf(stderr, "%s (errno %d)\n", message, errno);
    exit(2);
}

static void fault(int sig, siginfo_t *info, void *unused) {
    (void)unused;
    uintptr_t address = (uintptr_t)info->si_addr;
    int in_guard = (address >= reservation && address < stack_bottom) ||
                   (address >= stack_top && address < reservation_end);
    _exit(in_guard ? 42 : 128 + sig);
}

__attribute__((noinline)) static void stack_probe(void) {
    volatile unsigned char scratch[32768];
    for (size_t i = 0; i < sizeof scratch; i += 256) scratch[i] = (unsigned char)(i >> 8);
    operation_result = scratch[32512] == 127 ? 0 : -1;
}

static void run_operation(void) {
    switch (op) {
    case PROBE: stack_probe(); break;
    case SIGN: operation_result = OQS_SIG_sign(scheme, signature, &signature_len, digest, sizeof digest, sk); break;
    case VERIFY: operation_result = OQS_SIG_verify(scheme, digest, sizeof digest, signature, signature_len, pk); break;
    }
}

static uint64_t thread_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts)) die("thread clock failed");
    return (uint64_t)ts.tv_sec * 1000000000ULL + ts.tv_nsec;
}

static uint64_t run_limited(size_t bytes) {
    long page = sysconf(_SC_PAGESIZE);
    const size_t guard = 4U << 20;
    if (page <= 0 || bytes % (size_t)page || guard % (size_t)page) die("unsupported page size");
    size_t total = guard + bytes + guard;
    unsigned char *area = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (area == MAP_FAILED || mprotect(area + guard, bytes, PROT_READ | PROT_WRITE)) die("stack mapping failed");
    reservation = (uintptr_t)area;
    stack_bottom = reservation + guard;
    stack_top = stack_bottom + bytes;
    reservation_end = reservation + total;
    stack_t alternate = {0};
    alternate.ss_size = 128U << 10;
    alternate.ss_sp = malloc(alternate.ss_size);
    if (!alternate.ss_sp || sigaltstack(&alternate, NULL)) die("signal stack failed");
    struct sigaction action = {0};
    action.sa_sigaction = fault;
    action.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGSEGV, &action, NULL) || sigaction(SIGBUS, &action, NULL)) die("signal setup failed");
    if (getcontext(&callee)) die("getcontext failed");
    callee.uc_stack.ss_sp = area + guard;
    callee.uc_stack.ss_size = bytes;
    callee.uc_stack.ss_flags = 0;
    callee.uc_link = &caller;
    makecontext(&callee, run_operation, 0);
    uint64_t start = thread_ns();
    if (swapcontext(&caller, &callee)) die("swapcontext failed");
    return thread_ns() - start;
}

static size_t number(const char *s) {
    char *end;
    errno = 0;
    unsigned long value = strtoul(s, &end, 10);
    if (!*s || *end || errno || !value || value > (2U << 20)) die("invalid size");
    return (size_t)value;
}

static void read_exact(uint8_t *dest, size_t len) {
    if (!dest || fread(dest, 1, len, stdin) != len) die("fixture read failed");
}

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "probe")) {
        op = PROBE;
        run_limited(number(argv[2]));
        return operation_result != 0;
    }
    if (argc != 8) die("expected scheme, operation, stack and four field lengths");
    scheme = OQS_SIG_new(argv[1]);
    if (!scheme) die("scheme unavailable in linked library");
    if (!strcmp(argv[2], "sign")) op = SIGN;
    else if (!strcmp(argv[2], "verify")) op = VERIFY;
    else die("unknown operation");
    size_t budget = number(argv[3]), pklen = number(argv[4]), sklen = number(argv[5]);
    size_t capacity = number(argv[6]), reference_len = number(argv[7]);
    if (reference_len > capacity) die("signature exceeds library capacity");
    pk = malloc(pklen);
    sk = malloc(sklen);
    signature = malloc(capacity);
    read_exact(pk, pklen);
    read_exact(sk, sklen);
    read_exact(digest, sizeof digest);
    read_exact(signature, reference_len);
    if (fgetc(stdin) != EOF) die("trailing fixture bytes");
    if (OQS_SIG_verify(scheme, digest, sizeof digest, signature, reference_len, pk)) die("invalid reference fixture");
    signature_len = reference_len;
    if (op == SIGN) {
        memset(signature, 0, capacity);
        signature_len = 0;
    }
    uint64_t elapsed = run_limited(budget);
    if (operation_result || !signature_len || signature_len > capacity) die("native operation failed");
    if (OQS_SIG_verify(scheme, digest, sizeof digest, signature, signature_len, pk)) die("signature self-check failed");
    digest[0] ^= 1;
    if (!OQS_SIG_verify(scheme, digest, sizeof digest, signature, signature_len, pk)) die("changed digest accepted");
    printf("%llu %zu\n", (unsigned long long)elapsed, signature_len);
    OQS_SIG_free(scheme);
    free(signature);
    free(sk);
    free(pk);
    return 0;
}
'''


LIMITS_KIB = (16, 32, 64, 96, 128, 256, 512, 2048)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    require(len(paths) == 1, f'Expected one mapped liboqs shared object, found {paths}')
    return paths.pop()


def schemes():
    enabled = oqs.get_enabled_sig_mechanisms()
    by_name = {''.join(c for c in name.lower() if c.isalnum()): name for name in enabled}
    selected = [by_name[key] for key in ('mldsa44', 'falconpadded512', 'slhdsapuresha2128s', 'mayo1', 'mayo2')]
    compact = []
    for name in enabled:
        if 'sqisign' in name.lower():
            with oqs.Signature(name) as signer:
                dims = tuple(signer.details[k] for k in ('length_public_key', 'length_secret_key', 'length_signature'))
                if dims == (83, 270, 200):
                    compact.append(name)
    require(len(compact) == 1, f'Expected one SQIsign build matching the Turn 1891 fixture profile, found {compact}')
    return selected + compact


def measure(exe, name):
    cells = {(op, limit): [] for op in ('sign', 'verify') for limit in LIMITS_KIB}
    public_corpus = hashlib.sha256()
    for key in range(2):
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sk = signer.export_secret_key()
            capacity = signer.details['length_signature']
            for payment in range(3):
                digest = hashlib.sha256(f'Sitoshi/stack-limits/v1/{name}/{key}/{payment}'.encode()).digest()
                signature = signer.sign(digest)
                fixture = pk + sk + digest + signature
                for field in (pk, digest, signature):
                    public_corpus.update(len(field).to_bytes(4, 'big') + field)
                sizes = list(map(str, (len(pk), len(sk), capacity, len(signature))))
                order = list(cells)
                if (key * 3 + payment) % 2:
                    order.reverse()
                for op, limit in order:
                    run = subprocess.run([exe, name, op, str(limit * 1024), *sizes], input=fixture,
                                         capture_output=True, timeout=120)
                    row = {'key': key, 'payment': payment}
                    if run.returncode == 42:
                        row['outcome'] = 'guard_contact'
                    else:
                        require(run.returncode == 0, f'{name} {op} {limit} KiB: rc={run.returncode}, {run.stderr[-400:]!r}')
                        ns, actual = map(int, run.stdout.split())
                        require(ns > 0 and 0 < actual <= capacity, 'invalid worker output')
                        row.update(outcome='completed', thread_ns=ns, signature_bytes=actual)
                    cells[op, limit].append(row)
    results = {}
    for op in ('sign', 'verify'):
        panel = {}
        for limit in LIMITS_KIB:
            rows = cells[op, limit]
            times = [row['thread_ns'] for row in rows if row['outcome'] == 'completed']
            panel[limit] = {'completed': len(times), 'trials': rows,
                            'median_completed_ns': statistics.median(times) if times else None}
        require(panel[2048]['completed'] == 6, f'{name} {op} failed the 2 MiB positive control')
        results[op] = panel
    common = [limit for limit in LIMITS_KIB if all(results[op][limit]['completed'] == 6 for op in results)]
    return {'scheme': name, 'public_corpus_sha256': public_corpus.hexdigest(),
            'smallest_tested_KiB_with_all_sign_and_verify_calls_completed': min(common), 'panels_KiB': results}


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    selected = schemes()
    library = loaded_library()
    compiler = shutil.which('cc') or shutil.which('gcc')
    require(compiler, 'C compiler unavailable')
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / 'stack_worker.c'
        exe = Path(directory) / 'stack_worker'
        source.write_text(NATIVE)
        subprocess.run([compiler, '-std=c11', '-O2', '-Wall', '-Wextra', str(source), str(library),
                        '-pthread', '-Wl,-rpath,' + str(library.parent), '-o', str(exe)], check=True)
        for kib, expected in ((16, 42), (128, 0)):
            probe = subprocess.run([exe, 'probe', str(kib * 1024)], capture_output=True, timeout=10)
            require(probe.returncode == expected, f'{kib} KiB calibration returned {probe.returncode}')
        panels = [measure(exe, name) for name in selected]
    print(json.dumps({'status': 'PASS', 'host': platform.platform(), 'pinned_cpu': core,
                      'liboqs_file': library.name, 'liboqs_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
                      'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
                      'panels': panels,
                      'scope': 'Linux native call stack including the context trampoline. Each process verifies its stock fixture before the measured call. Times include the context switch and initial stack page faults. Key generation, caller buffers, heap, signal stack, firmware, wall latency and physical leakage are outside the limit. Signing uses fresh process randomness. A passing cell describes six calls, with no inferred worst-case guarantee.'}, sort_keys=True))


if __name__ == '__main__':
    main()
