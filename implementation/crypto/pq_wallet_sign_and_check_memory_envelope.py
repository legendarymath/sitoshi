"""Measure the memory envelope for signing and checking a 32-byte payment digest.

Each isolated native process receives one synthetic keypair over stdin. The same
keypair and three messages are used at every budget for an algorithm. The native
library retains its normal signing randomness. Key generation and algorithm setup
are outside the timed and stack-limited region. A cell passes only after every
payment verifies and every changed payment fails. The results describe this host
and library build. They do not bound library heap, firmware RAM or leakage.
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


BUDGETS_KIB = (1024, 32, 64, 128, 256)
FAMILIES = {
    'ML-DSA-44': ('ML-DSA-44',),
    'Falcon-padded-512': ('Falcon-padded-512',),
    'SLH-DSA-SHA2-128s': ('SLH-DSA-SHA2-128s', 'SLH_DSA_PURE_SHA2_128S', 'SLH_DSA_SHA2_128S_PURE'),
}
NATIVE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef void *(*create_fn)(const char *);
typedef int (*sign_fn)(const void *, uint8_t *, size_t *, const uint8_t *, size_t, const uint8_t *);
typedef int (*verify_fn)(const void *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);
static sign_fn sign_payment;
static verify_fn verify_payment;
static void *algorithm;
static uint8_t *pk, *sk, *signature, message[32];
static size_t sig_capacity, stack_bytes, changed_span;
static uint8_t *mapping, *stack_base;
static const size_t guard_bytes = 4u * 1024u * 1024u;
static uint8_t diagnostic_stack[65536];
static volatile sig_atomic_t phase;
static unsigned long long sign_ns[3], verify_ns[3];

static void fault(int sig, siginfo_t *info, void *context) {
    (void)context;
    uintptr_t addr = (uintptr_t)info->si_addr;
    uintptr_t low = (uintptr_t)stack_base;
    uintptr_t high = low + stack_bytes;
    if ((addr >= (uintptr_t)mapping && addr < low) || (addr >= high && addr < high + guard_bytes)) {
        _exit(90 + phase);
    }
    _exit(128 + sig);
}

static unsigned long long thread_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) _exit(21);
    return 1000000000ULL * (unsigned long long)t.tv_sec + (unsigned long long)t.tv_nsec;
}

static void *wallet(void *unused) {
    (void)unused;
    stack_t alt = {.ss_sp = diagnostic_stack, .ss_size = sizeof(diagnostic_stack)};
    if (sigaltstack(&alt, NULL)) _exit(22);
    for (unsigned i = 0; i < 3; ++i) {
        message[0] = (uint8_t)i;
        size_t actual = 0;
        phase = 1;
        unsigned long long start = thread_ns();
        int rc = sign_payment(algorithm, signature, &actual, message, sizeof(message), sk);
        sign_ns[i] = thread_ns() - start;
        if (rc || actual != sig_capacity) _exit(23);
        phase = 2;
        start = thread_ns();
        rc = verify_payment(algorithm, message, sizeof(message), signature, actual, pk);
        verify_ns[i] = thread_ns() - start;
        if (rc) _exit(24);
        phase = 3;
        message[31] ^= 1;
        if (!verify_payment(algorithm, message, sizeof(message), signature, actual, pk)) _exit(25);
        message[31] ^= 1;
    }
    phase = 0;
    volatile const uint8_t *p = stack_base;
    size_t first = 0;
    while (first < stack_bytes && p[first] == 0xa5) ++first;
    changed_span = stack_bytes - first;
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 7) return 2;
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 3; }
    void (*init)(void) = (void (*)(void))dlsym(lib, "OQS_init");
    create_fn create = (create_fn)dlsym(lib, "OQS_SIG_new");
    sign_payment = (sign_fn)dlsym(lib, "OQS_SIG_sign");
    verify_payment = (verify_fn)dlsym(lib, "OQS_SIG_verify");
    if (!init || !create || !sign_payment || !verify_payment) return 4;
    init();
    algorithm = create(argv[2]);
    if (!algorithm) return 5;
    stack_bytes = strtoul(argv[3], NULL, 10);
    size_t pk_len = strtoul(argv[4], NULL, 10), sk_len = strtoul(argv[5], NULL, 10);
    sig_capacity = strtoul(argv[6], NULL, 10);
    pk = malloc(pk_len); sk = malloc(sk_len); signature = malloc(sig_capacity);
    if (!pk || !sk || !signature || fread(pk, 1, pk_len, stdin) != pk_len || fread(sk, 1, sk_len, stdin) != sk_len) return 6;
    size_t length = stack_bytes + 2 * guard_bytes;
    mapping = mmap(NULL, length, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED) return 7;
    stack_base = mapping + guard_bytes;
    if (mprotect(stack_base, stack_bytes, PROT_READ | PROT_WRITE)) return 8;
    memset(stack_base, 0xa5, stack_bytes);
    struct sigaction action = {.sa_sigaction = fault, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGSEGV, &action, NULL) || sigaction(SIGBUS, &action, NULL)) return 9;
    pthread_attr_t attr;
    pthread_t thread;
    if (pthread_attr_init(&attr) || pthread_attr_setstack(&attr, stack_base, stack_bytes)) return 10;
    int err = pthread_create(&thread, &attr, wallet, NULL);
    if (err) { fprintf(stderr, "pthread_create: %s\n", strerror(err)); return 11; }
    if (pthread_join(thread, NULL)) return 12;
    printf("%zu", changed_span);
    for (unsigned i = 0; i < 3; ++i) printf(" %llu %llu", sign_ns[i], verify_ns[i]);
    putchar('\n');
    return 0;
}
'''


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(Path(fields[5]).resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'Expected one loaded liboqs shared object, found {paths}')
    return paths.pop()


def select_name(choices, enabled):
    def normalized(name):
        return ''.join(c for c in name.lower() if c.isalnum())
    for choice in choices:
        for name in enabled:
            if normalized(name) == normalized(choice):
                return name
    raise RuntimeError(f'Missing standard parameter set {choices}. Available SHA2-128s names: {[n for n in enabled if "128s" in n.lower() and "sha2" in n.lower()]}')


def measure_family(worker, library, name):
    with oqs.Signature(name) as signer:
        public = signer.generate_keypair()
        secret = signer.export_secret_key()
        capacity = int(signer.details['length_signature'])
    caller_bytes = len(public) + len(secret) + capacity + 32
    key_material = public + secret
    page = os.sysconf('SC_PAGESIZE')
    cells = []
    for budget in BUDGETS_KIB:
        stack = (budget * 1024 - caller_bytes) // page * page
        cell = {'budget_KiB': budget, 'thread_stack_bytes': stack}
        if stack < os.sysconf('SC_THREAD_STACK_MIN'):
            cell['outcome'] = 'below_pthread_minimum'
        else:
            args = [str(worker), str(library), name, str(stack), str(len(public)), str(len(secret)), str(capacity)]
            run = subprocess.run(args, input=key_material, capture_output=True, timeout=60)
            if run.returncode in (90, 91, 92, 93):
                cell['outcome'] = ('guard_runtime', 'guard_sign', 'guard_verify', 'guard_changed_message')[run.returncode - 90]
            elif run.returncode:
                raise RuntimeError(f'{name} at {budget} KiB exited {run.returncode}: {run.stderr.decode(errors="replace")}')
            else:
                values = list(map(int, run.stdout.split()))
                if len(values) != 7 or not 0 < values[0] <= stack or min(values[1:]) <= 0:
                    raise RuntimeError(f'Invalid native measurement {values}')
                cell.update(outcome='pass', observed_changed_stack_span_bytes=values[0], sign_cpu_ns=values[1::2], verify_cpu_ns=values[2::2], median_sign_cpu_ns=statistics.median(values[1::2]), median_verify_cpu_ns=statistics.median(values[2::2]))
        if budget == 1024 and cell['outcome'] != 'pass':
            raise RuntimeError(f'Baseline failed for {name}: {cell}')
        cells.append(cell)
    return {'algorithm': name, 'public_key_bytes': len(public), 'expanded_secret_key_bytes': len(secret), 'checked_signature_bytes': capacity, 'caller_buffer_bytes': caller_bytes, 'cells': cells}


def main():
    machine = platform.machine()
    if machine not in ('x86_64', 'aarch64'):
        raise RuntimeError(f'Stack span reader has not been specified for {machine}')
    enabled = oqs.get_enabled_sig_mechanisms()
    names = [select_name(choices, enabled) for choices in FAMILIES.values()]
    lib = loaded_library()
    allowed = sorted(os.sched_getaffinity(0))
    cpu = allowed[os.getpid() % len(allowed)]
    os.sched_setaffinity(0, {cpu})
    compiler = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    if not compiler:
        raise RuntimeError('A native C compiler is required')
    with tempfile.TemporaryDirectory() as temp:
        src, worker = Path(temp) / 'wallet.c', Path(temp) / 'wallet'
        src.write_text(NATIVE)
        subprocess.run([compiler, '-std=c11', '-O2', '-Wall', '-Wextra', '-pthread', str(src), '-ldl', '-o', str(worker)], check=True)
        families = [measure_family(worker, lib, name) for name in names]
        record = {'outcome': 'PASS', 'machine': machine, 'cpu': cpu, 'liboqs_sha256': hashlib.sha256(lib.read_bytes()).hexdigest(), 'worker_sha256': hashlib.sha256(worker.read_bytes()).hexdigest(), 'families': families, 'scope': 'Budget includes configured worker stack and four caller buffers. Excludes allocator overhead, library heap and globals, algorithm setup, harness and diagnostic stack. Changed stack span includes pthread setup and is an observed canary span. Each cell uses three fresh signatures. Timing is host thread CPU time.'}
        print(json.dumps(record, sort_keys=True))


if __name__ == '__main__':
    main()
