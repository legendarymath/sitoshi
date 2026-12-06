"""Measure liboqs wallet operations on Linux/glibc. Run from the pod venv.

Existing-key rows start with both keys in caller RAM. Fresh-key rows include
key generation in that same storage. Both sign a fixture digest and verify the
result. Memory observations cover the caller's four byte buffers, painted C
stack and interposed native heap allocations during the operation. Library
initialization, previously retained provider state, TLS, stacks on other
threads, allocator metadata and firmware are outside that accounting.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile

import oqs


SUITES = ('MAYO-1', 'MAYO-2', 'Falcon-padded-512', 'ML-DSA-44')
C_SOURCE = r'''
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/mman.h>
#include <ucontext.h>

/* Use the public liboqs ABI. Python gets the buffer capacities from the
   same loaded shared object before launching this executable. */
typedef struct OQS_SIG OQS_SIG;
extern void OQS_init(void);
extern OQS_SIG *OQS_SIG_new(const char *);
extern void OQS_SIG_free(OQS_SIG *);
extern int OQS_SIG_keypair(const OQS_SIG *, uint8_t *, uint8_t *);
extern int OQS_SIG_sign(const OQS_SIG *, uint8_t *, size_t *, const uint8_t *, size_t, const uint8_t *);
extern int OQS_SIG_verify(const OQS_SIG *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);

#ifdef TRACE_HEAP
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
extern void *OQS_MEM_malloc(size_t);
extern void OQS_MEM_insecure_free(void *);

/* Fixed instrumentation storage lives outside the measured heap and stack. */
#define SLOTS 4096
static _Thread_local struct allocation { void *p; size_t n; } slots[SLOTS];
static _Thread_local int watching;
static _Thread_local size_t occupied, live, peak, calls;
static void record(void *p, size_t n) {
    if (!watching || !p) return;
    size_t i = 0;
    while (i < occupied && slots[i].p != NULL) ++i;
    if (i == SLOTS) _exit(80);
    if (i == occupied) ++occupied;
    slots[i] = (struct allocation){p, n};
    live += n;
    if (live > peak) peak = live;
    ++calls;
}
static void forget(void *p) {
    if (!watching || !p) return;
    for (size_t i = 0; i < occupied; ++i) {
        if (slots[i].p == p) {
            live -= slots[i].n;
            slots[i].p = NULL;
            return;
        }
    }
}
void *malloc(size_t n) { void *p = __libc_malloc(n); record(p, n); return p; }
void *calloc(size_t k, size_t n) { void *p = __libc_calloc(k, n); record(p, k*n); return p; }
void free(void *p) { forget(p); __libc_free(p); }
void *realloc(void *old, size_t n) {
    /* Save the table index before realloc can end the old object's lifetime. */
    size_t i = 0;
    if (watching && old) while (i < occupied && slots[i].p != old) ++i;
    int tracked = watching && old && i < occupied;
    void *p = __libc_realloc(old, n);
    if (p || n == 0) {
        if (tracked) { live -= slots[i].n; slots[i].p = NULL; }
        record(p, n);
    }
    return p;
}
void *memalign(size_t a, size_t n) { void *p = __libc_memalign(a, n); record(p, n); return p; }
void *aligned_alloc(size_t a, size_t n) { return memalign(a, n); }
int posix_memalign(void **out, size_t a, size_t n) {
    if (a < sizeof(void *) || (a & (a-1))) return 22;
    void *p = memalign(a, n);
    if (!p) return 12;
    *out = p;
    return 0;
}
static void start_trace(void) {
    occupied = live = peak = calls = 0;
    watching = 1;
}
static void check_interposition(void) {
    start_trace();
    void *p = OQS_MEM_malloc(193);
    if (!p || live < 193 || peak < 193) _exit(81);
    OQS_MEM_insecure_free(p);
    if (live != 0) _exit(82);
    watching = 0;
}
#endif

static OQS_SIG *scheme;
static uint8_t *pk, *sk, *signature, message[32];
static size_t capacity, written;
static int fresh;
static void wallet_operation(void) {
    if (fresh && OQS_SIG_keypair(scheme, pk, sk)) _exit(60);
    written = 0;
    if (OQS_SIG_sign(scheme, signature, &written, message, sizeof message, sk)) _exit(61);
    if (!written || written > capacity) _exit(62);
    if (OQS_SIG_verify(scheme, message, sizeof message, signature, written, pk)) _exit(63);
}
static void wrong_message_control(void) {
    message[31] ^= 1;
    int accepted = OQS_SIG_verify(scheme, message, sizeof message, signature, written, pk) == 0;
    message[31] ^= 1;
    if (accepted) _exit(64);
}
#ifdef TRACE_HEAP
static ucontext_t origin, worker;
static void observed_operation(void) {
    start_trace();
    wallet_operation();
    watching = 0;
}
static void memory_samples(void) {
    const size_t stack_size = 2u << 20;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *mapping = mmap(NULL, stack_size + 2*page, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED) _exit(70);
    uint8_t *stack = mapping + page;
    if (mprotect(stack, stack_size, PROT_READ|PROT_WRITE)) _exit(71);
    for (unsigned i = 0; i < 8; ++i) {
        unsigned char paint = (i & 1) ? 0xa5 : 0x5a;
        memset(stack, paint, stack_size);
        message[0] = (uint8_t)(i+1);
        if (getcontext(&worker)) _exit(72);
        worker.uc_stack.ss_sp = stack;
        worker.uc_stack.ss_size = stack_size;
        worker.uc_stack.ss_flags = 0;
        worker.uc_link = &origin;
        makecontext(&worker, observed_operation, 0);
        if (swapcontext(&origin, &worker)) _exit(73);
        size_t untouched = 0;
        while (untouched < stack_size && stack[untouched] == paint) ++untouched;
        if (!untouched || untouched == stack_size) _exit(74);
        printf("%zu %zu %zu %zu %zu\n", stack_size-untouched, peak, live, calls, written);
        wrong_message_control();
    }
    munmap(mapping, stack_size + 2*page);
}
#else
static int64_t cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) _exit(75);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
static void timing_samples(void) {
    for (unsigned i = 0; i < 21; ++i) {
        message[0] = (uint8_t)(i+1);
        int64_t begin = cpu_ns();
        wallet_operation();
        int64_t elapsed = cpu_ns() - begin;
        if (elapsed <= 0) _exit(76);
        printf("%lld %zu\n", (long long)elapsed, written);
        wrong_message_control();
    }
}
#endif
int main(int argc, char **argv) {
    if (argc != 6) return 50;
    size_t pk_n = strtoul(argv[2], NULL, 10), sk_n = strtoul(argv[3], NULL, 10);
    capacity = strtoul(argv[4], NULL, 10);
    fresh = atoi(argv[5]);
    OQS_init();
    scheme = OQS_SIG_new(argv[1]);
    pk = malloc(pk_n); sk = malloc(sk_n); signature = malloc(capacity);
    if (!scheme || !pk || !sk || !signature) return 51;
    if (OQS_SIG_keypair(scheme, pk, sk)) return 52;
    wallet_operation();
    wrong_message_control();
#ifdef TRACE_HEAP
    check_interposition();
    memory_samples();
#else
    timing_samples();
#endif
    OQS_SIG_free(scheme);
    free(signature); free(sk); free(pk);
    return 0;
}
'''


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'Expected one mapped liboqs shared object, found {paths}')
    return paths.pop()


def samples(binary, suite, sizes, fresh, count, width):
    output = subprocess.check_output([str(binary), suite, *map(str, sizes), str(int(fresh))], text=True, timeout=90)
    rows = [list(map(int, line.split())) for line in output.splitlines()]
    if len(rows) != count or any(len(row) != width or not 0 < row[-1] <= sizes[-1] for row in rows):
        raise RuntimeError(f'Incomplete native receipt for {suite}')
    return rows


def main():
    if platform.machine().lower() not in ('x86_64', 'amd64', 'aarch64'):
        raise RuntimeError('Stack paint panel requires a supported downward-growing Linux stack')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    dimensions = {}
    for suite in SUITES:
        with oqs.Signature(suite) as signer:
            dimensions[suite] = tuple(signer.details[k] for k in ('length_public_key', 'length_secret_key', 'length_signature'))
    library = loaded_oqs()
    results = []
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        source = root / 'wallet.c'
        source.write_text(C_SOURCE)
        for name, flags in [('memory', ['-DTRACE_HEAP', '-rdynamic']), ('timing', [])]:
            subprocess.run([
                'cc', '-std=c11', '-O2', '-fno-builtin', *flags,
                str(source), str(library), '-pthread',
                '-Wl,-rpath,' + str(library.parent), '-o', str(root / name),
            ], check=True)
        for suite, sizes in dimensions.items():
            for fresh in (False, True):
                memory = samples(root / 'memory', suite, sizes, fresh, 8, 5)
                times = samples(root / 'timing', suite, sizes, fresh, 21, 2)
                durations = [row[0] for row in times]
                caller = sum(sizes) + 32
                results.append({
                    'scheme': suite,
                    'operation': 'keygen_sign_check' if fresh else 'sign_check',
                    'caller_buffers_B': caller,
                    'max_touched_stack_B': max(row[0] for row in memory),
                    'max_traced_live_heap_B': max(row[1] for row in memory),
                    'max_observed_component_sum_B': max(caller + row[0] + row[1] for row in memory),
                    'median_thread_cpu_ms': statistics.median(durations) / 1e6,
                    'thread_cpu_ns': durations,
                    'memory_samples': memory,
                })
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(),
        'liboqs_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
        'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
        'dimensions_pk_sk_sig_capacity_B': dimensions,
        'memory_sample_columns': ['touched_stack_B', 'peak_traced_live_heap_B', 'end_traced_live_heap_B', 'tracked_allocation_calls', 'signature_B'],
        'scope': 'Warmed Linux provider. Caller holds pk, sk, signature capacity and a 32-byte digest. Stack paint includes the context trampoline. Heap measures requested bytes on the operation thread through interposed allocator entry points. The per-sample sum combines component peaks which may occur at different times. Device RAM fit, firmware latency and side-channel resistance require separate evidence.',
        'rows': results}, separators=(',', ':')))


if __name__ == '__main__':
    main()
