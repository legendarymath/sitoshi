"""Measure stock liboqs operations on a pinned Linux/glibc host. Run with python3."""
import hashlib
import json
import os
import platform
import re
import statistics
import subprocess
import tempfile
from pathlib import Path

import oqs


NATIVE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <limits.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "check failed at line %d: %s\n", __LINE__, #x); abort(); } } while (0)

/* Only the active worker contributes observations. The table lives outside its stack. */
static size_t outstanding, peak, allocations;
#if TRACK_HEAP
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
static _Thread_local int measuring;
static struct { void *ptr; size_t bytes; } entries[4096];
static size_t used;
static void record(void *ptr, size_t bytes) {
    if (!measuring || !ptr) return;
    if (used == sizeof(entries) / sizeof(entries[0]) || bytes > SIZE_MAX - outstanding) _exit(90);
    entries[used].ptr = ptr;
    entries[used++].bytes = bytes;
    outstanding += bytes;
    if (outstanding > peak) peak = outstanding;
    ++allocations;
}
static void forget(void *ptr) {
    if (!measuring || !ptr) return;
    for (size_t i = 0; i < used; ++i) {
        if (entries[i].ptr == ptr) {
            outstanding -= entries[i].bytes;
            entries[i] = entries[--used];
            return;
        }
    }
}
void *malloc(size_t n) { void *p = __libc_malloc(n); record(p, n); return p; }
void *calloc(size_t n, size_t s) { void *p = __libc_calloc(n, s); if (p) record(p, n*s); return p; }
void free(void *p) { forget(p); __libc_free(p); }
void *realloc(void *p, size_t n) {
    void *q = __libc_realloc(p, n);
    if (q || n == 0) forget(p);
    record(q, n);
    return q;
}
void *reallocarray(void *p, size_t n, size_t s) {
    if (s && n > SIZE_MAX/s) { errno = ENOMEM; return NULL; }
    return realloc(p, n*s);
}
void *memalign(size_t align, size_t n) { void *p = __libc_memalign(align, n); record(p, n); return p; }
void *aligned_alloc(size_t align, size_t n) { return memalign(align, n); }
int posix_memalign(void **out, size_t align, size_t n) {
    if (align < sizeof(void *) || (align & (align-1))) return EINVAL;
    int saved = errno;
    void *p = memalign(align, n);
    errno = saved;
    if (!p) return ENOMEM;
    *out = p;
    return 0;
}
#endif

static void *algorithm;
static int (*keypair_fn)(const void *, uint8_t *, uint8_t *);
static int (*sign_fn)(const void *, uint8_t *, size_t *, const uint8_t *, size_t, const uint8_t *);
static int (*verify_fn)(const void *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);
static uint8_t *pk, *sk, *signature, message[32];
static size_t signature_len;
static int operation, result;
static long long elapsed_ns;
static atomic_int finished, resume_worker;

static long long cpu_ns(void) {
    struct timespec t;
    CHECK(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0);
    return (long long)t.tv_sec * 1000000000LL + t.tv_nsec;
}
__attribute__((noinline)) static void calibration(void) {
    volatile uint8_t local[8192];
    for (size_t i = 0; i < sizeof(local); ++i) local[i] = (uint8_t)i;
    uint8_t *a = malloc(4096), *b = calloc(2, 4096);
    CHECK(a && b);
    a[0] = local[7]; b[0] = local[8];
    CHECK(a[0] + b[0] == 15);
    free(a); free(b);
}
static void *worker(void *unused) {
    (void)unused;
    long long start = cpu_ns();
#if TRACK_HEAP
    measuring = 1;
#endif
    switch (operation) {
        case 0: break;
        case 1: calibration(); break;
        case 2: result = keypair_fn(algorithm, pk, sk); break;
        case 3: result = sign_fn(algorithm, signature, &signature_len, message, sizeof(message), sk); break;
        case 4: result = verify_fn(algorithm, message, sizeof(message), signature, signature_len, pk); break;
        default: abort();
    }
#if TRACK_HEAP
    measuring = 0;
#endif
    elapsed_ns = cpu_ns() - start;
    atomic_store(&finished, 1);
    while (!atomic_load(&resume_worker)) { }
    return NULL;
}
static void sample(int op, int trial) {
    const size_t stack_size = 4U << 20;
    long pagesize = sysconf(_SC_PAGESIZE);
    CHECK(pagesize > 0 && stack_size % (size_t)pagesize == 0);
    size_t total = stack_size + 2*(size_t)pagesize;
    uint8_t *mapping = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(mapping != MAP_FAILED);
    uint8_t *stack = mapping + pagesize;
    CHECK(mprotect(stack, stack_size, PROT_READ | PROT_WRITE) == 0);
    uint8_t fill = trial % 2 == 0 ? 0xa5 : 0x5a;
    memset(stack, fill, stack_size);
    pthread_attr_t attr;
    CHECK(pthread_attr_init(&attr) == 0);
    CHECK(pthread_attr_setstack(&attr, stack, stack_size) == 0);
    operation = op; result = 0; outstanding = peak = allocations = 0;
#if TRACK_HEAP
    used = 0;
#endif
    atomic_store(&finished, 0); atomic_store(&resume_worker, 0);
    pthread_t thread;
    CHECK(pthread_create(&thread, &attr, worker, NULL) == 0);
    while (!atomic_load(&finished)) sched_yield();
    /* Scan before thread teardown can discard pages. Targets have downward stacks. */
    size_t first = 0;
    while (first < stack_size && stack[first] == fill) ++first;
    size_t touched = stack_size - first;
    atomic_store(&resume_worker, 1);
    CHECK(pthread_join(thread, NULL) == 0);
    CHECK(pthread_attr_destroy(&attr) == 0);
    CHECK(munmap(mapping, total) == 0 && result == 0 && touched < stack_size);
    printf("ROW %d %d %zu %zu %zu %zu %lld\n", trial, op, touched, peak, outstanding, allocations, elapsed_ns);
}
static void *symbol(void *lib, const char *name) {
    void *p = dlsym(lib, name);
    if (!p) { fprintf(stderr, "missing symbol %s\n", name); exit(2); }
    return p;
}
int main(int argc, char **argv) {
    CHECK(argc == 7);
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 2; }
    void (*init)(void) = symbol(lib, "OQS_init");
    void *(*create)(const char *) = symbol(lib, "OQS_SIG_new");
    void (*destroy)(void *) = symbol(lib, "OQS_SIG_free");
    keypair_fn = symbol(lib, "OQS_SIG_keypair"); sign_fn = symbol(lib, "OQS_SIG_sign");
    verify_fn = symbol(lib, "OQS_SIG_verify");
    init(); algorithm = create(argv[2]); CHECK(algorithm);
    size_t pk_len = strtoul(argv[3], NULL, 10), sk_len = strtoul(argv[4], NULL, 10);
    size_t capacity = strtoul(argv[5], NULL, 10);
    pk = calloc(1, pk_len); sk = calloc(1, sk_len); signature = calloc(1, capacity);
    CHECK(pk && sk && signature);
    int trials = atoi(argv[6]);
    for (int i = 0; i < trials; ++i) {
        message[0] = (uint8_t)i;
        sample(0, i); sample(1, i); sample(2, i);
        signature_len = 0; sample(3, i); CHECK(signature_len == capacity);
        sample(4, i);
        message[31] ^= 1;
        CHECK(verify_fn(algorithm, message, sizeof(message), signature, signature_len, pk) != 0);
        message[31] ^= 1;
    }
    destroy(algorithm); free(signature); free(sk); free(pk);
    return 0;
}
'''

TRIALS = 7
OPERATIONS = ('empty', 'calibration', 'keygen', 'sign', 'verify')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def algorithms():
    enabled = list(oqs.get_enabled_sig_mechanisms())
    normalized = {re.sub('[^a-z0-9]', '', name.lower()): name for name in enabled}
    groups = [('falconpadded512',), ('mldsa44',),
              ('slhdsapuresha2128s', 'slhdsasha2128s', 'slhdsasha2128spure')]
    selected = []
    for group in groups:
        matches = [normalized[name] for name in group if name in normalized]
        require(len(matches) == 1, f'Expected one enabled mechanism for {group}, got {matches}; enabled={enabled}')
        selected.append(matches[0])
    return selected


def library_path():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and re.fullmatch(r'liboqs\.so(?:\.[\w.-]+)?', Path(fields[5]).name):
            paths.add(Path(fields[5]).resolve())
    require(len(paths) == 1, f'Expected the liboqs mapped by the Python binding, saw {paths}')
    return paths.pop()


def collect(executable, library, name, sizes, heap):
    command = [str(executable), str(library), name, *map(str, sizes), str(TRIALS)]
    output = subprocess.check_output(command, text=True, timeout=180)
    rows = {op: [] for op in OPERATIONS}
    for line in output.splitlines():
        if not line.startswith('ROW '):
            continue
        trial, index, stack, peak, retained, calls, ns = map(int, line.split()[1:])
        require(0 <= index < len(OPERATIONS), 'Unknown operation')
        op = OPERATIONS[index]
        require(trial == len(rows[op]), 'Missing or duplicate sample')
        if heap:
            rows[op].append({'peak_requested_B': peak, 'live_at_return_B': retained, 'alloc_calls': calls})
        else:
            rows[op].append({'stack_touched_B': stack, 'thread_cpu_ns': ns})
    require(all(len(samples) == TRIALS for samples in rows.values()), 'Incomplete panel')
    for empty, control in zip(rows['empty'], rows['calibration']):
        if heap:
            require(empty['peak_requested_B'] == 0 and control == {
                'peak_requested_B': 12288, 'live_at_return_B': 0, 'alloc_calls': 2}, 'Heap calibration failed')
        else:
            require(control['stack_touched_B'] >= 8192 and control['stack_touched_B'] > empty['stack_touched_B'],
                    'Stack calibration failed')
    return rows


def main():
    require(platform.machine().lower() in {'x86_64', 'amd64', 'aarch64', 'arm64', 'riscv64'}, 'Unsupported stack ABI')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    selected = algorithms()
    library = library_path()
    compiler = os.environ.get('CC', 'cc')
    flags = ['-O2', '-std=gnu11', '-fno-builtin', '-pthread', '-Wl,--export-dynamic']
    report = {'arch': platform.machine(), 'logical_cpu': core, 'libc': platform.libc_ver(),
              'cpu_model': next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name') and ':' in line), platform.machine()),
              'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
              'flags': flags, 'liboqs': str(library), 'liboqs_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
              'trials': TRIALS, 'panels': {}}
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        source = work / 'probe.c'
        source.write_text(NATIVE)
        binaries = []
        for track in (0, 1):
            binary = work / f'probe{track}'
            subprocess.run([compiler, *flags, f'-DTRACK_HEAP={track}', str(source), '-ldl', '-o', str(binary)], check=True)
            binaries.append(binary)
        for name in selected:
            with oqs.Signature(name) as mechanism:
                sizes = [int(mechanism.details[k]) for k in ('length_public_key', 'length_secret_key', 'length_signature')]
            require(all(0 < size < 2**24 for size in sizes), 'Unexpected OQS buffer metadata')
            plain = collect(binaries[0], library, name, sizes, False)
            heap = collect(binaries[1], library, name, sizes, True)
            summary = {}
            for op in OPERATIONS[2:]:
                times = [row['thread_cpu_ns'] for row in plain[op]]
                summary[op] = {'median_thread_cpu_ns': statistics.median(times), 'max_thread_cpu_ns': max(times),
                               'max_stack_touched_B': max(row['stack_touched_B'] for row in plain[op]),
                               'max_interposed_heap_B': max(row['peak_requested_B'] for row in heap[op])}
            report['panels'][name] = {'caller_buffers_B': dict(zip(('pk', 'sk', 'signature_capacity'), sizes)),
                                      'message_B': 32, 'summary': summary, 'plain_samples': plain, 'heap_samples': heap}
    report['scope'] = ('Fresh pthread per operation. Stack watermark includes thread startup and timing calls and detects touched bytes only. '
                       'The heap build counts visible worker-thread glibc allocation requests during the call, excluding prior allocations, '
                       'allocator overhead, internal arenas and direct mappings. The two maxima come from separate builds and samples. '
                       'CPU timing uses the plain build. Keys use the library RNG. This is host evidence; device peak RAM, leakage and FN-DSA conformance remain open.')
    report['status'] = 'PASS'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
