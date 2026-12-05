"""Profile liboqs signing on Linux/glibc. Run with python3 hw_wallet_profile.py.

Each observation comes from a new process and a new key. Key generation and
verification run on the main thread. Only the signing thread has a stack cap.
Heap observations cover allocations visible through the instrumented ELF symbols.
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

NATIVE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <dlfcn.h>
#include <errno.h>
#include <malloc.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

/* Forward directly to glibc. The accounting path itself never allocates. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
static _Thread_local int metering;
struct allocation { void *ptr; size_t bytes; };
static struct allocation live[4096];
static size_t count, current, peak, events;
static size_t lookup(void *p) {
    for (size_t i = 0; i < count; ++i) if (live[i].ptr == p) return i;
    return count;
}
static void forget(size_t i) {
    if (i < count) { current -= live[i].bytes; live[i] = live[--count]; }
}
static void *record(void *p) {
    if (metering && p) {
        if (count == sizeof live / sizeof live[0]) _exit(81);
        size_t bytes = malloc_usable_size(p);
        live[count++] = (struct allocation){p, bytes};
        current += bytes;
        if (current > peak) peak = current;
        ++events;
    }
    return p;
}
void *malloc(size_t n) { return record(__libc_malloc(n)); }
void *calloc(size_t n, size_t s) { return record(__libc_calloc(n, s)); }
void free(void *p) {
    if (metering && p) forget(lookup(p));
    __libc_free(p);
}
void *realloc(void *p, size_t n) {
    size_t i = metering && p ? lookup(p) : count;
    void *q = __libc_realloc(p, n);
    if (metering && (q || !n)) forget(i);
    return record(q);
}
void *reallocarray(void *p, size_t n, size_t s) {
    if (n && s > SIZE_MAX / n) { errno = ENOMEM; return NULL; }
    return realloc(p, n * s);
}
void *memalign(size_t a, size_t n) { return record(__libc_memalign(a, n)); }
void *aligned_alloc(size_t a, size_t n) { return record(__libc_memalign(a, n)); }
int posix_memalign(void **out, size_t a, size_t n) {
    if (a < sizeof(void *) || (a & (a-1))) return EINVAL;
    int saved = errno;
    void *p = record(__libc_memalign(a, n));
    errno = saved;
    if (!p) return ENOMEM;
    *out = p;
    return 0;
}

static OQS_SIG *alg;
static uint8_t *pk, *sk, *signature, message[32];
static size_t siglen, stack_size, guard_size;
static uint8_t *stack_base;
static unsigned char emergency_stack[65536];
static atomic_int parked, release_thread;
static int run_sign, sign_status;
static uint64_t elapsed;
static void fault(int signo, siginfo_t *info, void *ignored) {
    (void)ignored;
    uintptr_t a = (uintptr_t)info->si_addr, b = (uintptr_t)stack_base;
    if ((a >= b - guard_size && a < b) ||
        (a >= b + stack_size && a < b + stack_size + guard_size)) _exit(80);
    _exit(128 + signo);
}
static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) _exit(83);
    return (uint64_t)t.tv_sec * 1000000000ULL + t.tv_nsec;
}
static void *worker(void *ignored) {
    (void)ignored;
    stack_t alt = { .ss_sp = emergency_stack, .ss_size = sizeof emergency_stack };
    if (sigaltstack(&alt, NULL)) _exit(84);
    uint64_t start = now();
    metering = 1;
    if (run_sign) sign_status = OQS_SIG_sign(alg, signature, &siglen, message, sizeof message, sk);
    metering = 0;
    elapsed = now() - start;
    /* The controller scans while the thread is alive, before libc can recycle its stack. */
    atomic_store_explicit(&parked, 1, memory_order_release);
    while (!atomic_load_explicit(&release_thread, memory_order_acquire)) { }
    return NULL;
}
static int meter_control(void) {
    void *(*alloc_fn)(size_t) = dlsym(RTLD_DEFAULT, "malloc");
    void *(*resize_fn)(void *, size_t) = dlsym(RTLD_DEFAULT, "realloc");
    void (*free_fn)(void *) = dlsym(RTLD_DEFAULT, "free");
    if (!alloc_fn || !resize_fn || !free_fn) return 0;
    metering = 1;
    void *p = alloc_fn(73), *q = alloc_fn(151);
    if (!p || !q || current < 224) return 0;
    p = resize_fn(p, 4096);
    if (!p || current < 4247 || peak < current) return 0;
    free_fn(p); free_fn(q);
    metering = 0;
    if (count || current || events != 3) return 0;
    peak = events = 0;
    return 1;
}
int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--info")) {
        Dl_info info;
        void *version = dlsym(RTLD_DEFAULT, "OQS_version");
        if (!version || !dladdr(version, &info) || !info.dli_fname) return 85;
        puts(OQS_version()); puts(info.dli_fname); return 0;
    }
    if (argc != 4) return 2;
    OQS_init();
    if (!OQS_SIG_alg_is_enabled(argv[1])) return 77;
    alg = OQS_SIG_new(argv[1]);
    if (!alg || !meter_control()) return 3;
    stack_size = (size_t)strtoul(argv[2], NULL, 10) * 1024;
    guard_size = 1024 * 1024;
    run_sign = !strcmp(argv[3], "sign");
    if (!run_sign && strcmp(argv[3], "empty")) return 4;
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0 || stack_size % (size_t)page || guard_size % (size_t)page) return 5;
    pk = malloc(alg->length_public_key); sk = malloc(alg->length_secret_key);
    signature = malloc(alg->length_signature);
    if (!pk || !sk || !signature || OQS_SIG_keypair(alg, pk, sk) != OQS_SUCCESS) return 6;
    for (size_t i = 0; i < sizeof message; ++i) message[i] = (uint8_t)(31-i);
    uint8_t *map = mmap(NULL, guard_size * 2 + stack_size, PROT_NONE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED) return 7;
    stack_base = map + guard_size;
    if (mprotect(stack_base, stack_size, PROT_READ | PROT_WRITE)) return 8;
    memset(stack_base, 0xa5, stack_size);
    struct sigaction sa = {0}; sa.sa_sigaction = fault; sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGSEGV, &sa, NULL) || sigaction(SIGBUS, &sa, NULL)) return 9;
    pthread_attr_t attr; pthread_t thread;
    if (pthread_attr_init(&attr) || pthread_attr_setstack(&attr, stack_base, stack_size)) return 10;
    int err = pthread_create(&thread, &attr, worker, NULL);
    if (err) { fprintf(stderr, "pthread_create: %s\n", strerror(err)); return 11; }
    while (!atomic_load_explicit(&parked, memory_order_acquire)) sched_yield();
    size_t first = 0;
    while (first < stack_size && stack_base[first] == 0xa5) ++first;
    size_t touched = stack_size - first;
    atomic_store_explicit(&release_thread, 1, memory_order_release);
    if (pthread_join(thread, NULL) || pthread_attr_destroy(&attr)) return 12;
    if (run_sign) {
        if (sign_status != OQS_SUCCESS || siglen != alg->length_signature) return 13;
        if (OQS_SIG_verify(alg, message, sizeof message, signature, siglen, pk) != OQS_SUCCESS) return 14;
        message[0] ^= 1;
        if (OQS_SIG_verify(alg, message, sizeof message, signature, siglen, pk) == OQS_SUCCESS) return 15;
    } else if (events || siglen || !touched) return 16;
    printf("{\"pk_bytes\":%zu,\"sk_bytes\":%zu,\"signature_capacity_bytes\":%zu,"
           "\"signature_bytes\":%zu,\"caller_buffer_bytes\":%zu,\"stack_high_water_bytes\":%zu,"
           "\"heap_peak_usable_bytes\":%zu,\"heap_live_at_return_bytes\":%zu,"
           "\"heap_events\":%zu,\"elapsed_ns\":%llu}\n",
           alg->length_public_key, alg->length_secret_key, alg->length_signature, siglen,
           alg->length_public_key + alg->length_secret_key + alg->length_signature + sizeof message,
           touched, peak, current, events, (unsigned long long)elapsed);
    OQS_MEM_cleanse(sk, alg->length_secret_key); free(sk); free(pk); free(signature);
    OQS_SIG_free(alg); munmap(map, guard_size * 2 + stack_size); OQS_destroy();
    return 0;
}
'''

SCHEMES = {
    'ml-dsa-44': ['ML-DSA-44'],
    'fn-dsa-512': ['Falcon-padded-512'],
    'slh-dsa-128s': ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'],
}
REFERENCE_KIB = 1024
TRIALS = 5


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def build(directory):
    src, binary = directory / 'profile.c', directory / 'profile'
    src.write_text(NATIVE)
    cc = shlex.split(os.environ.get('CC', 'cc'))
    candidates = []
    if shutil.which('pkg-config'):
        result = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if result.returncode == 0:
            candidates.append(shlex.split(result.stdout))
    prefixes = [Path('/usr/local'), Path('/usr'), Path.home() / '_oqs']
    if os.environ.get('OQS_INSTALL_PATH'):
        prefixes.insert(0, Path(os.environ['OQS_INSTALL_PATH']))
    for prefix in prefixes:
        if (prefix / 'include/oqs/oqs.h').is_file():
            for subdir in ['lib', 'lib64']:
                lib = prefix / subdir
                candidates.append([f'-I{prefix}/include', f'-L{lib}', f'-Wl,-rpath,{lib}', '-loqs'])
    candidates.append(['-loqs'])
    errors = []
    for flags in candidates:
        cmd = cc + ['-O2', '-std=gnu11', '-fno-builtin', '-pthread', '-Wl,--export-dynamic', str(src), '-o', str(binary)] + flags + ['-ldl']
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode == 0:
            probe = subprocess.run([str(binary), '--info'], capture_output=True, text=True)
            if probe.returncode == 0:
                version, library = probe.stdout.strip().splitlines()
                return binary, {'liboqs_version': version, 'library': str(Path(library).resolve()), 'library_sha256': sha(library), 'compiler': subprocess.check_output(cc + ['--version'], text=True).splitlines()[0], 'link_flags': flags}
            errors.append(probe.stderr or f'library probe status {probe.returncode}')
        else:
            errors.append(proc.stderr)
    raise RuntimeError('Could not build and load the shared liboqs profiler: ' + '\n'.join(errors))


def sample(binary, name, kib, mode, allow_disabled=False):
    p = subprocess.run([str(binary), name, str(kib), mode], capture_output=True, text=True, timeout=180)
    if p.returncode == 77 and allow_disabled:
        return None
    if p.returncode == 80:
        return {'status': 'stack_guard_hit'}
    if p.returncode:
        raise RuntimeError(f'{name} {kib} KiB {mode}: exit {p.returncode}: {p.stderr}')
    row = json.loads(p.stdout)
    if not 0 < row['stack_high_water_bytes'] <= kib * 1024:
        raise ValueError('Invalid stack watermark')
    if mode == 'sign' and (row['signature_bytes'] == 0 or row['elapsed_ns'] <= 0):
        raise ValueError('Missing signature or clock reading')
    row['status'] = 'verified' if mode == 'sign' else 'empty_control'
    return row


def profile(binary, aliases):
    for name in aliases:
        control = sample(binary, name, REFERENCE_KIB, 'empty', allow_disabled=True)
        if control is not None:
            break
    else:
        raise RuntimeError(f'Required liboqs implementation unavailable: {aliases}')
    result = {'liboqs_algorithm': name, 'settings_by_stack_kib': {}}
    for kib in (REFERENCE_KIB, 32, 64, 128):
        empty = control if kib == REFERENCE_KIB else sample(binary, name, kib, 'empty')
        if empty['status'] != 'empty_control':
            raise RuntimeError(f'Thread harness alone exhausted {kib} KiB')
        rows = [sample(binary, name, kib, 'sign') for _ in range(TRIALS)]
        ok = [r for r in rows if r['status'] == 'verified']
        if kib == REFERENCE_KIB and len(ok) != TRIALS:
            raise RuntimeError(f'{name}: reference stack did not support every signing trial')
        setting = {'empty_thread_stack_high_water_bytes': empty['stack_high_water_bytes'], 'verified': len(ok), 'guard_hits': len(rows) - len(ok), 'samples': rows}
        if ok:
            setting['median_verified_sign_ns'] = statistics.median(r['elapsed_ns'] for r in ok)
            setting['max_observed_heap_usable_bytes'] = max(r['heap_peak_usable_bytes'] for r in ok)
            setting['max_observed_stack_high_water_bytes'] = max(r['stack_high_water_bytes'] for r in ok)
            setting['pk_plus_signature_bytes'] = ok[0]['pk_bytes'] + ok[0]['signature_bytes']
            setting['max_caller_buffers_plus_reserved_stack_plus_observed_heap_bytes'] = max(r['caller_buffer_bytes'] + kib * 1024 + r['heap_peak_usable_bytes'] for r in ok)
        result['settings_by_stack_kib'][str(kib)] = setting
    return result


def main():
    if platform.system() != 'Linux' or not os.confstr('CS_GNU_LIBC_VERSION'):
        raise RuntimeError('This profiler needs Linux, glibc, a C compiler and shared liboqs development files')
    allowed = sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {allowed[0]})
    with tempfile.TemporaryDirectory() as temp:
        binary, metadata = build(Path(temp))
        report = {'schema': 1, 'source_sha256': sha(__file__), **metadata, 'machine': platform.machine(), 'kernel': platform.release(), 'glibc': os.confstr('CS_GNU_LIBC_VERSION'), 'cpu_affinity': sorted(os.sched_getaffinity(0)), 'cpu_description': next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith(('model name', 'Hardware'))), platform.machine()), 'trials_per_setting': TRIALS, 'schemes': {key: profile(binary, names) for key, names in SCHEMES.items()}}
    report['scope'] = ('Fresh signer thread after main-thread key generation. Elapsed wall time includes allocation instrumentation. Guard hits identify faults inside the protected stack guard. The watermark includes thread startup, TLS, instrumentation and signing. Untouched stack slots can escape paint detection. Heap peak counts usable sizes of live allocations observed through the wrapped glibc entry points on the signing thread. Private allocators, direct mmap, realloc internals, other threads and pre-existing provider state are outside that measurement. Caller bytes include the expanded secret, public key, digest and output capacity. Only the stack is physically capped. The reported sum is a partial ledger and cannot qualify total firmware RAM. A SPHINCS+ backend is identified by its actual liboqs name. Falcon results apply to the padded implementation named in the report. Timing is host-specific.')
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
