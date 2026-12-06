"""Replay a disposable liboqs signature with separate Linux stack and heap probes.

Run with python3 on the glibc RunPod. Each new fixture uses fresh OS randomness.
Wallet buffers are caller-owned. The stack result includes the context trampoline.
The allocator result covers successful calls visible to the executable's malloc,
calloc, realloc and free hooks on the signing thread. Direct mappings, private
allocators, aligned-only entry points, TLS and retained library state are outside
that count. Neither reading measures total device RAM or side-channel leakage.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


SOURCE = r'''
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef CONTROL_DSO
/* A separate ELF object exercises allocation across a dynamic-link boundary. */
void allocator_control(void) {
    void *first = malloc(137);
    void *second = calloc(3, 71);
    if (!first || !second) abort();
    first = realloc(first, 293);
    if (!first) abort();
    free(second);
    free(first);
}
#else
#include <oqs/oqs.h>
#include <sys/mman.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

static void require(int ok, const char *message) {
    if (!ok) { fprintf(stderr, "%s\n", message); exit(1); }
}

#ifdef HEAP_PROBE
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);
extern void allocator_control(void);
struct allocation { uintptr_t address; size_t size; };
static _Thread_local int tracing;
static _Thread_local struct allocation allocations[4096];
static _Thread_local size_t used, live, peak, events, untracked_releases;

static void remember(void *ptr, size_t size) {
    if (!ptr) return;
    if (used == sizeof allocations / sizeof *allocations || size > SIZE_MAX - live) _exit(91);
    allocations[used++] = (struct allocation){(uintptr_t)ptr, size};
    live += size;
    if (live > peak) peak = live;
    ++events;
}
static void forget(uintptr_t address) {
    if (!address) return;
    for (size_t i = 0; i < used; ++i) {
        if (allocations[i].address == address) {
            live -= allocations[i].size;
            allocations[i] = allocations[--used];
            return;
        }
    }
    ++untracked_releases;
}
void *malloc(size_t size) {
    void *ptr = __libc_malloc(size);
    if (tracing) remember(ptr, size);
    return ptr;
}
void *calloc(size_t count, size_t size) {
    void *ptr = __libc_calloc(count, size);
    if (tracing && ptr) remember(ptr, count * size);
    return ptr;
}
void *realloc(void *ptr, size_t size) {
    uintptr_t old = (uintptr_t)ptr;
    void *result = __libc_realloc(ptr, size);
    /* On glibc, realloc(nonnull, 0) releases the old allocation. */
    if (tracing && (result || size == 0)) {
        forget(old);
        remember(result, size);
    }
    return result;
}
void free(void *ptr) {
    if (tracing) forget((uintptr_t)ptr);
    __libc_free(ptr);
}
static void begin_trace(void) {
    used = live = peak = events = untracked_releases = 0;
    tracing = 1;
}
#endif

/* Independent halves supply keygen and signing. The signing half is rewound
   solely to replay the same payment under the same disposable key. */
enum { HALF = 1024 * 1024 };
static uint8_t tape[2 * HALF];
static size_t cursor, limit;
static void fixture_random(uint8_t *out, size_t length) {
    if (length > limit - cursor) _exit(92);
    memcpy(out, tape + cursor, length);
    cursor += length;
}
static OQS_SIG *method;
static uint8_t *sk, *sig;
static uint8_t payment[32];
static size_t sig_len;
static OQS_STATUS signed_ok;
static void rewind_sign(void) {
    cursor = HALF;
    limit = sizeof tape;
    sig_len = 0;
    memset(sig, 0, method->length_signature);
}
static void sign_payment(void) {
    signed_ok = OQS_SIG_sign(method, sig, &sig_len, payment, sizeof payment, sk);
}
static void require_replay(const uint8_t *reference, size_t length, size_t rng_end) {
    require(signed_ok == OQS_SUCCESS && sig_len == length, "signature length changed");
    require(memcmp(sig, reference, length) == 0 && cursor == rng_end, "signature replay differs");
}

#ifndef HEAP_PROBE
static ucontext_t caller, worker;
__attribute__((noinline)) static void stack_control(void) {
    volatile uint8_t frame[8192];
    frame[0] = 17;
    frame[sizeof frame - 1] = 19;
}
static size_t stack_written(void (*operation)(void), unsigned char fill) {
    const size_t capacity = 2 * 1024 * 1024;
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0 && capacity % (size_t)page == 0, "page size");
    size_t mapped = capacity + 2 * (size_t)page;
    uint8_t *base = mmap(NULL, mapped, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    require(base != MAP_FAILED, "stack mapping");
    uint8_t *body = base + page;
    require(mprotect(body, capacity, PROT_READ | PROT_WRITE) == 0, "stack protection");
    memset(body, fill, capacity);
    require(getcontext(&worker) == 0, "getcontext");
    worker.uc_stack.ss_sp = body;
    worker.uc_stack.ss_size = capacity;
    worker.uc_stack.ss_flags = 0;
    worker.uc_link = &caller;
    makecontext(&worker, operation, 0);
    require(swapcontext(&caller, &worker) == 0, "swapcontext");
    size_t first = 0;
    while (first < capacity && body[first] == fill) ++first;
    require(munmap(base, mapped) == 0, "stack unmap");
    return capacity - first;
}
#endif

static uint64_t thread_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}
static void hex_bytes(const uint8_t *ptr, size_t len) {
    for (size_t i = 0; i < len; ++i) printf("%02x", ptr[i]);
}
int main(int argc, char **argv) {
    require(argc == 2 && fread(tape, 1, sizeof tape, stdin) == sizeof tape, "fixture input");
    require(fread(payment, 1, sizeof payment, stdin) == sizeof payment, "payment input");
    OQS_init();
    method = OQS_SIG_new(argv[1]);
    require(method != NULL, "algorithm unavailable");
    uint8_t *pk = malloc(method->length_public_key);
    sk = malloc(method->length_secret_key);
    sig = malloc(method->length_signature);
    uint8_t *reference = malloc(method->length_signature);
    require(pk && sk && sig && reference, "wallet buffers");
    OQS_randombytes_custom_algorithm(fixture_random);
    limit = HALF;
    require(OQS_SIG_keypair(method, pk, sk) == OQS_SUCCESS, "key generation");
    rewind_sign();
    sign_payment();
    require(signed_ok == OQS_SUCCESS && sig_len && sig_len <= method->length_signature, "reference signing");
    size_t length = sig_len, rng_end = cursor;
    memcpy(reference, sig, length);
    require(OQS_SIG_verify(method, payment, sizeof payment, sig, length, pk) == OQS_SUCCESS, "verify payment");
    payment[0] ^= 1;
    require(OQS_SIG_verify(method, payment, sizeof payment, sig, length, pk) != OQS_SUCCESS, "changed payment accepted");
    payment[0] ^= 1;
#ifdef HEAP_PROBE
    begin_trace();
    allocator_control();
    tracing = 0;
    require(peak == 506 && !live && !used && events == 3 && !untracked_releases, "cross-DSO heap calibration");
    rewind_sign();
    begin_trace();
    sign_payment();
    tracing = 0;
    require_replay(reference, length, rng_end);
    printf("{\"heap_peak_requested_B\":%zu,\"heap_live_at_return_B\":%zu,\"allocation_events\":%zu,\"untracked_releases\":%zu,", peak, live, events, untracked_releases);
#else
    size_t control = stack_written(stack_control, 0x59);
    require(control >= 8192, "stack control missed known frame");
    size_t spans[2];
    for (int i = 0; i < 2; ++i) {
        rewind_sign();
        spans[i] = stack_written(sign_payment, i ? 0xa6 : 0x59);
        require_replay(reference, length, rng_end);
    }
    /* Time a separate ordinary-stack replay, outside watermark scanning. */
    rewind_sign();
    uint64_t start = thread_ns();
    sign_payment();
    uint64_t elapsed = thread_ns() - start;
    require_replay(reference, length, rng_end);
    printf("{\"stack_written_B\":[%zu,%zu],\"stack_control_written_B\":%zu,\"ordinary_sign_thread_ns\":%llu,", spans[0], spans[1], control, (unsigned long long)elapsed);
#endif
    printf("\"rng_sign_B\":%zu,\"pk_hex\":\"", rng_end - HALF);
    hex_bytes(pk, method->length_public_key);
    printf("\",\"sig_hex\":\"");
    hex_bytes(reference, length);
    puts("\"}");
    OQS_MEM_cleanse(sk, method->length_secret_key);
    OQS_MEM_cleanse(tape, sizeof tape);
    free(reference); free(sig); free(sk); free(pk);
    OQS_SIG_free(method);
    OQS_destroy();
    return 0;
}
#endif
'''

METHODS = ('ML-DSA-44', 'Falcon-padded-512', 'SLH_DSA_PURE_SHA2_128S', 'SQIsign-p324-3')


def loaded_oqs():
    import oqs
    missing = set(METHODS) - set(oqs.get_enabled_sig_mechanisms())
    if missing:
        raise RuntimeError(f'Missing enabled algorithms: {sorted(missing)}')
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.is_absolute() and (path.name == 'liboqs.so' or path.name.startswith('liboqs.so.')):
                paths.add(path.resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'Expected one loaded liboqs, found {paths}')
    return paths.pop()


def compile_probes(directory, library):
    source = directory / 'probe.c'
    source.write_text(SOURCE)
    common = ['cc', '-std=c11', '-O2', '-Wall', '-fno-builtin']
    control = directory / 'libheapcontrol.so'
    subprocess.run([*common, '-DCONTROL_DSO', '-shared', '-fPIC', str(source), '-o', str(control)], check=True)
    include = [f'-I{prefix / "include"}' for prefix in library.parents if (prefix / 'include/oqs/oqs.h').is_file()]
    executables = []
    for name in ('stack', 'heap'):
        exe = directory / name
        mode = ['-DHEAP_PROBE', '-Wl,--export-dynamic'] if name == 'heap' else []
        deps = [str(control)] if name == 'heap' else []
        subprocess.run(
            [*common, *include, *mode, str(source), str(library), *deps,
             '-pthread', f'-Wl,-rpath,{library.parent}', '-o', str(exe)],
            check=True,
        )
        executables.append(exe)
    return executables


def main():
    library = loaded_oqs()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = []
    with tempfile.TemporaryDirectory(prefix='sitoshi-signer-') as tmp:
        stack, heap = compile_probes(Path(tmp), library)
        for method in METHODS:
            for fixture in range(2):
                payment = hashlib.sha256(f'Sitoshi/footprint/{method}/{fixture}'.encode()).digest()
                inputs = os.urandom(2 * 1024 * 1024) + payment
                results = [json.loads(subprocess.run([str(exe), method], input=inputs, stdout=subprocess.PIPE, check=True, timeout=45).stdout) for exe in (stack, heap)]
                a, b = results
                for field in ('pk_hex', 'sig_hex', 'rng_sign_B'):
                    if a[field] != b[field]:
                        raise RuntimeError(f'{method} fixture {fixture}: build mismatch in {field}')
                public_key = bytes.fromhex(a.pop('pk_hex'))
                signature = bytes.fromhex(a.pop('sig_hex'))
                del b['pk_hex'], b['sig_hex']
                row = dict(method=method, fixture=fixture, pk_B=len(public_key), sig_B=len(signature), public_replay_sha256=hashlib.sha256(public_key + signature).hexdigest())
                row.update(a)
                row.update(b)
                rows.append(row)
                print(json.dumps(row), flush=True)
    print(json.dumps(dict(status='PASS', fixtures=len(rows), linux_cpu=cpu, liboqs=str(library), liboqs_sha256=hashlib.sha256(library.read_bytes()).hexdigest())))


if __name__ == '__main__':
    main()
