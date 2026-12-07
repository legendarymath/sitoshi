"""Measure requested heap bytes on the calling thread of three native liboqs wallet operations.

Linux/glibc diagnostic. Public, deterministic entropy is for reproducible fixtures only.
Run with python3 implementation/crypto/pq_wallet_phase_heap_receipt.py.
"""
import hashlib
import json
import os
import platform
import shlex
import shutil
import subprocess
import tempfile
from pathlib import Path


PROBE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>

extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);
extern void *__libc_memalign(size_t, size_t);

/* Only the measuring thread enables collection. Storage is preallocated and the
   observer never allocates while updating its records. A slot holds a pointer
   acquired during the current phase. Pre-existing allocations have no slot. */
struct slot { uintptr_t address; size_t bytes; };
static struct slot slots[8192];
static _Thread_local int active;
static size_t used, live, peak, requests;
static void *(*real_aligned_alloc)(size_t, size_t);
static int (*real_posix_memalign)(void **, size_t, size_t);

__attribute__((constructor)) static void resolve_aligned_calls(void) {
    real_aligned_alloc = dlsym(RTLD_NEXT, "aligned_alloc");
    real_posix_memalign = dlsym(RTLD_NEXT, "posix_memalign");
    if (!real_aligned_alloc || !real_posix_memalign) _exit(80);
}
void pq_heap_begin(void) {
    if (active) _exit(81);
    used = live = peak = requests = 0;
    active = 1;
}
void pq_heap_end(size_t *result) {
    if (!active) _exit(82);
    active = 0;
    result[0] = peak;
    result[1] = live;
    result[2] = requests;
    result[3] = used;
}
static size_t find_slot(uintptr_t address) {
    for (size_t i = 0; i < used; ++i)
        if (slots[i].address == address) return i;
    return used;
}
static void forget(size_t index) {
    if (index == used) return;
    live -= slots[index].bytes;
    slots[index] = slots[--used];
}
static void record(void *pointer, size_t bytes) {
    if (!active || !pointer) return;
    if (used == sizeof(slots) / sizeof(slots[0]) || SIZE_MAX - live < bytes) _exit(83);
    if (find_slot((uintptr_t)pointer) != used) _exit(84);
    slots[used++] = (struct slot){(uintptr_t)pointer, bytes};
    live += bytes;
    if (live > peak) peak = live;
    ++requests;
}
void *malloc(size_t bytes) {
    void *p = __libc_malloc(bytes);
    record(p, bytes);
    return p;
}
void *calloc(size_t count, size_t width) {
    void *p = __libc_calloc(count, width);
    if (p) record(p, count * width);
    return p;
}
void free(void *p) {
    if (active && p) forget(find_slot((uintptr_t)p));
    __libc_free(p);
}
void *realloc(void *p, size_t bytes) {
    size_t index = active ? find_slot((uintptr_t)p) : 0;
    void *next = __libc_realloc(p, bytes);
    /* glibc releases the old allocation for realloc(p, 0). On ordinary
       failure the old allocation stays live. Count application-visible
       sizes on success, excluding transient copies inside the allocator. */
    if (active && (next || !bytes)) forget(index);
    record(next, bytes);
    return next;
}
void *memalign(size_t alignment, size_t bytes) {
    void *p = __libc_memalign(alignment, bytes);
    record(p, bytes);
    return p;
}
void *aligned_alloc(size_t alignment, size_t bytes) {
    if (!real_aligned_alloc) _exit(85);
    void *p = real_aligned_alloc(alignment, bytes);
    record(p, bytes);
    return p;
}
int posix_memalign(void **out, size_t alignment, size_t bytes) {
    if (!real_posix_memalign) _exit(86);
    int err = real_posix_memalign(out, alignment, bytes);
    if (!err) record(*out, bytes);
    return err;
}
'''

CONTROL = r'''
#define _GNU_SOURCE
#include <malloc.h>
#include <stdlib.h>
/* Invoke the allocator through another shared object, as liboqs does. */
int pq_allocator_control(void) {
    void *a = malloc(97), *b = calloc(3, 19), *c, *d = NULL, *e;
    if (!a || !b) return 0;
    a = realloc(a, 257);
    c = aligned_alloc(64, 64);
    if (!a || !c || posix_memalign(&d, 32, 96)) return 0;
    e = memalign(64, 128);
    if (!e) return 0;
    free(a); free(b); free(c); free(d); free(e);
    return 1;
}
'''

WORKER = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <fenv.h>
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

extern int pq_allocator_control(void);
static unsigned char tape[65536];
static size_t offset;
static void (*begin)(void);
static void (*end)(size_t *);
static void fixture_random(uint8_t *dst, size_t n) {
    if (n > sizeof(tape) - offset) _exit(40);
    memcpy(dst, tape + offset, n);
    offset += n;
}
static void start_phase(void) { if (begin) begin(); }
static void finish_phase(const char *name) {
    if (!end) return;
    size_t r[4];
    end(r);
    fprintf(stderr, "ALLOC %s %zu %zu %zu %zu\n", name, r[0], r[1], r[2], r[3]);
}
int main(int argc, char **argv) {
    if (argc != 3 || fesetround(FE_TONEAREST)) return 41;
    int instrument = strcmp(argv[2], "probe") == 0;
    begin = dlsym(RTLD_DEFAULT, "pq_heap_begin");
    end = dlsym(RTLD_DEFAULT, "pq_heap_end");
    if (!!begin != instrument || !!end != instrument) return 42;
    start_phase();
    if (!pq_allocator_control()) return 43;
    finish_phase("control");
    if (fread(tape, 1, sizeof(tape), stdin) != sizeof(tape)) return 44;
    OQS_init();
    OQS_randombytes_custom_algorithm(fixture_random);
    OQS_SIG *suite = OQS_SIG_new(argv[1]);
    if (!suite) { fprintf(stderr, "Suite unavailable: %s\n", argv[1]); return 45; }
    uint8_t *pk = malloc(suite->length_public_key);
    uint8_t *sk = malloc(suite->length_secret_key);
    uint8_t *signature = malloc(suite->length_signature);
    if (!pk || !sk || !signature) return 46;
    uint8_t message[32];
    for (size_t i = 0; i < sizeof(message); ++i) message[i] = (uint8_t)(0x80 + i);
    size_t signature_len = 0;
    start_phase();
    OQS_STATUS status = OQS_SIG_keypair(suite, pk, sk);
    finish_phase("keygen");
    if (status != OQS_SUCCESS) return 47;
    size_t key_entropy = offset;
    start_phase();
    status = OQS_SIG_sign(suite, signature, &signature_len, message, sizeof(message), sk);
    finish_phase("sign");
    if (status != OQS_SUCCESS || !signature_len || signature_len > suite->length_signature) return 48;
    size_t sign_entropy = offset - key_entropy;
    start_phase();
    status = OQS_SIG_verify(suite, message, sizeof(message), signature, signature_len, pk);
    finish_phase("verify");
    if (status != OQS_SUCCESS) return 49;
    message[0] ^= 1;
    if (OQS_SIG_verify(suite, message, sizeof(message), signature, signature_len, pk) == OQS_SUCCESS) return 50;
    fprintf(stderr, "META %zu %zu %zu %zu %zu %zu %s\n", suite->length_public_key,
        suite->length_secret_key, suite->length_signature, signature_len, key_entropy, sign_entropy, OQS_version());
    if (fwrite(pk, 1, suite->length_public_key, stdout) != suite->length_public_key ||
        fwrite(signature, 1, signature_len, stdout) != signature_len || fflush(stdout)) return 51;
    OQS_MEM_cleanse(sk, suite->length_secret_key);
    free(sk); free(signature); free(pk); OQS_SIG_free(suite); OQS_destroy();
    return 0;
}
'''

SUITES = ('Falcon-padded-512', 'ML-DSA-44', 'SLH_DSA_PURE_SHA2_128S')
PHASES = {'control', 'keygen', 'sign', 'verify'}


def require(condition, detail):
    if not condition:
        raise RuntimeError(str(detail))


def build(directory):
    cc = shlex.split(os.environ.get('CC', 'cc'))
    flags = ['-std=c11', '-O2', '-Wall', '-Wextra', '-fno-builtin']
    pkg = shutil.which('pkg-config')
    found = subprocess.run([pkg, '--cflags', '--libs', 'liboqs'], capture_output=True, text=True) if pkg else None
    oqs_flags = shlex.split(found.stdout) if found and found.returncode == 0 else ['-I/usr/local/include', '-L/usr/local/lib', '-L/usr/local/lib64', '-loqs']
    for name, source in [('probe', PROBE), ('control', CONTROL), ('worker', WORKER)]:
        (directory / (name + '.c')).write_text(source, encoding='ascii')
    for name in ('probe', 'control'):
        subprocess.run(cc + flags + ['-shared', '-fPIC', name + '.c', '-o', 'lib' + name + '.so', '-ldl'], cwd=directory, check=True)
    subprocess.run(cc + flags + ['worker.c', '-o', 'worker', '-L.', '-lcontrol', '-Wl,-rpath,$ORIGIN'] + oqs_flags + ['-pthread', '-ldl', '-lm'], cwd=directory, check=True)


def sample(directory, suite, entropy, instrument):
    env = os.environ.copy()
    if instrument:
        env['LD_PRELOAD'] = ' '.join(filter(None, (str(directory / 'libprobe.so'), env.get('LD_PRELOAD'))))
    process = subprocess.run([str(directory / 'worker'), suite, 'probe' if instrument else 'plain'],
                             env=env, input=entropy, capture_output=True, timeout=60)
    diagnostic = process.stderr.decode(errors='replace')
    require(process.returncode == 0, (suite, instrument, process.returncode, diagnostic[-2000:]))
    meta = None
    phases = {}
    for line in diagnostic.splitlines():
        fields = line.split()
        if fields[:1] == ['META']:
            require(meta is None and len(fields) == 8, line)
            meta = tuple(map(int, fields[1:7])) + (fields[7],)
        elif fields[:1] == ['ALLOC']:
            require(len(fields) == 6 and fields[1] not in phases, line)
            phases[fields[1]] = tuple(map(int, fields[2:]))
    require(meta is not None and len(process.stdout) == meta[0] + meta[3], 'invalid witness output')
    require(set(phases) == (PHASES if instrument else set()), 'missing or unexpected phase')
    if instrument:
        require(phases.pop('control') == (257 + 57 + 64 + 96 + 128, 0, 6, 0), 'allocator control mismatch')
    return process.stdout, meta, phases


def main():
    results = []
    with tempfile.TemporaryDirectory(prefix='pq_wallet_heap_') as temporary:
        directory = Path(temporary).resolve()
        build(directory)
        for suite in SUITES:
            for fixture in range(2):
                domain = f'Sitoshi/public/phase-heap/v1/{suite}/{fixture}'.encode('ascii')
                entropy = hashlib.shake_256(domain).digest(65536)
                baseline, reference_meta, _ = sample(directory, suite, entropy, False)
                observed, meta, phases = sample(directory, suite, entropy, True)
                require(reference_meta == meta and baseline == observed, (suite, fixture, 'fixture changed'))
                pk, sk, capacity, sig, key_rng, sign_rng, version = meta
                keys = ('peak_live_requested_B', 'retained_at_return_B', 'successful_requests', 'live_allocations_at_return')
                results.append({'suite': suite, 'fixture': fixture, 'liboqs': version,
                                'pk_B': pk, 'sk_B': sk, 'signature_buffer_B': capacity, 'signature_B': sig,
                                'caller_pk_sk_signature_buffers_B': pk + sk + capacity,
                                'key_entropy_B': key_rng, 'sign_entropy_B': sign_rng,
                                'pk_and_signature_sha256': hashlib.sha256(observed).hexdigest(),
                                'phases': {phase: dict(zip(keys, values)) for phase, values in phases.items()}})
    print(json.dumps({'status': 'PASS', 'arch': platform.machine(), 'libc': platform.libc_ver(),
                      'worker_source_sha256': hashlib.sha256(WORKER.encode()).hexdigest(),
                      'results': results, 'scope': 'Fresh Linux processes in nearest rounding. Counts successful public malloc, calloc, realloc, memalign, aligned_alloc and posix_memalign requests on the calling thread within each phase. A carried-in allocation resized in the phase counts at its full new size. Zero means no observed request through those entry points. Retained bytes may include caches. Caller buffers are reported separately. Hidden allocator calls, direct mappings, allocator overhead, stacks, device RAM and leakage are unmeasured. The test uses a payment-digest fixture and measures no consensus or timing change.'}, sort_keys=True))


if __name__ == '__main__':
    main()
