"""Run a restored SLH-DSA payment in a bounded Linux/glibc workspace.

The mapping contains the pthread stack, a first-fit heap with in-band headers,
and the serialized wallet buffers. Guards surround the mapping. Each trial is
an isolated process. Exit 75 is reserved for exhaustion of the test arena.
Other signals or errors invalidate the run. Provider startup, host I/O, runtime
bookkeeping, hidden allocator paths, and firmware are outside the measurement.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import oqs


NATIVE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <pthread.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <unistd.h>
#include <sys/mman.h>

extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
extern OQS_STATUS DIRECT_SIGN(uint8_t *, size_t *, const uint8_t *, size_t, const uint8_t *);
extern OQS_STATUS DIRECT_VERIFY(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);

enum { STACK = 24576, SK = 64, PK = 32, MSG = 32, SIG = 7856 };
typedef struct { uint32_t span, offset, requested; } Header;
static _Thread_local uint8_t *arena;
static _Thread_local size_t capacity;
static _Thread_local unsigned requests;

/* A zero offset marks a free span. Every header starts on a four-byte boundary. */
static Header *at(size_t i) { return (Header *)(arena + i); }
static void start_heap(uint8_t *base, size_t n) {
    arena = base;
    capacity = n;
    requests = 0;
    *at(0) = (Header){.span = (uint32_t)n};
}
static void exhausted(void) { _exit(75); }
static void *take(size_t n, size_t alignment) {
    if (!n) n = 1;
    if (!alignment || (alignment & (alignment - 1))) _exit(90);
    if (alignment > capacity || n > capacity) exhausted();
    for (size_t i = 0; i < capacity;) {
        Header *h = at(i);
        if (!h->offset) {
            while (i + h->span < capacity && !at(i + h->span)->offset)
                h->span += at(i + h->span)->span;
            uintptr_t base = (uintptr_t)h;
            uintptr_t user = (base + sizeof(*h) + alignment - 1) & ~(uintptr_t)(alignment - 1);
            size_t offset = user - base;
            size_t used = (offset + n + 3) & ~(size_t)3;
            if (used <= h->span) {
                size_t tail = h->span - used;
                if (tail >= sizeof(Header)) {
                    *at(i + used) = (Header){.span = (uint32_t)tail};
                    h->span = (uint32_t)used;
                }
                h->offset = (uint32_t)offset;
                h->requested = (uint32_t)n;
                ++requests;
                return (void *)user;
            }
        }
        i += h->span;
    }
    exhausted();
    return NULL;
}
static Header *owner(void *p) {
    for (size_t i = 0; i < capacity; i += at(i)->span) {
        Header *h = at(i);
        if (h->offset && (uint8_t *)h + h->offset == p) return h;
    }
    /* A foreign or stale pointer inside a trial invalidates the measurement. */
    _exit(91);
}
void *malloc(size_t n) { return arena ? take(n, _Alignof(max_align_t)) : __libc_malloc(n); }
void free(void *p) {
    if (!p) return;
    if (arena) owner(p)->offset = 0;
    else __libc_free(p);
}
void *calloc(size_t count, size_t size) {
    if (!arena) return __libc_calloc(count, size);
    if (size && count > SIZE_MAX / size) exhausted();
    size_t n = count * size;
    void *p = malloc(n);
    memset(p, 0, n);
    return p;
}
void *realloc(void *p, size_t n) {
    if (!arena) return __libc_realloc(p, n);
    if (!p) return malloc(n);
    if (!n) { free(p); return NULL; }
    Header *h = owner(p);
    if (n <= h->span - h->offset) { h->requested = (uint32_t)n; return p; }
    void *q = malloc(n);
    memcpy(q, p, h->requested);
    free(p);
    return q;
}
void *memalign(size_t a, size_t n) { return arena ? take(n, a) : __libc_memalign(a, n); }
void *aligned_alloc(size_t a, size_t n) { return memalign(a, n); }
int posix_memalign(void **out, size_t a, size_t n) {
    if (a < sizeof(void *) || (a & (a - 1))) return EINVAL;
    void *p = memalign(a, n);
    if (!p) return ENOMEM;
    *out = p;
    return 0;
}

typedef struct {
    const char *algorithm;
    uint8_t *base, *sk, *pk, *message, *signature;
    size_t heap_bytes;
    int direct, control;
    unsigned observed_requests;
} Trial;

static void *payment(void *arg) {
    Trial *t = arg;
    volatile uint8_t stack_probe = 0;
    uintptr_t sp = (uintptr_t)&stack_probe, low = (uintptr_t)t->base;
    if (sp < low || sp >= low + STACK) _exit(92);
    start_heap(t->base + STACK, t->heap_bytes);
    if (t->control) {
        void *a = calloc(2, 13), *b = NULL;
        if (((uint8_t *)a)[25] || posix_memalign(&b, 32, 31) || ((uintptr_t)b & 31)) _exit(93);
        memset(a, 0x73, 26);
        void *c = realloc(a, 48);
        if (((uint8_t *)c)[25] != 0x73) _exit(93);
        free(b);
        free(c);
        /* This succeeds only after adjacent free spans are reclaimed. */
        void *all = malloc(t->heap_bytes - 32);
        free(all);
        if (t->control == 2) (void)malloc(t->heap_bytes + 1);
    } else {
        size_t length = 0;
        OQS_SIG *alg = NULL;
        if (!t->direct) {
            alg = OQS_SIG_new(t->algorithm);
            if (!alg || alg->length_signature != SIG || alg->length_public_key != PK || alg->length_secret_key != SK) _exit(94);
        }
        OQS_STATUS signed_ok = t->direct ? DIRECT_SIGN(t->signature, &length, t->message, MSG, t->sk)
                                         : OQS_SIG_sign(alg, t->signature, &length, t->message, MSG, t->sk);
        if (signed_ok != OQS_SUCCESS || length != SIG) _exit(95);
        OQS_STATUS checked = t->direct ? DIRECT_VERIFY(t->message, MSG, t->signature, length, t->pk)
                                       : OQS_SIG_verify(alg, t->message, MSG, t->signature, length, t->pk);
        if (checked != OQS_SUCCESS) _exit(96);
        if (alg) OQS_SIG_free(alg);
    }
    for (size_t i = 0; i < capacity; i += at(i)->span) if (at(i)->offset) _exit(97);
    t->observed_requests = requests;
    arena = NULL;
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    size_t budget = strtoul(argv[2], NULL, 10), page = (size_t)sysconf(_SC_PAGESIZE);
    int embedded = atoi(argv[3]);
    if ((budget != 32768 && budget != 65536) || budget % page || STACK % page) return 3;
    uint8_t *map = mmap(NULL, budget + 2 * page, PROT_NONE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    if (map == MAP_FAILED || mprotect(map + page, budget, PROT_READ | PROT_WRITE)) return 4;
    Trial t = {.algorithm = argv[1], .base = map + page, .direct = atoi(argv[4]), .control = atoi(argv[5])};
    t.heap_bytes = budget - STACK - SK - MSG - SIG - (embedded ? 0 : PK);
    t.sk = t.base + STACK + t.heap_bytes;
    t.pk = embedded ? t.sk + SK - PK : t.sk + SK;
    t.message = t.sk + SK + (embedded ? 0 : PK);
    t.signature = t.message + MSG;
    if (t.signature + SIG != t.base + budget) return 5;
    if (!t.control && (fread(t.sk, 1, SK, stdin) != SK || (!embedded && fread(t.pk, 1, PK, stdin) != PK)
                       || fread(t.message, 1, MSG, stdin) != MSG)) return 6;
    OQS_init();
    pthread_attr_t attr;
    pthread_t thread;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr, 0)
        || pthread_attr_setstack(&attr, t.base, STACK) || pthread_create(&thread, &attr, payment, &t)
        || pthread_join(thread, NULL)) return 7;
    pthread_attr_destroy(&attr);
    if (!t.control && fwrite(t.signature, 1, SIG, stdout) != SIG) return 8;
    if (fflush(stdout)) return 9;
    fprintf(stderr, "requests=%u\n", t.observed_requests);
    return 0;
}
'''


def normalized(name):
    return re.sub('[^a-z0-9]', '', name.lower())


def require(condition, why):
    if not condition:
        raise RuntimeError(why)


def library_path():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    require(len(paths) == 1, f'expected one loaded liboqs image, found {paths}')
    return paths.pop()


def build(directory, library, algorithm):
    listing = subprocess.check_output(['nm', '-D', '--defined-only', str(library)], text=True)
    symbols = [line.split()[-1].split('@')[0] for line in listing.splitlines() if line.split()]
    stems = {normalized(algorithm), 'slhdsapuresha2128s', 'slhdsasha2128s'}
    definitions = []
    for operation in ('sign', 'verify'):
        matches = {s for s in symbols if normalized(s) in {'oqssig' + stem + operation for stem in stems}}
        require(len(matches) == 1, f'expected one exported pure SHA2-128s {operation} function, found {matches}')
        definitions.append(f'-DDIRECT_{operation.upper()}={matches.pop()}')
    source = directory / 'worker.c'
    worker = directory / 'worker'
    source.write_text(NATIVE)
    subprocess.run(['cc', '-std=c11', '-O2', '-fno-builtin', '-Wl,--export-dynamic', *definitions,
                    '-I' + str(library.parent.parent / 'include'), str(source), str(library), '-pthread',
                    '-Wl,-rpath,' + str(library.parent), '-o', str(worker)], check=True)
    return worker, definitions


def main():
    candidates = [n for n in oqs.get_enabled_sig_mechanisms()
                  if normalized(n) in {'slhdsapuresha2128s', 'slhdsasha2128s'}]
    require(len(candidates) == 1, f'ambiguous or absent pure SLH-DSA-SHA2-128s: {candidates}')
    name = candidates[0]
    library = library_path()
    env = os.environ.copy()
    env['LD_LIBRARY_PATH'] = str(library.parent) + ((':' + env['LD_LIBRARY_PATH']) if env.get('LD_LIBRARY_PATH') else '')
    rows = []
    with tempfile.TemporaryDirectory() as scratch:
        worker, symbols = build(Path(scratch), library, name)

        def trial(budget, embedded, direct, data=b'', control=0):
            return subprocess.run([str(worker), name, str(budget), str(int(embedded)), str(int(direct)), str(control)],
                                  input=data, capture_output=True, env=env, timeout=45)

        for control, expected in ((1, 0), (2, 75)):
            result = trial(32768, True, True, control=control)
            require(result.returncode == expected, f'allocator control {control}: {result.returncode}')
        for key_index in range(2):
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                sk = signer.export_secret_key()
            require(len(sk) == 64 and len(pk) == 32 and sk[32:] == pk, 'restored public-key layout mismatch')
            message = hashlib.sha256(b'Sitoshi/guarded-payment/v1' + bytes([key_index]) + pk).digest()
            changed = bytes([message[0] ^ 1]) + message[1:]
            with oqs.Signature(name) as verifier:
                for embedded in (False, True):
                    for direct in (False, True):
                        for budget in (65536, 32768):
                            data = sk + (b'' if embedded else pk) + message
                            result = trial(budget, embedded, direct, data)
                            passed = result.returncode == 0
                            require(passed or (budget == 32768 and result.returncode == 75),
                                    f'worker exit {result.returncode}, budget {budget}, embedded {embedded}, direct {direct}: {result.stderr[-300:]!r}')
                            count = None
                            if passed:
                                signature = result.stdout
                                require(len(signature) == 7856 and verifier.verify(message, signature, pk), 'independent verification failed')
                                require(not verifier.verify(changed, signature, pk), 'changed payment accepted')
                                found = re.search(rb'^requests=(\d+)$', result.stderr, re.M)
                                require(found is not None, 'allocator receipt missing')
                                count = int(found.group(1))
                                require(direct or count > 0, 'generic liboqs allocation control missed')
                            rows.append({'key': key_index, 'budget_B': budget, 'stack_B': 24576,
                                         'public_key': 'embedded' if embedded else 'separate',
                                         'dispatch': 'direct' if direct else 'generic',
                                         'arena_B_including_headers': budget - 24576 - 7952 - (0 if embedded else 32),
                                         'observed_requests_on_success': count,
                                         'result': 'SIGNED_AND_CHECKED' if passed else 'TEST_ARENA_EXHAUSTED'})
    fits = sorted({(r['public_key'], r['dispatch']) for r in rows if r['budget_B'] == 32768
                   and all(s['result'] == 'SIGNED_AND_CHECKED' for s in rows if s['budget_B'] == 32768
                           and (s['public_key'], s['dispatch']) == (r['public_key'], r['dispatch']))})
    print(json.dumps({'algorithm': name, 'liboqs_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
                      'direct_symbols': symbols, 'rows': rows, 'layouts_fitting_both_keys_32KiB': fits,
                      'scope': 'Host payment workspace after OQS_init. Arena headers count. Pre-existing provider state, invisible or other-thread allocations, harness bookkeeping, transport and firmware are outside the cap. Exhaustion applies to this allocator and layout.'}, sort_keys=True))


if __name__ == '__main__':
    main()
