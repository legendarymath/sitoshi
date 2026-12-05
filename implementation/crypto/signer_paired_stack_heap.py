"""Measure native signing on Linux/glibc. Run with python3 and an installed oqs binding."""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile


NATIVE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

/* Explicitly glibc-specific. These entry points avoid recursive symbol lookup. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);

enum { SLOTS = 256, STACK_BYTES = 2 * 1024 * 1024 };
struct slot { uintptr_t address; size_t bytes; };
struct meter {
    struct slot entries[SLOTS];
    size_t live, peak, calls;
    int overflow;
};
static _Thread_local struct meter *active;

static void record(void *p, size_t n) {
    if (!active || !p) return;
    active->calls++;
    for (size_t i = 0; i < SLOTS; ++i) {
        if (!active->entries[i].address) {
            active->entries[i] = (struct slot){(uintptr_t)p, n};
            active->live += n;
            if (active->live > active->peak) active->peak = active->live;
            return;
        }
    }
    active->overflow = 1;
}
static void forget(uintptr_t address) {
    if (!active || !address) return;
    for (size_t i = 0; i < SLOTS; ++i) {
        if (active->entries[i].address == address) {
            active->live -= active->entries[i].bytes;
            active->entries[i] = (struct slot){0, 0};
            return;
        }
    }
}
void *malloc(size_t n) {
    void *p = __libc_malloc(n); record(p, n); return p;
}
void *calloc(size_t count, size_t n) {
    void *p = __libc_calloc(count, n); if (p) record(p, count * n); return p;
}
void free(void *p) { forget((uintptr_t)p); __libc_free(p); }
void *realloc(void *p, size_t n) {
    uintptr_t old = (uintptr_t)p;
    void *next = __libc_realloc(p, n);
    if (next || n == 0) forget(old);
    record(next, n); return next;
}
void *reallocarray(void *p, size_t count, size_t n) {
    if (n && count > SIZE_MAX / n) { errno = ENOMEM; return NULL; }
    return realloc(p, count * n);
}
void *memalign(size_t a, size_t n) {
    void *p = __libc_memalign(a, n); record(p, n); return p;
}
void *aligned_alloc(size_t a, size_t n) { return memalign(a, n); }
int posix_memalign(void **out, size_t a, size_t n) {
    if (a < sizeof(void *) || (a & (a - 1))) return EINVAL;
    void *p = __libc_memalign(a, n);
    if (!p) return ENOMEM;
    record(p, n); *out = p; return 0;
}

typedef int (*sign_fn)(const void *, unsigned char *, size_t *, const unsigned char *, size_t, const unsigned char *);
struct args {
    sign_fn sign;
    const void *algorithm;
    unsigned char *sig;
    size_t *siglen;
    const unsigned char *message, *secret;
    size_t msglen;
    int mode, track, rc;
    uint64_t ns;
    struct meter heap;
    atomic_int stage;
};
static __attribute__((noinline)) int calibration(void) {
    volatile unsigned char frame[32768];
    for (size_t i = 0; i < sizeof(frame); ++i) frame[i] = (unsigned char)i;
    void *a = malloc(8192), *b = calloc(1, 4096);
    if (!a || !b) { free(a); free(b); return -1; }
    void *larger = realloc(a, 16384);
    if (!larger) { free(a); free(b); return -1; }
    free(b); free(larger);
    return frame[257] == 1 ? 0 : -1;
}
static void *worker(void *data) {
    struct args *a = data;
    struct timespec start, end;
    clock_gettime(CLOCK_MONOTONIC, &start);
    active = a->track ? &a->heap : NULL;
    if (a->mode == 1) a->rc = calibration();
    if (a->mode == 2) a->rc = a->sign(a->algorithm, a->sig, a->siglen, a->message, a->msglen, a->secret);
    active = NULL;
    clock_gettime(CLOCK_MONOTONIC, &end);
    a->ns = (end.tv_sec - start.tv_sec) * INT64_C(1000000000) + end.tv_nsec - start.tv_nsec;
    atomic_store_explicit(&a->stage, 1, memory_order_release);
    while (atomic_load_explicit(&a->stage, memory_order_acquire) != 2) { }
    return NULL;
}
/* Scan while the worker is parked, before pthread exit or stack reclamation. */
int survey_probe(sign_fn sign, const void *alg, unsigned char *sig, size_t *siglen,
                 const unsigned char *msg, size_t msglen, const unsigned char *sk,
                 int mode, int track, unsigned char paint, uint64_t out[6]) {
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0) return -1;
    size_t len = STACK_BYTES + 2 * (size_t)page;
    unsigned char *mapping = mmap(NULL, len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED) return -2;
    unsigned char *stack = mapping + page;
    int rc = mprotect(stack, STACK_BYTES, PROT_READ | PROT_WRITE);
    if (rc) { munmap(mapping, len); return -3; }
    memset(stack, paint, STACK_BYTES);
    struct args a = {.sign=sign, .algorithm=alg, .sig=sig, .siglen=siglen,
                     .message=msg, .msglen=msglen, .secret=sk, .mode=mode, .track=track};
    atomic_init(&a.stage, 0);
    pthread_t thread;
    pthread_attr_t attr;
    rc = pthread_attr_init(&attr);
    if (rc) { munmap(mapping, len); return rc; }
    rc = pthread_attr_setstack(&attr, stack, STACK_BYTES);
    if (!rc) rc = pthread_create(&thread, &attr, worker, &a);
    pthread_attr_destroy(&attr);
    if (rc) { munmap(mapping, len); return rc; }
    while (!atomic_load_explicit(&a.stage, memory_order_acquire)) sched_yield();
    size_t first = 0;
    while (first < STACK_BYTES && stack[first] == paint) ++first;
    out[0] = STACK_BYTES - first; out[1] = a.heap.peak; out[2] = a.heap.calls;
    out[3] = a.heap.live; out[4] = a.ns; out[5] = a.heap.overflow;
    atomic_store_explicit(&a.stage, 2, memory_order_release);
    if (pthread_join(thread, NULL)) abort();
    munmap(mapping, len);
    return a.rc;
}
'''


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def bind(lib, name, result, *arguments):
    fn = getattr(lib, name)
    fn.restype = result
    fn.argtypes = list(arguments)
    return fn


def normalized(name):
    return ''.join(c for c in name.lower() if c.isalnum())


def run_child(meter_path, shard):
    import oqs
    vp, size = ct.c_void_p, ct.c_size_t
    enabled = oqs.get_enabled_sig_mechanisms()
    def select(*aliases):
        matches = [n for n in enabled if normalized(n) in aliases]
        require(len(matches) == 1, ('provider selection', aliases, matches, enabled))
        return matches[0]
    falcon = select('falcon512')
    padded = select('falconpadded512')
    ml = select('mldsa44')
    slh = select('slhdsapuresha2128s', 'slhdsasha2128s')
    names = [falcon, padded, ml, slh]
    dims = {}
    for name in names:
        with oqs.Signature(name) as api:
            dims[name] = tuple(int(api.details['length_' + k]) for k in ('public_key', 'secret_key', 'signature'))
    require(dims[falcon][:2] == dims[padded][:2], 'Falcon shared-key lengths')
    libs = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            libs.add(fields[5])
    require(len(libs) == 1, ('mapped liboqs', sorted(libs)))
    lib_path = libs.pop()
    lib = ct.CDLL(lib_path)
    new = bind(lib, 'OQS_SIG_new', vp, ct.c_char_p)
    release = bind(lib, 'OQS_SIG_free', None, vp)
    keypair = bind(lib, 'OQS_SIG_keypair', ct.c_int, vp, vp, vp)
    verify = bind(lib, 'OQS_SIG_verify', ct.c_int, vp, vp, size, vp, size, vp)
    version = bind(lib, 'OQS_version', ct.c_char_p)().decode()
    probe = bind(ct.CDLL(meter_path), 'survey_probe', ct.c_int, vp, vp, vp,
                 ct.POINTER(size), vp, size, vp, ct.c_int, ct.c_int, ct.c_ubyte,
                 ct.POINTER(ct.c_uint64))
    sign = ct.cast(lib.OQS_SIG_sign, vp)
    handles = {}
    records = []
    def measure(mode, track, paint, handle=None, sig=None, used=None, msg=None, sk=None):
        result = (ct.c_uint64 * 6)()
        rc = probe(sign, handle, sig, ct.byref(used) if used is not None else None,
                   msg, len(msg) if msg is not None else 0, sk, mode, track, paint, result)
        require(rc == 0 and result[5] == 0, ('native probe or allocation table', rc, list(result)))
        return list(result[:5])
    try:
        for name in names:
            handles[name] = new(name.encode())
            require(handles[name], name)
        calibrations = []
        for paint in (0x5a, 0xa5):
            baseline = measure(0, 1, paint)
            cal = measure(1, 1, paint)
            require(cal[0] >= baseline[0] + 30000, ('stack calibration', baseline, cal))
            require(cal[1:4] == [20480, 3, 0], ('allocator calibration', cal))
            calibrations.append({'paint': paint, 'empty_stack_B': baseline[0], 'calibration_stack_B': cal[0], 'calibration_heap_B': cal[1]})
        for group in ([falcon, padded], [ml], [slh]):
            for key_index in range(2):
                pklen, sklen, _ = dims[group[0]]
                pk, sk = ct.create_string_buffer(pklen), ct.create_string_buffer(sklen)
                require(keypair(handles[group[0]], pk, sk) == 0, 'key generation')
                try:
                    for msg_index in range(3):
                        index = (shard, key_index, msg_index)
                        message = hashlib.sha256(('Sitoshi signer memory v1 ' + repr(index)).encode()).digest()
                        msg = (ct.c_ubyte * len(message)).from_buffer_copy(message)
                        other = (ct.c_ubyte * len(message)).from_buffer_copy(message)
                        other[0] ^= 1
                        reverse = (sum(index) % 2) != 0
                        for name in (group[::-1] if reverse else group):
                            for tracked in ((False, True) if reverse else (True, False)):
                                sig = ct.create_string_buffer(dims[name][2])
                                used = size()
                                stack, heap, calls, live, ns = measure(2, tracked, 0x5a if reverse else 0xa5, handles[name], sig, used, msg, sk)
                                require(0 < used.value <= len(sig), 'signature length')
                                require(verify(handles[name], msg, len(msg), sig, used.value, pk) == 0, 'signature verification')
                                require(verify(handles[name], other, len(other), sig, used.value, pk) != 0, 'changed message verified')
                                records.append({'algorithm': name, 'key_index': key_index, 'message_index': msg_index,
                                                'heap_tracking': tracked, 'stack_touched_B': stack, 'heap_peak_B': heap if tracked else None,
                                                'heap_calls': calls if tracked else None, 'heap_live_at_return_B': live if tracked else None,
                                                'sign_ns': ns, 'signature_B': used.value})
                finally:
                    ct.memset(sk, 0, sklen)
    finally:
        for handle in handles.values():
            if handle:
                release(handle)
    summary = {}
    for name in names:
        timing = [r for r in records if r['algorithm'] == name and not r['heap_tracking']]
        memory = [r for r in records if r['algorithm'] == name and r['heap_tracking']]
        require(len(timing) == len(memory) == 6, 'incomplete profile')
        summary[name] = {'untracked_median_sign_ms': statistics.median(r['sign_ns'] for r in timing) / 1e6,
                         'untracked_max_stack_touched_B': max(r['stack_touched_B'] for r in timing),
                         'tracked_max_heap_requested_live_B': max(r['heap_peak_B'] for r in memory),
                         'public_key_B': dims[name][0], 'secret_key_B': dims[name][1], 'signature_buffer_B': dims[name][2]}
    cpu_model = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith(('model name', 'Hardware')) and ':' in line), None)
    return {'result': 'PASS', 'schema': 'sitoshi/paired-native-signer-memory/1', 'shard': shard,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'liboqs': version, 'library_sha256': hashlib.sha256(Path(lib_path).read_bytes()).hexdigest(),
            'arch': platform.machine(), 'cpu_model': cpu_model, 'glibc': platform.libc_ver(), 'cpu_affinity': sorted(os.sched_getaffinity(0)),
            'calibration': calibrations, 'summary': summary, 'samples': records,
            'scope': 'Native host signing after provider initialization. Raw stack watermark includes pthread startup, TLS and probe frames on a downward-growing stack. It measures writes. Heap counts successful interposed allocation requests on the signing thread and excludes caller buffers, allocator overhead, direct mappings and internal allocator paths. Timing has tracking disabled, with forwarding hooks still loaded. Separate maxima cannot establish simultaneous total RAM, worst-case bounds, physical-wallet latency, leakage resistance or FN-DSA conformance.',
            'verify_cmd': 'python3 implementation/crypto/signer_paired_stack_heap.py'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--shard', type=int, default=0)
    parser.add_argument('--child', metavar='METER_SO')
    args = parser.parse_args()
    if args.child:
        print(json.dumps(run_child(args.child, args.shard), sort_keys=True))
        return
    require(platform.system() == 'Linux' and platform.libc_ver()[0] == 'glibc', 'Linux/glibc required')
    require(platform.machine() in ('x86_64', 'aarch64', 'riscv64'), 'unsupported stack architecture')
    cc = shutil.which('cc') or shutil.which('gcc')
    require(cc, 'C compiler required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-signer-memory-') as tmp:
        src = Path(tmp) / 'meter.c'
        so = Path(tmp) / 'meter.so'
        src.write_text(NATIVE)
        subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-shared', '-fno-builtin', '-pthread', str(src), '-o', str(so)], check=True)
        env = os.environ.copy()
        env['LD_PRELOAD'] = str(so) + (':' + env['LD_PRELOAD'] if env.get('LD_PRELOAD') else '')
        subprocess.run([sys.executable, str(Path(__file__).resolve()), '--child', str(so), '--shard', str(args.shard)], env=env, check=True, timeout=600)


if __name__ == '__main__':
    main()
