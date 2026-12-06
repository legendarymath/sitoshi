'''Measure observable glibc allocation requests across restored-key payment operations on Linux.''' 
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile

import oqs


CONTROL = r'''
#include <stdlib.h>
void wallet_heap_control(void) {
    unsigned char *p = calloc(4, 16);
    if (!p) abort();
    p[63] = 17;
    p = realloc(p, 160);
    if (!p || p[63] != 17) abort();
    void *q = NULL;
    if (posix_memalign(&q, 64, 96)) abort();
    free(p);
    free(q);
}
'''

WORKER = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <malloc.h>
#include <oqs/oqs.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

/* The executable exports the hooks. The system loader resolves liboqs and
   pthread dependencies in the normal process namespace before main. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);
extern void wallet_heap_control(void);
typedef void *(*aligned_fn)(size_t, size_t);
typedef int (*posix_fn)(void **, size_t, size_t);
static aligned_fn sys_aligned, sys_memalign;
static posix_fn sys_posix;
static __thread int tracing;
typedef struct { void *ptr; size_t requested, usable; } Slot;
static Slot slots[8192];
static size_t used, live, usable_live, peak, usable_peak, events;

static size_t lookup(void *p) {
    for (size_t n = used; n; --n) if (slots[n-1].ptr == p) return n-1;
    return SIZE_MAX;
}
static void forget(size_t i) {
    if (i == SIZE_MAX) return;
    live -= slots[i].requested;
    usable_live -= slots[i].usable;
    slots[i] = slots[--used];
}
static void remember(void *p, size_t n) {
    if (!tracing || !p) return;
    if (used == sizeof(slots)/sizeof(slots[0]) || lookup(p) != SIZE_MAX) _exit(81);
    size_t u = malloc_usable_size(p);
    if (u < n || n > SIZE_MAX-live || u > SIZE_MAX-usable_live) _exit(82);
    slots[used++] = (Slot){p,n,u};
    live += n; usable_live += u; ++events;
    if (live > peak) peak = live;
    if (usable_live > usable_peak) usable_peak = usable_live;
}
void *malloc(size_t n) { void *p = __libc_malloc(n); remember(p,n); return p; }
void *calloc(size_t n, size_t size) {
    void *p = __libc_calloc(n,size);
    if (p) remember(p,n*size);
    return p;
}
void free(void *p) {
    if (tracing && p) forget(lookup(p));
    __libc_free(p);
}
void *realloc(void *p, size_t n) {
    size_t i = tracing && p ? lookup(p) : SIZE_MAX;
    void *q = __libc_realloc(p,n);
    /* glibc frees a non-null old pointer for a zero-size request. An
       unsuccessful positive-size request leaves the old allocation live. */
    if (q || !n) forget(i);
    remember(q,n);
    return q;
}
void *reallocarray(void *p, size_t n, size_t size) {
    if (size && n > SIZE_MAX/size) { errno = ENOMEM; return NULL; }
    return realloc(p,n*size);
}
static void *original(const char *name) {
    void *f = dlsym(RTLD_NEXT,name);
    if (!f) _exit(83);
    return f;
}
int posix_memalign(void **out, size_t alignment, size_t n) {
    posix_fn f = sys_posix ? sys_posix : (posix_fn)original("posix_memalign");
    int rc = f(out,alignment,n);
    if (!rc) remember(*out,n);
    return rc;
}
void *aligned_alloc(size_t alignment, size_t n) {
    aligned_fn f = sys_aligned ? sys_aligned : (aligned_fn)original("aligned_alloc");
    void *p = f(alignment,n); remember(p,n); return p;
}
void *memalign(size_t alignment, size_t n) {
    aligned_fn f = sys_memalign ? sys_memalign : (aligned_fn)original("memalign");
    void *p = f(alignment,n); remember(p,n); return p;
}

typedef struct { const char *phase; int payment; size_t start, high, usable_high, end, count; } Row;
static Row rows[24];
static size_t row_count, start;
static void finish(const char *phase, int payment) {
    if (row_count == sizeof(rows)/sizeof(rows[0])) _exit(84);
    rows[row_count++] = (Row){phase,payment,start,peak,usable_peak,live,events};
    start = peak = live; usable_peak = usable_live; events = 0;
}
static void transfer(int output, unsigned char *buf, size_t n) {
    while (n) {
        ssize_t k = output ? write(1,buf,n) : read(0,buf,n);
        if (k < 0 && errno == EINTR) continue;
        if (k <= 0) _exit(85);
        n -= (size_t)k; buf += k;
    }
}
static void noop(void) {}
int main(int argc, char **argv) {
    if (argc != 6) return 60;
    Dl_info image; struct stat actual, expected;
    if (!dladdr((void *)OQS_SIG_new,&image) || stat(image.dli_fname,&actual) ||
        stat(argv[5],&expected) || actual.st_dev != expected.st_dev || actual.st_ino != expected.st_ino) return 61;
    pthread_once_t once = PTHREAD_ONCE_INIT;
    if (pthread_once(&once,noop)) return 62;
    sys_posix = (posix_fn)original("posix_memalign");
    sys_aligned = (aligned_fn)original("aligned_alloc");
    sys_memalign = (aligned_fn)original("memalign");
    size_t pn = strtoul(argv[2],NULL,10), sn = strtoul(argv[3],NULL,10), zn = strtoul(argv[4],NULL,10);
    if (!pn || !sn || !zn || pn > 65536 || sn > 65536 || zn > 65536) return 63;
    unsigned char *pk = malloc(pn), *sk = malloc(sn), *sig = malloc(zn), *msg = malloc(32);
    if (!pk || !sk || !sig || !msg) return 64;
    transfer(0,pk,pn); transfer(0,sk,sn);
    tracing = 1;
    wallet_heap_control();
    if (events != 3 || peak != 256 || live || used || usable_live || usable_peak < peak) return 65;
    finish("control",0);
    OQS_init(); finish("init",0);
    OQS_SIG *alg = OQS_SIG_new(argv[1]);
    if (!alg || alg->length_public_key != pn || alg->length_secret_key != sn || alg->length_signature != zn) return 66;
    /* Require allocation visibility across the actual liboqs DSO boundary. */
    if (!events || !live) return 67;
    finish("open_algorithm",0);
    for (int i=1; i<=3; ++i) {
        transfer(0,msg,32); size_t n = zn;
        if (OQS_SIG_sign(alg,sig,&n,msg,32,sk) != OQS_SUCCESS || n != zn) return 68;
        finish("sign",i);
        if (OQS_SIG_verify(alg,msg,32,sig,n,pk) != OQS_SUCCESS) return 69;
        finish("verify",i);
        msg[0] ^= 1;
        if (OQS_SIG_verify(alg,msg,32,sig,n,pk) == OQS_SUCCESS) return 70;
        finish("changed_message",i);
        transfer(1,sig,n);
    }
    OQS_SIG_free(alg); OQS_destroy(); finish("close",0);
    tracing = 0;
    for (size_t i=0; i<row_count; ++i) {
        Row r = rows[i];
        fprintf(stderr,"HEAP %s %d %zu %zu %zu %zu %zu\n",r.phase,r.payment,r.start,r.high,r.usable_high,r.end,r.count);
    }
    explicit_bzero(sk,sn); free(sk); free(pk); free(sig); free(msg);
    return 0;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def loaded_library():
    libraries = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            libraries.add(Path(fields[5]).resolve(strict=True))
    require(len(libraries) == 1, f'Expected one mapped liboqs image, saw {libraries}')
    return libraries.pop()


def build(folder, lib):
    (folder/'control.c').write_text(CONTROL)
    (folder/'worker.c').write_text(WORKER)
    cc = ['cc', '-std=gnu11', '-O2', '-fno-builtin', '-fPIC']
    subprocess.run(cc + ['-shared', 'control.c', '-o', 'control.so'], cwd=folder, check=True)
    subprocess.run(cc + ['worker.c', '-pie', '-I', str(lib.parent.parent/'include'), '-Wl,--export-dynamic', '-Wl,-z,now', '-L.', '-Wl,-rpath,$ORIGIN', '-l:control.so', str(lib), '-Wl,--no-as-needed', '-lpthread', '-ldl', '-o', 'worker'], cwd=folder, check=True)


def run_key(folder, lib, name, key_number, slh):
    with oqs.Signature(name) as owner:
        pk = owner.generate_keypair()
        sk = owner.export_secret_key()
        size = owner.details['length_signature']
        messages = [hashlib.sha256(b'Sitoshi wallet heap payment\0' + pk + bytes([i])).digest() for i in range(3)]
        cmd = [str(folder/'worker'), name, str(len(pk)), str(len(sk)), str(size), str(lib)]
        env = dict(os.environ, LD_BIND_NOW='1', LD_LIBRARY_PATH=str(lib.parent) + os.pathsep + os.environ.get('LD_LIBRARY_PATH',''))
        run = subprocess.run(cmd, input=pk + sk + b''.join(messages), capture_output=True, env=env, timeout=120)
        require(run.returncode == 0, f'{name} worker exit {run.returncode}: {run.stderr.decode(errors="replace")[-2000:]}')
        require(len(run.stdout) == 3*size, 'Unexpected signature stream length')
        for i, msg in enumerate(messages):
            sig = run.stdout[i*size:(i+1)*size]
            wrong = bytes([msg[0] ^ 1]) + msg[1:]
            require(owner.verify(msg,sig,pk) and not owner.verify(wrong,sig,pk), 'Independent stock verification failed')
    rows = []
    for line in run.stderr.decode().splitlines():
        if line.startswith('HEAP '):
            _, phase, *fields = line.split()
            index, start, peak, usable, end, calls = map(int, fields)
            require(usable >= peak >= max(start,end), 'Inconsistent phase counters')
            require(start == (rows[-1]['end_B'] if rows else 0), 'Lost a live allocation at a phase boundary')
            rows.append(dict(phase=phase, payment=index, start_B=start, peak_requested_B=peak, peak_usable_B=usable, end_B=end, successful_requests=calls))
    phases = [('control',0), ('init',0), ('open_algorithm',0)] + [(phase,i) for i in (1,2,3) for phase in ('sign','verify','changed_message')] + [('close',0)]
    require([(r['phase'],r['payment']) for r in rows] == phases, 'Incomplete phase trace')
    payments = [r for r in rows if r['phase'] in ('sign','verify')]
    high = max(r['peak_requested_B'] for r in payments)
    usable = max(r['peak_usable_B'] for r in payments)
    result = dict(algorithm=name, restored_key=key_number, caller_B=len(pk)+len(sk)+32+size, payment_requested_peak_B=high, payment_usable_peak_B=usable, phases=rows)
    if slh:
        require(result['caller_B'] == 7984, 'SLH caller layout differs from Turn 2065')
        result['remaining_B_if_T2065_stack_reserved_requested_heap'] = 32768-24576-result['caller_B']-high
        result['remaining_B_if_T2065_stack_reserved_usable_heap'] = 32768-24576-result['caller_B']-usable
    return result


def main():
    enabled = oqs.get_enabled_sig_mechanisms()
    normalized = {re.sub('[^a-z0-9]','',name.lower()): name for name in enabled}
    slh = next((normalized[key] for key in ('slhdsapuresha2128s','slhdsasha2128s') if key in normalized), None)
    require(slh and 'ML-DSA-44' in enabled and 'Falcon-padded-512' in enabled, 'Missing requested stock algorithm')
    lib = loaded_library()
    digest = hashlib.sha256(lib.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp).resolve()
        build(folder,lib)
        rows = [run_key(folder,lib,name,k,name == slh) for name in (slh,'ML-DSA-44','Falcon-padded-512') for k in (1,2)]
    print(json.dumps(dict(status='PASS', liboqs_sha256=digest, same_library_as_T2065=digest == 'f8b8cfd9896aa725ab94d24b3575caab9c3ab66637221ab48de88ed328654b0a', machine=platform.machine(), libc=os.confstr('CS_GNU_LIBC_VERSION'), rows=rows, scope='Requested and glibc usable bytes live through the observed allocator interfaces on the calling thread. Provider and algorithm objects allocated after tracing starts carry forward until freed. Pre-main allocations, internal allocator paths, mappings, metadata, fragmentation, other threads and firmware are outside the trace. The SLH subtraction imports the earlier stack reservation. This worker uses its ordinary host stack.')))


if __name__ == '__main__':
    main()
