"""Profile stock liboqs signing on Linux/glibc. Run from any directory.

The plain build measures native thread CPU time and a filled-stack watermark.
A separate build intercepts common glibc heap entry points during signing.
Caller buffers, stack watermark and intercepted heap requests have different
lifetimes. The report keeps them separate. No key material leaves the process.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile

import oqs


NATIVE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed at line %d: %s\n", __LINE__, #x); exit(2); } } while (0)
static const size_t stack_bytes = 8u << 20;
static unsigned char *stack_base, *pk, *sk, *sig;
static unsigned char msg[32];
static size_t sig_cap, sig_len, watermark, peak, live_bytes, events;
static uint64_t elapsed;
static void *scheme;
static int (*sign_fn)(const void *, unsigned char *, size_t *, const unsigned char *, size_t, const unsigned char *);

#ifdef METER
/* glibc-specific test executable. These definitions are exported before dlopen.
   The fixed ledger uses static storage outside the signer's stack. Only
   allocations originating on the measured thread within the call are counted. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
static _Thread_local int counting;
static struct entry { uintptr_t addr; size_t bytes; } ledger[65536];
static size_t entries;
static void record(void *p, size_t n) {
    if (!counting || !p) return;
    if (entries == sizeof ledger / sizeof ledger[0] || SIZE_MAX-live_bytes < n) _exit(3);
    ledger[entries++] = (struct entry){(uintptr_t)p, n};
    live_bytes += n;
    if (live_bytes > peak) peak = live_bytes;
    ++events;
}
static void forget(uintptr_t addr) {
    if (!counting || !addr) return;
    for (size_t i = entries; i > 0; --i) {
        if (ledger[i-1].addr == addr) {
            live_bytes -= ledger[i-1].bytes;
            ledger[i-1] = ledger[--entries];
            return;
        }
    }
}
void *malloc(size_t n) { void *p = __libc_malloc(n); record(p,n); return p; }
void *calloc(size_t a,size_t b) { void *p = __libc_calloc(a,b); if (p) record(p,a*b); return p; }
void free(void *p) { forget((uintptr_t)p); __libc_free(p); }
void *realloc(void *p,size_t n) {
    uintptr_t old = (uintptr_t)p;
    void *q = __libc_realloc(p,n);
    if (q || !n) forget(old);
    record(q,n);
    return q;
}
void *aligned_alloc(size_t a,size_t n) { void *p = __libc_memalign(a,n); record(p,n); return p; }
void *memalign(size_t a,size_t n) { void *p = __libc_memalign(a,n); record(p,n); return p; }
int posix_memalign(void **out,size_t a,size_t n) {
    if (a < sizeof(void *) || (a & (a-1))) return EINVAL;
    void *p = __libc_memalign(a,n);
    if (!p) return ENOMEM;
    *out = p; record(p,n); return 0;
}
static void begin_meter(void) { entries=peak=live_bytes=events=0; counting=1; }
static void end_meter(void) { counting=0; }
#else
static void begin_meter(void) {}
static void end_meter(void) {}
#endif

static uint64_t thread_ns(void) {
    struct timespec ts;
    CHECK(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0);
    return (uint64_t)ts.tv_sec*1000000000ull+(uint64_t)ts.tv_nsec;
}
__attribute__((noinline)) static void stack_probe(void) {
    volatile unsigned char scratch[32768];
    for (size_t i=0;i<sizeof scratch;i++) scratch[i]=0x3c;
    CHECK(scratch[0]==0x3c);
}
__attribute__((noinline)) static void heap_probe(void) {
    void *a=calloc(5,20), *b=malloc(321), *c=NULL;
    CHECK(a && b);
    b=realloc(b,456);
    CHECK(b && posix_memalign(&c,64,128)==0);
    free(a); free(b); free(c);
}
enum operation { EMPTY, CALIBRATE, SIGN };
static void *worker(void *arg) {
    enum operation op=*(enum operation *)arg;
    /* Read the watermark before pthread teardown can change the stack. */
    if (op==CALIBRATE) {
        stack_probe(); begin_meter(); heap_probe(); end_meter();
    } else if (op==SIGN) {
        uint64_t start=thread_ns();
        begin_meter();
        int rc=sign_fn(scheme,sig,&sig_len,msg,sizeof msg,sk);
        end_meter(); elapsed=thread_ns()-start;
        CHECK(rc==0 && sig_len && sig_len<=sig_cap);
    }
    volatile unsigned char *scan=stack_base;
    size_t i=0;
    while (i<stack_bytes && scan[i]==0xa5) ++i;
    watermark=stack_bytes-i;
    return NULL;
}
static size_t on_stack(enum operation op) {
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    size_t len=stack_bytes+2*page;
    unsigned char *map=mmap(NULL,len,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    CHECK(map!=MAP_FAILED);
    stack_base=map+page;
    CHECK(mprotect(stack_base,stack_bytes,PROT_READ|PROT_WRITE)==0);
    memset(stack_base,0xa5,stack_bytes);
    pthread_attr_t attr;
    pthread_t th;
    CHECK(pthread_attr_init(&attr)==0);
    CHECK(pthread_attr_setstack(&attr,stack_base,stack_bytes)==0);
    CHECK(pthread_create(&th,&attr,worker,&op)==0);
    CHECK(pthread_join(th,NULL)==0);
    CHECK(pthread_attr_destroy(&attr)==0);
    CHECK(munmap(map,len)==0);
    return watermark;
}
static void *symbol(void *lib,const char *name) {
    void *fn=dlsym(lib,name);
    if (!fn) { fprintf(stderr,"missing %s\n",name); exit(2); }
    return fn;
}
int main(int argc,char **argv) {
    CHECK(argc==6);
    void *lib=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL); CHECK(lib);
    void (*init)(void)=symbol(lib,"OQS_init"); init();
    void *(*make)(const char *)=symbol(lib,"OQS_SIG_new");
    void (*drop)(void *)=symbol(lib,"OQS_SIG_free");
    int (*keypair)(const void *,unsigned char *,unsigned char *)=symbol(lib,"OQS_SIG_keypair");
    int (*verify)(const void *,const unsigned char *,size_t,const unsigned char *,size_t,const unsigned char *)=symbol(lib,"OQS_SIG_verify");
    sign_fn=symbol(lib,"OQS_SIG_sign"); scheme=make(argv[2]); CHECK(scheme);
    size_t pk_n=strtoul(argv[3],NULL,10), sk_n=strtoul(argv[4],NULL,10);
    sig_cap=strtoul(argv[5],NULL,10);
    pk=malloc(pk_n); sk=malloc(sk_n); sig=malloc(sig_cap);
    CHECK(pk && sk && sig && pk_n && sk_n && sig_cap);
    size_t base=on_stack(EMPTY), probe=on_stack(CALIBRATE);
    CHECK(probe>=base+24576 && probe<stack_bytes);
#ifdef METER
    CHECK(events==4 && peak==684 && live_bytes==0);
#endif
    printf("CONTROL %zu %zu %zu\n",base,probe,peak);
    for (unsigned k=0;k<2;k++) {
        CHECK(keypair(scheme,pk,sk)==0);
        for (unsigned t=0;t<3;t++) {
            /* Public synthetic 32-byte payment digests, identical across schemes. */
            for (unsigned i=0;i<sizeof msg;i++) msg[i]=(unsigned char)(37*i+13*k+t);
            sig_len=0;
            size_t depth=on_stack(SIGN);
            CHECK(verify(scheme,msg,sizeof msg,sig,sig_len,pk)==0);
            msg[0]^=1;
            CHECK(verify(scheme,msg,sizeof msg,sig,sig_len,pk)!=0);
            printf("ROW %u %u %zu %llu %zu %zu %zu %zu\n",k,t,sig_len,
                   (unsigned long long)elapsed,depth,peak,live_bytes,events);
        }
    }
    explicit_bzero(sk,sk_n); free(sk); free(pk); free(sig); drop(scheme);
    return 0;
}
'''


def normalized(name):
    return re.sub('[^a-z0-9]', '', name.lower())


def library_path():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'Expected one mapped liboqs shared object, found {paths}')
    return paths.pop()


def run_build(binary, library, name, sizes, metered):
    args = [str(binary), str(library), name, *map(str, sizes)]
    output = subprocess.check_output(args, text=True, timeout=600)
    controls = [list(map(int, s.split()[1:])) for s in output.splitlines() if s.startswith('CONTROL ')]
    rows = [list(map(int, s.split()[1:])) for s in output.splitlines() if s.startswith('ROW ')]
    if len(controls) != 1 or len(rows) != 6 or any(len(r) != 8 for r in rows):
        raise RuntimeError(f'Incomplete native report for {name}')
    if [(r[0], r[1]) for r in rows] != [(k,t) for k in range(2) for t in range(3)]:
        raise RuntimeError(f'Unexpected sample order for {name}')
    data = []
    for key, trial, length, ns, depth, heap, retained, allocations in rows:
        row = dict(key=key, digest=trial, signature_bytes=length)
        if metered:
            row.update(peak_requested_heap_bytes=heap, live_at_return_bytes=retained,
                       allocation_events=allocations)
        else:
            row.update(thread_cpu_ns=ns, stack_watermark_bytes=depth)
        data.append(row)
    return {'empty_worker_stack_bytes': controls[0][0], 'probe_stack_bytes': controls[0][1],
            'probe_heap_bytes': controls[0][2] if metered else None, 'rows': data}


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    enabled = {normalized(n): n for n in oqs.get_enabled_sig_mechanisms()}
    families = [('mldsa44',), ('falconpadded512',), ('slhdsapuresha2128s','slhdsasha2128s'),
                ('mayo1',), ('mayo2',), ('sqisignp3243',)]
    names = []
    for aliases in families:
        matches = [enabled[a] for a in aliases if a in enabled]
        if not matches:
            raise RuntimeError(f'Required liboqs mechanism unavailable: {aliases}')
        names.append(matches[0])
    library = library_path()
    results = {}
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp, 'signer.c')
        source.write_text(NATIVE)
        binaries = []
        for mode in ('plain', 'heap'):
            binary = Path(temp, mode)
            flags = ['-DMETER', '-Wl,--export-dynamic'] if mode == 'heap' else []
            subprocess.run(['cc', '-std=gnu11', '-O2', '-fno-builtin', *flags, str(source),
                            '-pthread', '-ldl', '-o', str(binary)], check=True)
            binaries.append(binary)
        for name in names:
            with oqs.Signature(name) as wrapper:
                sizes = [wrapper.details[k] for k in ('length_public_key','length_secret_key','length_signature')]
            plain = run_build(binaries[0], library, name, sizes, False)
            heap = run_build(binaries[1], library, name, sizes, True)
            rows = plain['rows']
            elapsed = sorted(r['thread_cpu_ns'] for r in rows)
            results[name] = dict(public_key_bytes=sizes[0], secret_key_bytes=sizes[1],
                                 signature_capacity_bytes=sizes[2], digest_bytes=32,
                                 sign_argument_buffer_bytes=sizes[1]+sizes[2]+32,
                                 observed_signature_lengths=sorted({r['signature_bytes'] for r in rows}),
                                 median_sign_thread_ms=(elapsed[2]+elapsed[3])/2e6,
                                 max_observed_stack_watermark_bytes=max(r['stack_watermark_bytes'] for r in rows),
                                 max_observed_requested_heap_bytes=max(r['peak_requested_heap_bytes'] for r in heap['rows']),
                                 plain=plain, metered=heap)
    print(json.dumps(dict(status='PASS', pinned_core=core, machine=platform.machine(),
                          libc=platform.libc_ver(), kernel=platform.release(),
                          compiler=subprocess.check_output(['cc','--version'], text=True).splitlines()[0],
                          liboqs_path=str(library), liboqs_sha256=hashlib.sha256(library.read_bytes()).hexdigest(),
                          scope='Server liboqs dispatch. Fresh worker per call, key generation and verification outside timers. '
                                'The watermark includes pthread startup and wrapper frames and observes writes into a filled stack. '
                                'The glibc meter observes requested bytes through the listed entry points on the signing thread. '
                                'Direct mappings, private allocators, pre-existing library state and allocations on other threads are outside it. '
                                'Caller buffer accounting covers the secret key, digest and output capacity. The harness also retains the public key for verification. '
                                'Plain and metered builds use independent fresh keys. Sample maxima are descriptive. Target firmware RAM, wall latency, '
                                'physical leakage, Bitcoin sighash computation and FN-DSA conformance require separate evidence.', results=results), sort_keys=True))


if __name__ == '__main__':
    main()
