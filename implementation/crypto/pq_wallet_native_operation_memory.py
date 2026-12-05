"""Measure native liboqs wallet operations on one Linux/glibc CPU. Use synthetic keys only."""
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile

import oqs


CALIBRATION = r'''
#include <stdlib.h>
#include <stddef.h>
__attribute__((noinline)) void calibration(void) {
    volatile unsigned char frame[65536];
    volatile unsigned char *heap = malloc(8192);
    if (!heap) abort();
    for (size_t i = 0; i < sizeof(frame); ++i) frame[i] = 17;
    heap[0] = frame[0];
    free((void *)heap);
}
'''

NATIVE = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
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

/* Interpose public glibc allocation calls from dynamically linked code. The
   table is instrumentation storage and is outside the measured worker stack. */
extern void *__libc_malloc(size_t), *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t), *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
static _Thread_local int recording;
struct allocation { void *address; size_t size; };
static struct allocation owned[4096];
static size_t entries, live_bytes, peak_bytes, requests;
static void track(void *p, size_t n) {
    if (!recording || !p) return;
    if (entries == sizeof(owned)/sizeof(owned[0]) || n > SIZE_MAX-live_bytes) abort();
    owned[entries++] = (struct allocation){p,n};
    ++requests;
    live_bytes += n;
    if (live_bytes > peak_bytes) peak_bytes = live_bytes;
}
static size_t lookup(void *p) {
    for (size_t i=0; i<entries; ++i) if (owned[i].address == p) return i;
    return entries;
}
static void remove_at(size_t i) {
    if (i == entries) return;
    live_bytes -= owned[i].size;
    owned[i] = owned[--entries];
}
void *malloc(size_t n) { void *p=__libc_malloc(n); track(p,n); return p; }
void *calloc(size_t n, size_t s) {
    void *p=__libc_calloc(n,s);
    if (p) track(p,n*s);
    return p;
}
void free(void *p) {
    if (recording && p) remove_at(lookup(p));
    __libc_free(p);
}
void *realloc(void *old, size_t n) {
    size_t i=recording ? lookup(old) : 0;
    void *p=__libc_realloc(old,n);
    if (recording && (p || !n)) { remove_at(i); track(p,n); }
    return p;
}
void *memalign(size_t a, size_t n) { void *p=__libc_memalign(a,n); track(p,n); return p; }
void *aligned_alloc(size_t a, size_t n) { return memalign(a,n); }
int posix_memalign(void **out, size_t a, size_t n) {
    if (a<sizeof(void *) || (a&(a-1))) return EINVAL;
    int saved=errno;
    void *p=memalign(a,n);
    errno=saved;
    if (!p) return ENOMEM;
    *out=p;
    return 0;
}

static void require(int ok, const char *why) {
    if (!ok) { fprintf(stderr,"measurement failed: %s\n",why); exit(2); }
}
static void *symbol(void *lib, const char *name) {
    void *p=dlsym(lib,name);
    require(p!=NULL,name);
    return p;
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return (uint64_t)t.tv_sec*1000000000u+(uint64_t)t.tv_nsec;
}
static void *algorithm;
static uint8_t *pk,*sk,*sig,msg[32];
static size_t siglen,sigcap;
static int (*keypair)(const void *,uint8_t *,uint8_t *);
static int (*sign_msg)(const void *,uint8_t *,size_t *,const uint8_t *,size_t,const uint8_t *);
static int (*verify_msg)(const void *,const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *);
static void (*calibrate)(void);
enum stage { EMPTY, CALIBRATE, KEYGEN, SIGN, VERIFY };
static const char *names[]={"empty","calibrate","keygen","sign","verify"};
static _Atomic int finished,scanned;
static int status;
static uint64_t elapsed;
static void *worker(void *arg) {
    enum stage op=*(enum stage *)arg;
    uint64_t start=cpu_ns();
    recording=1;
    switch (op) {
    case EMPTY: break;
    case CALIBRATE: calibrate(); break;
    case KEYGEN: status=keypair(algorithm,pk,sk); break;
    case SIGN: status=sign_msg(algorithm,sig,&siglen,msg,sizeof(msg),sk); break;
    case VERIFY: status=verify_msg(algorithm,msg,sizeof(msg),sig,siglen,pk); break;
    }
    recording=0;
    elapsed=cpu_ns()-start;
    atomic_store_explicit(&finished,1,memory_order_release);
    /* Keep the stack mapped and stationary until the reader has sampled it. */
    while (!atomic_load_explicit(&scanned,memory_order_acquire)) {}
    return NULL;
}
static void measure(enum stage op,unsigned trial) {
    const size_t capacity=4u<<20;
    size_t page=(size_t)sysconf(_SC_PAGESIZE);
    uint8_t *map=mmap(NULL,capacity+2*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    require(map!=MAP_FAILED,"stack mapping");
    uint8_t *stack=map+page;
    require(mprotect(stack,capacity,PROT_READ|PROT_WRITE)==0,"stack protection");
    uint8_t fill=(trial&1) ? 0xa5 : 0x5a;
    memset(stack,fill,capacity);
    pthread_attr_t attr;
    require(pthread_attr_init(&attr)==0,"pthread attributes");
    require(pthread_attr_setstack(&attr,stack,capacity)==0,"custom pthread stack");
    entries=live_bytes=peak_bytes=requests=0;
    finished=scanned=status=0;
    pthread_t thread;
    require(pthread_create(&thread,&attr,worker,&op)==0,"worker creation");
    while (!atomic_load_explicit(&finished,memory_order_acquire)) sched_yield();
    size_t first=0;
    while (first<capacity && stack[first]==fill) ++first;
    atomic_store_explicit(&scanned,1,memory_order_release);
    require(pthread_join(thread,NULL)==0,"worker join");
    require(status==0,"liboqs operation");
    require(first>page,"watermark too close to guard");
    printf("%s %u %zu %zu %zu %zu %" PRIu64 "\n",names[op],trial,capacity-first,peak_bytes,live_bytes,requests,elapsed);
    require(pthread_attr_destroy(&attr)==0,"destroy attributes");
    require(munmap(map,capacity+2*page)==0,"unmap stack");
}
static void check_payment(void) {
    require(siglen && siglen<=sigcap,"signature length");
    require(verify_msg(algorithm,msg,sizeof(msg),sig,siglen,pk)==0,"original payment");
    msg[31]^=1;
    require(verify_msg(algorithm,msg,sizeof(msg),sig,siglen,pk)!=0,"changed payment");
    msg[31]^=1;
}
int main(int argc,char **argv) {
    require(argc==7,"arguments");
    void *lib=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);
    void *control=dlopen(argv[2],RTLD_NOW|RTLD_LOCAL);
    require(lib && control,"open libraries");
    calibrate=symbol(control,"calibration");
    void (*init)(void)=symbol(lib,"OQS_init");
    void *(*create)(const char *)=symbol(lib,"OQS_SIG_new");
    void (*destroy)(void *)=symbol(lib,"OQS_SIG_free");
    keypair=symbol(lib,"OQS_SIG_keypair");
    sign_msg=symbol(lib,"OQS_SIG_sign");
    verify_msg=symbol(lib,"OQS_SIG_verify");
    init();
    algorithm=create(argv[3]);
    pk=malloc(strtoull(argv[4],NULL,10));
    sk=malloc(strtoull(argv[5],NULL,10));
    sigcap=strtoull(argv[6],NULL,10);
    sig=malloc(sigcap);
    require(algorithm && pk && sk && sig,"profile allocation");
    require(keypair(algorithm,pk,sk)==0,"warm keygen");
    require(sign_msg(algorithm,sig,&siglen,msg,sizeof(msg),sk)==0,"warm sign");
    check_payment();
    for (unsigned t=0;t<8;++t) {
        msg[0]=(uint8_t)(t+1);
        measure(EMPTY,t);
        measure(CALIBRATE,t);
        measure(KEYGEN,t);
        measure(SIGN,t);
        measure(VERIFY,t);
        check_payment();
    }
    destroy(algorithm);
    free(pk); free(sk); free(sig);
    return 0;
}
'''


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            candidate = Path(fields[-1])
            if candidate.name.startswith('liboqs.so') and candidate.is_file():
                paths.add(candidate.resolve())
    if len(paths) != 1:
        raise RuntimeError(f'Expected one mapped liboqs, found {paths}')
    return paths.pop()


def run_profile(binary, library, control, mechanism):
    with oqs.Signature(mechanism) as implementation:
        info = implementation.details
        sizes = [int(info[k]) for k in ('length_public_key', 'length_secret_key', 'length_signature')]
    command = [str(binary), str(library), str(control), mechanism, *map(str, sizes)]
    output = subprocess.run(command, capture_output=True, text=True)
    if output.returncode:
        raise RuntimeError(f'{mechanism} exited {output.returncode}: {output.stderr}')
    stages = {name: [] for name in ('empty', 'calibrate', 'keygen', 'sign', 'verify')}
    for line in output.stdout.splitlines():
        stage, trial, stack, peak, end, allocations, ns = line.split()
        if int(trial) != len(stages[stage]):
            raise RuntimeError('Missing or duplicated trial')
        stages[stage].append(list(map(int, (stack, peak, end, allocations, ns))))
    if any(len(rows) != 8 for rows in stages.values()):
        raise RuntimeError('Incomplete stage data')
    for baseline, control_row in zip(stages['empty'], stages['calibrate']):
        if baseline[1:4] != [0, 0, 0] or control_row[1:4] != [8192, 0, 1]:
            raise RuntimeError('Shared-library allocation control failed')
        if control_row[0] < baseline[0] + 49152:
            raise RuntimeError('Stack calibration failed to distinguish the extra frame')
    summary = {}
    for stage, rows in stages.items():
        summary[stage] = {'max_touched_stack_span_bytes': max(r[0] for r in rows),
                          'max_observed_heap_request_bytes_live': max(r[1] for r in rows),
                          'median_thread_cpu_ns': statistics.median(r[4] for r in rows)}
    return {'mechanism': mechanism, 'caller_buffer_capacities': dict(zip(('pk', 'sk', 'signature', 'message'), [*sizes, 32])),
            'raw_columns': ['stack_span_B', 'peak_observed_heap_B', 'end_observed_heap_B', 'allocations', 'thread_cpu_ns'],
            'raw_in_trial_order': stages, 'summary': summary, 'changed_messages_rejected_after_measured_signing': 8}


def main():
    libc, version = platform.libc_ver()
    if libc != 'glibc' or platform.machine() not in ('x86_64', 'aarch64', 'riscv64'):
        raise RuntimeError('This build requires Linux/glibc with a downward-growing pthread stack')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    enabled = set(oqs.get_enabled_sig_mechanisms())
    slh = next((s for s in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s') if s in enabled), None)
    mechanisms = ['ML-DSA-44', 'Falcon-padded-512', slh]
    if any(m not in enabled for m in mechanisms):
        raise RuntimeError('Required signature profile unavailable')
    library = loaded_library()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        native = root / 'measure.c'
        native.write_text(NATIVE)
        probe = root / 'calibration.c'
        probe.write_text(CALIBRATION)
        control = root / 'calibration.so'
        binary = root / 'measure'
        flags = ['cc', '-std=gnu11', '-O2', '-fno-builtin']
        subprocess.run([*flags, '-fPIC', '-shared', str(probe), '-o', str(control)], check=True)
        subprocess.run([*flags, '-Wl,--export-dynamic', '-Wl,-z,now', str(native), '-pthread', '-ldl', '-o', str(binary)], check=True)
        results = [run_profile(binary, library, control, mechanism) for mechanism in mechanisms]
    with library.open('rb') as stream:
        library_sha = hashlib.file_digest(stream, 'sha256').hexdigest()
    print(json.dumps({'status': 'PASS', 'profiles': results, 'machine': platform.machine(), 'cpu_affinity': cpu,
                      'glibc': version, 'liboqs_sha256': library_sha, 'liboqs_version': oqs.oqs_version(),
                      'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                      'scope': 'Warm host library, fresh thread per measured call. Stack span includes pthread setup and detects changed bytes only. Heap counts public interposed glibc requests by the calling thread during the operation. Private arenas, direct mappings, allocator metadata, prior allocations and other threads are outside that counter. Separate maxima do not establish simultaneous peak RAM. Caller buffers are reported by capacity. CPU times include instrumentation. Physical signer fit, worst-case bounds and side-channel leakage require separate evidence.'}, sort_keys=True))


if __name__ == '__main__':
    main()
