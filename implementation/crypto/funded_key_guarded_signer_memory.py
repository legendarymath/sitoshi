"""Linux/glibc host experiment with disposable liboqs keys. Run directly with Python 3.

Each child imports the same secret bytes for its algorithm. The Python parent supplies
both the original funding public key and the payment digest through a private pipe.
The stack watermark includes pthread and probe frames. The heap counter measures
requested, simultaneously live bytes from four interposed glibc allocation APIs on
the signing thread. Neither measurement is whole-device RAM or a leakage test.
"""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile

import oqs


BUDGETS = (8192, 32, 64, 128)  # KiB; run the large positive control first.
NAMES = {
    'ML-DSA-44': {'mldsa44'},
    'Falcon-padded-512': {'falconpadded512'},
    'SLH-DSA-SHA2-128s': {'slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure'},
    'SQIsign-p324-3': {'sqisignp3243'},
}


def token(name):
    return re.sub(r'[-_ +]', '', name.lower())


def resolve(target, enabled):
    exact = [name for name in enabled if name == target]
    matches = exact or [name for name in enabled if token(name) in NAMES[target]]
    if len(matches) > 1:
        raise ValueError(f'Ambiguous {target} implementations: {matches}')
    return matches[0] if matches else None


def loaded_library():
    # Use the mapped object from the binding that actually generated the keys.
    # A loader soname or a system pkg-config result could select another build.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(None, 5)
        if len(parts) != 6 or not parts[5].startswith('/'):
            continue
        path = Path(parts[5])
        if re.fullmatch(r'liboqs(?:[-.][\w.-]+)?\.so(?:\.[\w.-]+)?', path.name) and path.is_file():
            paths.add(path.resolve())
    candidates = []
    for path in sorted(paths):
        library = ctypes.CDLL(str(path))
        if hasattr(library, 'OQS_SIG_new') and hasattr(library, 'OQS_SIG_alg_identifier'):
            candidates.append(path)
    if len(candidates) != 1:
        raise RuntimeError(f'Expected one mapped OQS signature library, found {candidates}')
    return candidates[0]


WORKER = r'''#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

/* One measured thread per fresh process. Keep the allocation ledger off its stack. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);
static __thread int tracking;
static struct { void *ptr; size_t size; } slots[1024];
static size_t live, peak, allocations;
static int ledger_full;
static void add(void *p, size_t n) {
    if (!tracking || !p) return;
    for (size_t i = 0; i < sizeof(slots)/sizeof(slots[0]); ++i) {
        if (!slots[i].ptr) {
            slots[i].ptr = p; slots[i].size = n; live += n; ++allocations;
            if (live > peak) peak = live;
            return;
        }
    }
    ledger_full = 1;
}
static size_t drop(void *p) {
    if (!tracking || !p) return 0;
    for (size_t i = 0; i < sizeof(slots)/sizeof(slots[0]); ++i) {
        if (slots[i].ptr == p) {
            size_t n = slots[i].size;
            slots[i].ptr = NULL; live -= n; return n;
        }
    }
    return 0;
}
void *malloc(size_t n) { void *p = __libc_malloc(n); add(p,n); return p; }
void *calloc(size_t a, size_t b) { void *p = __libc_calloc(a,b); if (p) add(p,a*b); return p; }
void free(void *p) { drop(p); __libc_free(p); }
void *realloc(void *old, size_t n) {
    size_t prev = drop(old);
    void *p = __libc_realloc(old,n);
    if (p) add(p,n);
    else if (prev && n) add(old,prev);
    return p;
}

static uint8_t *stack_base, *mapping, *pk, *sk, *sig;
static uint8_t msg[32], alt_mem[65536];
static size_t stack_n, guard_n, cap, sig_n, used;
static int mode, signed_ok;
static volatile sig_atomic_t in_sign;
static void *scheme;
static unsigned long long elapsed;
typedef int (*sign_fn)(const void *,uint8_t *,size_t *,const uint8_t *,size_t,const uint8_t *);
typedef int (*verify_fn)(const void *,const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *);
static sign_fn sign_message;
static void die(const char *s) { fprintf(stderr,"worker: %s\n",s); exit(2); }
static void *symbol(void *h, const char *s) { void *p=dlsym(h,s); if (!p) die(s); return p; }
static void fault(int signo, siginfo_t *info, void *ctx) {
    (void)ctx;
    uintptr_t a=(uintptr_t)info->si_addr, low=(uintptr_t)stack_base;
    int guard=(a >= (uintptr_t)mapping && a < low) || (a >= low+stack_n && a < low+stack_n+guard_n);
    _exit(in_sign && guard ? 77 : 128+signo);
}
static __attribute__((noinline)) void mark_stack(void) {
    volatile uint8_t pad[8192];
    for (size_t i=0;i<sizeof(pad);++i) pad[i]=(uint8_t)i;
}
static unsigned long long cpu_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)) die("clock_gettime");
    return (unsigned long long)ts.tv_sec*1000000000ull+(unsigned long long)ts.tv_nsec;
}
static void *run(void *unused) {
    (void)unused;
    stack_t alt={.ss_sp=alt_mem,.ss_size=sizeof(alt_mem)};
    if (sigaltstack(&alt,NULL)) die("sigaltstack");
    if (mode==2) {
        mark_stack();
        tracking=1;
        void *a=malloc(97), *b=calloc(3,41);
        if (!a || !b || peak!=220) die("heap calibration");
        free(a); b=realloc(b,257);
        if (!b || peak!=257) die("realloc calibration");
        free(b); tracking=0;
        if (live || ledger_full) die("heap ledger calibration");
    } else if (mode==1) {
        unsigned long long start=cpu_ns();
        in_sign=1; tracking=1;
        signed_ok=(sign_message(scheme,sig,&sig_n,msg,sizeof(msg),sk)==0);
        tracking=0; in_sign=0;
        elapsed=cpu_ns()-start;
    }
    /* Read while the thread is still alive, before pthread can discard pages. */
    size_t untouched=0;
    while (untouched<stack_n && stack_base[untouched]==0xa5) ++untouched;
    used=stack_n-untouched;
    return NULL;
}
static void read_exact(void *p,size_t n) { if (fread(p,1,n,stdin)!=n) die("short fixture"); }
int main(int argc,char **argv) {
    if (argc!=8) die("arguments");
    void *lib=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL);
    if (!lib) die(dlerror());
    void (*init)(void)=dlsym(lib,"OQS_init"); if (init) init();
    void *(*make)(const char *)=symbol(lib,"OQS_SIG_new");
    sign_message=(sign_fn)symbol(lib,"OQS_SIG_sign");
    verify_fn verify=(verify_fn)symbol(lib,"OQS_SIG_verify");
    scheme=make(argv[2]); if (!scheme) die("algorithm unavailable in child");
    size_t pk_n=strtoul(argv[3],NULL,10), sk_n=strtoul(argv[4],NULL,10);
    cap=strtoul(argv[5],NULL,10); stack_n=1024*strtoul(argv[6],NULL,10); mode=atoi(argv[7]);
    pk=malloc(pk_n); sk=malloc(sk_n); sig=malloc(cap);
    if (!pk || !sk || !sig) die("fixture allocation");
    read_exact(pk,pk_n); read_exact(sk,sk_n); read_exact(msg,sizeof(msg));
    if (fgetc(stdin)!=EOF) die("trailing fixture bytes");
    guard_n=1024*1024;
    mapping=mmap(NULL,stack_n+2*guard_n,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (mapping==MAP_FAILED) die("mmap");
    stack_base=mapping+guard_n;
    if (mprotect(stack_base,stack_n,PROT_READ|PROT_WRITE)) die("mprotect");
    memset(stack_base,0xa5,stack_n);
    struct sigaction sa={0}; sa.sa_sigaction=fault; sa.sa_flags=SA_SIGINFO|SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGSEGV,&sa,NULL) || sigaction(SIGBUS,&sa,NULL)) die("sigaction");
    pthread_attr_t attr; pthread_t thread;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr,0) ||
        pthread_attr_setstack(&attr,stack_base,stack_n) || pthread_create(&thread,&attr,run,NULL) ||
        pthread_join(thread,NULL)) die("custom pthread stack");
    if (!used || ledger_full) die("incomplete instrumentation");
    if (mode==1) {
        if (!signed_ok || !sig_n || sig_n>cap || verify(scheme,msg,sizeof(msg),sig,sig_n,pk)!=0) die("funded signature");
        msg[0]^=1;
        if (verify(scheme,msg,sizeof(msg),sig,sig_n,pk)==0) die("changed payment accepted");
    }
    printf("%zu %zu %zu %llu %zu\n",used,peak,allocations,elapsed,sig_n);
    return 0;
}
'''


def trial(exe, library, name, key, archive, cap, budget, mode, digest):
    args = [str(exe), str(library), name, str(len(key)), str(len(archive)), str(cap), str(budget), str(mode)]
    result = subprocess.run(args, input=key + archive + digest, capture_output=True, timeout=90)
    if mode == 1 and result.returncode == 77:
        return {'outcome': 'stack_guard_hit_during_sign'}
    if result.returncode:
        raise RuntimeError(f'{name} {budget} KiB mode={mode} exit={result.returncode}: {result.stderr.decode(errors="replace")[-1200:]}')
    fields = ('stack_watermark_B', 'observed_heap_peak_B', 'observed_allocations', 'instrumented_sign_cpu_ns', 'signature_B')
    values = list(map(int, result.stdout.split()))
    if len(values) != len(fields):
        raise ValueError(f'Unexpected worker output: {result.stdout!r}')
    return {'outcome': 'ok', **dict(zip(fields, values))}


def profile(exe, library, name):
    with oqs.Signature(name) as signer:
        key = bytes(signer.generate_keypair())
        archive = bytes(signer.export_secret_key())
        cap = signer.details['length_signature']
        if (len(key), len(archive)) != (signer.details['length_public_key'], signer.details['length_secret_key']):
            raise ValueError('Binding and archive sizes disagree')
    digests = [hashlib.sha256(b'Sitoshi/host-memory/v1\x00' + key + bytes([i])).digest() for i in range(3)]
    row = {'identifier': name, 'funded_key_sha256': hashlib.sha256(key).hexdigest(), 'public_key_B': len(key), 'archive_B': len(archive), 'signature_buffer_B': cap, 'budgets': []}
    for budget in BUDGETS:
        def run(mode, digest=digests[0]):
            return trial(exe, library, name, key, archive, cap, budget, mode, digest)
        baseline = run(0)['stack_watermark_B']
        calibrated = run(2)
        if calibrated['stack_watermark_B'] < 8192 or calibrated['stack_watermark_B'] <= baseline or calibrated['observed_heap_peak_B'] != 257:
            raise RuntimeError(f'Stack or heap calibration failed at {budget} KiB: {baseline}, {calibrated}')
        trials = [run(1, digest) for digest in digests]
        good = [t for t in trials if t['outcome'] == 'ok']
        if budget == BUDGETS[0] and len(good) != len(trials):
            raise RuntimeError(f'{name} failed the large-stack positive control')
        item = {'stack_KiB': budget, 'no_sign_watermark_B': baseline, 'verified_payments': len(good), 'changed_payments_rejected': len(good), 'guard_hits': len(trials)-len(good), 'trials': trials, 'median_success_cpu_ns': statistics.median(t['instrumented_sign_cpu_ns'] for t in good) if good else None}
        row['budgets'].append(item)
        print(json.dumps({'identifier': name, **item}), flush=True)
    return row


def main():
    target = 'SLH-DSA-SHA2-128s'
    assert resolve(target, ['SLH_DSA_PURE_SHA2_128S']) == 'SLH_DSA_PURE_SHA2_128S'
    assert resolve(target, ['SPHINCS+-SHA2-128s-simple', 'Hash-SLH-DSA-SHA2-128s', 'SLH-DSA-SHAKE-128s', 'SLH-DSA-SHA2-128f']) is None
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    enabled = list(oqs.get_enabled_sig_mechanisms())
    library = loaded_library()
    report = {'cpu': cpu, 'machine': os.uname().machine, 'liboqs': str(library), 'liboqs_sha256': hashlib.sha256(library.read_bytes()).hexdigest(), 'profiles': {}, 'missing': {}}
    with tempfile.TemporaryDirectory(prefix='sitoshi-signer-ram-') as temp:
        root = Path(temp)
        source, exe = root / 'worker.c', root / 'worker'
        source.write_text(WORKER)
        subprocess.run(['cc', '-std=gnu11', '-O2', '-fno-builtin', '-rdynamic', '-pthread', str(source), '-ldl', '-o', str(exe)], check=True)
        for target in NAMES:
            name = resolve(target, enabled)
            if name is None:
                related = {'SLH-DSA-SHA2-128s': ('slh', 'sphincs'), 'ML-DSA-44': ('mldsa',), 'Falcon-padded-512': ('falcon',), 'SQIsign-p324-3': ('sqisign',)}[target]
                report['missing'][target] = sorted(n for n in enabled if token(n).startswith(related))
                print(json.dumps({'unavailable': target, 'related_enabled_names': report['missing'][target]}), flush=True)
                continue
            report['profiles'][target] = profile(exe, library, name)
    if not report['profiles']:
        raise RuntimeError('No requested signer measured')
    report['coverage'] = 'partial' if report['missing'] else 'all_four'
    report['scope'] = 'Fresh Linux processes. Stack includes pthread/probe frames. Heap covers interposed malloc/calloc/realloc/free on the signing thread and excludes caller buffers, allocator overhead, aligned or private allocators. CPU timing includes instrumentation. No physical signer or leakage measurement.'
    print(json.dumps(report, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
