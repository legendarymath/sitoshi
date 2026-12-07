"""Profile stock liboqs signing on one Linux/glibc core. Run from any directory.

One fresh software key per algorithm. Key generation and verification take place
outside each signing measurement. No private keys or signatures are printed.
The stack and heap trials are separate. Their maxima are not a simultaneous
peak, a device SRAM requirement, or a leakage assessment.
"""
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import subprocess
import tempfile


SOURCE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

/* Linux/glibc process interposition. Use libc entry points directly so the
   observer never needs to allocate metadata through its own hooks. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
struct allocation { void *address; size_t bytes; };
static struct allocation records[8192];
static _Thread_local int observing;
static size_t used, live, peak, events;
static void require(int ok, const char *why) {
    if (!ok) { fprintf(stderr, "measurement failed: %s\n", why); exit(2); }
}
static void add(void *p, size_t n) {
    if (!observing || !p) return;
    if (used == sizeof(records)/sizeof(records[0]) || SIZE_MAX-live < n) _exit(82);
    records[used++] = (struct allocation){p,n};
    live += n;
    if (live > peak) peak = live;
    ++events;
}
static void drop(void *p) {
    if (!observing || !p) return;
    for (size_t i = used; i > 0; --i) {
        if (records[i-1].address == p) {
            live -= records[i-1].bytes;
            records[i-1] = records[--used];
            return;
        }
    }
}
void *malloc(size_t n) { void *p = __libc_malloc(n); add(p,n); return p; }
void *calloc(size_t n, size_t s) {
    void *p = __libc_calloc(n,s); if (p) add(p,n*s); return p;
}
void free(void *p) { drop(p); __libc_free(p); }
void *realloc(void *p, size_t n) {
    void *q = __libc_realloc(p,n);
    if (q || n == 0) drop(p);
    if (q) add(q,n);
    return q;
}
void *memalign(size_t a, size_t n) {
    void *p = __libc_memalign(a,n); add(p,n); return p;
}
void *aligned_alloc(size_t a, size_t n) { return memalign(a,n); }
int posix_memalign(void **out, size_t a, size_t n) {
    if (a < sizeof(void *) || (a & (a-1))) return EINVAL;
    void *p = memalign(a,n);
    if (!p) return ENOMEM;
    *out = p;
    return 0;
}
static void begin_heap(void) {
    used = live = peak = events = 0;
    observing = 1;
}
static void end_heap(void) { observing = 0; }

static OQS_SIG *alg;
static unsigned char *pk, *sk, *signature, digest[32];
static size_t signature_len;
static OQS_STATUS sign_status;
static void sign_once(void) {
    signature_len = 0;
    sign_status = OQS_SIG_sign(alg, signature, &signature_len, digest, sizeof digest, sk);
}
static void check_signature(void) {
    require(sign_status == OQS_SUCCESS && signature_len > 0 &&
            signature_len <= alg->length_signature, "sign output");
    require(OQS_SIG_verify(alg,digest,sizeof digest,signature,signature_len,pk) == OQS_SUCCESS,
            "signature on intended digest");
    digest[0] ^= 1;
    require(OQS_SIG_verify(alg,digest,sizeof digest,signature,signature_len,pk) != OQS_SUCCESS,
            "changed digest accepted");
    digest[0] ^= 1;
}
static uint64_t thread_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t) == 0,"thread clock");
    return (uint64_t)t.tv_sec*1000000000u + (uint64_t)t.tv_nsec;
}

/* Use a separate signal stack. Only an address inside one of our inaccessible
   guard ranges can produce exit 77. Other native failures fail the receipt. */
static uintptr_t map_start, stack_start, stack_end, map_end;
static unsigned char signal_stack[65536];
static void guard_fault(int sig, siginfo_t *info, void *ignored) {
    (void)ignored;
    uintptr_t p = (uintptr_t)info->si_addr;
    if ((p >= map_start && p < stack_start) || (p >= stack_end && p < map_end)) _exit(77);
    _exit(128+sig);
}
static void empty_call(void) { }
static void on_stack(unsigned char *lo, size_t bytes, void (*fn)(void)) {
    ucontext_t caller, target;
    require(getcontext(&target) == 0,"getcontext");
    target.uc_stack.ss_sp = lo;
    target.uc_stack.ss_size = bytes;
    target.uc_stack.ss_flags = 0;
    target.uc_link = &caller;
    makecontext(&target,fn,0);
    require(swapcontext(&caller,&target) == 0,"swapcontext");
}
static size_t changed(const unsigned char *p, size_t bytes, unsigned char fill) {
    size_t i = 0;
    while (i < bytes && p[i] == fill) ++i;
    return bytes-i;
}
static void stack_child(size_t bytes, unsigned char fill) {
    const size_t guard = 8u*1024*1024;
    unsigned char *base = mmap(NULL,guard+bytes+guard,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    require(base != MAP_FAILED,"stack map");
    unsigned char *lo = base + guard;
    require(mprotect(lo,bytes,PROT_READ|PROT_WRITE) == 0,"stack protection");
    map_start = (uintptr_t)base; stack_start = (uintptr_t)lo;
    stack_end = stack_start + bytes; map_end = stack_end + guard;
    stack_t ss = {.ss_sp=signal_stack,.ss_size=sizeof signal_stack,.ss_flags=0};
    struct sigaction sa = {0};
    sa.sa_sigaction = guard_fault; sa.sa_flags = SA_SIGINFO|SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    require(sigaltstack(&ss,NULL) == 0 && sigaction(SIGSEGV,&sa,NULL) == 0 &&
            sigaction(SIGBUS,&sa,NULL) == 0,"guard fault handler");
    memset(lo,fill,bytes);
    on_stack(lo,bytes,empty_call);
    size_t control = changed(lo,bytes,fill);
    memset(lo,fill,bytes);
    on_stack(lo,bytes,sign_once);
    size_t span = changed(lo,bytes,fill);
    check_signature();
    require(control > 0 && span > 0,"stack watermark control");
    printf("{\"kind\":\"stack\",\"bytes\":%zu,\"fill\":%u,\"result\":\"pass\",\"changed_span\":%zu,\"empty_span\":%zu,\"sig_bytes\":%zu}\n",
           bytes,(unsigned)fill,span,control,signature_len);
    fflush(stdout);
    _exit(0);
}
static void guarded_trial(size_t bytes, unsigned char fill) {
    fflush(NULL);
    pid_t child = fork();
    require(child >= 0,"fork");
    if (child == 0) stack_child(bytes,fill);
    int status;
    while (waitpid(child,&status,0) < 0) require(errno == EINTR,"waitpid");
    require(WIFEXITED(status),"child terminated outside guard handler");
    if (WEXITSTATUS(status) == 77) {
        printf("{\"kind\":\"stack\",\"bytes\":%zu,\"fill\":%u,\"result\":\"guard_fault\"}\n",bytes,(unsigned)fill);
    } else require(WEXITSTATUS(status) == 0,"guarded sign or verification failed");
}
int main(int argc, char **argv) {
    require(argc == 2,"one algorithm or --list required");
    OQS_init();
    if (strcmp(argv[1],"--list") == 0) {
        for (int i=0; i<OQS_SIG_alg_count(); ++i) {
            const char *name = OQS_SIG_alg_identifier(i);
            if (name && OQS_SIG_alg_is_enabled(name)) puts(name);
        }
        return 0;
    }
    struct rlimit no_core = {0,0};
    require(setrlimit(RLIMIT_CORE,&no_core) == 0,"core dump control");
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0 && 4096 % page == 0,"4 KiB guard requires compatible host pages");
    begin_heap();
    void *a = malloc(73), *b = NULL;
    int aligned = posix_memalign(&b,64,192);
    require(a && aligned == 0 && b,"heap control allocation");
    a = realloc(a,111);
    require(a != NULL,"heap control resize");
    free(a); free(b);
    end_heap();
    require(peak == 303 && events == 3 && live == 0,"heap control accounting");
    begin_heap();
    alg = OQS_SIG_new(argv[1]);
    end_heap();
    require(alg && events > 0,"liboqs allocation visibility control");
    printf("{\"kind\":\"algorithm\",\"liboqs\":\"%s\",\"claimed_nist_level\":%u,\"pk_bytes\":%zu,\"sk_bytes\":%zu,\"signature_buffer_bytes\":%zu,\"digest_bytes\":%zu,\"new_observed_allocations\":%zu}\n",
           OQS_version(),(unsigned)alg->claimed_nist_level,alg->length_public_key,alg->length_secret_key,
           alg->length_signature,sizeof digest,events);
    pk = malloc(alg->length_public_key); sk = malloc(alg->length_secret_key);
    signature = malloc(alg->length_signature);
    require(pk && sk && signature,"caller buffers");
    require(OQS_SIG_keypair(alg,pk,sk) == OQS_SUCCESS,"key generation");
    sign_once(); check_signature();
    for (unsigned i=1; i<=7; ++i) {
        digest[1] = (unsigned char)i;
        uint64_t start = thread_ns();
        sign_once();
        uint64_t elapsed = thread_ns()-start;
        check_signature();
        printf("{\"kind\":\"latency\",\"thread_ns\":%llu,\"sig_bytes\":%zu}\n",(unsigned long long)elapsed,signature_len);
    }
    for (unsigned i=1; i<=3; ++i) {
        digest[2] = (unsigned char)i;
        begin_heap(); sign_once(); end_heap();
        check_signature();
        printf("{\"kind\":\"heap\",\"peak_live_requested_bytes\":%zu,\"live_at_return\":%zu,\"allocation_events\":%zu,\"sig_bytes\":%zu}\n",peak,live,events,signature_len);
    }
    const size_t budgets[] = {4096,16384,65536,262144,1048576};
    for (size_t i=0; i<sizeof budgets/sizeof budgets[0]; ++i) {
        digest[3] = (unsigned char)(1+i);
        guarded_trial(budgets[i],0xa5);
        guarded_trial(budgets[i],0x5a);
    }
    OQS_MEM_secure_free(sk,alg->length_secret_key);
    free(pk); free(signature); OQS_SIG_free(alg); OQS_destroy();
    return 0;
}
'''


ALGORITHMS = {
    'MAYO-1': ('MAYO-1',),
    'SQIsign-p324-3': ('SQIsign-p324-3',),
    'ML-DSA-44': ('ML-DSA-44',),
    'Falcon-padded-512': ('Falcon-padded-512',),
    'SLH-DSA-SHA2-128s': ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'),
}
BUDGETS = (4096, 16384, 65536, 262144, 1048576)


def normalized(name):
    return ''.join(c for c in name.casefold() if c.isalnum())


def run(*args):
    return subprocess.check_output(args, text=True)


def package_flags():
    if shutil.which('pkg-config'):
        probe = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'],
                               capture_output=True, text=True)
        if probe.returncode == 0:
            return shlex.split(probe.stdout)
    return ['-I/usr/local/include', '-L/usr/local/lib', '-loqs']


def summarize(name, rows):
    info, = (r for r in rows if r['kind'] == 'algorithm')
    latency = [r for r in rows if r['kind'] == 'latency']
    heap = [r for r in rows if r['kind'] == 'heap']
    stacks = [r for r in rows if r['kind'] == 'stack']
    expected = {(n, f) for n in BUDGETS for f in (0xa5, 0x5a)}
    if (len(latency), len(heap), len(stacks)) != (7, 3, 10) or {
            (r['bytes'], r['fill']) for r in stacks} != expected:
        raise ValueError(f'incomplete trials for {name}')
    if any(r['thread_ns'] <= 0 for r in latency):
        raise ValueError('thread timer failed')
    both = [n for n in BUDGETS if all(r['result'] == 'pass' for r in stacks if r['bytes'] == n)]
    lengths = [r['sig_bytes'] for r in rows if 'sig_bytes' in r]
    if not all(0 < n <= info['signature_buffer_bytes'] for n in lengths):
        raise ValueError('invalid reported signature length')
    return {'algorithm': name, **info, 'median_sign_thread_ns': sorted(r['thread_ns'] for r in latency)[3],
            'signature_bytes_observed_min_max': [min(lengths), max(lengths)],
            'raw_pk_plus_sig_bytes_min_max': [info['pk_bytes'] + n for n in (min(lengths), max(lengths))],
            'signing_io_sk_digest_output_capacity_bytes': info['sk_bytes'] + info['digest_bytes'] + info['signature_buffer_bytes'],
            'max_observed_heap_requested_bytes': max(r['peak_live_requested_bytes'] for r in heap),
            'smallest_tested_stack_passing_both_fills': min(both) if both else None,
            'stack_budgets_passing_both_fills': both,
            'latency_trials': latency, 'heap_trials': heap, 'stack_trials': stacks}


def main():
    if platform.system() != 'Linux' or os.confstr('CS_GNU_LIBC_VERSION') is None:
        raise RuntimeError('requires Linux with glibc')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'signer.c'
        exe = Path(tmp) / 'signer'
        src.write_text(SOURCE, encoding='utf-8')
        compiler = shutil.which('gcc') or 'cc'
        flags = ['-std=gnu11', '-O2', '-fno-builtin', '-Wl,--export-dynamic']
        subprocess.run([compiler, *flags, str(src), '-o', str(exe), *package_flags(), '-pthread', '-ldl', '-lm'], check=True)
        enabled = {normalized(s): s for s in run(str(exe), '--list').splitlines()}
        picked = {}
        for label, aliases in ALGORITHMS.items():
            matches = [enabled[normalized(a)] for a in aliases if normalized(a) in enabled]
            if not matches:
                raise RuntimeError(f'required algorithm unavailable: {label}; enabled related identifiers: ' +
                                   str([s for s in enabled.values() if normalized(s).startswith(normalized(label)[:3])]))
            picked[label] = matches[0]
        reports = []
        for name in picked.values():
            report = summarize(name, [json.loads(line) for line in run(str(exe), name).splitlines()])
            reports.append(report)
            print(json.dumps(report, separators=(',', ':')), flush=True)
        if not any(r['stack_budgets_passing_both_fills'] for r in reports):
            raise RuntimeError('no successful guarded signing measurement')
        print(json.dumps({'status': 'PASS', 'core': core, 'machine': platform.machine(),
                          'glibc': os.confstr('CS_GNU_LIBC_VERSION'), 'compiler': run(compiler, '--version').splitlines()[0],
                          'compiler_flags': flags, 'methods': picked,
                          'scope': 'One warm software key per method. Raw public key plus signature excludes Bitcoin framing and spend-path charges. Heap counts signing-thread requests reaching the interposed glibc interfaces; it excludes allocator metadata, private pools, hidden libc calls, mmap and pre-existing provider state. Stack spans include context entry and allocator interposition. A null stack result means no tested budget passed both fills. Timing is host thread CPU time for stock signing with the observer disabled. No device RAM, leakage, security-level equivalence or worst-case latency claim.'}))


if __name__ == '__main__':
    main()
