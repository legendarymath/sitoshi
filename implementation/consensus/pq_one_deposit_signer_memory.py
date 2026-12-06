"""Profile one-deposit signing kernels on Linux/glibc x86-64. Run from repo root."""
import argparse
import hashlib
import json
import os
import platform
import signal
import statistics
import subprocess
import tempfile
from pathlib import Path

OUT = Path('benchmarks/pq_one_deposit_signer_memory.json')
BUDGETS = (32768, 65536, 131072, 1048576)
REPEATS = 9
MODES = {'schnorr': 'schnorr', 'ml_dsa_44': 'pq', 'sit_0103_one_deposit': 'pair', 'falcon_padded_512': 'pq', 'slh_sha2_128s': 'pq'}

RUST = r'''
use secp256k1::{All, Keypair, Message, Secp256k1, SecretKey, XOnlyPublicKey, schnorr::Signature};
use std::{ptr, slice, sync::OnceLock};
static SIGNER: OnceLock<(Secp256k1<All>, Keypair, XOnlyPublicKey)> = OnceLock::new();
#[no_mangle]
pub extern "C" fn schn_init() {
    SIGNER.get_or_init(|| {
        let ctx = Secp256k1::new();
        // Public benchmark fixture, never a wallet key.
        let key = SecretKey::from_slice(&[0x37; 32]).unwrap();
        let kp = Keypair::from_secret_key(&ctx, &key);
        let pk = XOnlyPublicKey::from_keypair(&kp).0;
        (ctx, kp, pk)
    });
}
#[no_mangle]
pub unsafe extern "C" fn schn_sign(msg: *const u8, out: *mut u8) {
    let (ctx, kp, _) = SIGNER.get().unwrap();
    let m = Message::from_digest_slice(slice::from_raw_parts(msg, 32)).unwrap();
    let sig = ctx.sign_schnorr_no_aux_rand(&m, kp);
    ptr::copy_nonoverlapping(sig.as_ref().as_ptr(), out, 64);
}
#[no_mangle]
pub unsafe extern "C" fn schn_verify(msg: *const u8, sig: *const u8) -> i32 {
    let (ctx, _, pk) = SIGNER.get().unwrap();
    let m = Message::from_digest_slice(slice::from_raw_parts(msg, 32)).unwrap();
    let s = Signature::from_slice(slice::from_raw_parts(sig, 64)).unwrap();
    ctx.verify_schnorr(&s, &m, pk).is_ok() as i32
}
'''

# The instrumented executable exports its allocation functions to ELF dependencies.
# All bookkeeping lives in static storage outside the worker stack. The timer
# executable has none of these wrappers. The RunPod uses glibc.
HEAP = r'''
extern void *__libc_malloc(size_t), *__libc_calloc(size_t,size_t);
extern void *__libc_realloc(void *,size_t), *__libc_memalign(size_t,size_t);
extern void __libc_free(void *);
static _Thread_local int tracing;
static struct { void *ptr; size_t n; } slots[2048];
static size_t live, peak, requests;
static void forget(void *p) {
    if (!tracing || !p) return;
    for (size_t i=0; i<2048; ++i) if (slots[i].ptr == p) {
        live -= slots[i].n; slots[i].ptr = NULL; return;
    }
}
static void *record(void *p, size_t n) {
    if (!tracing || !p) return p;
    for (size_t i=0; i<2048; ++i) if (!slots[i].ptr) {
        slots[i].ptr=p; slots[i].n=n; live+=n; ++requests;
        if (live>peak) peak=live;
        return p;
    }
    _exit(78);
}
void *malloc(size_t n) { return record(__libc_malloc(n), n); }
void *calloc(size_t k,size_t n) { void *p=__libc_calloc(k,n); return record(p,k*n); }
void free(void *p) { forget(p); __libc_free(p); }
void *realloc(void *p,size_t n) {
    void *v=__libc_realloc(p,n);
    if (v || !n) forget(p);
    return record(v,n);
}
void *memalign(size_t a,size_t n) { return record(__libc_memalign(a,n),n); }
void *aligned_alloc(size_t a,size_t n) { return record(__libc_memalign(a,n),n); }
int posix_memalign(void **out,size_t a,size_t n) {
    if (a<sizeof(void*) || (a & (a-1))) return EINVAL;
    void *p=__libc_memalign(a,n);
    if (!p) return ENOMEM;
    *out=record(p,n); return 0;
}
'''

C = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#ifdef PROFILE
HEAP_HOOKS
#else
static size_t live, peak, requests;
#endif
extern void *OQS_SIG_new(const char *);
extern void OQS_SIG_free(void *);
extern int OQS_SIG_keypair(const void *,unsigned char *,unsigned char *);
extern int OQS_SIG_sign(const void *,unsigned char *,size_t *,const unsigned char *,size_t,const unsigned char *);
extern int OQS_SIG_verify(const void *,const unsigned char *,size_t,const unsigned char *,size_t,const unsigned char *);
extern void schn_init(void), schn_sign(const unsigned char *,unsigned char *);
extern int schn_verify(const unsigned char *,const unsigned char *);
static void *algorithm;
static unsigned char *sk,*pk,*sig, schn[64], deposit[32], sweep[32];
static size_t siglen,capacity;
static int with_schn,with_pq,probe,sign_rc;
static atomic_int ready,scanned;
static long long elapsed;
static long long now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)) abort();
    return (long long)t.tv_sec*1000000000LL+t.tv_nsec;
}
static void *worker(void *arg) {
    (void)arg;
#ifdef PROFILE
    tracing=1;
    if (probe) {
        void *a=malloc(111), *b=calloc(3,100);
        if (!a || !b) abort();
        a=realloc(a,500); if (!a) abort();
        free(a); free(b);
    }
#else
    long long start=now();
#endif
    if (with_schn) schn_sign(deposit,schn);
    if (with_pq) sign_rc=OQS_SIG_sign(algorithm,sig,&siglen,sweep,32,sk);
#ifdef PROFILE
    tracing=0;
#else
    elapsed=now()-start;
#endif
    atomic_store(&ready,1);
    while (!atomic_load(&scanned)) { }
    return NULL;
}
int main(int argc,char **argv) {
    if (argc!=9) return 2;
    struct rlimit limit={0,0}; if (setrlimit(RLIMIT_CORE,&limit)) return 2;
    const char *mode=argv[1];
    with_schn=!strcmp(mode,"schnorr") || !strcmp(mode,"pair");
    with_pq=!strcmp(mode,"pq") || !strcmp(mode,"pair");
    probe=!strcmp(mode,"probe");
    if (!with_schn && !with_pq && !probe && strcmp(mode,"idle")) return 2;
    size_t budget=strtoul(argv[3],NULL,10), page=(size_t)sysconf(_SC_PAGESIZE);
    int sample=atoi(argv[7]); unsigned char paint=(unsigned char)atoi(argv[8]);
    deposit[0]=0x44; sweep[0]=0x53; deposit[31]=sweep[31]=(unsigned char)sample;
    if (with_schn) schn_init();
    if (with_pq) {
        algorithm=OQS_SIG_new(argv[2]); capacity=strtoul(argv[6],NULL,10);
        pk=malloc(strtoul(argv[4],NULL,10)); sk=malloc(strtoul(argv[5],NULL,10)); sig=malloc(capacity);
        if (!algorithm || !pk || !sk || !sig || OQS_SIG_keypair(algorithm,pk,sk)) return 3;
    }
    if (!page || budget%page) return 4;
    unsigned char *map=mmap(NULL,budget+2*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (map==MAP_FAILED) return 4;
    unsigned char *stack=map+page;
    if (mprotect(stack,budget,PROT_READ|PROT_WRITE)) return 4;
    memset(stack,paint,budget);
    pthread_attr_t attr; pthread_t tid;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr,0) ||
        pthread_attr_setstack(&attr,stack,budget) || pthread_create(&tid,&attr,worker,NULL)) return 4;
    while (!atomic_load(&ready)) sched_yield();
    size_t i=0; while (i<budget && stack[i]==paint) ++i;
    atomic_store(&scanned,1);
    if (pthread_join(tid,NULL)) return 4;
    if (sign_rc) return 5;
    if (with_schn) {
        if (!schn_verify(deposit,schn)) return 6;
        deposit[1]^=1; if (schn_verify(deposit,schn)) return 6;
    }
    if (with_pq) {
        if (!siglen || siglen>capacity || OQS_SIG_verify(algorithm,sweep,32,sig,siglen,pk)) return 7;
        sweep[1]^=1; if (!OQS_SIG_verify(algorithm,sweep,32,sig,siglen,pk)) return 7;
    }
    printf("%zu %zu %zu %zu %lld %zu\n",budget-i,peak,live,requests,elapsed,siglen+64*with_schn);
    if (with_pq) { OQS_SIG_free(algorithm); free(sig); free(sk); free(pk); }
    pthread_attr_destroy(&attr); munmap(map,budget+2*page); return 0;
}
'''

FIELDS = ('touched_stack_bytes', 'peak_observed_heap_bytes', 'retained_observed_heap_bytes', 'heap_requests', 'thread_ns', 'signature_bytes')

def run_trial(exe, mode, scheme, lengths, budget, sample, paint, allow_signal=False):
    args = list(map(str, (exe, mode, scheme, budget, *lengths, sample, paint)))
    p = subprocess.run(args, capture_output=True, text=True, timeout=90)
    row = dict(stack_budget=budget, sample=sample, paint=paint)
    if allow_signal and p.returncode in (-signal.SIGSEGV, -signal.SIGBUS):
        return dict(row, outcome='process_signal', signal=-p.returncode)
    if p.returncode:
        raise RuntimeError(f'{mode} at {budget} B: exit {p.returncode}, {p.stderr[-1000:]}')
    values = list(map(int, p.stdout.strip().splitlines()[-1].split()))
    return dict(row, outcome='verified', **dict(zip(FIELDS, values, strict=True)))

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def version(command):
    return subprocess.check_output(command, text=True).splitlines()[0]

def build(tmp, lib):
    crate = tmp / 'secp'
    (crate / 'src').mkdir(parents=True)
    (crate / 'Cargo.toml').write_text('[package]\nname="signbench"\nversion="0.1.0"\nedition="2021"\n[lib]\ncrate-type=["cdylib"]\n[dependencies]\nsecp256k1="=0.29.1"\n')
    (crate / 'src/lib.rs').write_text(RUST)
    subprocess.run(['cargo','build','--release','--offline','--target-dir',str(tmp/'target')], cwd=crate, check=True)
    native = tmp / 'target/release'
    src = tmp / 'panel.c'
    src.write_text(C.replace('HEAP_HOOKS', HEAP))
    for name, flags in [('profile',['-DPROFILE','-fno-builtin','-Wl,--export-dynamic']), ('latency',[])]:
        subprocess.run(['cc','-std=gnu11','-O2','-pthread',*flags,str(src),str(lib),'-L'+str(native),'-lsignbench','-Wl,-rpath,'+str(native),'-Wl,-rpath,'+str(lib.parent),'-o',str(tmp/name)], check=True)
    return sha(crate / 'Cargo.lock')

def summarize(data):
    result = {}
    for name, mode in MODES.items():
        panel = data['panels'][name]
        profile, timing = panel['profile'], panel['latency']
        assert [(r['stack_budget'],r['paint']) for r in profile] == [(b,p) for b in BUDGETS for p in (165,90)]
        successful = []
        for r in profile:
            if r['outcome']=='process_signal':
                assert r['stack_budget']<max(BUDGETS) and r['signal'] in (signal.SIGSEGV,signal.SIGBUS)
                continue
            assert r['outcome']=='verified' and 0<r['touched_stack_bytes']<=r['stack_budget']
            assert r['peak_observed_heap_bytes']>=r['retained_observed_heap_bytes']>=0
            successful.append(r)
        assert len(timing)==REPEATS and [r['sample'] for r in timing]==list(range(REPEATS))
        expected = (64 if mode in ('pair','schnorr') else 0) + (panel['pq_lengths'][2] if mode in ('pair','pq') else 0)
        assert all(r['signature_bytes']==expected for r in successful+timing)
        assert all(r['outcome']=='verified' and r['thread_ns']>0 and r['stack_budget']==max(BUDGETS) for r in timing)
        largest = [r for r in successful if r['stack_budget']==max(BUDGETS)]
        assert len(largest)==2
        result[name] = dict(smallest_budget_passing_both_paints=min(b for b in BUDGETS if sum(r['stack_budget']==b for r in successful)==2), touched_stack_at_1MiB=max(r['touched_stack_bytes'] for r in largest), observed_heap_peak_at_1MiB=max(r['peak_observed_heap_bytes'] for r in largest), median_sign_thread_ns=statistics.median(r['thread_ns'] for r in timing))
    return result

def validate(data):
    assert data['schema']==1 and set(data['panels'])==set(MODES)
    for r in data['controls']['idle']:
        assert r['outcome']=='verified' and r['heap_requests']==r['peak_observed_heap_bytes']==0
    probe=data['controls']['allocation_probe']
    assert (probe['peak_observed_heap_bytes'],probe['retained_observed_heap_bytes'],probe['heap_requests'])==(800,0,3)
    assert data['summary']==summarize(data)

def measure():
    import oqs
    if platform.machine()!='x86_64' or platform.libc_ver()[0]!='glibc':
        raise RuntimeError('This stack and allocation probe requires Linux x86-64 with glibc')
    cpu=min(os.sched_getaffinity(0)); os.sched_setaffinity(0,{cpu})
    paths={Path(line.split()[-1]).resolve() for line in Path('/proc/self/maps').read_text().splitlines() if '/liboqs.so' in line}
    if len(paths)!=1: raise RuntimeError(f'Expected one loaded liboqs: {paths}')
    lib=paths.pop(); enabled=set(oqs.get_enabled_sig_mechanisms())
    slh=next((s for s in ('SLH_DSA_PURE_SHA2_128S','SLH-DSA-SHA2-128s','SLH-DSA-pure-SHA2-128s') if s in enabled),None)
    schemes={'ml_dsa_44':'ML-DSA-44','sit_0103_one_deposit':'ML-DSA-44','schnorr':'unused','falcon_padded_512':'Falcon-padded-512','slh_sha2_128s':slh}
    assert all(s in enabled for s in schemes.values() if s!='unused')
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td); lock=build(tmp,lib); prof=tmp/'profile'; timer=tmp/'latency'
        controls={'idle':[run_trial(prof,'idle','unused',(0,0,0),max(BUDGETS),0,p) for p in (165,90)],'allocation_probe':run_trial(prof,'probe','unused',(0,0,0),max(BUDGETS),0,165)}
        panels={}
        for name, mode in MODES.items():
            s=schemes[name]; sizes=[0,0,0]
            if mode!='schnorr':
                with oqs.Signature(s) as signer:
                    sizes=[signer.details[k] for k in ('length_public_key','length_secret_key','length_signature')]
            panels[name]=dict(scheme=s,mode=mode,pq_lengths=sizes,profile=[],latency=[])
            for b in BUDGETS:
                for paint in (165,90):
                    panels[name]['profile'].append(run_trial(prof,mode,s,sizes,b,0,paint,b<max(BUDGETS)))
        names=list(MODES)
        for j in range(REPEATS):
            order=names[j%len(names):]+names[:j%len(names)]
            for name in order if j%2==0 else reversed(order):
                p=panels[name]; p['latency'].append(run_trial(timer,p['mode'],p['scheme'],p['pq_lengths'],max(BUDGETS),j,165))
        data=dict(schema=1,cpu=cpu,host=platform.platform(),cpu_model=next(x.split(':',1)[1].strip() for x in Path('/proc/cpuinfo').read_text().splitlines() if x.startswith('model name')),cc=version(['cc','--version']),rustc=version(['rustc','--version']),liboqs=str(lib),liboqs_sha256=sha(lib),cargo_lock_sha256=lock,source_sha256=sha(__file__),controls=controls,panels=panels,scope='Fresh process per trial. Key generation and context setup precede the first worker sign. Static 32-byte digest fixtures separate deposit and sweep roles. The pair signs Schnorr first. Stack paint includes pthread startup and instrumentation. Heap counts successful interposed glibc requests on the signing thread, excluding preallocated keys, outputs, contexts, direct mappings and allocator overhead. Stack and heap peaks may occur at different times. A guard-panel signal records process failure with cause unassigned. Clean latency includes signing RNG where the library uses it. Measurements describe this server build only.')
        data['summary']=summarize(data); validate(data); return data

def main():
    parser=argparse.ArgumentParser(); parser.add_argument('--check',action='store_true'); args=parser.parse_args()
    if args.check:
        data=json.loads(OUT.read_text()); validate(data); assert data['source_sha256']==sha(__file__)
    else:
        data=measure(); OUT.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w',dir=OUT.parent,delete=False) as f:
            temp=Path(f.name)
            try:
                json.dump(data,f,indent=2,allow_nan=False); f.write('\n'); f.flush(); os.fsync(f.fileno())
            except BaseException:
                temp.unlink(missing_ok=True); raise
        try:
            validate(json.loads(temp.read_text())); os.replace(temp,OUT)
        finally:
            temp.unlink(missing_ok=True)
    print(json.dumps(dict(status='PASS',action='check' if args.check else 'measure',dataset=str(OUT),sha256=sha(OUT),summary=data['summary'])))

if __name__=='__main__':
    main()
