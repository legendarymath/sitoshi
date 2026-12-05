/* Linux/glibc host benchmark. Build with and without TRACE_HEAP. */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

static void check(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", what); exit(1); }
}

#ifdef TRACE_HEAP
/* The table is observer storage outside the worker stack. Only the worker's
   measured interval writes it. Count requested bytes, including alignment API
   requests. Allocations internal to a private allocator are outside scope. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
static _Thread_local int armed;
static struct allocation { void *ptr; size_t bytes; } records[4096];
static size_t used, live, peak, alloc_calls;

static void add(void *p, size_t bytes) {
    if (!armed || !p) return;
    if (used == sizeof(records)/sizeof(records[0]) || bytes > SIZE_MAX-live) _exit(91);
    records[used++] = (struct allocation){p, bytes};
    live += bytes;
    if (live > peak) peak = live;
    ++alloc_calls;
}
static void drop(void *p) {
    if (!armed || !p) return;
    for (size_t i=0; i<used; ++i) {
        if (records[i].ptr == p) {
            live -= records[i].bytes;
            records[i] = records[--used];
            return;
        }
    }
}
void *malloc(size_t n) { void *p=__libc_malloc(n); add(p,n); return p; }
void *calloc(size_t n, size_t s) { void *p=__libc_calloc(n,s); if (p) add(p,n*s); return p; }
void free(void *p) { drop(p); __libc_free(p); }
void *realloc(void *p, size_t n) {
    void *q=__libc_realloc(p,n);
    if (q || !n) { drop(p); add(q,n); }
    return q;
}
void *memalign(size_t a, size_t n) { void *p=__libc_memalign(a,n); add(p,n); return p; }
void *aligned_alloc(size_t a, size_t n) { return memalign(a,n); }
int posix_memalign(void **out, size_t a, size_t n) {
    if (a < sizeof(void *) || (a & (a-1))) return EINVAL;
    int saved=errno;
    void *p=__libc_memalign(a,n);
    errno=saved;
    if (!p) return ENOMEM;
    *out=p; add(p,n); return 0;
}
#endif

struct sample {
    OQS_SIG *scheme;
    uint8_t *secret, *signature;
    uint8_t message[32];
    size_t siglen, written_depth, heap_peak, heap_end, calls;
    unsigned char *stack;
    size_t capacity;
    int control;
    OQS_STATUS status;
    uint64_t ns;
};

static uint64_t cpu_ns(void) {
    struct timespec t;
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return (uint64_t)t.tv_sec*UINT64_C(1000000000)+(uint64_t)t.tv_nsec;
}

static void *work(void *arg) {
    struct sample *s=arg;
#ifdef TRACE_HEAP
    used=live=peak=alloc_calls=0;
#endif
    uint64_t start=cpu_ns();
#ifdef TRACE_HEAP
    armed=1;
#endif
    if (s->control) {
        /* Two live allocations exercise allocation, accounting and release. */
        void *a=malloc(1234), *b=NULL;
        check(a && !posix_memalign(&b,64,678),"allocation control");
        memset(a,3,1234); memset(b,7,678); free(a); free(b);
    } else {
        s->status=OQS_SIG_sign(s->scheme,s->signature,&s->siglen,s->message,sizeof(s->message),s->secret);
    }
#ifdef TRACE_HEAP
    armed=0;
    s->heap_peak=peak; s->heap_end=live; s->calls=alloc_calls;
#endif
    s->ns=cpu_ns()-start;
    /* Scan before pthread teardown can discard pages. This measures writes,
       including pthread startup and the observer, on a downward-growing stack. */
    const volatile unsigned char *p=s->stack;
    size_t i=0;
    while (i<s->capacity && p[i]==0xa5) ++i;
    s->written_depth=s->capacity-i;
    return NULL;
}

static void run_thread(struct sample *s) {
    const size_t cap=16u*1024u*1024u;
    long pg=sysconf(_SC_PAGESIZE); check(pg>0,"page size");
    size_t guard=(size_t)pg;
    unsigned char *map=mmap(NULL,cap+2*guard,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    check(map!=MAP_FAILED,"stack map");
    s->stack=map+guard; s->capacity=cap;
    check(!mprotect(s->stack,cap,PROT_READ|PROT_WRITE),"stack protection");
    memset(s->stack,0xa5,cap);
    pthread_attr_t attr; pthread_t worker;
    check(!pthread_attr_init(&attr),"pthread attributes");
    check(!pthread_attr_setstack(&attr,s->stack,cap),"pthread stack");
    check(!pthread_create(&worker,&attr,work,s),"pthread create");
    check(!pthread_join(worker,NULL),"pthread join");
    check(!pthread_attr_destroy(&attr),"pthread attr destroy");
    /* The signing stack can contain ephemeral key material. */
    explicit_bzero(s->stack,cap);
    check(!munmap(map,cap+2*guard),"stack release");
    s->stack=NULL;
}

static const char *resolve(const char *a, const char *b) {
    for (size_t i=0; i<OQS_SIG_alg_count(); ++i) {
        const char *name=OQS_SIG_alg_identifier(i);
        char norm[128]; size_t j=0;
        for (const unsigned char *p=(const unsigned char *)name; *p; ++p) {
            if (isalnum(*p) && j+1<sizeof(norm)) norm[j++]=(char)tolower(*p);
        }
        norm[j]=0;
        if ((!strcmp(norm,a) || (b && !strcmp(norm,b))) && OQS_SIG_alg_is_enabled(name)) return name;
    }
    fprintf(stderr,"Missing enabled liboqs algorithm %s\n",a); exit(2);
}

static int compare_ns(const void *a,const void *b) {
    uint64_t x=*(const uint64_t *)a,y=*(const uint64_t *)b;
    return (x>y)-(x<y);
}

static void measure(const char *name,const char *peer_name) {
    OQS_SIG *alg=OQS_SIG_new(name), *peer=peer_name?OQS_SIG_new(peer_name):NULL;
    check(alg && (!peer_name || peer),"algorithm context");
    if (peer) check(peer->length_public_key==alg->length_public_key && peer->length_signature==alg->length_signature,"UOV peer buffer compatibility");
    uint8_t *pk=malloc(alg->length_public_key), *sk=malloc(alg->length_secret_key), *sig=malloc(alg->length_signature);
    check(pk && sk && sig,"caller buffers");
    check(OQS_SIG_keypair(alg,pk,sk)==OQS_SUCCESS,"keypair");
    struct sample s={.scheme=alg,.secret=sk,.signature=sig};
#ifdef TRACE_HEAP
    const unsigned rounds=5;
    const char *mode="interposed_memory";
#else
    const unsigned rounds=9;
    const char *mode="plain_timing";
#endif
    uint64_t times[9];
    printf("{\"scheme\":\"%s\",\"mode\":\"%s\",\"pk_bytes\":%zu,\"secret_key_bytes\":%zu,\"message_bytes\":32,\"signature_capacity\":%zu,\"samples\":[",name,mode,alg->length_public_key,alg->length_secret_key,alg->length_signature);
    for (unsigned i=0; i<rounds; ++i) {
        s.message[0]=(uint8_t)(i+1); s.siglen=0; run_thread(&s);
        check(s.status==OQS_SUCCESS && s.siglen>0 && s.siglen<=alg->length_signature,"signature");
        check(OQS_SIG_verify(alg,s.message,sizeof(s.message),sig,s.siglen,pk)==OQS_SUCCESS,"stock verification");
        if (peer) check(OQS_SIG_verify(peer,s.message,sizeof(s.message),sig,s.siglen,pk)==OQS_SUCCESS,"other UOV format verification");
        s.message[31]^=1;
        check(OQS_SIG_verify(alg,s.message,sizeof(s.message),sig,s.siglen,pk)!=OQS_SUCCESS,"changed message");
        s.message[31]^=1;
        times[i]=s.ns;
        printf("%s{\"signature_bytes\":%zu",i?",":"",s.siglen);
#ifdef TRACE_HEAP
        printf(",\"written_stack_depth\":%zu,\"observed_heap_peak\":%zu,\"observed_heap_at_return\":%zu,\"observed_allocations\":%zu",s.written_depth,s.heap_peak,s.heap_end,s.calls);
#else
        printf(",\"thread_cpu_ns\":%" PRIu64,s.ns);
#endif
        putchar('}');
    }
    putchar(']');
#ifndef TRACE_HEAP
    qsort(times,rounds,sizeof(times[0]),compare_ns);
    printf(",\"median_sign_ns\":%" PRIu64,times[rounds/2]);
#endif
    printf(",\"cross_verifier\":\"%s\",\"status\":\"PASS\"}\n",peer_name?peer_name:"none"); fflush(stdout);
    OQS_MEM_secure_free(sk,alg->length_secret_key); free(pk); free(sig);
    if (peer) OQS_SIG_free(peer);
    OQS_SIG_free(alg);
}

int main(void) {
    cpu_set_t allowed,one; CPU_ZERO(&allowed); CPU_ZERO(&one);
    check(!sched_getaffinity(0,sizeof(allowed),&allowed),"CPU affinity");
    int cpu=0; while (cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&allowed)) ++cpu;
    check(cpu<CPU_SETSIZE,"available CPU"); CPU_SET(cpu,&one);
    check(!sched_setaffinity(0,sizeof(one),&one),"pin CPU");
    OQS_init();
    struct sample control={.control=1}; run_thread(&control);
#ifdef TRACE_HEAP
    check(control.heap_peak==1912 && !control.heap_end && control.calls==2,"heap control totals");
    /* Also test interposition across the linked liboqs shared-object boundary. */
    used=live=peak=alloc_calls=0; armed=1;
    OQS_SIG *probe=OQS_SIG_new("ML-DSA-44");
    armed=0; check(probe && alloc_calls>0,"liboqs allocation visibility"); OQS_SIG_free(probe);
#endif
    printf("{\"cpu\":%d,\"liboqs\":\"%s\",\"control_written_stack_depth\":%zu}\n",cpu,OQS_version(),control.written_depth);
    const char *expanded=resolve("ovispkc",NULL), *compact=resolve("ovispkcskc",NULL);
    measure(expanded,compact); measure(compact,expanded);
    measure(resolve("falconpadded512",NULL),NULL);
    measure(resolve("mldsa44",NULL),NULL);
    measure(resolve("slhdsapuresha2128s","slhdsasha2128s"),NULL);
    OQS_destroy();
    return 0;
}
