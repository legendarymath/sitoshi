#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <ctype.h>
#include <errno.h>
#include <gnu/libc-version.h>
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

/* Linux/glibc host benchmark. The meter observes public allocation calls on
 * the signing thread. Private allocators, other threads, pre-existing caches,
 * allocator rounding and physical leakage are outside the measurement. */
static void check(int ok, const char *message) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", message); exit(1); }
}
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);

typedef struct Entry Entry;
struct Entry { uintptr_t address; size_t bytes; Entry *next; };
enum { BUCKETS = 2048, PER_SLAB = 256 };
typedef struct Slab Slab;
struct Slab { Slab *next; Entry entries[PER_SLAB]; };
typedef struct {
    Entry *bucket[BUCKETS], *spare;
    Slab *slabs;
    size_t live, peak, objects, peak_objects, calls, slab_count;
} Meter;
static _Thread_local Meter *active;

static size_t bucket_for(uintptr_t address) {
    return ((address >> 4) ^ (address >> 16)) % BUCKETS;
}
static Entry *take_entry(Meter *m) {
    if (!m->spare) {
        Slab *s = mmap(NULL, sizeof *s, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (s == MAP_FAILED) {
            static const char error[] = "FAIL: mmap for heap-meter metadata\n";
            (void)write(2, error, sizeof error - 1); _exit(91);
        }
        s->next = m->slabs; m->slabs = s; ++m->slab_count;
        for (size_t i = 0; i < PER_SLAB; ++i) {
            s->entries[i].next = m->spare; m->spare = &s->entries[i];
        }
    }
    Entry *e = m->spare; m->spare = e->next; return e;
}
static void record(void *p, size_t bytes) {
    Meter *m = active;
    if (!m || !p) return;
    size_t b = bucket_for((uintptr_t)p);
    Entry *e = take_entry(m);
    e->address = (uintptr_t)p; e->bytes = bytes;
    e->next = m->bucket[b]; m->bucket[b] = e;
    m->live += bytes; ++m->calls; ++m->objects;
    if (m->live > m->peak) m->peak = m->live;
    if (m->objects > m->peak_objects) m->peak_objects = m->objects;
}
static void forget(uintptr_t address) {
    Meter *m = active;
    if (!m || !address) return;
    Entry **slot = &m->bucket[bucket_for(address)];
    while (*slot && (*slot)->address != address) slot = &(*slot)->next;
    if (*slot) {
        Entry *e = *slot; *slot = e->next; m->live -= e->bytes;
        --m->objects; e->next = m->spare; m->spare = e;
    }
}
static void release_metadata(Meter *m) {
    Slab *s = m->slabs;
    while (s) { Slab *next = s->next; munmap(s, sizeof *s); s = next; }
}
void *malloc(size_t n) { void *p = __libc_malloc(n); record(p,n); return p; }
void *calloc(size_t n, size_t w) {
    void *p = __libc_calloc(n,w); if (p) record(p,n*w); return p;
}
void free(void *p) { forget((uintptr_t)p); __libc_free(p); }
void *realloc(void *p, size_t n) {
    uintptr_t old = (uintptr_t)p;
    void *q = __libc_realloc(p,n);
    if (q || !n) forget(old); /* glibc frees a non-null p on realloc(p,0). */
    record(q,n); return q;
}
void *memalign(size_t a, size_t n) {
    void *p = __libc_memalign(a,n); record(p,n); return p;
}
void *aligned_alloc(size_t a, size_t n) {
    if (!a || (a & (a-1))) { errno = EINVAL; return NULL; }
    return memalign(a,n);
}
int posix_memalign(void **out, size_t a, size_t n) {
    if (a < sizeof(void *) || (a & (a-1))) return EINVAL;
    int saved = errno; void *p = memalign(a,n); errno = saved;
    if (!p) return ENOMEM;
    *out = p; return 0;
}

static void heap_control(void) {
    enum { COUNT = 8192 };
    void **items = calloc(COUNT,sizeof *items);
    check(items != NULL,"heap control buffer");
    Meter m = {0}; active = &m;
    for (unsigned wave = 0; wave < 2; ++wave) {
        for (size_t i = 0; i < COUNT; ++i) {
            items[i] = malloc(19); check(items[i] != NULL,"control malloc");
        }
        check(m.live == COUNT*19 && m.objects == COUNT,"simultaneous live bytes");
        for (size_t i = COUNT; i; --i) free(items[i-1]);
        check(!m.live && !m.objects,"control frees");
    }
    check(m.slab_count == COUNT/PER_SLAB && m.calls == 2*COUNT,"entry recycling");
    void *p = OQS_MEM_malloc(111);
    check(p && m.live == 111,"allocation from linked liboqs visible");
    OQS_MEM_insecure_free(p);
    check(!m.objects,"liboqs free visible");
    p = calloc(7,9); check(p && m.live == 63,"calloc accounting");
    p = realloc(p,257); check(p && m.live == 257 && m.objects == 1,"realloc accounting");
    free(p);
    check(posix_memalign(&p,64,113) == 0 && m.live == 113 && !((uintptr_t)p%64),"aligned allocation");
    free(p); active = NULL;
    check(!m.live && !m.objects && m.peak == COUNT*19,"heap control peak");
    release_metadata(&m); free(items);
}

typedef struct {
    OQS_SIG *alg;
    const uint8_t *sk, *msg;
    uint8_t *sig;
    size_t siglen;
    int measured, control, rc;
    uintptr_t low, high;
    size_t touched;
    uint64_t ns;
    Meter meter;
} Job;
static inline __attribute__((always_inline)) uintptr_t stack_pointer(void) {
    uintptr_t sp;
#if defined(__x86_64__)
    __asm__ volatile("mov %%rsp,%0" : "=r"(sp));
#elif defined(__aarch64__)
    __asm__ volatile("mov %0,sp" : "=r"(sp));
#else
#error This stack probe needs a supported downward-growing Linux ABI.
#endif
    return sp;
}
static __attribute__((noinline)) void stack_control(void) {
    volatile unsigned char frame[8192];
    for (size_t i = 0; i < sizeof frame; i += 32) frame[i] = 0x39;
    frame[sizeof frame-1] = 0x39;
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t) == 0,"thread clock");
    return (uint64_t)t.tv_sec*UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static void *worker(void *arg) {
    Job *j = arg;
    (void)cpu_ns(); /* Resolve the clock before painting unused stack. */
    uintptr_t sp = stack_pointer();
    check(sp > j->low + 16384 && sp < j->high,"worker stack bounds");
    uintptr_t cut = sp - 512; /* Leave the ABI red zone and a margin untouched. */
    for (uintptr_t i = j->low; i < cut; ++i) *(volatile uint8_t *)i = 0xa5;
    uint64_t start = cpu_ns();
    active = j->measured ? &j->meter : NULL;
    if (j->control) stack_control();
    else j->rc = OQS_SIG_sign(j->alg,j->sig,&j->siglen,j->msg,32,j->sk);
    active = NULL;
    j->ns = cpu_ns() - start;
    uintptr_t first = j->low;
    while (first < cut && *(volatile const uint8_t *)first == 0xa5) ++first;
    j->touched = first == cut ? 0 : sp-first;
    return NULL;
}
static void on_guarded_stack(Job *j) {
    const size_t cap = 8u << 20;
    long page = sysconf(_SC_PAGESIZE); check(page > 0,"page size");
    size_t total = cap + 2*(size_t)page;
    uint8_t *map = mmap(NULL,total,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    check(map != MAP_FAILED,"guarded mapping");
    uint8_t *base = map+page;
    check(!mprotect(base,cap,PROT_READ|PROT_WRITE),"stack protection");
    j->low = (uintptr_t)base; j->high = j->low+cap;
    pthread_attr_t attr; pthread_t thread;
    check(!pthread_attr_init(&attr),"thread attributes");
    check(!pthread_attr_setstack(&attr,base,cap),"set stack");
    check(!pthread_create(&thread,&attr,worker,j),"start worker");
    check(!pthread_join(thread,NULL),"join worker");
    pthread_attr_destroy(&attr); munmap(map,total);
}
static int pin_core(void) {
    cpu_set_t allowed, one;
    check(!sched_getaffinity(0,sizeof allowed,&allowed),"read affinity");
    int core = 0;
    while (core < CPU_SETSIZE && !CPU_ISSET(core,&allowed)) ++core;
    check(core < CPU_SETSIZE,"available core"); CPU_ZERO(&one); CPU_SET(core,&one);
    check(!sched_setaffinity(0,sizeof one,&one),"pin core"); return core;
}
static int same_label(const char *a, const char *b) {
    while (*a || *b) {
        while (*a && !isalnum((unsigned char)*a)) ++a;
        while (*b && !isalnum((unsigned char)*b)) ++b;
        if (!*a || !*b) return *a == *b;
        if (tolower((unsigned char)*a++) != tolower((unsigned char)*b++)) return 0;
    }
    return 1;
}
static OQS_SIG *open_scheme(const char *name) {
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *s = OQS_SIG_alg_identifier(i);
        int match = same_label(s,name) || (same_label(name,"SLH-DSA-SHA2-128s") && same_label(s,"SLH-DSA-pure-SHA2-128s"));
        if (match && OQS_SIG_alg_is_enabled(s)) return OQS_SIG_new(s);
    }
    fprintf(stderr,"Missing enabled liboqs scheme: %s\n",name); return NULL;
}
int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    int core = pin_core(); OQS_init(); heap_control();
    Job control = {.control=1}; on_guarded_stack(&control);
    check(control.touched >= 8000 && control.touched <= 16384,"known stack frame watermark");
    printf("{\"event\":\"controls\",\"cpu\":%d,\"glibc\":\"%s\",\"liboqs\":\"%s\",\"stack_control_span_B\":%zu,\"heap_control_peak_B\":%u}\n",core,gnu_get_libc_version(),OQS_version(),control.touched,8192u*19u);
    const char *names[] = {"Falcon-padded-512","ML-DSA-44","SLH-DSA-SHA2-128s","MAYO-1","SQIsign-p324-3"};
    unsigned rows = 0;
    for (size_t a = 0; a < sizeof names/sizeof *names; ++a) {
        OQS_SIG *alg = open_scheme(names[a]); check(alg != NULL,"requested panel member");
        uint8_t *pk = malloc(alg->length_public_key), *sk = malloc(alg->length_secret_key);
        uint8_t *sig = malloc(alg->length_signature); check(pk && sk && sig,"caller buffers");
        for (unsigned key = 0; key < 2; ++key) {
            uint8_t msg[32] = {0}; msg[0] = (uint8_t)a; msg[1] = (uint8_t)key;
            check(OQS_SIG_keypair(alg,pk,sk) == OQS_SUCCESS,"fresh keypair");
            for (unsigned pass = 0; pass < 2; ++pass) {
                Job j = {.alg=alg,.sk=sk,.msg=msg,.sig=sig,.measured=(int)(pass^key)};
                on_guarded_stack(&j);
                check(j.rc == OQS_SUCCESS && j.siglen && j.siglen <= alg->length_signature,"sign");
                check(OQS_SIG_verify(alg,msg,sizeof msg,sig,j.siglen,pk) == OQS_SUCCESS,"ordinary verify");
                printf("{\"scheme\":\"%s\",\"key\":%u,\"heap_meter\":%s,\"sig_B\":%zu,\"pk_B\":%zu,\"sk_msg_sig_capacity_B\":%zu,\"observed_stack_span_B\":%zu,\"sign_thread_ns\":%" PRIu64,alg->method_name,key,j.measured?"true":"false",j.siglen,alg->length_public_key,alg->length_secret_key+sizeof msg+alg->length_signature,j.touched,j.ns);
                if (j.measured) printf(",\"peak_requested_heap_B\":%zu,\"live_at_return_B\":%zu,\"peak_live_objects\":%zu,\"allocation_calls\":%zu",j.meter.peak,j.meter.live,j.meter.peak_objects,j.meter.calls);
                puts("}"); release_metadata(&j.meter); ++rows;
            }
        }
        OQS_MEM_cleanse(sk,alg->length_secret_key); free(sk); free(pk); free(sig); OQS_SIG_free(alg);
    }
    OQS_destroy(); check(rows == 20,"complete panel");
    puts("{\"status\":\"PASS\",\"verified_signatures\":20,\"scope\":\"glibc host; stack span observed below caller SP, including clocks and hooks; heap counts successful public allocations on the signing thread; stack and heap peaks may occur at different times\"}");
    return 0;
}
