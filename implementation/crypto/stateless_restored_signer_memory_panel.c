/* Linux/glibc host measurements for signing after expanded-key restore. */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <ctype.h>
#include <errno.h>
#include <malloc.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/utsname.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

static void require(int ok, const char *reason) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", reason); exit(1); }
}

/* glibc entry points avoid recursion during dynamic loader startup. Count
   requested bytes of allocations born inside the measured thread/interval. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
struct allocation { void *ptr; size_t size; };
static _Thread_local struct allocation live[2048];
static _Thread_local size_t used, current, peak, events;
static _Thread_local int tracking;

static void record(void *ptr, size_t size) {
    if (!ptr) return;
    if (used == sizeof(live)/sizeof(live[0]) || SIZE_MAX-current < size) _exit(81);
    live[used++] = (struct allocation){ptr, size};
    current += size;
    if (current > peak) peak = current;
    ++events;
}
static size_t find_slot(void *ptr) {
    for (size_t i = 0; i < used; ++i) if (live[i].ptr == ptr) return i;
    return used;
}
static void forget(size_t i) {
    if (i < used) { current -= live[i].size; live[i] = live[--used]; }
}
static void begin_heap(void) { used = current = peak = events = 0; tracking = 1; }
void *malloc(size_t size) {
    void *p = __libc_malloc(size); if (tracking) record(p, size); return p;
}
void *calloc(size_t n, size_t size) {
    void *p = __libc_calloc(n, size); if (tracking && p) record(p, n*size); return p;
}
void free(void *p) {
    if (tracking && p) forget(find_slot(p));
    __libc_free(p);
}
void *realloc(void *p, size_t size) {
    if (!tracking) return __libc_realloc(p, size);
    size_t slot = find_slot(p);
    void *q = __libc_realloc(p, size);
    if (q || size == 0) forget(slot);
    record(q, size); return q;
}
void *memalign(size_t alignment, size_t size) {
    void *p = __libc_memalign(alignment, size); if (tracking) record(p, size); return p;
}
void *aligned_alloc(size_t alignment, size_t size) { return memalign(alignment, size); }
int posix_memalign(void **out, size_t alignment, size_t size) {
    if (alignment < sizeof(void *) || (alignment & (alignment-1))) return EINVAL;
    int saved = errno;
    void *p = memalign(alignment, size);
    errno = saved;
    if (!p) return ENOMEM;
    *out = p; return 0;
}

static OQS_SIG *scheme;
static uint8_t *restored, *signature;
static uint8_t payment[32];
static size_t signature_size;
static OQS_STATUS sign_status;
static void sign_payment(void) {
    signature_size = 0;
    sign_status = OQS_SIG_sign(scheme, signature, &signature_size, payment, sizeof(payment), restored);
}
static void check_signature(const uint8_t *pk) {
    require(sign_status == OQS_SUCCESS && signature_size && signature_size <= scheme->length_signature, "sign");
    require(OQS_SIG_verify(scheme, payment, sizeof(payment), signature, signature_size, pk) == OQS_SUCCESS, "payment verification");
    uint8_t other[sizeof(payment)]; memcpy(other, payment, sizeof(other)); other[31] ^= 1;
    require(OQS_SIG_verify(scheme, other, sizeof(other), signature, signature_size, pk) != OQS_SUCCESS, "wrong payment accepted");
}

static void empty_call(void) {}
static __attribute__((noinline)) void known_stack(void) {
    volatile unsigned char probe[32768];
    for (size_t i = 0; i < sizeof(probe); ++i) probe[i] = (unsigned char)i;
}
static size_t watermark(void (*fn)(void), unsigned char paint) {
    const size_t capacity = 16u*1024u*1024u;
    long page = sysconf(_SC_PAGESIZE); require(page > 0, "page size");
    size_t span = capacity+2*(size_t)page;
    unsigned char *map = mmap(NULL, span, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    require(map != MAP_FAILED, "stack mapping");
    unsigned char *stack = map+page;
    require(mprotect(stack, capacity, PROT_READ|PROT_WRITE) == 0, "stack guard");
    memset(stack, paint, capacity);
    ucontext_t caller, callee;
    require(getcontext(&callee) == 0, "getcontext");
    callee.uc_stack.ss_sp = stack; callee.uc_stack.ss_size = capacity; callee.uc_stack.ss_flags = 0;
    callee.uc_link = &caller; makecontext(&callee, fn, 0);
    require(swapcontext(&caller, &callee) == 0, "swapcontext");
    size_t untouched = 0;
    while (untouched < capacity && stack[untouched] == paint) ++untouched;
    require(untouched >= (size_t)page && untouched < capacity, "stack bounds or growth direction");
    require(munmap(map, span) == 0, "unmap"); return capacity-untouched;
}
static uint64_t thread_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec*1000000000ULL+(uint64_t)t.tv_nsec;
}
static size_t compact_size_len(size_t n) {
    if (n < 253) return 1;
    if (n <= UINT16_MAX) return 3;
    if (n <= UINT32_MAX) return 5;
    return 9;
}
static int same_spelling(const char *a, const char *b) {
    for (;;) {
        while (*a && !isalnum((unsigned char)*a)) ++a;
        while (*b && !isalnum((unsigned char)*b)) ++b;
        if (tolower((unsigned char)*a) != tolower((unsigned char)*b)) return 0;
        if (!*a) return 1;
        ++a; ++b;
    }
}
static const char *resolve(const char *wanted, const char *alias) {
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier(i);
        if (name && (same_spelling(name,wanted) || (alias && same_spelling(name,alias))) && OQS_SIG_alg_is_enabled(name)) return name;
    }
    fprintf(stderr, "Missing required algorithm %s\n", wanted); exit(2);
}
static uint8_t *buffer(size_t n) {
    uint8_t *p = malloc(n); require(p != NULL, "fixture allocation"); return p;
}

static void profile(const char *name, unsigned family, int cpu) {
    OQS_SIG *original = OQS_SIG_new(name); require(original != NULL, "original context");
    size_t sk_bytes = original->length_secret_key, pk_bytes = original->length_public_key;
    uint8_t *pk = buffer(pk_bytes), *sk = buffer(sk_bytes), *backup = buffer(sk_bytes);
    signature = buffer(original->length_signature);
    require(OQS_SIG_keypair(original, pk, sk) == OQS_SUCCESS, "keypair");
    memcpy(backup, sk, sk_bytes);
    OQS_randombytes(payment, sizeof(payment)); payment[0] = (uint8_t)family; payment[1] = 0;
    scheme = original; restored = sk; sign_payment(); check_signature(pk);
    OQS_MEM_cleanse(sk, sk_bytes); free(sk); OQS_SIG_free(original);
    /* A fresh liboqs context is a cross-library positive control for the heap hooks. */
    begin_heap();
    OQS_SIG *calibration = OQS_SIG_new(name);
    OQS_SIG_free(calibration);
    tracking = 0;
    require(calibration != NULL && peak > 0 && events > 0 && current == 0 && used == 0, "liboqs heap hook calibration");
    size_t control_peak = peak;
    restored = buffer(sk_bytes); memcpy(restored, backup, sk_bytes);
    OQS_MEM_cleanse(backup, sk_bytes); free(backup);
    scheme = OQS_SIG_new(name); require(scheme != NULL, "restored context");
    for (unsigned round = 0; round < 3; ++round) {
        for (unsigned offset = 0; offset < 3; ++offset) {
            unsigned mode = (round+offset)%3;
            payment[1] = (uint8_t)(1+round*3+offset);
            size_t stack = 0, heap = 0, outstanding = 0, allocations = 0;
            uint64_t elapsed = 0;
            if (mode == 0) {
                const unsigned char paints[] = {0x5a, 0xa5, 0x71};
                stack = watermark(sign_payment, paints[round]);
            } else if (mode == 1) {
                begin_heap(); sign_payment(); tracking = 0;
                heap = peak; outstanding = current; allocations = events;
            } else {
                uint64_t start = thread_ns(); sign_payment(); elapsed = thread_ns()-start;
                require(elapsed > 0, "empty signing clock interval");
            }
            check_signature(pk);
            size_t framed = 1+compact_size_len(pk_bytes)+pk_bytes+compact_size_len(signature_size)+signature_size;
            printf("{\"algorithm\":\"%s\",\"cpu\":%d,\"round\":%u,\"expanded_key_B\":%zu,\"public_key_B\":%zu,\"signature_B\":%zu,\"two_item_vector_B\":%zu,\"sig_buffer_capacity_B\":%zu,", name,cpu,round,sk_bytes,pk_bytes,signature_size,framed,scheme->length_signature);
            if (mode == 0) printf("\"stack_touched_span_B\":%zu", stack);
            if (mode == 1) printf("\"tracked_peak_requested_B\":%zu,\"tracked_live_at_return_B\":%zu,\"allocation_events\":%zu,\"liboqs_control_peak_B\":%zu",heap,outstanding,allocations,control_peak);
            if (mode == 2) printf("\"sign_thread_ns\":%llu", (unsigned long long)elapsed);
            puts("}");
        }
    }
    OQS_MEM_cleanse(restored, sk_bytes); free(restored); free(signature); free(pk); OQS_SIG_free(scheme);
}
int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    cpu_set_t allowed, selected; CPU_ZERO(&allowed);
    require(sched_getaffinity(0,sizeof(allowed),&allowed) == 0, "read affinity");
    int cpu = 0; while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu,&allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "empty affinity"); CPU_ZERO(&selected); CPU_SET(cpu,&selected);
    require(sched_setaffinity(0,sizeof(selected),&selected) == 0, "pin thread");
    OQS_init(); struct utsname host; require(uname(&host) == 0, "uname");
    size_t base = watermark(empty_call,0xa5), control = watermark(known_stack,0x5a);
    require(control >= 32768 && control > base+30000, "32 KiB stack calibration");
    printf("{\"arch\":\"%s\",\"liboqs\":\"%s\",\"compiler\":\"%s\",\"empty_stack_B\":%zu,\"stack_control_B\":%zu}\n",host.machine,OQS_version(),__VERSION__,base,control);
    const char *names[] = {resolve("ML-DSA-44",NULL),resolve("Falcon-padded-512",NULL),resolve("SLH-DSA-SHA2-128s","SLH_DSA_PURE_SHA2_128S"),resolve("MAYO-2",NULL),resolve("SQIsign-p324-3",NULL)};
    for (unsigned i = 0; i < sizeof(names)/sizeof(names[0]); ++i) profile(names[i],i,cpu);
    OQS_destroy();
    puts("{\"status\":\"PASS\",\"scope\":\"One fresh key per scheme. Warm host library, fresh context, expanded-key restore in process. Stack reports deepest observed write including trampoline. Heap covers intercepted glibc allocation APIs on the signing thread, excluding existing allocations, allocator overhead, direct mappings and other threads. CPU samples use a separate call with tracking disabled. Two-item framing excludes script and transaction overhead. These observations do not bound device RAM, establish constant-time signing or authorize a spend path.\"}");
    return 0;
}
