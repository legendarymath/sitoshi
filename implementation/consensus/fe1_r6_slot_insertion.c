/* Measure FE-1 evaluation-slot payload insertion on Linux. */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/utsname.h>
#include <time.h>
#include <unistd.h>
#include <inttypes.h>

#define N 512
#define Q 12289u
#define MAX_KEYS 1024
#define PASSES 18

typedef struct { uint16_t point[N]; } Slot;
typedef struct { uint8_t pk[897], sig[666], msg[32]; } Payment;
typedef struct { uint64_t ns; long minor, major; } Sample;
enum Mode { STOCK, RESIDENT, FIRST_WRITE };
_Static_assert(sizeof(Slot) == 1024, "evaluation slot width");
static Slot source[MAX_KEYS];
static Payment payments[MAX_KEYS];
static uint32_t roots[N];
static volatile uint32_t touch_sink;
static size_t page_bytes;

static void require(int condition, const char *message) {
    if (!condition) { fprintf(stderr, "FE-1 insertion: %s\n", message); exit(EXIT_FAILURE); }
}

static unsigned pin_core(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "get affinity");
    unsigned cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "empty affinity");
    CPU_ZERO(&one); CPU_SET(cpu, &one);
    require(sched_setaffinity(0, sizeof(one), &one) == 0, "pin thread");
    return cpu;
}

static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static uint32_t power(uint32_t a, unsigned n) {
    uint32_t out = 1;
    while (n) { if (n & 1u) out = out * a % Q; a = a * a % Q; n >>= 1; }
    return out;
}

static void make_roots(void) {
    uint32_t psi = 2;
    while (psi < Q && power(psi, N) != Q - 1) ++psi;
    require(psi < Q, "primitive 1024th root");
    uint32_t step = psi * psi % Q;
    roots[0] = psi;
    for (unsigned i = 1; i < N; ++i) roots[i] = roots[i-1] * step % Q;
    require(roots[N-1] * step % Q == psi, "negacyclic root cycle");
}

/* Produce real evaluation payloads outside the timer. Natural odd-root order
 * and canonical residues suffice for this byte-copy measurement. */
static void evaluate_key(const uint8_t pk[897], Slot *slot) {
    require(pk[0] == 9, "Falcon public-key header");
    uint32_t coefficients[N];
    unsigned bit = 0;
    for (unsigned i = 0; i < N; ++i) {
        uint32_t c = 0;
        for (unsigned j = 0; j < 14; ++j, ++bit)
            c = 2*c + ((pk[1 + bit/8] >> (7 - bit%8)) & 1u);
        require(c < Q, "noncanonical public coefficient");
        coefficients[i] = c;
    }
    require(bit == 896*8, "public-key length");
    uint32_t sum = 0;
    for (unsigned j = 0; j < N; ++j) {
        uint32_t y = 0;
        for (unsigned i = N; i > 0; --i) y = (y * roots[j] + coefficients[i-1]) % Q;
        slot->point[j] = (uint16_t)y;
        sum += y;
    }
    require(sum % Q == N * coefficients[0] % Q, "inverse transform constant coefficient");
}

static void make_payments(OQS_SIG *alg) {
    require(alg->length_public_key == 897 && alg->length_signature == 666, "padded Falcon dimensions");
    uint8_t *secret = malloc(alg->length_secret_key);
    require(secret != NULL, "secret key buffer");
    for (unsigned i = 0; i < MAX_KEYS; ++i) {
        Payment *p = &payments[i];
        memcpy(p->msg, "Sitoshi FE1 insertion", sizeof("Sitoshi FE1 insertion")-1);
        p->msg[30] = (uint8_t)(i >> 8); p->msg[31] = (uint8_t)i;
        size_t len = 0;
        require(OQS_SIG_keypair(alg, p->pk, secret) == OQS_SUCCESS, "key generation");
        require(OQS_SIG_sign(alg, p->sig, &len, p->msg, sizeof p->msg, secret) == OQS_SUCCESS && len == sizeof p->sig, "sign payment");
        require(OQS_SIG_verify(alg, p->msg, sizeof p->msg, p->sig, len, p->pk) == OQS_SUCCESS, "positive control");
        p->msg[0] ^= 1;
        require(OQS_SIG_verify(alg, p->msg, sizeof p->msg, p->sig, len, p->pk) != OQS_SUCCESS, "changed payment accepted");
        p->msg[0] ^= 1;
        for (unsigned j = 0; j < i; ++j) require(memcmp(p->pk, payments[j].pk, sizeof p->pk) != 0, "duplicate key");
        evaluate_key(p->pk, &source[i]);
    }
    OQS_MEM_secure_free(secret, alg->length_secret_key);
}

/* Preserve one insertion per check instead of allowing a compiler to turn the
 * batch into one large memcpy with a different library dispatch threshold. */
__attribute__((noinline)) static void insert_slot(Slot *dest, const Slot *resolved) {
    memcpy(dest, resolved, sizeof *dest);
}

static Sample sample(OQS_SIG *alg, enum Mode mode, unsigned count) {
    size_t bytes = count * sizeof(Slot);
    Slot *table = NULL;
    if (mode != STOCK) {
        table = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        require(table != MAP_FAILED, "map destination");
        require(madvise(table, bytes, MADV_NOHUGEPAGE) == 0, "select base pages");
        if (mode == RESIDENT) {
            volatile uint8_t *pages = (volatile uint8_t *)table;
            for (size_t off = 0; off < bytes; off += page_bytes) pages[off] = 1;
        }
        uint32_t s = 0;
        for (unsigned i = 0; i < count; ++i)
            for (unsigned j = 0; j < N; j += 32) s += source[i].point[j];
        touch_sink = s;
    }
    struct rusage before, after;
    require(getrusage(RUSAGE_THREAD, &before) == 0, "initial fault counters");
    uint64_t start = cpu_ns();
    if (mode == STOCK) {
        for (unsigned i = 0; i < count; ++i) {
            const Payment *p = &payments[i];
            require(OQS_SIG_verify(alg, p->msg, sizeof p->msg, p->sig, sizeof p->sig, p->pk) == OQS_SUCCESS, "timed stock verification");
        }
    } else {
        for (unsigned i = 0; i < count; ++i) insert_slot(&table[i], &source[i]);
    }
    uint64_t end = cpu_ns();
    require(getrusage(RUSAGE_THREAD, &after) == 0 && end > start, "final counters");
    if (table != NULL) {
        require(memcmp(table, source, bytes) == 0, "inserted payload differs");
        require(munmap(table, bytes) == 0, "unmap destination");
    }
    return (Sample){end - start, after.ru_minflt - before.ru_minflt, after.ru_majflt - before.ru_majflt};
}

static void print_sample(const char *name, Sample s) {
    printf(",\"%s\":{\"thread_ns\":%" PRIu64 ",\"minor_faults\":%ld,\"major_faults\":%ld}", name, s.ns, s.minor, s.major);
}

int main(void) {
    const unsigned sizes[] = {32, 256, 1024};
    const enum Mode order[6][3] = {{STOCK,RESIDENT,FIRST_WRITE},{RESIDENT,FIRST_WRITE,STOCK},{FIRST_WRITE,STOCK,RESIDENT},{STOCK,FIRST_WRITE,RESIDENT},{FIRST_WRITE,RESIDENT,STOCK},{RESIDENT,STOCK,FIRST_WRITE}};
    unsigned cpu = pin_core();
    long page = sysconf(_SC_PAGESIZE); require(page > 0, "page size"); page_bytes = (size_t)page;
    struct utsname host; require(uname(&host) == 0, "host architecture");
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512"); require(alg != NULL, "padded Falcon unavailable");
    make_roots(); make_payments(alg);
    for (unsigned m = 0; m < 3; ++m) (void)sample(alg, (enum Mode)m, 32);
    printf("{\"schema\":1,\"arch\":\"%s\",\"kernel\":\"%s\",\"liboqs\":\"%s\",\"cpu\":%u,\"page_bytes\":%zu,\"slot_bytes\":%zu,\"distinct_keys\":%u,\"changed_message_rejections\":%u,\"order_codes\":[\"stock\",\"resident\",\"first_write\"],\"scope\":\"Sequential evaluation payload copies from pre-read sources. First-write includes demand paging. Mapping, key recovery, namespace indexing, and disclosure verification are outside the copy timer. The denominator is stock padded Falcon verification.\",\"pairs\":[", host.machine, host.release, OQS_version(), cpu, page_bytes, sizeof(Slot), MAX_KEYS, MAX_KEYS);
    for (unsigned k = 0; k < sizeof sizes/sizeof sizes[0]; ++k) {
        for (unsigned p = 0; p < PASSES; ++p) {
            Sample values[3]; const enum Mode *perm = order[(p+k)%6];
            for (unsigned j = 0; j < 3; ++j) values[perm[j]] = sample(alg, perm[j], sizes[k]);
            printf("%s{\"keys\":%u,\"pass\":%u,\"order\":[%d,%d,%d]", k || p ? "," : "", sizes[k], p, perm[0], perm[1], perm[2]);
            print_sample("stock", values[STOCK]); print_sample("resident", values[RESIDENT]); print_sample("first_write", values[FIRST_WRITE]);
            putchar('}');
        }
    }
    puts("],\"harness_status\":\"PASS\"}");
    require(fflush(stdout) == 0, "write dataset");
    OQS_SIG_free(alg); OQS_destroy(); return 0;
}
