#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <ctype.h>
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

/* Linux host measurement. All keys, messages and output buffers live outside
 * the measured thread stack. Each observation uses a fresh guarded mapping. */
enum { STACK_BYTES = 8 * 1024 * 1024, CAL_BYTES = 32 * 1024, SAMPLES = 8 };
enum mode { EMPTY, CALIBRATE, SIGN_CHECK };
struct job {
    enum mode mode;
    const OQS_SIG *scheme;
    unsigned char *pk, *sk, *signature;
    unsigned char digest[32];
    size_t signature_len;
    uint64_t sign_ns, check_ns;
    uintptr_t low, high;
    atomic_int ready, release;
};

static void require(int ok, const char *reason) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", reason); exit(1); }
}

static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}

__attribute__((noinline)) static void calibrate(void) {
    volatile unsigned char frame[CAL_BYTES];
    for (size_t i = 0; i < sizeof(frame); ++i) frame[i] = 0x3c;
}

static void *worker(void *arg) {
    struct job *j = arg;
    volatile unsigned char top_marker = 0;
    uintptr_t marker = (uintptr_t)&top_marker;
    require(marker > j->low + STACK_BYTES / 2 && marker < j->high,
            "expected Linux thread frame near high end of supplied stack");
    uint64_t start = cpu_ns();
    if (j->mode == CALIBRATE) calibrate();
    if (j->mode == SIGN_CHECK) {
        require(OQS_SIG_sign(j->scheme, j->signature, &j->signature_len,
                             j->digest, sizeof(j->digest), j->sk) == OQS_SUCCESS, "sign");
        require(j->signature_len > 0 && j->signature_len <= j->scheme->length_signature,
                "signature length");
    }
    uint64_t signed_at = cpu_ns();
    if (j->mode == SIGN_CHECK)
        require(OQS_SIG_verify(j->scheme, j->digest, sizeof(j->digest), j->signature,
                               j->signature_len, j->pk) == OQS_SUCCESS, "wallet self-check");
    j->check_ns = cpu_ns() - signed_at;
    j->sign_ns = signed_at - start;
    /* Keep the thread alive until the parent reads the paint. Thread exit or
     * libc stack reclamation must never become part of the measurement. */
    atomic_store_explicit(&j->ready, 1, memory_order_release);
    while (!atomic_load_explicit(&j->release, memory_order_acquire)) { }
    return NULL;
}

static size_t measure(struct job *j, int cpu, unsigned char paint) {
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0 && STACK_BYTES % page == 0, "page size");
    size_t total = STACK_BYTES + 2 * (size_t)page;
    unsigned char *mapping = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    require(mapping != MAP_FAILED, "map guarded stack");
    unsigned char *stack = mapping + page;
    require(mprotect(stack, STACK_BYTES, PROT_READ | PROT_WRITE) == 0, "enable stack");
    memset(stack, paint, STACK_BYTES);
    j->low = (uintptr_t)stack;
    j->high = j->low + STACK_BYTES;
    atomic_init(&j->ready, 0);
    atomic_init(&j->release, 0);
    pthread_attr_t attr;
    cpu_set_t cpus;
    CPU_ZERO(&cpus);
    CPU_SET(cpu, &cpus);
    require(pthread_attr_init(&attr) == 0, "thread attributes");
    require(pthread_attr_setstack(&attr, stack, STACK_BYTES) == 0, "use painted stack");
    require(pthread_attr_setaffinity_np(&attr, sizeof(cpus), &cpus) == 0, "pin worker");
    pthread_t thread;
    require(pthread_create(&thread, &attr, worker, j) == 0, "launch worker");
    require(pthread_attr_destroy(&attr) == 0, "release attributes");
    while (!atomic_load_explicit(&j->ready, memory_order_acquire)) sched_yield();
    size_t first = 0;
    while (first < STACK_BYTES && stack[first] == paint) ++first;
    size_t depth = STACK_BYTES - first;
    atomic_store_explicit(&j->release, 1, memory_order_release);
    require(pthread_join(thread, NULL) == 0, "join worker");
    require(munmap(mapping, total) == 0, "release stack");
    require(depth > 0 && first >= (size_t)page, "missing stack mark or exhausted measurement range");
    return depth;
}

static size_t prefix_bytes(size_t n) { return n < 253 ? 1 : n <= 65535 ? 3 : 5; }
static size_t section_bytes(size_t pk, size_t sig) {
    return 1 + prefix_bytes(pk) + pk + prefix_bytes(sig) + sig;
}

static double median(const uint64_t values[SAMPLES]) {
    uint64_t v[SAMPLES];
    memcpy(v, values, sizeof(v));
    for (size_t i = 1; i < SAMPLES; ++i) {
        uint64_t value = v[i];
        size_t k = i;
        while (k && v[k - 1] > value) { v[k] = v[k - 1]; --k; }
        v[k] = value;
    }
    return (v[SAMPLES / 2 - 1] + (double)v[SAMPLES / 2]) / 2;
}

static void panel(OQS_SIG *s, int cpu, int sqisign) {
    unsigned char *pk = malloc(s->length_public_key), *sk = malloc(s->length_secret_key);
    unsigned char *sig = malloc(s->length_signature);
    require(pk && sk && sig, "key and signature buffers");
    uint64_t signs[SAMPLES], checks[SAMPLES];
    size_t peak = 0;
    for (unsigned key = 0; key < 2; ++key) {
        require(OQS_SIG_keypair(s, pk, sk) == OQS_SUCCESS, "fresh keypair");
        for (unsigned trial = 0; trial < SAMPLES / 2; ++trial) {
            unsigned i = key * (SAMPLES / 2) + trial;
            struct job j = {.mode=SIGN_CHECK, .scheme=s, .pk=pk, .sk=sk, .signature=sig};
            /* The same eight synthetic 32-byte intents are used by every scheme. */
            memcpy(j.digest, "Sitoshi signer stack fixture", sizeof("Sitoshi signer stack fixture") - 1);
            j.digest[30] = (unsigned char)key;
            j.digest[31] = (unsigned char)trial;
            unsigned char paint = i % 2 ? 0x5a : 0xa5;
            size_t depth = measure(&j, cpu, paint);
            size_t wire = section_bytes(s->length_public_key, j.signature_len);
            if (sqisign) require(wire == 286, "SQIsign observed section differs from 286-byte panel");
            j.digest[0] ^= 1;
            require(OQS_SIG_verify(s, j.digest, sizeof(j.digest), sig, j.signature_len, pk) != OQS_SUCCESS,
                    "changed digest accepted");
            signs[i] = j.sign_ns;
            checks[i] = j.check_ns;
            if (depth > peak) peak = depth;
            printf("{\"scheme\":\"%s\",\"key\":%u,\"trial\":%u,\"paint\":%u,\"pk_B\":%zu,\"sig_B\":%zu,\"framed_section_B\":%zu,\"sign_cpu_ns\":%llu,\"self_check_cpu_ns\":%llu,\"observed_stack_depth_B\":%zu}\n",
                   s->method_name, key, trial, paint, s->length_public_key, j.signature_len, wire,
                   (unsigned long long)signs[i], (unsigned long long)checks[i], depth);
        }
    }
    printf("{\"scheme\":\"%s\",\"median_sign_us\":%.3f,\"median_self_check_us\":%.3f,\"max_observed_stack_depth_B\":%zu}\n",
           s->method_name, median(signs) / 1000., median(checks) / 1000., peak);
    OQS_MEM_secure_free(sk, s->length_secret_key);
    free(pk);
    free(sig);
}

static void normalized_name(const char *name, char out[160]) {
    size_t k = 0;
    for (; *name; ++name) {
        unsigned char c = (unsigned char)*name;
        if (isalnum(c)) { require(k < 159, "algorithm name length"); out[k++] = (char)tolower(c); }
    }
    out[k] = 0;
}

int main(void) {
    OQS_init();
    cpu_set_t allowed;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read allowed CPUs");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "available CPU");
    printf("{\"liboqs\":\"%s\",\"cpu\":%d,\"mapped_stack_B\":%d}\n", OQS_version(), cpu, STACK_BYTES);
    for (unsigned p = 0; p < 2; ++p) {
        unsigned char paint = p ? 0x5a : 0xa5;
        struct job control = {.mode=EMPTY};
        size_t empty = measure(&control, cpu, paint);
        control.mode = CALIBRATE;
        size_t touched = measure(&control, cpu, paint);
        require(touched >= CAL_BYTES && touched > empty, "known stack write must be visible");
        printf("{\"paint\":%u,\"empty_thread_depth_B\":%zu,\"calibration_depth_B\":%zu}\n", paint, empty, touched);
    }
    unsigned seen[4] = {0};
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier(i);
        char id[160];
        normalized_name(name, id);
        int kind;
        if (!strcmp(id, "falconpadded512")) kind = 0;
        else if (!strcmp(id, "mldsa44")) kind = 1;
        else if (!strcmp(id, "slhdsasha2128s") || !strcmp(id, "slhdsapuresha2128s")) kind = 2;
        else if (!strncmp(id, "sqisign", 7)) kind = 3;
        else continue;
        OQS_SIG *s = OQS_SIG_new(name);
        if (!s) continue;
        /* Size selects a comparison class. Print every matching implementation
         * by name so equal lengths never silently identify two algorithms. */
        if (kind != 3 || section_bytes(s->length_public_key, s->length_signature) == 286) {
            panel(s, cpu, kind == 3);
            ++seen[kind];
        }
        OQS_SIG_free(s);
    }
    for (int i = 0; i < 4; ++i) require(seen[i] > 0, "requested implementation missing from native panel");
    OQS_destroy();
    puts("{\"status\":\"PASS\",\"scope\":\"Fresh native threads on one Linux CPU. Observed stack depth includes thread setup and written library frames. Heap, untouched reservations, key generation, transaction hashing, physical boards and leakage are outside this measurement.\"}");
    return 0;
}
