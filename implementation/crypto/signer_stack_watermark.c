#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <ctype.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

/* Measure the lowest changed byte of a fresh, guarded, downward-growing
 * pthread stack. Read it inside the worker before pthread teardown can
 * discard pages. The total includes pthread startup and the measurement
 * frame. It excludes heap buffers and is an observation, not an upper bound. */
#if !defined(__linux__) || !defined(__x86_64__)
#error This probe is calibrated for Linux x86-64
#endif

static const size_t stack_bytes = 8u * 1024u * 1024u;
enum operation { EMPTY, CALIBRATE, KEYPAIR, SIGN, VERIFY };
static const char *labels[] = {"empty", "calibrate", "keypair", "sign", "verify"};

struct job {
    OQS_SIG *scheme;
    uint8_t *pk, *sk, *signature;
    size_t signature_len;
    uint8_t message[32];
    uint8_t *stack;
    uint8_t pattern;
    size_t used;
    enum operation op;
    OQS_STATUS status;
};

static void require(int condition, const char *reason) {
    if (!condition) {
        fprintf(stderr, "FAIL %s\n", reason);
        exit(EXIT_FAILURE);
    }
}

__attribute__((noinline)) static void calibration_frame(uint8_t value) {
    volatile uint8_t pad[32768];
    for (size_t i = 0; i < sizeof pad; ++i) pad[i] = value;
}

static void *worker(void *arg) {
    struct job *j = arg;
    uint8_t marker;
    uintptr_t here = (uintptr_t)&marker, low = (uintptr_t)j->stack;
    require(here > low + stack_bytes / 2 && here < low + stack_bytes,
            "unexpected pthread stack placement");
    j->status = OQS_SUCCESS;
    switch (j->op) {
    case EMPTY: break;
    case CALIBRATE: calibration_frame((uint8_t)~j->pattern); break;
    case KEYPAIR: j->status = OQS_SIG_keypair(j->scheme, j->pk, j->sk); break;
    case SIGN:
        j->status = OQS_SIG_sign(j->scheme, j->signature, &j->signature_len,
                                 j->message, sizeof j->message, j->sk);
        break;
    case VERIFY:
        j->status = OQS_SIG_verify(j->scheme, j->message, sizeof j->message,
                                   j->signature, j->signature_len, j->pk);
        break;
    }
    const volatile uint8_t *bytes = j->stack;
    size_t first = 0;
    while (first < stack_bytes && bytes[first] == j->pattern) ++first;
    j->used = stack_bytes - first;
    return NULL;
}

static size_t measure(struct job *j, enum operation op, uint8_t pattern) {
    long page_size = sysconf(_SC_PAGESIZE);
    require(page_size > 0, "page size");
    size_t page = (size_t)page_size, length = stack_bytes + 2 * page;
    uint8_t *map = mmap(NULL, length, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    require(map != MAP_FAILED, "stack mapping");
    j->stack = map + page;
    require(mprotect(j->stack, stack_bytes, PROT_READ | PROT_WRITE) == 0, "guard pages");
    memset(j->stack, pattern, stack_bytes);
    j->op = op;
    j->pattern = pattern;
    pthread_attr_t attrs;
    pthread_t thread;
    require(pthread_attr_init(&attrs) == 0, "pthread attributes");
    require(pthread_attr_setstack(&attrs, j->stack, stack_bytes) == 0, "pthread stack");
    require(pthread_create(&thread, &attrs, worker, j) == 0, "pthread create");
    require(pthread_join(thread, NULL) == 0, "pthread join");
    require(pthread_attr_destroy(&attrs) == 0, "attribute cleanup");
    require(munmap(map, length) == 0, "unmap stack");
    j->stack = NULL;
    require(j->status == OQS_SUCCESS, labels[op]);
    require(j->used > 0 && j->used < stack_bytes - page, "invalid watermark");
    return j->used;
}

/* Match punctuation variants but never silently identify a SPHINCS+
 * implementation as standardized SLH-DSA. Print the library's exact name. */
static int matches(const char *actual, const char *normalized) {
    for (; *actual; ++actual) {
        unsigned char c = (unsigned char)*actual;
        if (!isalnum(c)) continue;
        if (!*normalized || toupper(c) != *normalized++) return 0;
    }
    return *normalized == '\0';
}

static OQS_SIG *select_scheme(const char *const *names) {
    for (size_t n = 0; names[n]; ++n) {
        for (size_t i = 0; i < (size_t)OQS_SIG_alg_count(); ++i) {
            const char *id = OQS_SIG_alg_identifier(i);
            if (id && matches(id, names[n]) && OQS_SIG_alg_is_enabled(id))
                return OQS_SIG_new(id);
        }
    }
    return NULL;
}

static void profile(const char *const *names) {
    struct job j = {0};
    j.scheme = select_scheme(names);
    require(j.scheme != NULL, names[0]);
    OQS_SIG *s = j.scheme;
    j.pk = malloc(s->length_public_key);
    j.sk = malloc(s->length_secret_key);
    j.signature = malloc(s->length_signature);
    require(j.pk && j.sk && j.signature, "key and signature buffers");
    /* Warm the library on the main stack before the measured jobs. Each
     * measured keypair is subsequently used to sign and verify a message. */
    require(OQS_SIG_keypair(s, j.pk, j.sk) == OQS_SUCCESS, "warm keypair");
    require(OQS_SIG_sign(s, j.signature, &j.signature_len, j.message,
                         sizeof j.message, j.sk) == OQS_SUCCESS, "warm sign");
    require(OQS_SIG_verify(s, j.message, sizeof j.message, j.signature,
                           j.signature_len, j.pk) == OQS_SUCCESS, "warm verify");
    printf("algorithm=%s implementation=%s public_key_B=%zu secret_key_B=%zu signature_capacity_B=%zu\n",
           s->method_name, s->alg_version, s->length_public_key, s->length_secret_key, s->length_signature);
    const uint8_t fills[] = {0xa5, 0x5a};
    for (size_t run = 0; run < sizeof fills; ++run) {
        j.message[0] = (uint8_t)(run + 1);
        for (enum operation op = KEYPAIR; op <= VERIFY; ++op) {
            size_t used = measure(&j, op, fills[run]);
            printf("algorithm=%s run=%zu op=%s observed_stack_B=%zu\n",
                   s->method_name, run + 1, labels[op], used);
            if (op == SIGN) {
                require(j.signature_len > 0 && j.signature_len <= s->length_signature, "signature length");
                printf("algorithm=%s run=%zu serialized_signature_B=%zu\n",
                       s->method_name, run + 1, j.signature_len);
            }
        }
        j.message[1] ^= 1;
        require(OQS_SIG_verify(s, j.message, sizeof j.message, j.signature,
                               j.signature_len, j.pk) != OQS_SUCCESS, "wrong message accepted");
        j.message[1] ^= 1;
    }
    OQS_MEM_secure_free(j.sk, s->length_secret_key);
    free(j.pk);
    free(j.signature);
    OQS_SIG_free(s);
}

int main(void) {
    OQS_init();
    printf("liboqs=%s probe_compiler=%s architecture=x86_64\n", OQS_version(), __VERSION__);
    struct job control = {0};
    const uint8_t fills[] = {0xa5, 0x5a};
    for (size_t i = 0; i < sizeof fills; ++i) {
        size_t base = measure(&control, EMPTY, fills[i]);
        size_t deep = measure(&control, CALIBRATE, fills[i]);
        printf("fill=%02x empty_stack_B=%zu calibration_stack_B=%zu\n", fills[i], base, deep);
        require(deep > base + 16384 && deep < base + 49152,
                "watermark failed to distinguish the 32 KiB calibration frame");
    }
    const char *ml[] = {"MLDSA44", NULL};
    const char *falcon[] = {"FALCONPADDED512", NULL};
    const char *hash[] = {"SLHDSAPURESHA2128S", "SLHDSASHA2128S", "SPHINCSSHA2128SSIMPLE", NULL};
    profile(ml);
    profile(falcon);
    profile(hash);
    OQS_destroy();
    puts("PASS native stack calibration, sign/verify, and changed-message controls");
    return 0;
}
