/* Linux host experiment. Each fork signs the identical disposable fixture.
 * Only the checked response buffer and request counters are shared. */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

#define POOL_BYTES (1024u * 1024u)
enum { SHORT_SUPPLY = 72, SIGN_ERROR = 73, VERIFY_ERROR = 74 };

struct response {
    size_t calls, requested, served, largest, published;
    uint8_t signature[];
};

struct result {
    size_t budget, calls, requested, served, largest, published;
    int exit_code;
};

static const uint8_t *pool;
static size_t limit;
static struct response *reply;

static void require(int ok, const char *reason) {
    if (!ok) {
        fprintf(stderr, "randomness-budget check failed: %s\n", reason);
        exit(EXIT_FAILURE);
    }
}

/* The liboqs callback returns void. This adapter gives a signer process a
 * fail-closed boundary. A short refill never returns a partial random string. */
static void draw(uint8_t *out, size_t count) {
    if (count > SIZE_MAX - reply->requested) _exit(SIGN_ERROR);
    reply->calls++;
    reply->requested += count;
    if (count > reply->largest) reply->largest = count;
    if (count > limit - reply->served) _exit(SHORT_SUPPLY);
    if (count) memcpy(out, pool + reply->served, count);
    reply->served += count;
}

static struct result run_case(const OQS_SIG *alg, const uint8_t *pk,
                              const uint8_t *sk, const uint8_t message[32],
                              size_t budget, size_t mapping_bytes) {
    memset(reply, 0, mapping_bytes);
    limit = budget;
    pid_t child = fork();
    require(child >= 0, "fork");
    if (child == 0) {
        uint8_t *scratch = calloc(1, alg->length_signature);
        if (!scratch) _exit(SIGN_ERROR);
        size_t n = 0;
        OQS_randombytes_custom_algorithm(draw);
        if (OQS_SIG_sign(alg, scratch, &n, message, 32, sk) != OQS_SUCCESS ||
            n != alg->length_signature) _exit(SIGN_ERROR);
        /* Count signing only. Verification uses the ordinary provider. */
        if (OQS_randombytes_switch_algorithm("system") != OQS_SUCCESS) _exit(VERIFY_ERROR);
        if (OQS_SIG_verify(alg, message, 32, scratch, n, pk) != OQS_SUCCESS) _exit(VERIFY_ERROR);
        memcpy(reply->signature, scratch, n);
        reply->published = n;
        OQS_MEM_secure_free(scratch, alg->length_signature);
        _exit(0);
    }
    int status;
    pid_t done;
    do { done = waitpid(child, &status, 0); } while (done < 0 && errno == EINTR);
    require(done == child && WIFEXITED(status), "signer terminated abnormally");
    int code = WEXITSTATUS(status);
    require(code == 0 || code == SHORT_SUPPLY, "provider or verification error");
    require(reply->served <= budget, "randomness budget exceeded");
    if (code == SHORT_SUPPLY) {
        require(reply->requested > budget && reply->published == 0, "unexpected short-supply receipt");
        for (size_t i = 0; i < alg->length_signature; ++i)
            require(reply->signature[i] == 0, "partial signature reached response buffer");
    } else {
        uint8_t other[32];
        memcpy(other, message, sizeof(other));
        other[0] ^= 1;
        require(reply->requested == reply->served, "unfilled successful request");
        require(reply->published == alg->length_signature, "incomplete response");
        require(OQS_SIG_verify(alg, message, 32, reply->signature, reply->published, pk) == OQS_SUCCESS,
                "parent rejected released response");
        require(OQS_SIG_verify(alg, other, 32, reply->signature, reply->published, pk) != OQS_SUCCESS,
                "changed-message control accepted");
    }
    return (struct result){budget, reply->calls, reply->requested, reply->served,
                           reply->largest, reply->published, code};
}

static void print_case(const char *label, struct result r) {
    printf("{\"case\":\"%s\",\"budget_B\":%zu,\"callback_calls\":%zu,"
           "\"requested_through_last_call_B\":%zu,\"served_B\":%zu,\"largest_request_B\":%zu,"
           "\"published_B\":%zu,\"outcome\":\"%s\"}", label, r.budget, r.calls,
           r.requested, r.served, r.largest, r.published, r.exit_code ? "short_supply" : "verified");
}

static void profile(const char *name, unsigned fixture) {
    OQS_SIG *alg = OQS_SIG_new(name);
    require(alg != NULL, name);
    uint8_t *pk = malloc(alg->length_public_key), *sk = malloc(alg->length_secret_key);
    uint8_t *random_input = malloc(POOL_BYTES), *expected = malloc(alg->length_signature);
    require(pk && sk && random_input && expected, "fixture allocation");
    require(OQS_SIG_keypair(alg, pk, sk) == OQS_SUCCESS, "disposable key generation");
    OQS_randombytes(random_input, POOL_BYTES);
    pool = random_input;
    uint8_t message[32] = {0};
    message[0] = (uint8_t)fixture;
    size_t mapping_bytes = sizeof(*reply) + alg->length_signature;
    reply = mmap(NULL, mapping_bytes, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    require(reply != MAP_FAILED, "shared response mapping");
    struct result discovery = run_case(alg, pk, sk, message, POOL_BYTES, mapping_bytes);
    require(discovery.exit_code == 0, "discovery pool too small");
    size_t demand = discovery.served;
    memcpy(expected, reply->signature, alg->length_signature);
    struct result exact = run_case(alg, pk, sk, message, demand, mapping_bytes);
    require(exact.exit_code == 0 && exact.served == demand, "exact supply failed to replay demand");
    int byte_replay = memcmp(expected, reply->signature, alg->length_signature) == 0;
    struct result zero = run_case(alg, pk, sk, message, 0, mapping_bytes);
    require(zero.exit_code == (demand ? SHORT_SUPPLY : 0), "unexpected zero-supply outcome");
    printf("{\"algorithm\":\"%s\",\"fixture\":%u,\"public_key_B\":%zu,\"signature_B\":%zu,"
           "\"exact_response_byte_replay\":%s,\"cases\":[", name, fixture, alg->length_public_key,
           alg->length_signature, byte_replay ? "true" : "false");
    print_case("discovery", discovery);
    putchar(','); print_case("exact", exact);
    if (demand) {
        struct result short_one = run_case(alg, pk, sk, message, demand - 1, mapping_bytes);
        require(short_one.exit_code == SHORT_SUPPLY, "one-byte-short request published");
        putchar(','); print_case("one_byte_short", short_one);
    }
    putchar(','); print_case("zero", zero);
    printf("]}");
    require(munmap(reply, mapping_bytes) == 0, "response unmap");
    OQS_MEM_secure_free(random_input, POOL_BYTES);
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    free(expected); free(pk); OQS_SIG_free(alg);
}

int main(void) {
    static const char *names[] = {"Falcon-padded-512", "ML-DSA-44", "SLH_DSA_PURE_SHA2_128S"};
    OQS_init();
    printf("{\"schema\":\"sitoshi/pq-wallet-randomness-budget/1\",\"liboqs\":\"%s\",\"profiles\":[", OQS_version());
    for (size_t a = 0; a < sizeof(names) / sizeof(names[0]); ++a) {
        for (unsigned f = 0; f < 3; ++f) {
            if (a || f) putchar(',');
            profile(names[a], f);
        }
    }
    printf("],\"result\":\"PASS\",\"scope\":\"Disposable host keys. A parent re-verifies with the same liboqs build. Counts cover signing calls routed through the installed callback. They measure requested provider input bytes. Device entropy quality, min-entropy, internal expansion, other randomness paths and physical refill latency require independent evidence. Short supply terminates this adapter's worker. The experiment does not establish native device error handling.\"}\n");
    OQS_destroy();
    return 0;
}
