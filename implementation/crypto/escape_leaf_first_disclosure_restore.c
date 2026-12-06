#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Standalone benchmark. The liboqs RNG hook is process-global. Only keygen
 * uses the tape. Every signature uses the system RNG. Tapes are fresh for
 * each key and never leave this process. Replay tests this particular build. */
enum { SLOTS = 8, TAPE_CAP = 1024 };
static const uint8_t *tape;
static size_t tape_size, consumed;

static void require(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "FAIL: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static void read_tape(uint8_t *out, size_t n) {
    require(n <= tape_size - consumed, "keygen exceeded supplied entropy transcript");
    memcpy(out, tape + consumed, n);
    consumed += n;
}

static uint64_t cpu_ns(void) {
    struct timespec ts;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread CPU clock");
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int pin_cpu(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "read affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (CPU_ISSET(i, &allowed)) {
            CPU_ZERO(&one);
            CPU_SET(i, &one);
            require(sched_setaffinity(0, sizeof one, &one) == 0, "pin CPU");
            return i;
        }
    }
    require(0, "empty affinity set");
    return -1;
}

static void *alloc_bytes(size_t n) {
    void *p = malloc(n);
    require(p != NULL, "allocation");
    return p;
}

static size_t keygen(OQS_SIG *alg, const uint8_t *entropy, size_t n,
                     uint8_t *pk, uint8_t *sk, uint64_t *elapsed) {
    tape = entropy;
    tape_size = n;
    consumed = 0;
    OQS_randombytes_custom_algorithm(read_tape);
    uint64_t start = cpu_ns();
    OQS_STATUS result = OQS_SIG_keypair(alg, pk, sk);
    *elapsed = cpu_ns() - start;
    require(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS, "restore system RNG");
    tape = NULL;
    require(result == OQS_SUCCESS && consumed > 0, "keygen did not use the replayable RNG");
    return consumed;
}

/* Serialize the disclosure fields exactly as two consecutive witness items.
 * The stack count, script and control block belong to the enclosing spend. */
static size_t write_item(uint8_t *dst, const uint8_t *data, size_t n) {
    require(n <= UINT16_MAX, "item exceeds benchmark serializer range");
    size_t prefix = 1;
    if (n < 253) {
        dst[0] = (uint8_t)n;
    } else {
        dst[0] = 253;
        dst[1] = (uint8_t)n;
        dst[2] = (uint8_t)(n >> 8);
        prefix = 3;
    }
    memcpy(dst + prefix, data, n);
    return prefix + n;
}

static size_t read_item(const uint8_t *wire, size_t left, const uint8_t **data, size_t *n) {
    require(left >= 1 && wire[0] <= 253, "item prefix");
    size_t prefix = 1;
    *n = wire[0];
    if (wire[0] == 253) {
        require(left >= 3, "truncated item length");
        *n = (size_t)wire[1] + 256U * wire[2];
        require(*n >= 253, "noncanonical item length");
        prefix = 3;
    }
    require(*n <= left - prefix, "truncated item");
    *data = wire + prefix;
    return prefix + *n;
}

typedef struct {
    size_t entropy_b, sig_b, disclosure_b;
    uint64_t rebuild_ns, pin_ns, sign_ns, verify_ns;
} Row;

static uint64_t total(const Row *r) {
    return r->rebuild_ns + r->pin_ns + r->sign_ns + r->verify_ns;
}

static Row measure(OQS_SIG *alg, const uint8_t digest[32], int check_other_backup) {
    Row r = {0};
    uint8_t entropy[TAPE_CAP], funded_pin[32], restored_pin[32], changed_digest[32];
    uint8_t *pk = alloc_bytes(alg->length_public_key);
    uint8_t *sk = alloc_bytes(alg->length_secret_key);
    uint8_t *signature = alloc_bytes(alg->length_signature);
    uint8_t *wire = alloc_bytes(6 + alg->length_public_key + alg->length_signature);
    uint64_t setup_ns;
    OQS_randombytes(entropy, sizeof entropy);
    r.entropy_b = keygen(alg, entropy, sizeof entropy, pk, sk, &setup_ns);
    require(SHA256(pk, alg->length_public_key, funded_pin) != NULL, "create reference pin");
    OQS_MEM_cleanse(sk, alg->length_secret_key);
    memset(pk, 0, alg->length_public_key);

    if (check_other_backup) {
        uint8_t other[TAPE_CAP];
        OQS_randombytes(other, sizeof other);
        keygen(alg, other, sizeof other, pk, sk, &setup_ns);
        require(SHA256(pk, alg->length_public_key, restored_pin) != NULL, "hash control key");
        require(memcmp(restored_pin, funded_pin, 32) != 0, "wrong backup matched funded pin");
        OQS_MEM_cleanse(other, sizeof other);
        OQS_MEM_cleanse(sk, alg->length_secret_key);
        memset(pk, 0, alg->length_public_key);
    }

    size_t replayed = keygen(alg, entropy, r.entropy_b, pk, sk, &r.rebuild_ns);
    require(replayed == r.entropy_b, "entropy consumption changed on replay");
    uint64_t start = cpu_ns();
    require(SHA256(pk, alg->length_public_key, restored_pin) != NULL, "hash restored key");
    require(memcmp(restored_pin, funded_pin, 32) == 0, "restored key disagrees with reference pin");
    r.pin_ns = cpu_ns() - start;
    start = cpu_ns();
    require(OQS_SIG_sign(alg, signature, &r.sig_b, digest, 32, sk) == OQS_SUCCESS, "sign");
    r.sign_ns = cpu_ns() - start;
    require(r.sig_b > 0 && r.sig_b <= alg->length_signature, "signature length");

    size_t first = write_item(wire, signature, r.sig_b);
    r.disclosure_b = first + write_item(wire + first, pk, alg->length_public_key);
    const uint8_t *decoded_sig, *decoded_pk;
    size_t sig_b, pk_b;
    size_t offset = read_item(wire, r.disclosure_b, &decoded_sig, &sig_b);
    offset += read_item(wire + offset, r.disclosure_b - offset, &decoded_pk, &pk_b);
    require(offset == r.disclosure_b && pk_b == alg->length_public_key && sig_b == r.sig_b,
            "disclosure round trip");
    require(!memcmp(pk, decoded_pk, pk_b) && !memcmp(signature, decoded_sig, sig_b), "item contents");
    start = cpu_ns();
    require(OQS_SIG_verify(alg, digest, 32, decoded_sig, sig_b, decoded_pk) == OQS_SUCCESS,
            "verify decoded disclosure");
    r.verify_ns = cpu_ns() - start;
    memcpy(changed_digest, digest, 32);
    changed_digest[0] ^= 1;
    require(OQS_SIG_verify(alg, changed_digest, 32, decoded_sig, sig_b, decoded_pk) != OQS_SUCCESS,
            "changed digest accepted");
    OQS_MEM_cleanse(entropy, sizeof entropy);
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    free(pk);
    free(signature);
    free(wire);
    return r;
}

static int compare_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}

int main(void) {
    OQS_init();
    int cpu = pin_cpu();
    OQS_SIG *alg[2] = {OQS_SIG_new("SLH_DSA_PURE_SHA2_128S"), OQS_SIG_new("ML-DSA-44")};
    if (!alg[0]) alg[0] = OQS_SIG_new("SLH-DSA-SHA2-128s");
    require(alg[0] && alg[1], "required FIPS mechanisms unavailable");
    require(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS, "select system RNG");
    Row rows[SLOTS][2];
    int64_t time_saved[SLOTS], wire_saved[SLOTS];
    for (int slot = 0; slot < SLOTS; ++slot) {
        uint8_t digest[32];
        char label[80];
        int n = snprintf(label, sizeof label, "Sitoshi/first-escape/payment-fixture/%d", slot);
        require(n > 0 && (size_t)n < sizeof label, "digest label");
        require(SHA256((const uint8_t *)label, (size_t)n, digest) != NULL, "payment fixture digest");
        for (int order = 0; order < 2; ++order) {
            int arm = (slot + order) % 2;
            rows[slot][arm] = measure(alg[arm], digest, slot == 0);
        }
        time_saved[slot] = (int64_t)total(&rows[slot][0]) - (int64_t)total(&rows[slot][1]);
        wire_saved[slot] = (int64_t)rows[slot][0].disclosure_b - (int64_t)rows[slot][1].disclosure_b;
    }
    qsort(time_saved, SLOTS, sizeof *time_saved, compare_i64);
    qsort(wire_saved, SLOTS, sizeof *wire_saved, compare_i64);
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"cpu\":%d,\"rows\":[", OQS_version(), cpu);
    for (int slot = 0; slot < SLOTS; ++slot) {
        for (int arm = 0; arm < 2; ++arm) {
            Row *r = &rows[slot][arm];
            printf("%s{\"slot\":%d,\"algorithm\":\"%s\",\"keygen_entropy_B\":%zu,\"pk_B\":%zu,\"sig_B\":%zu,\"disclosure_B\":%zu,\"rebuild_ns\":%llu,\"pin_ns\":%llu,\"sign_ns\":%llu,\"verify_ns\":%llu,\"sum_cpu_ns\":%llu}",
                   slot || arm ? "," : "", slot, alg[arm]->method_name, r->entropy_b,
                   alg[arm]->length_public_key, r->sig_b, r->disclosure_b,
                   (unsigned long long)r->rebuild_ns, (unsigned long long)r->pin_ns,
                   (unsigned long long)r->sign_ns, (unsigned long long)r->verify_ns,
                   (unsigned long long)total(r));
        }
    }
    printf("],\"paired_median_SLH_minus_ML_cpu_ns\":%.1f,\"paired_median_SLH_minus_ML_disclosure_B\":%.1f,\"scope\":\"First disclosure under a pre-funding choice. Two serialized witness items. Sum covers keygen, pin check, sign and verify in a warm host process. Entropy replay is build-local. The reference pin stands in for independently authenticated wallet data. Excludes media IO, address discovery, Bitcoin sighash, script and control block, consensus charges and physical signer measurements.\"}\n",
           (time_saved[SLOTS/2-1] + (double)time_saved[SLOTS/2]) / 2,
           (wire_saved[SLOTS/2-1] + (double)wire_saved[SLOTS/2]) / 2);
    OQS_SIG_free(alg[0]);
    OQS_SIG_free(alg[1]);
    OQS_destroy();
    return 0;
}
