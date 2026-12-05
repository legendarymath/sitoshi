/* Measure a reset-after-signing scratch buffer for Falcon's aligned_alloc calls.
 * Linux/glibc, shared liboqs. Ordinary allocations, caller buffers and stack
 * remain outside this measurement. Each allocation keeps its space until the
 * signing call ends, even if the provider frees it earlier. This models a wallet
 * implementation that can erase the whole scratch buffer after signing.
 */
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Use glibc's underlying allocator for untracked requests and counted spills. */
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);

enum { MAX_ALIGNMENT = 4096, MAX_CAPACITY = 65536, MAX_REQUESTS = 128 };
struct request { size_t alignment, bytes; uintptr_t address; int live; };
struct shape { size_t alignment, bytes; };
static _Alignas(MAX_ALIGNMENT) unsigned char storage[MAX_ALIGNMENT * 2 + MAX_CAPACITY + 1];
static _Thread_local int signing, invalid_trace;
static _Thread_local struct request requests[MAX_REQUESTS];
static _Thread_local size_t count, capacity, cursor, spills;
static _Thread_local unsigned char *base;

static void require(int condition, const char *reason) {
    if (!condition) {
        fprintf(stderr, "FAIL %s\n", reason);
        exit(EXIT_FAILURE);
    }
}

/* Exported from the executable so the shared provider resolves these hooks. */
void *aligned_alloc(size_t alignment, size_t bytes) {
    if (!signing) return __libc_memalign(alignment, bytes);
    if (!alignment || (alignment & (alignment - 1)) || alignment > MAX_ALIGNMENT ||
        !bytes || bytes > MAX_CAPACITY || count == MAX_REQUESTS || cursor > MAX_CAPACITY) {
        invalid_trace = 1;
        return __libc_memalign(alignment, bytes);
    }
    uintptr_t next = (uintptr_t)base + cursor;
    size_t padding = (size_t)(-next & (uintptr_t)(alignment - 1));
    size_t start = cursor + padding;
    cursor = start + bytes;
    void *result;
    if (cursor <= capacity) {
        result = base + start;
    } else {
        ++spills;
        result = __libc_memalign(alignment, bytes);
    }
    if (!result) invalid_trace = 1;
    requests[count++] = (struct request){alignment, bytes, (uintptr_t)result, result != NULL};
    return result;
}

void free(void *pointer) {
    if (!pointer) return;
    uintptr_t address = (uintptr_t)pointer;
    if (signing) {
        for (size_t i = count; i > 0; --i) {
            struct request *r = &requests[i - 1];
            if (r->live && r->address == address) {
                r->live = 0;
                break;
            }
        }
    }
    uintptr_t first = (uintptr_t)storage;
    if (address >= first && address < first + sizeof storage) return;
    __libc_free(pointer);
}

static void trial(const OQS_SIG *alg, const uint8_t *sk, const uint8_t *pk,
                  uint8_t *sig, size_t offset, size_t limit, uint8_t trial_id) {
    require(offset < MAX_ALIGNMENT && limit <= MAX_CAPACITY, "trial exceeds harness bounds");
    base = storage + MAX_ALIGNMENT + offset;
    capacity = limit;
    count = cursor = spills = 0;
    invalid_trace = 0;
    memset(requests, 0, sizeof requests);
    base[-1] = 0xa5;
    base[limit] = 0x5a;
    uint8_t message[] = "Sitoshi Falcon scratch capacity trial";
    message[sizeof message - 1] = trial_id;
    size_t sig_bytes = 0;
    signing = 1;
    OQS_STATUS status = OQS_SIG_sign(alg, sig, &sig_bytes, message, sizeof message, sk);
    signing = 0;
    require(status == OQS_SUCCESS, "signing failed");
    require(!invalid_trace && count > 0, "aligned allocation trace absent or outside harness bounds");
    require(base[-1] == 0xa5 && base[limit] == 0x5a, "scratch boundary changed");
    for (size_t i = 0; i < count; ++i) require(!requests[i].live, "allocation outlived signing call");
    require(sig_bytes == 666 && sig_bytes == alg->length_signature, "unexpected padded signature length");
    require(OQS_SIG_verify(alg, message, sizeof message, sig, sig_bytes, pk) == OQS_SUCCESS,
            "signature did not verify");
    message[0] ^= 1;
    require(OQS_SIG_verify(alg, message, sizeof message, sig, sig_bytes, pk) != OQS_SUCCESS,
            "changed message verified");
    OQS_MEM_cleanse(storage, sizeof storage);
}

/* Compute the first aligned start at or after each allocation's predecessor.
 * This calculation uses only recorded sizes, alignments and the base residue.
 */
static size_t required_bytes(const struct shape *trace, size_t length, size_t offset) {
    size_t end = offset;
    for (size_t i = 0; i < length; ++i) {
        size_t a = trace[i].alignment;
        end = ((end + a - 1) / a) * a + trace[i].bytes;
    }
    return end - offset;
}

int main(void) {
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512");
    require(alg != NULL, "Falcon-padded-512 unavailable");
    uint8_t *pk = malloc(alg->length_public_key);
    uint8_t *sk = malloc(alg->length_secret_key);
    uint8_t *sig = malloc(alg->length_signature);
    require(pk && sk && sig, "caller allocation failed");
    require(OQS_SIG_keypair(alg, pk, sk) == OQS_SUCCESS, "key generation failed");

    /* A zero-capacity run records the provider's allocation sequence. */
    trial(alg, sk, pk, sig, 0, 0, 0);
    size_t length = count, period = 1;
    struct shape trace[MAX_REQUESTS];
    require(spills == length, "zero-capacity control missed a spill");
    for (size_t i = 0; i < length; ++i) {
        trace[i] = (struct shape){requests[i].alignment, requests[i].bytes};
        if (trace[i].alignment > period) period = trace[i].alignment;
        printf("{\"request\":%zu,\"alignment_bytes\":%zu,\"requested_bytes\":%zu}\n",
               i + 1, trace[i].alignment, trace[i].bytes);
    }
    size_t worst_offset = 0, worst_capacity = required_bytes(trace, length, 0);
    for (size_t offset = 1; offset < period; ++offset) {
        size_t need = required_bytes(trace, length, offset);
        if (need > worst_capacity) { worst_capacity = need; worst_offset = offset; }
    }
    require(worst_capacity <= MAX_CAPACITY, "recorded shape exceeds fixture storage");
    size_t offsets[] = {0, worst_offset};
    size_t actual_trials = 0;
    for (size_t j = 0; j < (worst_offset ? 2u : 1u); ++j) {
        size_t offset = offsets[j], need = required_bytes(trace, length, offset);
        for (size_t short_by = 0; short_by <= 1; ++short_by) {
            trial(alg, sk, pk, sig, offset, need - short_by, (uint8_t)(++actual_trials));
            require(count == length, "provider request count changed between trials");
            for (size_t i = 0; i < length; ++i) {
                require(requests[i].alignment == trace[i].alignment && requests[i].bytes == trace[i].bytes,
                        "provider request shape changed between trials");
            }
            require(cursor == need && spills == short_by, "measured spill boundary differs from prediction");
            printf("{\"base_residue\":%zu,\"capacity_bytes\":%zu,\"aligned_heap_spills\":%zu,\"signature_verified\":true}\n",
                   offset, capacity, spills);
        }
    }
    printf("{\"result\":\"PASS\",\"provider\":\"Falcon-padded-512\",\"liboqs\":\"%s\","
           "\"alignment_period_bytes\":%zu,\"aligned_base_capacity_bytes\":%zu,"
           "\"worst_base_capacity_bytes\":%zu,\"boundary_signatures_verified\":%zu,"
           "\"scope\":\"signing-thread aligned_alloc calls with whole-buffer reset\",\"physical_board\":false}\n",
           OQS_version(), period, required_bytes(trace, length, 0), worst_capacity, actual_trials);
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    free(pk);
    free(sig);
    OQS_SIG_free(alg);
    OQS_destroy();
    return 0;
}
