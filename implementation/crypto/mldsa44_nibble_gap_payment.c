#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <assert.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { ROWS = 4, WIDTH = 256, OMEGA = 80, HINT = 84, PREFIX = 2336,
       SIG = 2420, PK = 1312, MAX_TAIL = 71, PAYMENTS = 1024, PAIRS = 12,
       STOCK_FIRST_WU = 3973, STOCK_FLOOR_WU = 3256 };

typedef struct {
    uint8_t pk[PK], message[32], stock[SIG], packed[PREFIX + MAX_TAIL];
    size_t tail_len;
} Payment;

/* Flatten the four polynomials in FIPS row order. A nibble 15 skips
 * 15 positions. A nibble d < 15 skips d positions and emits the next
 * position. Low nibble first. An unused final high nibble must equal 15.
 * The surrounding witness item supplies the byte length. */
static void put_nibble(uint8_t *out, size_t *used, unsigned value) {
    assert(value <= 15 && *used < 2 * MAX_TAIL);
    size_t byte = *used / 2;
    if (*used % 2 == 0) out[byte] = (uint8_t)(0xf0 | value);
    else out[byte] = (uint8_t)((out[byte] & 15) | (value << 4));
    ++*used;
}

/* For h emitted positions, the total skipped distance is at most 1024-h.
 * The stream uses at most h + floor((1024-h)/15) nibbles. This bound is
 * nondecreasing up to h=80. The self-test includes a 142-nibble witness. */
static int encode(const uint8_t hint[HINT], uint8_t out[MAX_TAIL], size_t *length) {
    unsigned begin = 0, next = 0;
    size_t used = 0;
    for (unsigned row = 0; row < ROWS; ++row) {
        unsigned end = hint[OMEGA + row];
        if (end < begin || end > OMEGA) return 0;
        for (unsigned i = begin; i < end; ++i) {
            unsigned pos = WIDTH * row + hint[i];
            if (pos < next) return 0;
            unsigned gap = pos - next;
            while (gap >= 15) {
                put_nibble(out, &used, 15);
                gap -= 15;
            }
            put_nibble(out, &used, gap);
            next = pos + 1;
        }
        begin = end;
    }
    for (unsigned i = begin; i < OMEGA; ++i) if (hint[i]) return 0;
    *length = (used + 1) / 2;
    return 1;
}

static int decode(const uint8_t *in, size_t length, uint8_t hint[HINT]) {
    if (length > MAX_TAIL) return 0;
    memset(hint, 0, HINT);
    if (!length) return 1;
    size_t symbols = 2 * length;
    if ((in[length - 1] >> 4) == 15) {
        /* A pad can follow only a terminal low nibble. No other suffix
         * is ignored, so an accepted byte string has one interpretation. */
        if ((in[length - 1] & 15) == 15) return 0;
        --symbols;
    }
    unsigned next = 0, count = 0;
    for (size_t i = 0; i < symbols; ++i) {
        unsigned d = (in[i / 2] >> (4 * (i % 2))) & 15;
        next += d;
        if (next >= ROWS * WIDTH) return 0;
        if (d == 15) continue;
        if (count == OMEGA) return 0;
        hint[count++] = (uint8_t)(next % WIDTH);
        ++hint[OMEGA + next / WIDTH];
        ++next;
    }
    for (unsigned r = 1; r < ROWS; ++r) hint[OMEGA + r] += hint[OMEGA + r - 1];
    return 1;
}

static uint32_t test_random(uint32_t *state) {
    *state = *state * UINT32_C(1664525) + UINT32_C(1013904223);
    return *state;
}

static void codec_tests(void) {
    uint8_t h[HINT] = {0}, restored[HINT], wire[MAX_TAIL], again[MAX_TAIL];
    size_t n = 0, m = 0;
    assert(encode(h, wire, &n) && n == 0 && decode(wire, n, restored));
    assert(memcmp(h, restored, HINT) == 0);
    h[0] = 0; h[1] = 15; h[2] = 31;
    memset(h + OMEGA, 3, ROWS);
    assert(encode(h, wire, &n) && n == 2 && wire[0] == 0xe0 && wire[1] == 0x0f);
    assert(decode(wire, n, restored) && memcmp(h, restored, HINT) == 0);
    for (unsigned p = 0; p < WIDTH * ROWS; ++p) {
        memset(h, 0, HINT);
        h[0] = (uint8_t)(p % WIDTH);
        for (unsigned r = p / WIDTH; r < ROWS; ++r) h[OMEGA + r] = 1;
        assert(encode(h, wire, &n) && decode(wire, n, restored));
        assert(memcmp(h, restored, HINT) == 0);
    }
    memset(h, 0, HINT);
    for (unsigned i = 0; i < OMEGA; ++i) h[i] = (uint8_t)((930 + i) % WIDTH);
    h[HINT - 1] = OMEGA;
    assert(encode(h, wire, &n) && n == MAX_TAIL);
    assert(decode(wire, n, restored) && memcmp(h, restored, HINT) == 0);
    for (unsigned count = 0; count <= OMEGA; ++count)
        assert((count + (ROWS * WIDTH - count) / 15 + 1) / 2 <= MAX_TAIL);
    memset(wire, 0, sizeof wire);
    assert(!decode(wire, 41, restored)); /* 82 emitted positions */
    memset(wire, 255, sizeof wire);
    assert(!decode(wire, 1, restored)); /* dangling continuation */
    wire[35] = 0;
    assert(!decode(wire, 36, restored)); /* position past the last row */
    uint32_t state = 61;
    unsigned accepted = 0, rejected = 0;
    uint8_t sample[MAX_TAIL + 1];
    for (unsigned i = 0; i < 20000; ++i) {
        n = (test_random(&state) >> 12) % (sizeof sample + 1);
        for (size_t j = 0; j < n; ++j) sample[j] = (uint8_t)(test_random(&state) >> 24);
        if (!decode(sample, n, restored)) { ++rejected; continue; }
        ++accepted;
        assert(encode(restored, again, &m) && m == n && memcmp(sample, again, n) == 0);
    }
    assert(accepted && rejected);
    printf("{\"codec\":\"PASS\",\"largest_constructed_tail_B\":%d,\"canonical_samples\":%u,\"rejected_samples\":%u}\n", MAX_TAIL, accepted, rejected);
}

static void make_payments(OQS_SIG *alg, Payment *payments) {
    uint8_t *secret = malloc(alg->length_secret_key);
    assert(secret);
    for (unsigned i = 0; i < PAYMENTS; ++i) {
        Payment *p = &payments[i];
        size_t size = 0;
        p->message[0] = (uint8_t)i;
        p->message[1] = (uint8_t)(i >> 8);
        assert(OQS_SIG_keypair(alg, p->pk, secret) == OQS_SUCCESS);
        assert(OQS_SIG_sign(alg, p->stock, &size, p->message, sizeof p->message, secret) == OQS_SUCCESS && size == SIG);
        memcpy(p->packed, p->stock, PREFIX);
        assert(encode(p->stock + PREFIX, p->packed + PREFIX, &p->tail_len));
        uint8_t rebuilt[SIG];
        memcpy(rebuilt, p->packed, PREFIX);
        assert(decode(p->packed + PREFIX, p->tail_len, rebuilt + PREFIX));
        assert(memcmp(rebuilt, p->stock, SIG) == 0);
        assert(OQS_SIG_verify(alg, p->message, sizeof p->message, rebuilt, SIG, p->pk) == OQS_SUCCESS);
        p->message[31] ^= 1;
        assert(OQS_SIG_verify(alg, p->message, sizeof p->message, rebuilt, SIG, p->pk) != OQS_SUCCESS);
        p->message[31] ^= 1;
    }
    OQS_MEM_secure_free(secret, alg->length_secret_key);
}

static uint64_t thread_ns(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static uint64_t time_panel(OQS_SIG *alg, const Payment *payments, int packed, unsigned start) {
    uint8_t rebuilt[SIG];
    uint64_t before = thread_ns();
    for (unsigned j = 0; j < PAYMENTS; ++j) {
        const Payment *p = &payments[(start + j) % PAYMENTS];
        const uint8_t *sig = p->stock;
        if (packed) {
            memcpy(rebuilt, p->packed, PREFIX);
            assert(decode(p->packed + PREFIX, p->tail_len, rebuilt + PREFIX));
            sig = rebuilt;
        }
        assert(OQS_SIG_verify(alg, p->message, sizeof p->message, sig, SIG, p->pk) == OQS_SUCCESS);
    }
    return thread_ns() - before;
}

static int pin_core(void) {
    cpu_set_t allowed, chosen;
    assert(sched_getaffinity(0, sizeof allowed, &allowed) == 0);
    for (int i = 0; i < CPU_SETSIZE; ++i) if (CPU_ISSET(i, &allowed)) {
        CPU_ZERO(&chosen);
        CPU_SET(i, &chosen);
        assert(sched_setaffinity(0, sizeof chosen, &chosen) == 0);
        return i;
    }
    abort();
}

int main(void) {
#ifdef NDEBUG
#error This replay requires active assertions.
#endif
    codec_tests();
    int cpu = pin_core();
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("ML-DSA-44");
    assert(alg && alg->length_public_key == PK && alg->length_signature == SIG);
    Payment *payments = calloc(PAYMENTS, sizeof *payments);
    assert(payments);
    make_payments(alg, payments);
    unsigned min_tail = MAX_TAIL, max_tail = 0, tail_sum = 0;
    for (unsigned i = 0; i < PAYMENTS; ++i) {
        unsigned n = (unsigned)payments[i].tail_len;
        if (n < min_tail) min_tail = n;
        if (n > max_tail) max_tail = n;
        tail_sum += n;
    }
    time_panel(alg, payments, 0, 0);
    time_panel(alg, payments, 1, 0);
    unsigned pairs_all_savings = 0;
    int64_t smallest_panel_saving = INT64_MAX;
    for (unsigned r = 0; r < PAIRS; ++r) {
        uint64_t ns[2];
        int first = r % 2;
        ns[first] = time_panel(alg, payments, first, r * 83);
        ns[1 - first] = time_panel(alg, payments, 1 - first, r * 83);
        assert(ns[0] && ns[1]);
        uint64_t floor_wu = (STOCK_FLOOR_WU * ns[1] + ns[0] - 1) / ns[0];
        int64_t panel_saving = 0;
        unsigned fully_retained = 0;
        for (unsigned j = 0; j < PAYMENTS; ++j) {
            /* Both signature lengths have the same CompactSize width. */
            uint64_t raw = STOCK_FIRST_WU - HINT + payments[j].tail_len;
            uint64_t charge = raw > floor_wu ? raw : floor_wu;
            panel_saving += STOCK_FIRST_WU - (int64_t)charge;
            fully_retained += charge == raw;
        }
        pairs_all_savings += fully_retained == PAYMENTS;
        if (panel_saving < smallest_panel_saving) smallest_panel_saving = panel_saving;
        printf("{\"pair\":%u,\"stock_first\":%s,\"stock_thread_ns\":%" PRIu64 ",\"candidate_thread_ns\":%" PRIu64 ",\"modeled_floor_WU\":%" PRIu64 ",\"net_panel_saving_WU\":%" PRId64 ",\"payments_retaining_full_saving\":%u}\n", r, first == 0 ? "true" : "false", ns[0], ns[1], floor_wu, panel_saving, fully_retained);
    }
    printf("{\"status\":\"PASS\",\"cpu\":%d,\"liboqs\":\"%s\",\"fresh_keys\":%d,\"tail_B_min_mean_max\":[%u,%.4f,%u],\"panel_wire_saving_B\":%u,\"pairs_retaining_all_wire_savings\":%u,\"least_observed_mean_saving_WU_per_input\":%.4f,\"scope\":\"Warm single-host signature verification. Candidate includes prefix copy and canonical decode. First-use pricing imports the 3973 WU input and 3256 WU floor.\"}\n", cpu, OQS_version(), PAYMENTS, min_tail, (double)tail_sum / PAYMENTS, max_tail, (unsigned)(PAYMENTS * HINT) - tail_sum, pairs_all_savings, (double)smallest_panel_saving / PAYMENTS);
    free(payments);
    OQS_SIG_free(alg);
    OQS_destroy();
    return 0;
}
