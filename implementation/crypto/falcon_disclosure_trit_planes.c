#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Research transport codec. Its output reconstructs the ordinary Falcon key.
 * All five test keys per selector family below are public test material.
 * No change to the Falcon signer, signature, commitment or verification rule. */
enum { Q = 12289, N = 512, RAW = 897, SHORT = 871, KEYS = 128, MSGS = 4,
       SIG = 666, ROUNDS = 15, TAG = 0xa1, TRIT_RANKS = 129140163 };
static const uint32_t mask27 = (1u << 27) - 1u;

static void check(int ok, const char *why) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", why); exit(1); }
}

/* Falcon's ordinary header is followed by 512 big-endian 14-bit fields. */
static int unpack_raw(const uint8_t *raw, uint16_t a[N]) {
    if (raw[0] != 9) return 0;
    unsigned pos = 1, bits = 0;
    uint32_t buf = 0;
    for (unsigned i = 0; i < N; ++i) {
        while (bits < 14) { buf = (buf << 8) | raw[pos++]; bits += 8; }
        bits -= 14;
        a[i] = (uint16_t)((buf >> bits) & 16383u);
        if (a[i] >= Q) return 0;
    }
    return 1;
}

static void pack_raw(const uint16_t a[N], uint8_t raw[RAW]) {
    unsigned pos = 1, bits = 0;
    uint32_t buf = 0;
    raw[0] = 9;
    for (unsigned i = 0; i < N; ++i) {
        buf = (buf << 14) | a[i]; bits += 14;
        while (bits >= 8) { bits -= 8; raw[pos++] = (uint8_t)(buf >> bits); }
    }
}

/* Choose the first absent value among 12288, 12287, 12286, 12285.
 * Selector 4 is the ordinary-key fallback. Requiring the first absent value
 * gives each key a single encoding, including keys supplied by a peer. */
static unsigned selector(const uint16_t a[N]) {
    unsigned present = 0;
    for (unsigned i = 0; i < N; ++i) {
        if (a[i] >= Q - 4) present |= 1u << (Q - 1 - a[i]);
    }
    for (unsigned m = 0; m < 4; ++m) if (!(present & (1u << m))) return m;
    return 4;
}

/* Thirty 27-bit groups occupy bits 0..809 of a 102-byte plane. Even
 * the final five-byte window, starting at byte 97, stays inside the plane. */
static void put_rank(uint8_t *plane, unsigned group, uint32_t rank) {
    unsigned bit = 27 * group;
    uint64_t word = (uint64_t)rank << (bit % 8);
    for (unsigned j = 0; j < 5; ++j) plane[bit / 8 + j] |= (uint8_t)(word >> (8 * j));
}

static uint32_t get_rank(const uint8_t *plane, unsigned group) {
    unsigned bit = 27 * group;
    uint64_t word = 0;
    for (unsigned j = 0; j < 5; ++j) word |= (uint64_t)plane[bit / 8 + j] << (8 * j);
    return (uint32_t)(word >> (bit % 8)) & mask27;
}

static size_t encode(const uint8_t raw[RAW], uint8_t out[RAW]) {
    uint16_t a[N];
    if (!unpack_raw(raw, a)) return 0;
    unsigned m = selector(a);
    if (m == 4) { memcpy(out, raw, RAW); return RAW; }
    /* Exchange the absent symbol with 12288. Every resulting value is
     * in [0,12287], exactly three banks of 4096 values. */
    for (unsigned i = 0; i < N; ++i) if (a[i] == Q - 1) a[i] = (uint16_t)(Q - 1 - m);
    out[0] = TAG;
    for (unsigned i = 0; i < N; i += 2) {
        unsigned p = 1 + 3 * (i / 2), x = a[i] & 4095u, y = a[i + 1] & 4095u;
        out[p] = (uint8_t)x;
        out[p + 1] = (uint8_t)((x >> 8) | (y << 4));
        out[p + 2] = (uint8_t)(y >> 4);
    }
    uint8_t *plane = out + 769;
    memset(plane, 0, 102);
    for (unsigned g = 0; g < 30; ++g) {
        uint32_t rank = 0;
        for (int j = 16; j >= 0; --j) rank = 3 * rank + (a[17 * g + j] >> 12);
        put_rank(plane, g, rank);
    }
    unsigned tail = (a[510] >> 12) + 3u * (a[511] >> 12);
    plane[101] |= (uint8_t)((tail << 2) | (m << 6));
    return SHORT;
}

static int decode(const uint8_t *in, size_t len, uint8_t raw[RAW]) {
    uint16_t a[N];
    if (len == RAW) {
        if (!unpack_raw(in, a) || selector(a) != 4) return 0;
        memcpy(raw, in, RAW); return 1;
    }
    if (len != SHORT || in[0] != TAG) return 0;
    const uint8_t *plane = in + 769;
    unsigned tail = (plane[101] >> 2) & 15u, m = plane[101] >> 6;
    if (tail >= 9) return 0;
    for (unsigned i = 0; i < N; i += 2) {
        unsigned p = 1 + 3 * (i / 2);
        a[i] = (uint16_t)(in[p] | ((in[p + 1] & 15u) << 8));
        a[i + 1] = (uint16_t)((in[p + 1] >> 4) | (in[p + 2] << 4));
    }
    for (unsigned g = 0; g < 30; ++g) {
        uint32_t rank = get_rank(plane, g);
        if (rank >= TRIT_RANKS) return 0;
        for (unsigned j = 0; j < 17; ++j) {
            a[17 * g + j] |= (uint16_t)((rank % 3u) << 12);
            rank /= 3u;
        }
    }
    a[510] |= (uint16_t)((tail % 3u) << 12);
    a[511] |= (uint16_t)((tail / 3u) << 12);
    for (unsigned i = 0; i < N; ++i) if (a[i] == Q - 1 - m) a[i] = Q - 1;
    if (selector(a) != m) return 0;
    pack_raw(a, raw); return 1;
}

static void controls(void) {
    uint16_t a[N] = {0};
    uint8_t raw[RAW], wire[RAW], restored[RAW];
    for (unsigned m = 0; m <= 4; ++m) {
        if (m) a[m - 1] = (uint16_t)(Q - m);
        pack_raw(a, raw);
        size_t n = encode(raw, wire);
        check(n == (size_t)(m == 4 ? RAW : SHORT), "selector length");
        if (m < 4) check((wire[SHORT - 1] >> 6) == m, "selector bits");
        check(decode(wire, n, restored) && !memcmp(restored, raw, RAW), "selector restore");
        if (m < 4) check(!decode(raw, RAW, restored), "redundant raw form");
    }
    /* Cover every legal coefficient in both high and low packing positions. */
    for (unsigned phase = 0; phase < 2; ++phase) {
        for (unsigned start = 0; start < Q; start += 256) {
            memset(a, 0, sizeof(a));
            for (unsigned j = 0; j < 256 && start + j < Q; ++j) a[2*j + phase] = (uint16_t)(start + j);
            pack_raw(a, raw); size_t n = encode(raw, wire);
            check(n && decode(wire, n, restored) && !memcmp(restored, raw, RAW), "coefficient coverage");
        }
    }
    memset(a, 0, sizeof(a)); a[0] = 4096; a[1] = 8192; a[510] = 8192; a[511] = 4096;
    pack_raw(a, raw); check(encode(raw, wire) == SHORT, "layout fixture");
    check(wire[769] == 7 && wire[870] == 20, "trit order and tail bits");
    check(!decode(wire, SHORT - 1, restored) && !decode(wire, SHORT + 1, restored), "length");
    wire[0] ^= 1; check(!decode(wire, SHORT, restored), "unknown tag"); wire[0] ^= 1;
    wire[870] |= 64; check(!decode(wire, SHORT, restored), "nonminimal selector");
    wire[870] = 36; check(!decode(wire, SHORT, restored), "tail rank 9");
    wire[870] = 20; memset(wire + 769, 0, 4); put_rank(wire + 769, 0, TRIT_RANKS);
    check(!decode(wire, SHORT, restored), "group rank exactly 3^17");
    a[0] = Q; pack_raw(a, raw);
    check(!encode(raw, wire) && !decode(raw, RAW, restored), "out-of-field coefficient");
}

/* Public deterministic fixtures. Never use this generator for wallet funds. */
static uint64_t counter;
static void fixture_random(uint8_t *out, size_t n) {
    while (n) {
        uint8_t block[32] = "Sitoshi-Falcon-trit-v1", digest[32];
        for (unsigned j = 0; j < 8; ++j) block[24+j] = (uint8_t)(counter >> (8*j));
        ++counter; SHA256(block, sizeof(block), digest);
        size_t take = n < sizeof(digest) ? n : sizeof(digest);
        memcpy(out, digest, take); out += take; n -= take;
    }
}

typedef struct {
    uint8_t raw[RAW], wire[RAW], msg[MSGS][32], sig[MSGS][SIG];
    size_t wire_len;
} Fixture;
static Fixture fixtures[KEYS];

static uint64_t thread_ns(void) {
    struct timespec t;
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
}

static uint64_t panel(const OQS_SIG *alg, unsigned compact, unsigned payments, unsigned start) {
    uint8_t restored[RAW];
    uint64_t begin = thread_ns();
    for (unsigned k = 0; k < KEYS; ++k) {
        const Fixture *f = &fixtures[(start + k) % KEYS];
        const uint8_t *pk = f->raw;
        if (compact) { check(decode(f->wire, f->wire_len, restored), "timed decode"); pk = restored; }
        for (unsigned j = 0; j < payments; ++j)
            check(OQS_SIG_verify(alg, f->msg[j], 32, f->sig[j], SIG, pk) == OQS_SUCCESS, "timed verify");
    }
    return thread_ns() - begin;
}

static int compare_double(const void *pa, const void *pb) {
    double a = *(const double *)pa, b = *(const double *)pb;
    return (a > b) - (a < b);
}

int main(void) {
    controls();
    cpu_set_t available, one;
    check(sched_getaffinity(0, sizeof(available), &available) == 0, "get affinity");
    int cpu = 0; while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &available)) ++cpu;
    check(cpu < CPU_SETSIZE, "available CPU"); CPU_ZERO(&one); CPU_SET(cpu, &one);
    check(sched_setaffinity(0, sizeof(one), &one) == 0, "pin CPU");
    OQS_init(); OQS_randombytes_custom_algorithm(fixture_random);
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512");
    check(alg && alg->length_public_key == RAW && alg->length_signature == SIG, "Falcon-padded-512 sizes");
    uint8_t *sk = malloc(alg->length_secret_key); check(sk != NULL, "key buffer");
    size_t counts[5] = {0}, framed = 0;
    for (unsigned i = 0; i < KEYS; ++i) {
        Fixture *f = &fixtures[i]; uint8_t restored[RAW];
        check(OQS_SIG_keypair(alg, f->raw, sk) == OQS_SUCCESS, "keypair");
        f->wire_len = encode(f->raw, f->wire);
        check(decode(f->wire, f->wire_len, restored) && !memcmp(restored, f->raw, RAW), "exact key restore");
        for (unsigned k = 0; k < i; ++k) check(memcmp(fixtures[k].raw, f->raw, RAW) != 0, "distinct keys");
        ++counts[f->wire_len == RAW ? 4 : f->wire[SHORT-1] >> 6]; framed += 3 + f->wire_len;
        for (unsigned j = 0; j < MSGS; ++j) {
            uint8_t label[4] = {0x53, 0x46, (uint8_t)i, (uint8_t)j}; size_t bytes = 0;
            SHA256(label, sizeof(label), f->msg[j]);
            check(OQS_SIG_sign(alg, f->sig[j], &bytes, f->msg[j], 32, sk) == OQS_SUCCESS && bytes == SIG, "sign");
            check(OQS_SIG_verify(alg, f->msg[j], 32, f->sig[j], bytes, restored) == OQS_SUCCESS, "restored verify");
            f->msg[j][0] ^= 1;
            check(OQS_SIG_verify(alg, f->msg[j], 32, f->sig[j], bytes, restored) != OQS_SUCCESS, "changed message");
            f->msg[j][0] ^= 1;
        }
    }
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    printf("{\"liboqs\":\"%s\",\"cpu\":%d,\"distinct_keys\":%d,\"selector_counts_0_to_3_then_raw\":[%zu,%zu,%zu,%zu,%zu],\"ordinary_framed_B\":%d,\"candidate_framed_B\":%zu,\"timings\":[", OQS_version(), cpu, KEYS, counts[0], counts[1], counts[2], counts[3], counts[4], KEYS*(RAW+3), framed);
    for (unsigned payments = 1; payments <= 4; payments += 3) {
        double ratios[ROUNDS]; panel(alg, 0, payments, 0); panel(alg, 1, payments, 0);
        printf("%s{\"payments_per_disclosure\":%u,\"paired_panel_ns_stock_then_codec\":[", payments == 1 ? "" : ",", payments);
        for (unsigned r = 0; r < ROUNDS; ++r) {
            uint64_t t[2]; unsigned first = r % 2, start = (17 * r) % KEYS;
            t[first] = panel(alg, first, payments, start); t[1-first] = panel(alg, 1-first, payments, start);
            ratios[r] = (double)t[1] / (double)t[0];
            printf("%s[%llu,%llu]", r ? "," : "", (unsigned long long)t[0], (unsigned long long)t[1]);
        }
        qsort(ratios, ROUNDS, sizeof(ratios[0]), compare_double);
        printf("],\"median_paired_codec_over_stock\":%.6f}", ratios[ROUNDS/2]);
    }
    puts("],\"scope\":\"key transport and native Falcon verification; no chain or hardware signer\",\"status\":\"PASS\"}");
    OQS_SIG_free(alg); OQS_destroy(); return 0;
}
