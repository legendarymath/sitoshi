#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

/* ML-DSA-44, pure mode, empty context, 32-byte wallet payment digest.
 * The independent verifier uses public data only. Its automatic storage and
 * input copy share the guarded stack. The host driver owns the oracle keys. */
enum { Q = 8380417, N = 256, G1 = 131072, G2 = 95232, BETA = 78,
       PK = 1312, SIG = 2420, HINT = 32 + 4 * 576, CAP = 12288, KEYS = 16 };
typedef int32_t Poly[N];
typedef struct { uint8_t pk[PK], sig[SIG], msg[32]; } Payment;
typedef struct { uint64_t lane[25]; unsigned rate, pos; } Shake;

static uint64_t rol(uint64_t v, unsigned n) {
    return n ? (v << n) | (v >> (64 - n)) : v;
}

static void permute(uint64_t a[25]) {
    static const uint64_t rc[24] = {
        0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,0x8000808bULL,
        0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,
        0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,
        0x80000001ULL,0x8000000080008008ULL
    };
    static const unsigned rot[25] = {0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
    uint64_t b[25], c[5];
    for (unsigned r = 0; r < 24; ++r) {
        for (unsigned x = 0; x < 5; ++x)
            c[x] = a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20];
        for (unsigned y = 0; y < 5; ++y) {
            for (unsigned x = 0; x < 5; ++x) {
                unsigned i = x + 5*y;
                uint64_t d = c[(x+4)%5] ^ rol(c[(x+1)%5], 1);
                b[y + 5*((2*x+3*y)%5)] = rol(a[i] ^ d, rot[i]);
            }
        }
        for (unsigned y = 0; y < 5; ++y)
            for (unsigned x = 0; x < 5; ++x)
                a[x+5*y] = b[x+5*y] ^ (~b[(x+1)%5+5*y] & b[(x+2)%5+5*y]);
        a[0] ^= rc[r];
    }
}

static void init(Shake *s, unsigned rate) { *s = (Shake){.rate = rate}; }
static void xor_byte(Shake *s, unsigned pos, uint8_t v) {
    s->lane[pos/8] ^= (uint64_t)v << (8*(pos%8));
}
static void absorb(Shake *s, const uint8_t *p, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        xor_byte(s, s->pos, p[i]);
        if (++s->pos == s->rate) { permute(s->lane); s->pos = 0; }
    }
}
static void finish(Shake *s) {
    xor_byte(s, s->pos, 0x1f);
    xor_byte(s, s->rate-1, 0x80);
    s->pos = s->rate;
}
static uint8_t take(Shake *s) {
    if (s->pos == s->rate) { permute(s->lane); s->pos = 0; }
    unsigned i = s->pos++;
    return (uint8_t)(s->lane[i/8] >> (8*(i%8)));
}
static void squeeze(Shake *s, uint8_t *out, unsigned count) {
    finish(s);
    for (unsigned i = 0; i < count; ++i) out[i] = take(s);
}

static int32_t addq(int32_t a, int32_t b) { int32_t v = a+b; return v >= Q ? v-Q : v; }
static int32_t subq(int32_t a, int32_t b) { return a >= b ? a-b : a-b+Q; }
static int32_t mulq(int32_t a, int32_t b) { return (int32_t)((int64_t)a*b % Q); }

/* 1753^BitRev8(k). Generate the public factors without a writable table. */
static int32_t twiddle(unsigned k) {
    int32_t w = 1;
    for (unsigned i = 0; i < 8; ++i, k >>= 1) {
        w = mulq(w, w);
        if (k & 1) w = mulq(w, 1753);
    }
    return w;
}
static void forward(Poly a) {
    unsigned k = 0;
    for (unsigned len = 128; len; len /= 2) {
        for (unsigned start = 0; start < N; start += 2*len) {
            int32_t z = twiddle(++k);
            for (unsigned j = start; j < start+len; ++j) {
                int32_t t = mulq(z, a[j+len]);
                a[j+len] = subq(a[j], t);
                a[j] = addq(a[j], t);
            }
        }
    }
}
static void inverse(Poly a) {
    unsigned k = 256;
    for (unsigned len = 1; len < N; len *= 2) {
        for (unsigned start = 0; start < N; start += 2*len) {
            int32_t z = Q - twiddle(--k);
            for (unsigned j = start; j < start+len; ++j) {
                int32_t t = a[j];
                a[j] = addq(t, a[j+len]);
                a[j+len] = mulq(z, subq(t, a[j+len]));
            }
        }
    }
    for (unsigned j = 0; j < N; ++j) a[j] = mulq(a[j], 8347681);
}
static unsigned field(const uint8_t *src, unsigned i, unsigned width) {
    unsigned v = 0;
    for (unsigned j = 0; j < width; ++j) {
        unsigned bit = i*width+j;
        v |= ((unsigned)(src[bit/8] >> (bit%8)) & 1u) << j;
    }
    return v;
}
static void challenge(Poly c, const uint8_t seed[32]) {
    Shake s;
    init(&s, 136); absorb(&s, seed, 32); finish(&s);
    uint64_t signs = 0;
    for (unsigned j = 0; j < 8; ++j) signs |= (uint64_t)take(&s) << (8*j);
    memset(c, 0, sizeof(Poly));
    for (unsigned j = N-39; j < N; ++j) {
        unsigned b;
        do { b = take(&s); } while (b > j);
        c[j] = c[b]; c[b] = (signs & 1) ? Q-1 : 1; signs >>= 1;
    }
    forward(c);
}
static void matrix_product(Poly acc, const Poly z, const uint8_t rho[32], unsigned row, unsigned col) {
    Shake s;
    uint8_t suffix[2] = {(uint8_t)col, (uint8_t)row};
    init(&s, 168); absorb(&s, rho, 32); absorb(&s, suffix, 2); finish(&s);
    for (unsigned j = 0; j < N; ++j) {
        unsigned v;
        do {
            v = take(&s);
            v |= (unsigned)take(&s) << 8;
            v |= (unsigned)(take(&s) & 127) << 16;
        } while (v >= Q);
        acc[j] = addq(acc[j], mulq((int32_t)v, z[j]));
    }
}
static unsigned high_bits(int32_t v, int hint) {
    int high = (v+G2-1)/(2*G2);
    int low = v-high*(2*G2);
    if (high == 44) { high = 0; low = v-Q; }
    if (!hint) return (unsigned)high;
    return (unsigned)((high + (low > 0 ? 1 : 43)) % 44);
}

static __attribute__((noinline)) int wallet_verify(const Payment *p) {
    const uint8_t *h = p->sig + HINT;
    unsigned start = 0;
    for (unsigned r = 0; r < 4; ++r) {
        unsigned end = h[80+r];
        if (end < start || end > 80) return 0;
        for (unsigned i = start+1; i < end; ++i) if (h[i-1] >= h[i]) return 0;
        start = end;
    }
    for (unsigned i = start; i < 80; ++i) if (h[i]) return 0;

    Shake hash;
    uint8_t digest[64], prefix[2] = {0, 0};
    init(&hash, 136); absorb(&hash, p->pk, PK); squeeze(&hash, digest, 64);
    init(&hash, 136); absorb(&hash, digest, 64); absorb(&hash, prefix, 2);
    absorb(&hash, p->msg, sizeof(p->msg)); squeeze(&hash, digest, 64);
    init(&hash, 136); absorb(&hash, digest, 64);
    Poly c, acc, tmp;
    challenge(c, p->sig);
    unsigned hint_pos = 0;
    for (unsigned row = 0; row < 4; ++row) {
        memset(acc, 0, sizeof(acc));
        for (unsigned col = 0; col < 4; ++col) {
            const uint8_t *packed = p->sig + 32 + 576*col;
            for (unsigned i = 0; i < N; ++i) {
                int32_t z = G1 - (int32_t)field(packed, i, 18);
                if (z <= -(G1-BETA) || z >= G1-BETA) return 0;
                tmp[i] = z < 0 ? z+Q : z;
            }
            forward(tmp);
            matrix_product(acc, tmp, p->pk, row, col);
        }
        for (unsigned i = 0; i < N; ++i)
            tmp[i] = (int32_t)(field(p->pk+32+320*row, i, 10) << 13);
        forward(tmp);
        for (unsigned i = 0; i < N; ++i) acc[i] = subq(acc[i], mulq(c[i], tmp[i]));
        inverse(acc);
        for (unsigned i = 0; i < N; i += 4) {
            uint32_t word = 0;
            for (unsigned j = 0; j < 4; ++j) {
                int hint = hint_pos < h[80+row] && h[hint_pos] == i+j;
                hint_pos += (unsigned)hint;
                word |= high_bits(acc[i+j], hint) << (6*j);
            }
            uint8_t bytes[3] = {(uint8_t)word, (uint8_t)(word>>8), (uint8_t)(word>>16)};
            absorb(&hash, bytes, 3);
        }
    }
    squeeze(&hash, digest, 32);
    return memcmp(digest, p->sig, 32) == 0;
}

static ucontext_t caller, worker;
static Payment transport;
static uint8_t *stack_base;
static int checked, local_in_guard;
static void run_on_stack(void) {
    Payment local = transport;
    uintptr_t base = (uintptr_t)stack_base, addr = (uintptr_t)&local;
    local_in_guard = addr >= base && addr <= base+CAP-sizeof(local);
    __asm__ volatile("" : "+m"(local));
    checked = wallet_verify(&local);
}
static void require(int ok, const char *label) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", label); exit(1); }
}
static uint64_t nanos(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec*1000000000ULL + (uint64_t)t.tv_nsec;
}
static size_t guarded_check(uint64_t *elapsed) {
    memset(stack_base, 0xa5, CAP);
    require(getcontext(&worker) == 0, "getcontext");
    worker.uc_stack.ss_sp = stack_base; worker.uc_stack.ss_size = CAP;
    worker.uc_stack.ss_flags = 0; worker.uc_link = &caller;
    makecontext(&worker, run_on_stack, 0);
    checked = -1; local_in_guard = 0;
    uint64_t begin = nanos();
    require(swapcontext(&caller, &worker) == 0, "swapcontext");
    *elapsed = nanos()-begin;
    require(local_in_guard && checked >= 0, "input copy and verifier return");
    size_t first = 0;
    while (first < CAP && stack_base[first] == 0xa5) ++first;
    return CAP-first;
}
static void apply_control(Payment *p, unsigned variant) {
    uint8_t *h = p->sig + HINT;
    switch (variant) {
    case 0: break;
    case 1: p->msg[31] ^= 1; break;
    case 2: p->sig[0] ^= 1; break;
    case 3: p->sig[32] = p->sig[33] = 0; p->sig[34] &= 0xfc; break;
    case 4: h[80] = 81; break;
    case 5: memset(h, 0, 84); memset(h+80, 2, 4); break;
    case 6: memset(h, 0, 84); h[79] = 1; break;
    }
}
int main(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "affinity read");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "allowed CPU");
    CPU_ZERO(&one); CPU_SET(cpu, &one);
    require(sched_setaffinity(0, sizeof(one), &one) == 0, "CPU pin");
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0 && CAP % page == 0, "page-aligned stack cap");
    size_t mapped = CAP + 2*(size_t)page;
    uint8_t *region = mmap(NULL, mapped, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    require(region != MAP_FAILED, "stack reserve");
    stack_base = region + page;
    require(mprotect(stack_base, CAP, PROT_READ|PROT_WRITE) == 0, "two guards");
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("ML-DSA-44");
    require(alg && alg->length_public_key == PK && alg->length_signature == SIG, "oracle profile");
    uint8_t *sk = malloc(alg->length_secret_key);
    require(sk != NULL, "oracle secret buffer");
    size_t peak = 0;
    for (unsigned key = 0; key < KEYS; ++key) {
        Payment good;
        require(OQS_SIG_keypair(alg, good.pk, sk) == OQS_SUCCESS, "keygen");
        OQS_randombytes(good.msg, sizeof(good.msg));
        size_t n = 0;
        require(OQS_SIG_sign(alg, good.sig, &n, good.msg, sizeof(good.msg), sk) == OQS_SUCCESS && n == SIG, "sign");
        for (unsigned variant = 0; variant < 7; ++variant) {
            transport = good;
            apply_control(&transport, variant);
            int reference = OQS_SIG_verify(alg, transport.msg, sizeof(transport.msg), transport.sig, SIG, transport.pk) == OQS_SUCCESS;
            uint64_t elapsed;
            size_t span = guarded_check(&elapsed);
            if (span > peak) peak = span;
            if (reference != (variant == 0) || checked != reference) {
                fprintf(stderr, "FAIL key=%u case=%u liboqs=%d wallet=%d\n", key, variant, reference, checked);
                return 1;
            }
            if (variant == 0) printf("{\"key\":%u,\"guarded_check_thread_ns\":%" PRIu64 ",\"observed_span_B\":%zu}\n", key, elapsed, span);
        }
    }
    OQS_MEM_secure_free(sk, alg->length_secret_key); OQS_SIG_free(alg);
    require(munmap(region, mapped) == 0, "stack unmap");
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"cpu\":%d,\"valid\":%d,\"negative\":%d,\"stack_cap_B\":%d,\"input_copy_B\":%zu,\"max_observed_span_B\":%zu,\"scope\":\"public-data self-check only; times include context switches and input copy; host stack excludes oracle and driver; no device or leakage measurement\"}\n", OQS_version(), cpu, KEYS, 6*KEYS, CAP, sizeof(Payment), peak);
    OQS_destroy();
    return 0;
}
