// Public FRI terminal evaluation benchmark for the two-fold Turn 1524 dimensions.
// Inputs are fresh deterministic fixtures. Timings cover evaluation at already
// projected coordinates, including the dot reader's per-coordinate power table.
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <random>
#include <sched.h>
#include <set>
#include <stdexcept>
#include <string>
#include <time.h>
#include <vector>
#include <openssl/sha.h>

using Word = uint64_t;
using Wide = __uint128_t;
using Vec = std::vector<Word>;
constexpr Word E = 0xffffffffULL;
constexpr Word P = 0xffffffff00000001ULL;
constexpr unsigned DEGREE_COUNT = 2048, DOMAIN = 1u << 17, INITIAL_COSETS = 1u << 19;
constexpr unsigned QUERIES = 121, OWNERS = 12, REPS = 12;
constexpr Word SEED = 152403;

static void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}
static Word sub(Word a, Word b) { return a >= b ? a - b : P - (b - a); }

// 2^64 = 2^32 - 1 (mod P). Both parts of the high word fit in 32 bits.
static inline Word reduce(Wide value) {
    Word lo = Word(value), hi = Word(value >> 64);
    Word high_digit = hi >> 32;
    Word a = lo - high_digit;
    if (lo < high_digit) a -= E;
    Word b = (hi & E) * E;
    Word s = a + b;
    if (s < a) s += E;
    return s >= P ? s - P : s;
}
static Word horner(const Vec& c, Word x) {
    Word y = c.back();
    for (size_t i = c.size() - 1; i > 0; --i) y = reduce(Wide(y) * x + c[i - 1]);
    return y;
}
static Word dot16(const Vec& c, Word x) {
    std::array<Word, 17> power{};
    power[0] = 1;
    power[1] = x;
    for (unsigned i = 2; i <= 16; ++i) power[i] = reduce(Wide(power[i - 1]) * x);
    Word y = 0;
    size_t end = c.size();
    while (end) {
        size_t count = (end - 1) % 16 + 1, begin = end - count;
        Wide acc = Wide(y) * power[count] + c[begin];
        Word wraps = 0;
        for (size_t j = 1; j < count; ++j) {
            Wide previous = acc;
            acc += Wide(c[begin + j]) * power[j];
            wraps += acc < previous;
        }
        // Each unsigned accumulator wrap contributes 2^128 = -2^32 (mod P).
        y = sub(reduce(acc), wraps << 32);
        end = begin;
    }
    return y;
}

// Reference arithmetic uses native wide remainder throughout, independently of reduce().
static Word ref_mul(Word a, Word b) { return Word(Wide(a) * b % P); }
static Word ref_pow(Word x, Word n) {
    Word y = 1;
    while (n) {
        if (n & 1) y = ref_mul(y, x);
        x = ref_mul(x, x);
        n >>= 1;
    }
    return y;
}
static Word ref_horner(const Vec& c, Word x) {
    Word y = 0;
    for (auto i = c.rbegin(); i != c.rend(); ++i) y = Word((Wide(y) * x + *i) % P);
    return y;
}
static Vec full_transform(const Vec& c, Word root) {
    Vec a(DOMAIN, 0);
    std::copy(c.begin(), c.end(), a.begin());
    for (unsigned i = 1, j = 0; i < DOMAIN; ++i) {
        unsigned bit = DOMAIN / 2;
        while (j & bit) { j ^= bit; bit >>= 1; }
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (unsigned width = 2; width <= DOMAIN; width *= 2) {
        Word stride = ref_pow(root, DOMAIN / width);
        for (unsigned start = 0; start < DOMAIN; start += width) {
            Word w = 1;
            for (unsigned j = start; j < start + width / 2; ++j) {
                Word u = a[j], v = ref_mul(w, a[j + width / 2]);
                a[j] = Word((Wide(u) + v) % P);
                a[j + width / 2] = Word((Wide(u) + P - v) % P);
                w = ref_mul(w, stride);
            }
        }
    }
    return a;
}
static void arithmetic_controls() {
    std::mt19937_64 rng(152404);
    const Vec edge{0, 1, E, E + 1, P - 2, P - 1};
    for (Word hi : Vec{0, 1, E, E + 1, P, UINT64_MAX}) {
        for (Word lo : Vec{0, 1, E, E + 1, P, UINT64_MAX}) {
            Wide n = (Wide(hi) << 64) | lo;
            require(reduce(n) == n % P, "wide boundary reduction");
        }
    }
    for (unsigned i = 0; i < 100000; ++i) {
        Word hi = rng(), lo = rng();
        Wide n = (Wide(hi) << 64) | lo;
        require(reduce(n) == n % P, "wide random reduction");
    }
    for (unsigned length : {1u, 2u, 15u, 16u, 17u, 31u, 32u, 33u, 2048u}) {
        for (unsigned family = 0; family < 3; ++family) {
            Vec c(length, 0);
            for (Word& a : c) {
                if (family == 1) a = P - 1;
                if (family == 2) a = rng() % P;
            }
            for (Word x : edge) {
                Word expected = ref_horner(c, x);
                require(horner(c, x) == expected && dot16(c, x) == expected, "terminal boundary");
            }
        }
    }
}
struct Owner { Vec c, x, expected, out; };
static void evaluate(Owner& o, unsigned method) {
    if (method == 0 || method == 2) {
        for (size_t i = 0; i < o.x.size(); ++i)
            o.out[i] = method == 0 ? horner(o.c, o.x[i]) : dot16(o.c, o.x[i]);
        return;
    }
    size_t i = 0;
    for (; i + 4 <= o.x.size(); i += 4) {
        std::array<Word, 4> y, x;
        y.fill(o.c.back());
        std::copy_n(o.x.begin() + i, 4, x.begin());
        for (size_t j = o.c.size() - 1; j > 0; --j) {
            for (unsigned k = 0; k < 4; ++k) y[k] = reduce(Wide(y[k]) * x[k] + o.c[j - 1]);
        }
        std::copy(y.begin(), y.end(), o.out.begin() + i);
    }
    for (; i < o.x.size(); ++i) o.out[i] = horner(o.c, o.x[i]);
}
static Word thread_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return Word(t.tv_sec) * 1000000000 + Word(t.tv_nsec);
}
static int pin() {
    cpu_set_t allowed, one;
    CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "get affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) if (CPU_ISSET(i, &allowed)) {
        CPU_ZERO(&one);
        CPU_SET(i, &one);
        require(sched_setaffinity(0, sizeof(one), &one) == 0, "set affinity");
        return i;
    }
    throw std::runtime_error("empty affinity");
}
static void append_le(std::vector<unsigned char>& data, Word x) {
    for (unsigned i = 0; i < 8; ++i) data.push_back(static_cast<unsigned char>(x >> (8 * i)));
}
static std::string fingerprint(const std::vector<unsigned char>& wire) {
    unsigned char digest[SHA256_DIGEST_LENGTH];
    require(SHA256(wire.data(), wire.size(), digest) != nullptr, "fixture hash");
    const char* hex = "0123456789abcdef";
    std::string result;
    for (unsigned char b : digest) { result += hex[b >> 4]; result += hex[b & 15]; }
    return result;
}
static void emit_vec(const Vec& v) {
    std::cout << '[';
    for (size_t i = 0; i < v.size(); ++i) { if (i) std::cout << ','; std::cout << v[i]; }
    std::cout << ']';
}
int main() try {
    int cpu = pin();
    arithmetic_controls();
    Word root = ref_pow(7, (P - 1) / DOMAIN);
    require(ref_pow(root, DOMAIN) == 1 && ref_pow(root, DOMAIN / 2) == P - 1, "domain order");
    std::mt19937_64 rng(SEED);
    std::vector<unsigned char> fixture;
    std::vector<Owner> owners(OWNERS);
    Vec query_counts;
    for (auto& o : owners) {
        o.c.resize(DEGREE_COUNT);
        for (Word& v : o.c) { do { v = rng(); } while (v >= P); append_le(fixture, v); }
        std::set<unsigned> initial, projected;
        while (initial.size() < QUERIES) initial.insert(unsigned(rng() & (INITIAL_COSETS - 1)));
        for (unsigned i : initial) { append_le(fixture, i); projected.insert(i % DOMAIN); }
        Vec evaluations = full_transform(o.c, root);
        for (unsigned i : projected) {
            Word x = ref_pow(root, i);
            require(ref_horner(o.c, x) == evaluations[i], "transform coordinate");
            o.x.push_back(x);
            o.expected.push_back(evaluations[i]);
        }
        o.out.resize(o.x.size());
        query_counts.push_back(o.x.size());
        for (unsigned m = 0; m < 3; ++m) {
            evaluate(o, m);
            require(o.out == o.expected, "untimed terminal comparison");
        }
    }
    // All six method orders occur twice. Each timed pass visits every owner.
    const unsigned order[6][3] = {{0,1,2},{2,1,0},{1,2,0},{0,2,1},{2,0,1},{1,0,2}};
    std::array<Vec, 3> durations;
    for (unsigned rep = 0; rep < REPS; ++rep) for (unsigned m : order[rep % 6]) {
        for (auto& o : owners) std::fill(o.out.begin(), o.out.end(), P);
        Word t = thread_ns();
        for (auto& o : owners) evaluate(o, m);
        Word elapsed = thread_ns() - t;
        require(elapsed > 0, "empty timing");
        durations[m].push_back(elapsed);
        for (const auto& o : owners) require(o.out == o.expected, "timed terminal comparison");
    }
    std::cout << "{\"status\":\"PASS\",\"scope\":\"public terminal evaluation only\",\"pinned_cpu\":" << cpu
              << ",\"fixture_seed\":" << SEED << ",\"fixture_sha256\":\"" << fingerprint(fixture)
              << "\",\"owners\":" << OWNERS << ",\"coefficients_per_owner\":" << DEGREE_COUNT
              << ",\"terminal_domain\":" << DOMAIN << ",\"initial_queries_per_owner\":" << QUERIES
              << ",\"distinct_terminal_coordinates_per_owner\":";
    emit_vec(query_counts);
    std::cout << ",\"panel_thread_ns\":{";
    const char* names[] = {"scalar_horner", "four_point_horner", "dot16"};
    for (unsigned m = 0; m < 3; ++m) {
        if (m) std::cout << ',';
        std::cout << '"' << names[m] << "\":";
        emit_vec(durations[m]);
    }
    std::cout << "}}\n";
    return 0;
} catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
