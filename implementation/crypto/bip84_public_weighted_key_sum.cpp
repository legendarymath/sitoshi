// Public arithmetic for the weighted witness-key equality in SIT-BIP-0501.
// Inputs to the kernel are canonical compressed keys and already assigned weights.
// The fixture generator supplies synthetic weights. It does not implement the
// recovery transcript, derive wallet keys, or change the private proof relation.
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Key = std::array<unsigned char, 33>;
using Weight = std::array<unsigned char, 32>;
struct Term { Key key; Weight weight; };
template<auto release> struct Free {
    template<class T> void operator()(T* ptr) const { release(ptr); }
};
using Num = std::unique_ptr<BIGNUM, Free<BN_free>>;
using Point = std::unique_ptr<EC_POINT, Free<EC_POINT_free>>;
using Group = std::unique_ptr<EC_GROUP, Free<EC_GROUP_free>>;
using Context = std::unique_ptr<BN_CTX, Free<BN_CTX_free>>;

void need(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}
struct Curve {
    Group group{EC_GROUP_new_by_curve_name(NID_secp256k1)};
    Context ctx{BN_CTX_new()};
    Num order{BN_new()};
    Curve() {
        need(group && ctx && order, "curve allocation");
        need(EC_GROUP_get_order(group.get(), order.get(), ctx.get()) == 1, "curve order");
    }
    Point point() const {
        Point p{EC_POINT_new(group.get())};
        need(bool(p), "point allocation");
        return p;
    }
    Point parse(const Key& key) const {
        auto p = point();
        need(key[0] == 2 || key[0] == 3, "compressed key prefix");
        need(EC_POINT_oct2point(group.get(), p.get(), key.data(), key.size(), ctx.get()) == 1, "compressed key");
        return p;
    }
    bool equal(const Point& a, const Point& b) const {
        int cmp = EC_POINT_cmp(group.get(), a.get(), b.get(), ctx.get());
        need(cmp >= 0, "point comparison");
        return cmp == 0;
    }
};
Num number(const Weight& bytes) {
    Num n{BN_bin2bn(bytes.data(), int(bytes.size()), nullptr)};
    need(bool(n), "scalar allocation");
    return n;
}
Weight encode(const BIGNUM* n) {
    Weight out{};
    need(BN_bn2binpad(n, out.data(), int(out.size())) == int(out.size()), "scalar encoding");
    return out;
}
Weight fixture_scalar(const Curve& c, unsigned char domain, unsigned index) {
    unsigned char in[5] = {domain, static_cast<unsigned char>(index >> 24),
        static_cast<unsigned char>(index >> 16), static_cast<unsigned char>(index >> 8),
        static_cast<unsigned char>(index)};
    Weight digest{};
    need(SHA256(in, sizeof(in), digest.data()) != nullptr, "fixture hash");
    auto n = number(digest);
    need(BN_nnmod(n.get(), n.get(), c.order.get(), c.ctx.get()) == 1, "fixture reduction");
    need(!BN_is_zero(n.get()), "fixture scalar is zero");
    return encode(n.get());
}
std::vector<Term> fixture(const Curve& c, unsigned count, unsigned distinct) {
    std::vector<Key> keys(distinct);
    for (unsigned i = 0; i < distinct; ++i) {
        auto scalar = number(fixture_scalar(c, 'K', i));
        auto p = c.point();
        need(EC_POINT_mul(c.group.get(), p.get(), scalar.get(), nullptr, nullptr, c.ctx.get()) == 1, "fixture key");
        need(EC_POINT_point2oct(c.group.get(), p.get(), POINT_CONVERSION_COMPRESSED,
              keys[i].data(), keys[i].size(), c.ctx.get()) == keys[i].size(), "fixture encoding");
    }
    std::vector<Term> terms;
    for (unsigned i = 0; i < count; ++i) terms.push_back({keys[i % distinct], fixture_scalar(c, 'W', i)});
    return terms;
}
Point reference(const Curve& c, const std::vector<Term>& terms) {
    auto sum = c.point();
    auto product = c.point();
    need(EC_POINT_set_to_infinity(c.group.get(), sum.get()) == 1, "reference identity");
    for (const auto& term : terms) {
        auto key = c.parse(term.key);
        auto scalar = number(term.weight);
        need(EC_POINT_mul(c.group.get(), product.get(), nullptr, key.get(), scalar.get(), c.ctx.get()) == 1, "multiply");
        need(EC_POINT_add(c.group.get(), sum.get(), sum.get(), product.get(), c.ctx.get()) == 1, "sum");
    }
    return sum;
}
Point multiscalar(const Curve& c, const std::vector<Term>& terms, bool group_keys) {
    std::vector<Point> points;
    std::vector<Num> weights;
    points.reserve(terms.size());
    weights.reserve(terms.size());
    std::map<Key, size_t> slots;
    for (const auto& term : terms) {
        auto scalar = number(term.weight);
        if (group_keys) {
            auto [it, fresh] = slots.try_emplace(term.key, points.size());
            if (!fresh) {
                auto* total = weights[it->second].get();
                need(BN_mod_add(total, total, scalar.get(), c.order.get(), c.ctx.get()) == 1, "sum weights");
                continue;
            }
        }
        points.push_back(c.parse(term.key));
        weights.push_back(std::move(scalar));
    }
    std::vector<const EC_POINT*> bases;
    std::vector<const BIGNUM*> coefficients;
    bases.reserve(points.size());
    coefficients.reserve(weights.size());
    for (size_t i = 0; i < points.size(); ++i) {
        bases.push_back(points[i].get());
        coefficients.push_back(weights[i].get());
    }
    auto sum = c.point();
    need(EC_POINTs_mul(c.group.get(), sum.get(), nullptr, bases.size(), bases.data(),
          coefficients.data(), c.ctx.get()) == 1, "public multiscalar multiplication");
    return sum;
}
Point evaluate(const Curve& c, const std::vector<Term>& terms, int mode) {
    if (mode == 0) return reference(c, terms);
    return multiscalar(c, terms, mode == 2);
}
void controls(const Curve& c) {
    auto terms = fixture(c, 4, 2);
    Weight one{};
    one.back() = 1;
    Num minus_one{BN_dup(c.order.get())};
    need(minus_one && BN_sub_word(minus_one.get(), 1) == 1, "negative unit");
    terms[0].weight = one;
    terms[2].weight = encode(minus_one.get());
    terms[1].weight.fill(0);
    terms[3].weight.fill(0);
    auto expected = c.parse(terms[3].key);
    for (int mode = 0; mode < 3; ++mode) {
        auto zero = evaluate(c, terms, mode);
        need(EC_POINT_is_at_infinity(c.group.get(), zero.get()) == 1, "two occurrences must cancel");
        auto changed = terms;
        changed[3].weight = one;
        need(c.equal(evaluate(c, changed, mode), expected), "changed occurrence must contribute its own key");
    }
}
int pin_cpu() {
    cpu_set_t available;
    CPU_ZERO(&available);
    need(sched_getaffinity(0, sizeof(available), &available) == 0, "read CPU affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &available)) continue;
        cpu_set_t one;
        CPU_ZERO(&one);
        CPU_SET(i, &one);
        need(sched_setaffinity(0, sizeof(one), &one) == 0, "pin CPU");
        return i;
    }
    throw std::runtime_error("empty affinity");
}
int64_t cpu_ns() {
    timespec t{};
    need(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return int64_t(t.tv_sec) * 1000000000 + t.tv_nsec;
}
void panel(const Curve& c, unsigned n, unsigned distinct) {
    auto terms = fixture(c, n, distinct);
    auto expected = reference(c, terms);
    for (int mode = 0; mode < 3; ++mode) need(c.equal(evaluate(c, terms, mode), expected), "warmup mismatch");
    std::array<int, 3> order{0, 1, 2};
    std::array<std::vector<int64_t>, 3> times;
    do {
        for (int mode : order) {
            auto start = cpu_ns();
            auto result = evaluate(c, terms, mode);
            times[mode].push_back(cpu_ns() - start);
            need(c.equal(result, expected), "timed result mismatch");
        }
    } while (std::next_permutation(order.begin(), order.end()));
    const char* names[] = {"individual", "joint", "grouped_joint"};
    std::cout << "{\"inputs\":" << n << ",\"distinct_keys\":" << distinct << ",\"thread_cpu_ns\":{";
    for (int mode = 0; mode < 3; ++mode) {
        if (mode) std::cout << ',';
        std::cout << '"' << names[mode] << "\":[";
        for (size_t j = 0; j < times[mode].size(); ++j) {
            if (j) std::cout << ',';
            std::cout << times[mode][j];
        }
        std::cout << ']';
    }
    std::cout << "}}\n";
}
int main() {
    try {
        int cpu = pin_cpu();
        Curve c;
        controls(c);
        std::cout << "{\"cpu\":" << cpu << ",\"openssl\":\"" << OpenSSL_version(OPENSSL_VERSION) << "\"}\n";
        for (unsigned n : {1u, 16u, 64u, 256u}) {
            std::vector<unsigned> counts{1u, std::min(8u, n), n};
            counts.erase(std::unique(counts.begin(), counts.end()), counts.end());
            for (unsigned distinct : counts) panel(c, n, distinct);
        }
        std::cout << "{\"status\":\"verified\",\"scope\":\"Public sum from synthetic compressed keys and preassigned weights. Includes decoding, grouping and arithmetic. Transcript generation, private proof and block validation excluded.\"}\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
