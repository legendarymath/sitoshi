// Public-point preparation for the experimental SIT-BIP-0501 BIP84 relation.
// All keys, seeds and coefficients are public benchmark fixtures. Each input keeps
// its own coefficient. Only the evaluation of the resulting group sum changes.
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/hmac.h>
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
#include <utility>
#include <vector>

using Byte = unsigned char;
using Bytes = std::vector<Byte>;
using Pub = std::array<Byte, 33>;
using Chain = std::array<Byte, 32>;
template<class T, void (*Free)(T*)> struct Release {
    void operator()(T* value) const { Free(value); }
};
using Num = std::unique_ptr<BIGNUM, Release<BIGNUM, BN_free>>;
using Point = std::unique_ptr<EC_POINT, Release<EC_POINT, EC_POINT_free>>;
using Group = std::unique_ptr<EC_GROUP, Release<EC_GROUP, EC_GROUP_free>>;
using Context = std::unique_ptr<BN_CTX, Release<BN_CTX, BN_CTX_free>>;

static void require(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}
static Num number(const Byte* data, int len) {
    Num out(BN_bin2bn(data, len, nullptr));
    require(bool(out), "BN_bin2bn");
    return out;
}
static Num fresh() {
    Num out(BN_new());
    require(bool(out), "BN_new");
    return out;
}
static void append_index(Bytes& bytes, uint32_t index) {
    for (int shift : {24, 16, 8, 0}) bytes.push_back(Byte(index >> shift));
}
struct Curve {
    Group group{EC_GROUP_new_by_curve_name(NID_secp256k1)};
    Context ctx{BN_CTX_new()};
    Num order = fresh();
    Curve() {
        require(group && ctx, "allocate curve");
        require(EC_GROUP_get_order(group.get(), order.get(), ctx.get()) == 1, "curve order");
    }
    Point point() const {
        Point p(EC_POINT_new(group.get()));
        require(bool(p), "allocate point");
        return p;
    }
    Point generator(const BIGNUM* k) const {
        auto p = point();
        require(EC_POINT_mul(group.get(), p.get(), k, nullptr, nullptr, ctx.get()) == 1, "generator multiply");
        return p;
    }
    Pub encode(const EC_POINT* p) const {
        Pub bytes{};
        require(EC_POINT_point2oct(group.get(), p, POINT_CONVERSION_COMPRESSED, bytes.data(), bytes.size(), ctx.get()) == bytes.size(), "encode point");
        return bytes;
    }
    Point decode(const Pub& bytes) const {
        auto p = point();
        require(EC_POINT_oct2point(group.get(), p.get(), bytes.data(), bytes.size(), ctx.get()) == 1, "decode point");
        return p;
    }
};
struct Node { Num secret; Chain chain; Pub pub; };
static Node derive(const Curve& c, const Byte* key, int key_len, const Bytes& msg, const BIGNUM* parent) {
    std::array<Byte, 64> digest{};
    unsigned len = 0;
    require(HMAC(EVP_sha512(), key, key_len, msg.data(), msg.size(), digest.data(), &len) && len == digest.size(), "BIP32 HMAC");
    auto secret = number(digest.data(), 32);
    require(BN_cmp(secret.get(), c.order.get()) < 0, "invalid BIP32 fixture tweak");
    if (parent) require(BN_mod_add(secret.get(), secret.get(), parent, c.order.get(), c.ctx.get()) == 1, "child scalar");
    require(!BN_is_zero(secret.get()), "zero BIP32 fixture key");
    Chain chain{};
    std::copy(digest.begin() + 32, digest.end(), chain.begin());
    auto p = c.generator(secret.get());
    return {std::move(secret), chain, c.encode(p.get())};
}
static Node child(const Curve& c, const Node& parent, uint32_t index) {
    Bytes msg(33, 0);
    if (index & 0x80000000u) {
        require(BN_bn2binpad(parent.secret.get(), msg.data() + 1, 32) == 32, "hardened scalar encoding");
    } else {
        std::copy(parent.pub.begin(), parent.pub.end(), msg.begin());
    }
    append_index(msg, index);
    return derive(c, parent.chain.data(), int(parent.chain.size()), msg, parent.secret.get());
}
struct Term { const Node* key; Num weight; };
using Terms = std::vector<Term>;
static Terms make_terms(const Curve& c, const std::vector<const Node*>& ordered) {
    // Synthetic public weights exercise the arithmetic kernel independently of
    // the draft's commitment and challenge implementation. Bind the entire list
    // and the slot so that repeated keys retain separately generated weights.
    const std::string domain = "Sitoshi/BIP84/public-weight-benchmark/v1";
    Bytes list(domain.begin(), domain.end());
    append_index(list, uint32_t(ordered.size()));
    for (const auto* k : ordered) list.insert(list.end(), k->pub.begin(), k->pub.end());
    std::array<Byte, 64> root{};
    require(SHA512(list.data(), list.size(), root.data()) != nullptr, "fixture root");
    Terms terms;
    for (size_t i = 0; i < ordered.size(); ++i) {
        Bytes preimage(root.begin(), root.end());
        append_index(preimage, uint32_t(i));
        std::array<Byte, 64> hash{};
        require(SHA512(preimage.data(), preimage.size(), hash.data()) != nullptr, "fixture coefficient");
        auto w = number(hash.data(), int(hash.size()));
        require(BN_nnmod(w.get(), w.get(), c.order.get(), c.ctx.get()) == 1, "reduce weight");
        terms.push_back({ordered[i], std::move(w)});
    }
    return terms;
}
static Point oracle(const Curve& c, const Terms& terms) {
    auto sum = fresh();
    auto product = fresh();
    for (const auto& t : terms) {
        require(BN_mod_mul(product.get(), t.key->secret.get(), t.weight.get(), c.order.get(), c.ctx.get()) == 1, "oracle product");
        require(BN_mod_add(sum.get(), sum.get(), product.get(), c.order.get(), c.ctx.get()) == 1, "oracle sum");
    }
    return c.generator(sum.get());
}
enum class Mode { Direct, Cached, Folded };
static Point prepare(const Curve& c, const Terms& terms, Mode mode) {
    std::vector<Point> owned;
    std::map<Pub, size_t> slots;
    std::vector<Num> totals;
    std::vector<const EC_POINT*> bases;
    std::vector<const BIGNUM*> weights;
    owned.reserve(terms.size());
    bases.reserve(terms.size());
    weights.reserve(terms.size());
    for (const auto& t : terms) {
        if (mode == Mode::Direct) {
            owned.push_back(c.decode(t.key->pub));
            bases.push_back(owned.back().get());
            weights.push_back(t.weight.get());
            continue;
        }
        auto [it, inserted] = slots.try_emplace(t.key->pub, owned.size());
        size_t i = it->second;
        if (inserted) owned.push_back(c.decode(t.key->pub));
        if (mode == Mode::Cached) {
            bases.push_back(owned[i].get());
            weights.push_back(t.weight.get());
        } else if (inserted) {
            totals.emplace_back(BN_dup(t.weight.get()));
            require(bool(totals.back()), "copy first weight");
            bases.push_back(owned[i].get());
            weights.push_back(totals.back().get());
        } else {
            require(BN_mod_add(totals[i].get(), totals[i].get(), t.weight.get(), c.order.get(), c.ctx.get()) == 1, "fold public weights");
        }
    }
    auto result = c.point();
    require(EC_POINTs_mul(c.group.get(), result.get(), nullptr, bases.size(), bases.data(), weights.data(), c.ctx.get()) == 1, "public multiscalar multiplication");
    return result;
}
static void check_point(const Curve& c, const Point& result, const Point& expected) {
    require(EC_POINT_cmp(c.group.get(), result.get(), expected.get(), c.ctx.get()) == 0, "point differs from scalar oracle");
}
static void cancellation_test(const Curve& c, const Node& a, const Node& b) {
    auto terms = make_terms(c, {&a, &b, &a});
    require(BN_one(terms[0].weight.get()) == 1, "unit weight");
    require(BN_copy(terms[2].weight.get(), c.order.get()) != nullptr, "copy order");
    require(BN_sub_word(terms[2].weight.get(), 1) == 1, "opposite weight");
    for (unsigned middle : {7u, 0u}) {
        require(BN_set_word(terms[1].weight.get(), middle) == 1, "middle weight");
        auto expected = c.generator(b.secret.get());
        require(EC_POINT_mul(c.group.get(), expected.get(), nullptr, expected.get(), terms[1].weight.get(), c.ctx.get()) == 1, "cancellation control");
        require(EC_POINT_is_at_infinity(c.group.get(), expected.get()) == int(middle == 0), "identity control");
        for (auto mode : {Mode::Direct, Mode::Cached, Mode::Folded}) check_point(c, prepare(c, terms, mode), expected);
    }
}
static uint64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + uint64_t(t.tv_nsec);
}
static int pin_cpu() {
    cpu_set_t allowed;
    CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &allowed)) continue;
        cpu_set_t selected;
        CPU_ZERO(&selected);
        CPU_SET(i, &selected);
        require(sched_setaffinity(0, sizeof(selected), &selected) == 0, "pin CPU");
        return i;
    }
    throw std::runtime_error("empty CPU set");
}
static double median(std::vector<double> values) {
    std::sort(values.begin(), values.end());
    size_t k = values.size() / 2;
    return (values[k - 1] + values[k]) / 2.0;
}
static void panel(const Curve& c, const Node& account, const Node& branch, const std::vector<Node>& children, int inputs, int distinct) {
    std::vector<const Node*> keys{&account, &branch};
    for (int i = 0; i < inputs; ++i) keys.push_back(&children.at(i % distinct));
    auto terms = make_terms(c, keys);
    auto expected = oracle(c, terms);
    for (auto mode : {Mode::Direct, Mode::Cached, Mode::Folded}) check_point(c, prepare(c, terms, mode), expected);
    std::array<int, 3> order{0, 1, 2};
    std::vector<double> fold_over_cached, cached_over_direct;
    std::cout << "{\"inputs\":" << inputs << ",\"distinct_terminal_keys\":" << distinct << ",\"parent_keys\":2,\"samples\":[";
    for (int round = 0; round < 12; ++round) {
        std::array<uint64_t, 3> elapsed{};
        for (int m : order) {
            auto start = cpu_ns();
            auto result = prepare(c, terms, static_cast<Mode>(m));
            elapsed[m] = cpu_ns() - start;
            require(elapsed[m] > 0, "empty CPU sample");
            check_point(c, result, expected);
        }
        if (round) std::cout << ',';
        std::cout << "{\"order\":[" << order[0] << ',' << order[1] << ',' << order[2] << "],\"cpu_ns\":[" << elapsed[0] << ',' << elapsed[1] << ',' << elapsed[2] << "]}";
        fold_over_cached.push_back(double(elapsed[2]) / elapsed[1]);
        cached_over_direct.push_back(double(elapsed[1]) / elapsed[0]);
        std::next_permutation(order.begin(), order.end());
    }
    std::cout << "],\"median_paired_folded_over_cached\":" << median(fold_over_cached) << ",\"median_paired_cached_over_direct\":" << median(cached_over_direct) << '}';
}
int main() {
    try {
        int cpu = pin_cpu();
        Curve c;
        Bytes seed(64);
        for (size_t i = 0; i < seed.size(); ++i) seed[i] = Byte(i);
        const std::string label = "Bitcoin seed";
        auto master = derive(c, reinterpret_cast<const Byte*>(label.data()), int(label.size()), seed, nullptr);
        auto purpose = child(c, master, 0x80000054u);
        auto coin = child(c, purpose, 0x80000001u);
        auto account = child(c, coin, 0x80000000u);
        auto branch = child(c, account, 0);
        std::vector<Node> children;
        for (unsigned i = 0; i < 256; ++i) children.push_back(child(c, branch, i));
        std::map<Pub, bool> seen;
        for (const Node* k : {&account, &branch}) require(seen.emplace(k->pub, true).second, "fixture parent collision");
        for (const auto& k : children) require(seen.emplace(k.pub, true).second, "fixture terminal collision");
        cancellation_test(c, account, branch);
        std::cout << "{\"schema\":1,\"cpu\":" << cpu << ",\"openssl\":\"" << OpenSSL_version(OPENSSL_VERSION) << "\",\"compiler\":\"" << __VERSION__ << "\",\"modes\":[\"parse_per_term\",\"parse_once\",\"parse_once_and_fold\"],\"scope\":\"Warm single-thread public arithmetic with compressed BIP84 keys and precomputed synthetic slot weights. Timings include temporary tables, point decoding and the public multiscalar multiplication. Full transcript, proof and block validation costs are outside this measurement.\",\"panels\":[";
        bool first = true;
        for (int n : {1, 16, 64, 256}) {
            std::vector<int> layouts{1};
            if (n > 1) layouts.insert(layouts.end(), {n / 2, n});
            for (int d : layouts) {
                if (!first) std::cout << ',';
                first = false;
                panel(c, account, branch, children, n, d);
            }
        }
        std::cout << "],\"status\":\"verified\"}\n";
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
