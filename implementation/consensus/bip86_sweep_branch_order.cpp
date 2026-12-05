// Run from the repository root with the supplied verify_cmd. Requires OpenSSL 1.1+.
// All keys are public test fixtures. The timed relation begins at m/86'/0'.
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <utility>
#include <vector>

using Byte = unsigned char;
template<size_t N> using Bytes = std::array<Byte, N>;
using Key = Bytes<32>;
using Prefix = Bytes<33>;
using Script = Bytes<34>;
using Branch = std::pair<uint32_t, uint32_t>;
constexpr uint32_t hard = uint32_t(1) << 31;

static void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

template<size_t N> static std::string hex(const Bytes<N>& bytes) {
    std::ostringstream out;
    for (Byte b : bytes) out << std::hex << std::setfill('0') << std::setw(2) << unsigned(b);
    return out.str();
}

struct Node { Key secret, chain; };
struct Parent { Node node; Prefix pub; };
struct Input { Branch branch; uint32_t index; Script expected; };

static Bytes<64> mac(const Byte* key, int key_size, const Byte* data, size_t size) {
    Bytes<64> out;
    unsigned len = 0;
    check(HMAC(EVP_sha512(), key, key_size, data, size, out.data(), &len) && len == out.size(), "HMAC-SHA512");
    return out;
}

class Curve {
    EC_GROUP* group = EC_GROUP_new_by_curve_name(NID_secp256k1);
    BN_CTX* ctx = BN_CTX_new();
    BIGNUM *order = BN_new(), *left = BN_new(), *right = BN_new();
    EC_POINT *point = nullptr, *internal = nullptr;
    Bytes<64> tag_prefix;

    Key add(const Key& secret, const Byte* increment, bool negate) {
        check(BN_bin2bn(secret.data(), 32, left) && BN_bin2bn(increment, 32, right), "decode scalar");
        check(!BN_is_zero(left) && BN_cmp(left, order) < 0 && BN_cmp(right, order) < 0, "invalid scalar");
        if (negate) check(BN_sub(left, order, left), "negate internal scalar");
        check(BN_mod_add(left, left, right, order, ctx) && !BN_is_zero(left), "invalid derived key");
        Key result;
        check(BN_bn2binpad(left, result.data(), 32) == 32, "encode scalar");
        return result;
    }

    Prefix pub(const Key& key) {
        ++multiplications;
        check(BN_bin2bn(key.data(), 32, left) && EC_POINT_mul(group, point, left, nullptr, nullptr, ctx), "scalar multiplication");
        Prefix result;
        check(EC_POINT_point2oct(group, point, POINT_CONVERSION_COMPRESSED, result.data(), result.size(), ctx) == result.size(), "SEC encoding");
        return result;
    }

    Node child(const Node& parent, const Prefix& prefix, uint32_t index) {
        Bytes<37> message;
        std::copy(prefix.begin(), prefix.end(), message.begin());
        for (unsigned i = 0; i < 4; ++i) message[33+i] = Byte(index >> (24-8*i));
        const auto digest = mac(parent.chain.data(), 32, message.data(), message.size());
        Node out;
        out.secret = add(parent.secret, digest.data(), false);
        std::copy(digest.begin()+32, digest.end(), out.chain.begin());
        return out;
    }

public:
    uint64_t multiplications = 0;
    Curve() {
        check(group && ctx && order && left && right, "curve allocation");
        point = EC_POINT_new(group);
        internal = EC_POINT_new(group);
        check(point && internal && EC_GROUP_get_order(group, order, ctx), "curve initialization");
        const Byte tag[] = "TapTweak";
        check(SHA256(tag, sizeof(tag)-1, tag_prefix.data()), "tag hash");
        std::copy_n(tag_prefix.begin(), 32, tag_prefix.begin()+32);
    }
    Curve(const Curve&) = delete;
    Curve& operator=(const Curve&) = delete;
    ~Curve() {
        EC_POINT_free(internal); EC_POINT_free(point); EC_GROUP_free(group);
        BN_free(left); BN_free(right); BN_free(order); BN_CTX_free(ctx);
    }
    Node hardened(const Node& parent, uint32_t index) {
        check(index < hard, "hardened index");
        Prefix prefix{};
        std::copy(parent.secret.begin(), parent.secret.end(), prefix.begin()+1);
        return child(parent, prefix, index | hard);
    }
    Node normal(const Parent& parent, uint32_t index) {
        check(index < hard, "normal index");
        return child(parent.node, parent.pub, index);
    }
    Parent prepared(const Node& node) { return Parent{node, pub(node.secret)}; }

    Script output(const Node& leaf, bool point_reference = false) {
        Prefix p = pub(leaf.secret);
        Bytes<96> preimage;
        std::copy(tag_prefix.begin(), tag_prefix.end(), preimage.begin());
        std::copy(p.begin()+1, p.end(), preimage.begin()+64);
        Key tweak;
        check(SHA256(preimage.data(), preimage.size(), tweak.data()), "tweak hash");
        Prefix q;
        if (point_reference) {
            // Untimed oracle adds the tweak to the even lift of the internal point.
            p[0] = 2;
            check(EC_POINT_oct2point(group, internal, p.data(), p.size(), ctx), "even lift");
            check(BN_bin2bn(tweak.data(), 32, right) && BN_cmp(right, order) < 0, "tweak range");
            check(EC_POINT_mul(group, point, right, internal, BN_value_one(), ctx), "public tweak");
            check(EC_POINT_point2oct(group, point, POINT_CONVERSION_COMPRESSED, q.data(), q.size(), ctx) == q.size(), "output encoding");
        } else {
            q = pub(add(leaf.secret, tweak.data(), p[0] == 3));
        }
        Script script{{0x51, 0x20}};
        std::copy(q.begin()+1, q.end(), script.begin()+2);
        return script;
    }
};

static Node fixture_coin(Curve& curve) {
    const char* mnemonic = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";
    const Byte salt[] = "mnemonic", master_key[] = "Bitcoin seed";
    Bytes<64> seed;
    check(PKCS5_PBKDF2_HMAC(mnemonic, int(std::strlen(mnemonic)), salt, sizeof(salt)-1, 2048, EVP_sha512(), 64, seed.data()), "fixture seed");
    const auto digest = mac(master_key, sizeof(master_key)-1, seed.data(), seed.size());
    Node master;
    std::copy_n(digest.begin(), 32, master.secret.begin());
    std::copy_n(digest.begin()+32, 32, master.chain.begin());
    return curve.hardened(curve.hardened(master, 86), 0);
}

static std::vector<Input> fixture(Curve& curve, const Node& coin, unsigned size, int layout) {
    std::vector<Input> inputs;
    for (unsigned i = 0; i < size; ++i) {
        Branch branch{0, 0};
        unsigned index = i;
        if (layout == 1) { branch = {i % 8, (i / 8) % 2}; index = i / 16; }
        if (layout == 2) { branch = {i, i % 2}; index = 0; }
        const Parent account = curve.prepared(curve.hardened(coin, branch.first));
        const Parent chain = curve.prepared(curve.normal(account, branch.second));
        inputs.push_back(Input{branch, index, curve.output(curve.normal(chain, index), true)});
    }
    check(hex(inputs.front().expected) == "5120a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c", "published BIP-86 first receiving script");
    return inputs;
}

enum Mode { Direct, Memoized, Ordered };
static const char* names[] = {"direct", "memoized", "ordered"};

static bool verify(Curve& curve, const Node& coin, const std::vector<Input>& inputs, Mode mode) {
    bool valid = true;
    auto visit = [&](const Input& input, const Parent& chain) {
        const Script actual = curve.output(curve.normal(chain, input.index));
        if (actual != input.expected) valid = false;
    };
    if (mode == Direct) {
        for (const auto& input : inputs) {
            const auto account = curve.prepared(curve.hardened(coin, input.branch.first));
            visit(input, curve.prepared(curve.normal(account, input.branch.second)));
        }
    } else if (mode == Memoized) {
        std::map<uint32_t, Parent> accounts;
        std::map<Branch, Parent> chains;
        for (const auto& input : inputs) {
            auto chain = chains.find(input.branch);
            if (chain == chains.end()) {
                auto account = accounts.find(input.branch.first);
                if (account == accounts.end()) account = accounts.emplace(input.branch.first, curve.prepared(curve.hardened(coin, input.branch.first))).first;
                chain = chains.emplace(input.branch, curve.prepared(curve.normal(account->second, input.branch.second))).first;
            }
            visit(input, chain->second);
        }
    } else {
        std::vector<size_t> order(inputs.size());
        std::iota(order.begin(), order.end(), size_t(0));
        std::sort(order.begin(), order.end(), [&](size_t a, size_t b) { return inputs[a].branch < inputs[b].branch; });
        Branch previous{hard, hard};
        Parent account{}, chain{};
        for (auto pos : order) {
            const auto& input = inputs[pos];
            if (input.branch.first != previous.first) account = curve.prepared(curve.hardened(coin, input.branch.first));
            if (input.branch != previous) chain = curve.prepared(curve.normal(account, input.branch.second));
            visit(input, chain);
            previous = input.branch;
        }
    }
    return valid;
}

static uint64_t cpu_ns() {
    timespec t;
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return uint64_t(t.tv_sec)*1000000000 + t.tv_nsec;
}

static void measure(Curve& curve, const Node& coin, unsigned size, int layout) {
    const char* layouts[] = {"one_receive_chain", "interleaved_accounts_and_change", "distinct_accounts"};
    auto inputs = fixture(curve, coin, size, layout);
    std::set<uint32_t> accounts;
    std::set<Branch> chains;
    for (const auto& input : inputs) { accounts.insert(input.branch.first); chains.insert(input.branch); }
    std::array<Mode, 3> order{{Direct, Memoized, Ordered}};
    for (Mode mode : order) {
        check(verify(curve, coin, inputs, mode), "valid warm-up");
        inputs.back().expected.back() ^= 1;
        check(!verify(curve, coin, inputs, mode), "changed output accepted");
        inputs.back().expected.back() ^= 1;
        if (size > 1) {
            std::swap(inputs.front().expected, inputs.back().expected);
            check(!verify(curve, coin, inputs, mode), "wrong input association accepted");
            std::swap(inputs.front().expected, inputs.back().expected);
        }
    }
    unsigned pass = 0;
    do {
        for (unsigned slot = 0; slot < order.size(); ++slot) {
            Mode mode = order[slot];
            curve.multiplications = 0;
            uint64_t start = cpu_ns();
            bool valid = verify(curve, coin, inputs, mode);
            uint64_t elapsed = cpu_ns() - start;
            const auto expected = mode == Direct ? 4ULL*size : 2ULL*size + accounts.size() + chains.size();
            check(valid && elapsed && curve.multiplications == expected, "timed result or point count");
            std::cout << "{\"layout\":\"" << layouts[layout] << "\",\"inputs\":" << size << ",\"accounts\":" << accounts.size() << ",\"branches\":" << chains.size() << ",\"pass\":" << pass << ",\"slot\":" << slot << ",\"method\":\"" << names[mode] << "\",\"cpu_ns\":" << elapsed << ",\"generator_multiplications\":" << curve.multiplications << "}\n";
        }
        ++pass;
    } while (std::next_permutation(order.begin(), order.end()));
    check(pass == 6, "incomplete pass schedule");
}

int main() {
    try {
        Curve curve;
        const Node coin = fixture_coin(curve);
        for (unsigned size : {1u, 16u, 64u, 252u})
            for (int layout = 0; layout < 3; ++layout) measure(curve, coin, size, layout);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
