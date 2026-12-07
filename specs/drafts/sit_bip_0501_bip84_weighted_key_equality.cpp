/* SIT-BIP-0501 research annex: batch the final BIP84 public-key equality.

Scope. T2721 supplies the chainstate-bound payment digest D. T2726 supplies
ordered compressed keys Q[i] from the actual native P2WPKH spend. Ordinary
input validation, previous-output lookup and all existing signatures remain
prerequisites. This annex defines a proof interface and a cleartext executable
reference. It assigns no witness version, opcode, recovery privilege or fee.

Wire. Integers below are unsigned big-endian. Tags are the literal ASCII
strings in the code, without terminators. D is exactly 32 bytes. The prover
supplies a 64-byte commitment C. Its private opening consists of a fresh
32-byte random salt, the 64-byte BIP32 seed, and one (account:u32, change:u8,
index:u32) tuple per input in transaction order. The path is exactly
m/84'/0'/account'/change/index. Both indices are below 2^31 and change is
0 or 1. An invalid BIP32 derivation fails at the specified index. Each
repeated input key retains its own tuple. The deterministic salt in main is
for synthetic tests only. Wallets must generate a fresh private salt for each
proof. C = SHA512(commit_tag || salt || seed || count:u32 || tuples).

Verifier preparation. Require count > 0 and exactly one strictly encoded
33-byte secp256k1 point per designated input. Before allocating, a node must
derive count from the validated transaction. It never accepts a second count
from the proof. Compute T = SHA512(batch_tag || D || C || count:u32 || keys).
For position i, starting at zero, take the first 32 bytes of
SHA512(weight_tag || T || i:u32 || counter:u32), starting at counter zero.
Accept the first unsigned value in [1,n-1], with n the secp256k1 order.
This draft tries counters 0 and 1 only. If both fail the batch profile is
unavailable. A wallet can choose a fresh salt before producing the proof.
Compute R = sum(a[i] Q[i]) in the group. The verifier constructs T, the
weights and R itself. The proof system must bind this verifier-derived public
instance, including D and C, to the proof. Represent R at that interface by
33 zero bytes for infinity or ordinary compressed SEC for a finite point.

Private relation. Check the opening of C, derive every specified BIP32 child
scalar k[i] from the same seed, constrain each to its canonical range and
compute s = sum(a[i] k[i]) mod n. Require sG = R including the identity
case. The proof must keep s, the child scalars, paths, salt and seed private.
Publishing s for a singleton would disclose its spending scalar. Ancestor
public keys needed by normal child derivation still require curve operations.
For repeated paths an exact comparator can already reuse the derived point.

Soundness boundary. For a fixed committed opening and fixed public keys,
write E[i] = k[i]G - Q[i]. If any E[j] is nonzero, fixing all other weights
leaves at most one value of a[j] that makes the sum zero, because the group
has prime order. Conditional on successful independent uniform weights this
gives at most 1/(n-1) for one fixed inconsistent instance. A prover can try
many commitments. The fixed-instance calculation is insufficient for an
adaptive Fiat-Shamir or QROM security claim. An adoption decision also needs
a compiled proof with hiding, binding, sound non-native scalar arithmetic,
full verifier costs and a comparison against exact distinct-key checks.
*/
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <limits>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<unsigned char>;
using Num = std::unique_ptr<BIGNUM, decltype(&BN_clear_free)>;
using Point = std::unique_ptr<EC_POINT, decltype(&EC_POINT_free)>;
using Group = std::unique_ptr<EC_GROUP, decltype(&EC_GROUP_free)>;
using Context = std::unique_ptr<BN_CTX, decltype(&BN_CTX_free)>;

void require(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
Bytes ascii(const std::string& s) { return Bytes(s.begin(), s.end()); }
void append(Bytes& out, const Bytes& in) { out.insert(out.end(), in.begin(), in.end()); }
void u32(Bytes& out, uint32_t x) {
    for (int shift = 24; shift >= 0; shift -= 8) out.push_back(static_cast<unsigned char>(x >> shift));
}
void count32(Bytes& out, size_t n) {
    require(n > 0 && n <= std::numeric_limits<uint32_t>::max(), "input count");
    u32(out, static_cast<uint32_t>(n));
}
Bytes hash512(const Bytes& in) {
    Bytes out(64);
    require(SHA512(in.data(), in.size(), out.data()) != nullptr, "SHA512");
    return out;
}
Bytes mac512(const Bytes& key, const Bytes& in) {
    Bytes out(64);
    unsigned len = 0;
    require(HMAC(EVP_sha512(), key.data(), static_cast<int>(key.size()), in.data(), in.size(), out.data(), &len) && len == 64, "HMAC");
    return out;
}
Num number() {
    Num x(BN_new(), BN_clear_free);
    require(bool(x), "BN allocation");
    return x;
}
Num integer(const unsigned char* p) {
    Num x(BN_bin2bn(p, 32, nullptr), BN_clear_free);
    require(bool(x), "scalar decode");
    return x;
}
Bytes scalar_bytes(const BIGNUM* x) {
    Bytes out(32);
    require(BN_bn2binpad(x, out.data(), 32) == 32, "scalar width");
    return out;
}
struct Curve {
    Group group{EC_GROUP_new_by_curve_name(NID_secp256k1), EC_GROUP_free};
    Context ctx{BN_CTX_new(), BN_CTX_free};
    Num order = number();
    Curve() { require(group && ctx && EC_GROUP_get_order(group.get(), order.get(), ctx.get()), "curve setup"); }
    Point point() const {
        Point p(EC_POINT_new(group.get()), EC_POINT_free);
        require(bool(p), "point allocation");
        return p;
    }
    Point base(const BIGNUM* k) const {
        auto p = point();
        require(EC_POINT_mul(group.get(), p.get(), k, nullptr, nullptr, ctx.get()), "base multiplication");
        return p;
    }
    Bytes encode(const EC_POINT* p) const {
        if (EC_POINT_is_at_infinity(group.get(), p)) return Bytes(33, 0);
        Bytes out(33);
        require(EC_POINT_point2oct(group.get(), p, POINT_CONVERSION_COMPRESSED, out.data(), out.size(), ctx.get()) == 33, "point encode");
        return out;
    }
    Point key(const Bytes& b) const {
        require(b.size() == 33 && (b[0] == 2 || b[0] == 3), "SEC prefix or length");
        auto p = point();
        require(EC_POINT_oct2point(group.get(), p.get(), b.data(), b.size(), ctx.get()) == 1 && encode(p.get()) == b, "noncanonical key");
        return p;
    }
};
struct Path { uint32_t account; uint8_t change; uint32_t index; };
constexpr uint32_t hard = uint32_t(1) << 31;
void check_path(const Path& p) {
    require(p.account < hard && p.change <= 1 && p.index < hard, "BIP84 path");
}
struct Node { Num k; Bytes chain; };
Node master(const Curve& ec, const Bytes& seed) {
    require(seed.size() == 64, "seed length");
    auto h = mac512(ascii("Bitcoin seed"), seed);
    auto k = integer(h.data());
    require(!BN_is_zero(k.get()) && BN_cmp(k.get(), ec.order.get()) < 0, "invalid master");
    return {std::move(k), Bytes(h.begin()+32, h.end())};
}
Node child(const Curve& ec, const Node& parent, uint32_t index, const Bytes& prefix) {
    Bytes message = prefix;
    u32(message, index);
    auto h = mac512(parent.chain, message);
    auto tweak = integer(h.data());
    auto k = number();
    require(BN_cmp(tweak.get(), ec.order.get()) < 0 && BN_mod_add(k.get(), parent.k.get(), tweak.get(), ec.order.get(), ec.ctx.get()) && !BN_is_zero(k.get()), "invalid child");
    return {std::move(k), Bytes(h.begin()+32, h.end())};
}
Node hardened(const Curve& ec, const Node& parent, uint32_t index) {
    Bytes prefix{0};
    append(prefix, scalar_bytes(parent.k.get()));
    return child(ec, parent, hard | index, prefix);
}
std::vector<Num> derive(const Curve& ec, const Bytes& seed, const std::vector<Path>& paths) {
    auto coin = hardened(ec, hardened(ec, master(ec, seed), 84), 0);
    std::vector<Num> result;
    uint32_t last_account = hard, last_change = 2;
    Node account{Num(nullptr, BN_clear_free), {}}, branch{Num(nullptr, BN_clear_free), {}};
    Bytes account_key, branch_key;
    for (const auto& p : paths) {
        check_path(p);
        if (p.account != last_account) {
            account = hardened(ec, coin, p.account);
            account_key = ec.encode(ec.base(account.k.get()).get());
            last_account = p.account;
            last_change = 2;
        }
        if (p.change != last_change) {
            branch = child(ec, account, p.change, account_key);
            branch_key = ec.encode(ec.base(branch.k.get()).get());
            last_change = p.change;
        }
        result.push_back(child(ec, branch, p.index, branch_key).k);
    }
    return result;
}
Bytes commitment(const Bytes& salt, const Bytes& seed, const std::vector<Path>& paths) {
    require(salt.size() == 32 && seed.size() == 64, "opening width");
    Bytes b = ascii("SIT0501/B84/commit/v1");
    append(b, salt); append(b, seed); count32(b, paths.size());
    for (const auto& p : paths) {
        check_path(p); u32(b, p.account); b.push_back(p.change); u32(b, p.index);
    }
    return hash512(b);
}
Num weight(const Curve& ec, const Bytes& transcript, uint32_t i) {
    Bytes prefix = ascii("SIT0501/B84/weight/v1");
    append(prefix, transcript); u32(prefix, i);
    for (uint32_t counter = 0; counter < 2; ++counter) {
        Bytes input = prefix; u32(input, counter);
        auto a = integer(hash512(input).data());
        if (!BN_is_zero(a.get()) && BN_cmp(a.get(), ec.order.get()) < 0) return a;
    }
    throw std::runtime_error("unavailable weight");
}
struct Instance { Bytes transcript; std::vector<Num> weights; Bytes rhs; };
Instance prepare(const Curve& ec, const Bytes& d, const Bytes& c, const std::vector<Bytes>& keys) {
    require(d.size() == 32 && c.size() == 64, "public width");
    Bytes b = ascii("SIT0501/B84/batch/v1");
    append(b, d); append(b, c); count32(b, keys.size());
    std::vector<Point> points;
    for (const auto& k : keys) { points.push_back(ec.key(k)); append(b, k); }
    Instance inst{hash512(b), {}, {}};
    std::vector<const BIGNUM*> scalars;
    std::vector<const EC_POINT*> bases;
    for (size_t i = 0; i < points.size(); ++i) {
        inst.weights.push_back(weight(ec, inst.transcript, static_cast<uint32_t>(i)));
        scalars.push_back(inst.weights.back().get()); bases.push_back(points[i].get());
    }
    auto r = ec.point();
    require(EC_POINTs_mul(ec.group.get(), r.get(), nullptr, bases.size(), bases.data(), scalars.data(), ec.ctx.get()), "public multi-scalar multiplication");
    inst.rhs = ec.encode(r.get());
    return inst;
}
bool sum_check(const Curve& ec, const Instance& inst, const std::vector<Num>& children) {
    require(inst.weights.size() == children.size(), "weight count");
    auto sum = number(), term = number();
    BN_zero(sum.get());
    for (size_t i = 0; i < children.size(); ++i) {
        require(BN_mod_mul(term.get(), inst.weights[i].get(), children[i].get(), ec.order.get(), ec.ctx.get()) && BN_mod_add(sum.get(), sum.get(), term.get(), ec.order.get(), ec.ctx.get()), "private scalar arithmetic");
    }
    return ec.encode(ec.base(sum.get()).get()) == inst.rhs;
}
bool relation(const Curve& ec, const Instance& inst, const Bytes& c, const Bytes& salt, const Bytes& seed, const std::vector<Path>& paths) {
    return commitment(salt, seed, paths) == c && sum_check(ec, inst, derive(ec, seed, paths));
}
void boundary_checks(const Curve& ec) {
    auto zero = number(), one = number(), neg = number();
    BN_zero(zero.get());
    require(BN_one(one.get()) && BN_sub(neg.get(), ec.order.get(), one.get()), "identity fixture");
    std::vector<Num> children;
    children.push_back(std::move(one)); children.push_back(std::move(neg));
    Instance inst{{}, {}, Bytes(33, 0)};
    for (int i = 0; i < 2; ++i) { auto a = number(); require(BN_one(a.get()), "unit weight"); inst.weights.push_back(std::move(a)); }
    require(sum_check(ec, inst, children) && ec.encode(ec.base(zero.get()).get()) == inst.rhs, "identity equality");
    for (const Bytes& bad : std::vector<Bytes>{Bytes(33, 0), Bytes(32, 2), Bytes(33, 4), Bytes(33, 255)}) {
        bool rejected = false;
        try { ec.key(bad); } catch (const std::runtime_error&) { rejected = true; }
        require(rejected, "malformed spending key accepted");
    }
}
void panel(const Curve& ec, const Bytes& seed, const Bytes& salt, const Bytes& d, const std::vector<Path>& paths) {
    auto children = derive(ec, seed, paths);
    std::vector<Bytes> keys;
    for (const auto& k : children) keys.push_back(ec.encode(ec.base(k.get()).get()));
    auto c = commitment(salt, seed, paths);
    auto inst = prepare(ec, d, c, keys);
    require(relation(ec, inst, c, salt, seed, paths), "batch rejected exact keys");
    Bytes changed_d = d; changed_d.back() ^= 1;
    require(prepare(ec, changed_d, c, keys).transcript != inst.transcript, "payment binding");
    auto other_keys = keys;
    other_keys.back()[0] ^= 1;
    require(!relation(ec, prepare(ec, d, c, other_keys), c, salt, seed, paths), "changed spending key");
    auto other_paths = paths; other_paths.back().index ^= 1;
    require(!relation(ec, inst, c, salt, seed, other_paths), "changed opening");
    auto other_salt = salt; other_salt.front() ^= 1;
    require(!relation(ec, inst, c, other_salt, seed, paths), "changed salt");
    const std::set<Bytes> distinct(keys.begin(), keys.end());
    if (keys.front() != keys.back()) {
        other_keys = keys; std::swap(other_keys.front(), other_keys.back());
        require(!relation(ec, prepare(ec, d, c, other_keys), c, salt, seed, paths), "key order");
    }
    std::cout << "{\"inputs\":" << keys.size() << ",\"distinct_fixture_keys\":" << distinct.size() << ",\"commitment_B\":" << c.size() << ",\"public_prepare_cpu_us\":[";
    for (int trial = 0; trial < 5; ++trial) {
        auto start = std::clock();
        auto measured = prepare(ec, d, c, keys);
        auto end = std::clock();
        require(start != std::clock_t(-1) && end != std::clock_t(-1) && end >= start && measured.rhs == inst.rhs, "timed public result");
        if (trial) std::cout << ',';
        std::cout << (double(end-start) * 1000000.0 / CLOCKS_PER_SEC);
    }
    std::cout << "],\"scope\":\"warm native public preparation only\"}\n";
}
int main() {
    try {
        Curve ec;
        boundary_checks(ec);
        Bytes seed = hash512(ascii("SIT0501 synthetic seed"));
        Bytes salt(32, 17), d(32, 93);
        for (uint32_t count : {1u, 16u, 64u, 256u}) {
            std::vector<Path> paths;
            for (uint32_t i = 0; i < count; ++i) paths.push_back({0, 0, i});
            panel(ec, seed, salt, d, paths);
        }
        panel(ec, seed, salt, d, {{0,0,0}, {1,1,7}, {0,0,0}});
        std::cout << "{\"status\":\"verified\",\"scope\":\"synthetic cleartext relation with opaque payment digest; proof bytes, circuit gates, QROM security and block CPU unmeasured\"}\n";
        return 0;
    } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
