// Public BIP-86 account claims. Variable-time table access is for PUBLIC tweaks only.
// The private-key oracle and Schnorr fixture generator use OpenSSL multiplication.
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<unsigned char>;
template<class T, void (*Release)(T*)> struct Drop { void operator()(T* p) const { Release(p); } };
using Big = std::unique_ptr<BIGNUM, Drop<BIGNUM, BN_free>>;
using Point = std::unique_ptr<EC_POINT, Drop<EC_POINT, EC_POINT_free>>;
using Group = std::unique_ptr<EC_GROUP, Drop<EC_GROUP, EC_GROUP_free>>;
using Context = std::unique_ptr<BN_CTX, Drop<BN_CTX, BN_CTX_free>>;
void need(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }
Bytes join(Bytes a, const Bytes& b) { a.insert(a.end(), b.begin(), b.end()); return a; }
Bytes u32(unsigned i) { return {static_cast<unsigned char>(i >> 24), static_cast<unsigned char>(i >> 16), static_cast<unsigned char>(i >> 8), static_cast<unsigned char>(i)}; }
Bytes hash256(const Bytes& a) { Bytes h(32); need(SHA256(a.data(), a.size(), h.data()) != nullptr, "SHA256"); return h; }
Bytes tag_prefix(const std::string& name) { Bytes h = hash256(Bytes(name.begin(), name.end())); return join(h, h); }
Bytes mac512(const Bytes& key, const Bytes& msg) {
    Bytes h(64); unsigned len = 0;
    need(HMAC(EVP_sha512(), key.data(), static_cast<int>(key.size()), msg.data(), msg.size(), h.data(), &len) != nullptr && len == h.size(), "HMAC-SHA512");
    return h;
}
Big integer(const Bytes& x) { Big n(BN_bin2bn(x.data(), static_cast<int>(x.size()), nullptr)); need(bool(n), "BN_bin2bn"); return n; }
Bytes fixed(const BIGNUM* x) { Bytes b(32); need(BN_bn2binpad(x, b.data(), 32) == 32, "scalar encoding"); return b; }
Bytes xpart(const Bytes& compressed) { return Bytes(compressed.begin() + 1, compressed.end()); }
uint64_t cpu_ns() { timespec ts; need(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread CPU clock"); return uint64_t(ts.tv_sec) * 1000000000 + ts.tv_nsec; }
int pin() {
    cpu_set_t allowed; CPU_ZERO(&allowed); need(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "get affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) if (CPU_ISSET(cpu, &allowed)) {
        cpu_set_t one; CPU_ZERO(&one); CPU_SET(cpu, &one); need(sched_setaffinity(0, sizeof(one), &one) == 0, "pin CPU"); return cpu;
    }
    throw std::runtime_error("empty affinity");
}
struct Curve {
    Group g{EC_GROUP_new_by_curve_name(NID_secp256k1)};
    Context ctx{BN_CTX_new()};
    Big order{BN_new()};
    std::vector<Point> table;
    Bytes tap = tag_prefix("TapTweak"), challenge = tag_prefix("BIP0340/challenge");
    Curve() { need(g && ctx && order && EC_GROUP_get_order(g.get(), order.get(), ctx.get()) == 1, "curve setup"); }
    Point point() const { Point p(EC_POINT_new(g.get())); need(bool(p), "point allocation"); return p; }
    Point copy(const EC_POINT* p) const { Point q(EC_POINT_dup(p, g.get())); need(bool(q), "point copy"); return q; }
    void add(EC_POINT* out, const EC_POINT* a, const EC_POINT* b) { need(EC_POINT_add(g.get(), out, a, b, ctx.get()) == 1, "point addition"); }
    Bytes encode(const EC_POINT* p) {
        Bytes b(33); need(EC_POINT_point2oct(g.get(), p, POINT_CONVERSION_COMPRESSED, b.data(), b.size(), ctx.get()) == b.size(), "invalid or infinite point"); return b;
    }
    Point decode(const Bytes& b) { auto p = point(); need(EC_POINT_oct2point(g.get(), p.get(), b.data(), b.size(), ctx.get()) == 1, "point import"); return p; }
    Point stock(const BIGNUM* k) { auto p = point(); need(EC_POINT_mul(g.get(), p.get(), k, nullptr, nullptr, ctx.get()) == 1, "generator multiplication"); return p; }
    void build() {
        need(table.empty(), "table initialized twice"); table.reserve(64 * 15);
        auto base = copy(EC_GROUP_get0_generator(g.get()));
        for (unsigned position = 0; position < 64; ++position) {
            auto multiple = copy(base.get());
            for (unsigned digit = 1; digit <= 15; ++digit) {
                table.push_back(copy(multiple.get()));
                if (digit < 15) add(multiple.get(), multiple.get(), base.get());
            }
            if (position < 63) for (int bit = 0; bit < 4; ++bit) need(EC_POINT_dbl(g.get(), base.get(), base.get(), ctx.get()) == 1, "table doubling");
        }
        std::vector<EC_POINT*> points; for (const auto& p : table) points.push_back(p.get());
        need(EC_POINTs_make_affine(g.get(), points.size(), points.data(), ctx.get()) == 1, "table normalization");
    }
    Point public_mul(const Bytes& scalar, bool use_table) {
        need(scalar.size() == 32, "public scalar width"); auto k = integer(scalar);
        need(BN_cmp(k.get(), order.get()) < 0, "invalid child or TapTweak scalar");
        if (!use_table) return stock(k.get());
        auto out = point(); need(EC_POINT_set_to_infinity(g.get(), out.get()) == 1, "identity");
        for (unsigned pos = 0; pos < 64; ++pos) {
            unsigned digit = (scalar[31 - pos / 2] >> (4 * (pos % 2))) & 15;
            if (digit) add(out.get(), out.get(), table.at(15 * pos + digit - 1).get());
        }
        return out;
    }
    Big sum(const BIGNUM* a, const BIGNUM* b) { Big r(BN_new()); need(r && BN_mod_add(r.get(), a, b, order.get(), ctx.get()) == 1, "scalar sum"); return r; }
    Big even_secret(Big k, const Bytes& pub) {
        if (pub[0] == 3) need(BN_sub(k.get(), order.get(), k.get()) == 1, "key parity");
        return k;
    }
};
struct PrivateNode { Bytes secret, chain; };
struct PublicNode { Bytes pub, chain; };
PublicNode expose(Curve& c, const PrivateNode& n) { return {c.encode(c.stock(integer(n.secret).get()).get()), n.chain}; }
struct ChildData { Bytes tweak, chain; };
ChildData child_data(const PublicNode& n, unsigned index) {
    need(index < 0x80000000U, "hardened public child"); auto i = mac512(n.chain, join(n.pub, u32(index)));
    return {Bytes(i.begin(), i.begin() + 32), Bytes(i.begin() + 32, i.end())};
}
PrivateNode private_child(Curve& c, const PrivateNode& n, unsigned index) {
    auto d = child_data(expose(c, n), index); auto t = integer(d.tweak); need(BN_cmp(t.get(), c.order.get()) < 0, "private CKD tweak");
    auto k = c.sum(integer(n.secret).get(), t.get()); need(!BN_is_zero(k.get()), "zero private child"); return {fixed(k.get()), d.chain};
}
Bytes oracle_output(Curve& c, const PrivateNode& child) {
    auto p = expose(c, child).pub; auto k = c.even_secret(integer(child.secret), p);
    auto t = integer(hash256(join(c.tap, xpart(p)))); need(BN_cmp(t.get(), c.order.get()) < 0, "oracle TapTweak");
    auto q = c.sum(k.get(), t.get()); return xpart(c.encode(c.stock(q.get()).get()));
}
struct Branch { Point point; PublicNode node; };
Branch branch(Curve& c, const PublicNode& account, const EC_POINT* ap, unsigned b, bool fast) {
    auto d = child_data(account, b); auto p = c.public_mul(d.tweak, fast); c.add(p.get(), p.get(), ap);
    PublicNode node{c.encode(p.get()), d.chain}; return {std::move(p), std::move(node)};
}
struct Claim { unsigned b, index; Bytes output; };
bool sweep(Curve& c, const PublicNode& account, const std::vector<Claim>& claims, bool fast) {
    auto ap = c.decode(account.pub); std::array<std::unique_ptr<Branch>, 2> cache;
    for (const auto& claim : claims) {
        if (claim.b >= cache.size()) return false;
        auto& slot = cache[claim.b]; if (!slot) slot.reset(new Branch(branch(c, account, ap.get(), claim.b, fast)));
        auto d = child_data(slot->node, claim.index); auto internal = c.public_mul(d.tweak, fast);
        c.add(internal.get(), internal.get(), slot->point.get()); auto pk = c.encode(internal.get());
        if (pk[0] == 3) need(EC_POINT_invert(c.g.get(), internal.get(), c.ctx.get()) == 1, "even lift");
        auto output = c.public_mul(hash256(join(c.tap, xpart(pk))), fast); c.add(output.get(), output.get(), internal.get());
        if (xpart(c.encode(output.get())) != claim.output) return false;
    }
    return true;
}
struct Signature { Bytes pub, msg, rx, s; };
Big challenge(Curve& c, const Signature& sig) {
    auto e = integer(hash256(join(join(join(c.challenge, sig.rx), sig.pub), sig.msg)));
    need(BN_nnmod(e.get(), e.get(), c.order.get(), c.ctx.get()) == 1, "challenge reduction"); return e;
}
Signature fixture_signature(Curve& c, unsigned i) {
    Bytes label = u32(i); auto sk = integer(hash256(join(Bytes{1}, label))); auto nonce = integer(hash256(join(Bytes{2}, label)));
    for (const BIGNUM* n : {sk.get(), nonce.get()}) need(!BN_is_zero(n) && BN_cmp(n, c.order.get()) < 0, "fixture scalar");
    auto pub = c.encode(c.stock(sk.get()).get()), r = c.encode(c.stock(nonce.get()).get());
    Signature sig{xpart(pub), hash256(join(Bytes{3}, label)), xpart(r), {}};
    sk = c.even_secret(std::move(sk), pub); nonce = c.even_secret(std::move(nonce), r); auto e = challenge(c, sig);
    need(BN_mod_mul(e.get(), e.get(), sk.get(), c.order.get(), c.ctx.get()) == 1, "fixture challenge product");
    sig.s = fixed(c.sum(e.get(), nonce.get()).get()); return sig;
}
bool verify_signature(Curve& c, const Signature& sig) {
    auto pub = c.decode(join(Bytes{2}, sig.pub)); auto s = integer(sig.s); if (BN_cmp(s.get(), c.order.get()) >= 0) return false;
    auto e = challenge(c, sig); if (!BN_is_zero(e.get())) need(BN_sub(e.get(), c.order.get(), e.get()) == 1, "negative challenge");
    auto r = c.point(); need(EC_POINT_mul(c.g.get(), r.get(), s.get(), pub.get(), e.get(), c.ctx.get()) == 1, "Schnorr verification");
    if (EC_POINT_is_at_infinity(c.g.get(), r.get())) return false;
    return c.encode(r.get()) == join(Bytes{2}, sig.rx);
}
void test_table(Curve& c) {
    // Exercise every stored point and both ends of the scalar range.
    for (unsigned pos = 0; pos < 64; ++pos) for (unsigned digit = 1; digit <= 15; ++digit) {
        Bytes k(32, 0); k[31 - pos / 2] = static_cast<unsigned char>(digit << (4 * (pos % 2)));
        auto a = c.public_mul(k, false), b = c.public_mul(k, true);
        need(EC_POINT_cmp(c.g.get(), a.get(), b.get(), c.ctx.get()) == 0, "table point disagreement");
    }
    auto last = integer(fixed(c.order.get())); need(BN_sub_word(last.get(), 1) == 1, "order minus one");
    for (const Bytes& k : {Bytes(32, 0), fixed(last.get())}) {
        auto a = c.public_mul(k, false), b = c.public_mul(k, true);
        need(EC_POINT_cmp(c.g.get(), a.get(), b.get(), c.ctx.get()) == 0, "boundary disagreement");
    }
}
double median(std::vector<double> values) { std::sort(values.begin(), values.end()); return (values[(values.size()-1)/2] + values[values.size()/2]) / 2; }
void print_samples(const std::vector<uint64_t>& samples) {
    std::cout << '['; for (size_t i = 0; i < samples.size(); ++i) { if (i) std::cout << ','; std::cout << samples[i]; } std::cout << ']';
}
void panel(Curve& c, const PublicNode& account, const std::vector<Claim>& claims, const std::vector<Signature>& signatures, bool mixed) {
    unsigned count = static_cast<unsigned>(claims.size()); unsigned branches = mixed && count > 1 ? 2 : 1;
    unsigned debit = 2 * count + branches; std::array<std::vector<uint64_t>, 3> samples;
    auto run = [&](int mode) {
        if (mode < 2) need(sweep(c, account, claims, mode == 1), "public sweep rejected oracle output");
        else for (unsigned i = 0; i < debit; ++i) need(verify_signature(c, signatures.at(i)), "calibration signature rejected");
    };
    for (int m = 0; m < 3; ++m) run(m);
    for (int cycle = 0; cycle < 2; ++cycle) {
        std::array<int,3> order{{0,1,2}};
        do { for (int m : order) { uint64_t start = cpu_ns(); run(m); uint64_t elapsed = cpu_ns() - start; samples[m].push_back(elapsed); } } while (std::next_permutation(order.begin(), order.end()));
    }
    std::vector<double> ratio, paired; unsigned within = 0;
    for (size_t i = 0; i < samples[0].size(); ++i) {
        ratio.push_back(double(samples[1][i]) / samples[2][i]); paired.push_back(double(samples[1][i]) / samples[0][i]); within += samples[1][i] <= samples[2][i];
    }
    std::cout << "{\"outputs\":" << count << ",\"layout\":\"" << (mixed ? "alternating" : "receive") << "\",\"distinct_branches\":" << branches << ",\"allowance_signatures\":" << debit << ",\"stock_ns\":";
    print_samples(samples[0]); std::cout << ",\"table_ns\":"; print_samples(samples[1]); std::cout << ",\"allowance_ns\":"; print_samples(samples[2]);
    std::cout << ",\"median_paired_table_over_stock\":" << median(paired) << ",\"median_paired_table_over_allowance\":" << median(ratio) << ",\"trials_within_allowance\":" << within << '}';
}
int main() {
    try {
        int cpu = pin(); Curve c; uint64_t start = cpu_ns(); c.build(); uint64_t build = cpu_ns() - start; test_table(c);
        PrivateNode root{hash256(Bytes{'a','c','c','t'}), hash256(Bytes{'c','o','d','e'})}; auto account = expose(c, root);
        std::array<PrivateNode,2> children{{private_child(c, root, 0), private_child(c, root, 1)}};
        std::vector<Signature> signatures; for (unsigned i = 0; i < 512; ++i) signatures.push_back(fixture_signature(c, i));
        auto wrong = signatures.front(); wrong.msg[0] ^= 1; need(!verify_signature(c, wrong), "changed calibration message accepted");
        std::cout << "{\"openssl\":\"" << OpenSSL_version(OPENSSL_VERSION) << "\",\"compiler\":\"" << __VERSION__ << "\",\"cpu\":" << cpu << ",\"table_points\":" << c.table.size() << ",\"table_build_cpu_ns\":" << build << ",\"panels\":[";
        bool first = true;
        for (bool mixed : {false, true}) {
            std::vector<Claim> full;
            for (unsigned i = 0; i < 255; ++i) { unsigned b = mixed ? i % 2 : 0; unsigned index = mixed ? i / 2 : i; full.push_back({b, index, oracle_output(c, private_child(c, children[b], index))}); }
            for (unsigned n : {1U,16U,32U,64U,255U}) {
                std::vector<Claim> claims(full.begin(), full.begin() + n); claims.back().output[0] ^= 1;
                need(!sweep(c, account, claims, false) && !sweep(c, account, claims, true), "changed output accepted"); claims.back().output[0] ^= 1;
                if (!first) std::cout << ',';
                first = false; panel(c, account, claims, signatures, mixed);
            }
        }
        std::cout << "],\"scope\":\"Public account-to-output checks on synthetic account nodes. The table is built once per process. Each sweep imports the account and derives its branches anew. Schnorr calibration uses stock OpenSSL joint multiplication. No IBD, device-memory or complete proof measurement.\",\"serialized_payment_proof_bytes\":null,\"complete_proof_verify_ms\":null,\"status\":\"PASS\"}\n";
        return 0;
    } catch (const std::exception& e) { std::cerr << "verification failed: " << e.what() << '\n'; return 1; }
}
