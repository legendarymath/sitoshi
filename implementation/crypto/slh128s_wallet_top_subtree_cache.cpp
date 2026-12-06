// Public top-tree cache for pure SLH-DSA-SHA2-128s. Linux, OpenSSL and liboqs.
// The fixture signs through stock liboqs. Only construction of the top XMSS
// authentication path is timed. All upper nodes supplied by storage are checked
// against the enrolled public root on every use. No secret is written to disk.
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = unsigned char;
using Node = std::array<Byte, 16>;
using Address = std::array<Byte, 22>;
using Cut = std::array<Node, 16>;
using Path = std::array<Node, 9>;
static_assert(sizeof(Cut) == 256);

static void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}
static int pin_thread() {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "read CPU affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &allowed)) continue;
        CPU_ZERO(&one);
        CPU_SET(i, &one);
        require(sched_setaffinity(0, sizeof one, &one) == 0, "set CPU affinity");
        return i;
    }
    throw std::runtime_error("empty CPU affinity");
}
static uint64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + t.tv_nsec;
}
static void put32(Byte *out, unsigned value) {
    for (int i = 3; i >= 0; --i) { out[i] = Byte(value); value >>= 8; }
}
// The top layer is layer 6, tree 0. Unused address fields stay zero.
static Address address(Byte type, unsigned keypair, unsigned chain_or_height, unsigned step_or_index) {
    Address a{};
    a[0] = 6;
    a[9] = type;
    put32(a.data() + 10, keypair);
    put32(a.data() + 14, chain_or_height);
    put32(a.data() + 18, step_or_index);
    return a;
}
static Node finish(SHA256_CTX &ctx) {
    std::array<Byte, SHA256_DIGEST_LENGTH> full{};
    SHA256_Final(full.data(), &ctx);
    Node out{};
    std::copy_n(full.begin(), out.size(), out.begin());
    return out;
}
struct TopTree {
    Node secret_seed{}, enrolled_root{};
    SHA256_CTX seeded{};
    unsigned leaves = 0;

    TopTree(const Byte *sk, const Byte *pk) {
        std::copy_n(sk, 16, secret_seed.begin());
        std::copy_n(pk + 16, 16, enrolled_root.begin());
        std::array<Byte, 64> prefix{};
        std::copy_n(pk, 16, prefix.begin());
        SHA256_Init(&seeded);
        SHA256_Update(&seeded, prefix.data(), prefix.size());
    }
    ~TopTree() { OQS_MEM_cleanse(secret_seed.data(), secret_seed.size()); }
    SHA256_CTX start(const Address &a) const {
        SHA256_CTX ctx = seeded;
        SHA256_Update(&ctx, a.data(), a.size());
        return ctx;
    }
    Node hash_one(const Address &a, const Node &x) const {
        auto ctx = start(a);
        SHA256_Update(&ctx, x.data(), x.size());
        return finish(ctx);
    }
    Node leaf(unsigned index) {
        ++leaves;
        auto endpoints = start(address(1, index, 0, 0));
        for (unsigned chain = 0; chain < 35; ++chain) {
            Node x = hash_one(address(5, index, chain, 0), secret_seed);
            for (unsigned step = 0; step < 15; ++step)
                x = hash_one(address(0, index, chain, step), x);
            SHA256_Update(&endpoints, x.data(), x.size());
        }
        return finish(endpoints);
    }
    Node parent(unsigned height, unsigned index, const Node &left, const Node &right) const {
        auto ctx = start(address(2, 0, height, index));
        SHA256_Update(&ctx, left.data(), left.size());
        SHA256_Update(&ctx, right.data(), right.size());
        return finish(ctx);
    }
    Node subtree(unsigned height, unsigned index) {
        if (height == 0) return leaf(index);
        const Node left = subtree(height - 1, index * 2);
        const Node right = subtree(height - 1, index * 2 + 1);
        return parent(height, index, left, right);
    }
    Cut enroll() {
        Cut cut{};
        for (unsigned i = 0; i < cut.size(); ++i) cut[i] = subtree(5, i);
        return cut;
    }
    bool authenticate(Cut level, unsigned index, Path &path) const {
        unsigned width = level.size();
        for (unsigned height = 5; height < 9; ++height) {
            path[height] = level[(index >> height) ^ 1U];
            width /= 2;
            for (unsigned i = 0; i < width; ++i)
                level[i] = parent(height + 1, i, level[2*i], level[2*i + 1]);
        }
        return level[0] == enrolled_root;
    }
    Path payment_path(unsigned index, const Cut *restored) {
        require(index < 512, "top leaf outside tree");
        Path path{};
        if (restored) require(authenticate(*restored, index, path), "cache root mismatch");
        const unsigned online_levels = restored ? 5 : 9;
        for (unsigned height = 0; height < online_levels; ++height)
            path[height] = subtree(height, (index >> height) ^ 1U);
        return path;
    }
};

// Recover the top leaf independently from the stock signature randomizer and
// the pure-mode message with empty context. The first 21 H_msg output bytes
// select FORS nodes. The next seven contain the 54-bit bottom tree index.
static unsigned top_index(const Byte *randomizer, const Byte *pk, const Byte *payment) {
    SHA256_CTX ctx;
    std::array<Byte, 32> inner{}, first_block{};
    const Byte framing[2] = {0, 0};
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, randomizer, 16);
    SHA256_Update(&ctx, pk, 32);
    SHA256_Update(&ctx, framing, sizeof framing);
    SHA256_Update(&ctx, payment, 32);
    SHA256_Final(inner.data(), &ctx);
    const Byte counter[4]{};
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, randomizer, 16);
    SHA256_Update(&ctx, pk, 16);
    SHA256_Update(&ctx, inner.data(), inner.size());
    SHA256_Update(&ctx, counter, sizeof counter);
    SHA256_Final(first_block.data(), &ctx);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | first_block[i];
    return unsigned((tree >> 45) & 511);
}
static OQS_SIG *pure_slh() {
    for (size_t i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier(i);
        std::string normalized;
        for (const unsigned char *c = reinterpret_cast<const unsigned char *>(name); *c; ++c)
            if (std::isalnum(*c)) normalized.push_back(char(std::tolower(*c)));
        if (normalized == "slhdsapuresha2128s" || normalized == "slhdsasha2128s") {
            if (auto *sig = OQS_SIG_new(name)) return sig;
        }
    }
    throw std::runtime_error("pure SLH-DSA-SHA2-128s is unavailable");
}
static int replay() {
    const int cpu = pin_thread();
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg(pure_slh(), OQS_SIG_free);
    require(alg->length_secret_key == 64 && alg->length_public_key == 32 && alg->length_signature == 7856, "unexpected SLH dimensions");
    Cut prior{};
    std::vector<double> ratios;
    for (unsigned key = 0; key < 4; ++key) {
        std::array<Byte, 64> sk{};
        std::array<Byte, 32> pk{};
        require(OQS_SIG_keypair(alg.get(), pk.data(), sk.data()) == OQS_SUCCESS, "stock keygen");
        TopTree wallet(sk.data(), pk.data());
        const auto begin = cpu_ns();
        const Cut cache = wallet.enroll();
        const auto build_ns = cpu_ns() - begin;
        require(wallet.leaves == 512, "enrollment leaf count");
        Path scratch{};
        require(wallet.authenticate(cache, 0, scratch), "enrollment versus stock public root");
        for (unsigned i = 0; i < cache.size(); ++i) {
            Cut changed = cache;
            changed[i][i] ^= 1;
            require(!wallet.authenticate(changed, 0, scratch), "changed subtree accepted");
        }
        if (key) require(!wallet.authenticate(prior, 0, scratch), "another key's backup accepted");
        prior = cache;
        std::cout << "{\"key\":" << key << ",\"cold_build_thread_ns\":" << build_ns << "}\n";
        for (unsigned sample = 0; sample < 4; ++sample) {
            const std::string label = "Sitoshi/top-subtree/payment/" + std::to_string(key) + "/" + std::to_string(sample);
            std::array<Byte, 32> msg{};
            SHA256(reinterpret_cast<const Byte *>(label.data()), label.size(), msg.data());
            std::vector<Byte> sig(alg->length_signature);
            size_t len = 0;
            require(OQS_SIG_sign(alg.get(), sig.data(), &len, msg.data(), msg.size(), sk.data()) == OQS_SUCCESS && len == sig.size(), "stock signing");
            const unsigned index = top_index(sig.data(), pk.data(), msg.data());
            std::array<Path, 2> paths{};
            std::array<uint64_t, 2> times{};
            for (unsigned pass = 0; pass < 2; ++pass) {
                const unsigned mode = (pass + sample + key) % 2;
                wallet.leaves = 0;
                const auto start = cpu_ns();
                paths[mode] = wallet.payment_path(index, mode ? &cache : nullptr);
                times[mode] = cpu_ns() - start;
                require(wallet.leaves == (mode ? 31U : 511U), "online leaf count");
            }
            require(paths[0] == paths[1], "cached versus direct path");
            const size_t offset = len - 9 * 16;
            for (unsigned h = 0; h < 9; ++h) {
                auto dest = sig.begin() + offset + 16*h;
                require(std::equal(paths[1][h].begin(), paths[1][h].end(), dest), "path differs from stock signature");
                std::copy(paths[1][h].begin(), paths[1][h].end(), dest);
            }
            require(OQS_SIG_verify(alg.get(), msg.data(), msg.size(), sig.data(), len, pk.data()) == OQS_SUCCESS, "stock verify rebuilt payment");
            sig[offset + sample] ^= 1;
            require(OQS_SIG_verify(alg.get(), msg.data(), msg.size(), sig.data(), len, pk.data()) != OQS_SUCCESS, "bad authentication path accepted");
            require(times[0] && times[1], "clock resolution");
            ratios.push_back(double(times[1]) / double(times[0]));
            std::cout << "{\"key\":" << key << ",\"sample\":" << sample << ",\"top_leaf\":" << index << ",\"direct_thread_ns\":" << times[0] << ",\"cached_thread_ns\":" << times[1] << "}\n";
        }
        OQS_MEM_cleanse(sk.data(), sk.size());
    }
    std::sort(ratios.begin(), ratios.end());
    const auto n = ratios.size();
    std::cout << "{\"status\":\"PASS\",\"mechanism\":\"" << alg->method_name << "\",\"liboqs\":\"" << OQS_version() << "\",\"compiler\":\"" << __VERSION__ << "\",\"cpu\":" << cpu << ",\"paired_payments\":" << n << ",\"cache_B\":" << sizeof(Cut) << ",\"changed_tables_rejected\":64,\"other_key_tables_rejected\":3,\"median_cached_over_direct_path_cpu\":" << (ratios[n/2-1] + ratios[n/2])/2 << ",\"scope\":\"top authentication path including per-use authentication of the public cache; Linux host; storage reads, full signing latency, device RAM and leakage unmeasured\"}\n";
    return 0;
}
int main() {
    try { return replay(); }
    catch (const std::exception &e) { std::cerr << e.what() << '\n'; return 1; }
}
