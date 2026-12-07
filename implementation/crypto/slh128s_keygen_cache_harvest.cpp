// Compare collecting public SHA2-128s subtree roots during top-tree key generation
// with regenerating the tree after enrollment. Linux, C++17, OpenSSL and liboqs.
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

namespace {
using Byte = uint8_t;
using Node = std::array<Byte, 16>;
using Address = std::array<Byte, 22>;
using Cache = std::array<Node, 32>;
using Bytes = std::vector<Byte>;
static_assert(sizeof(Cache) == 512);

void require(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}

int pin_cpu() {
    int cpu = sched_getcpu();
    require(cpu >= 0 && cpu < CPU_SETSIZE, "cannot identify current CPU");
    cpu_set_t mask;
    CPU_ZERO(&mask);
    CPU_SET(cpu, &mask);
    require(sched_setaffinity(0, sizeof(mask), &mask) == 0, "CPU affinity failed");
    return cpu;
}

int64_t cpu_ns() {
    timespec ts{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread clock failed");
    return int64_t(ts.tv_sec) * 1000000000 + ts.tv_nsec;
}

void put32(Byte* p, unsigned x) {
    for (int i = 3; i >= 0; --i) { p[i] = Byte(x); x >>= 8; }
}

// SHA2 compressed address for hypertree layer 6, tree 0.
Address address(Byte type, unsigned keypair, unsigned chain_or_height, unsigned step_or_index) {
    Address a{};
    a[0] = 6;
    a[9] = type;
    put32(a.data() + 10, keypair);
    put32(a.data() + 14, chain_or_height);
    put32(a.data() + 18, step_or_index);
    return a;
}

class TopTreeHash {
    SHA256_CTX prefix_{};
public:
    unsigned calls = 0;
    explicit TopTreeHash(const Byte* public_seed) {
        std::array<Byte, 64> block{};
        std::copy_n(public_seed, 16, block.begin());
        SHA256_Init(&prefix_);
        SHA256_Update(&prefix_, block.data(), block.size());
    }
    Node hash(const Address& a, const Byte* data, size_t size) {
        SHA256_CTX ctx = prefix_;
        std::array<Byte, SHA256_DIGEST_LENGTH> out{};
        SHA256_Update(&ctx, a.data(), a.size());
        SHA256_Update(&ctx, data, size);
        SHA256_Final(out.data(), &ctx);
        Node n{};
        std::copy_n(out.begin(), n.size(), n.begin());
        ++calls;
        return n;
    }
    Node leaf(const Byte* secret_seed, unsigned index) {
        std::array<Byte, 35 * 16> endpoints{};
        for (unsigned chain = 0; chain < 35; ++chain) {
            Node n = hash(address(5, index, chain, 0), secret_seed, 16);
            for (unsigned step = 0; step < 15; ++step)
                n = hash(address(0, index, chain, step), n.data(), n.size());
            std::copy(n.begin(), n.end(), endpoints.begin() + 16 * chain);
        }
        return hash(address(1, index, 0, 0), endpoints.data(), endpoints.size());
    }
    Node parent(const Node& left, const Node& right, unsigned height, unsigned index) {
        std::array<Byte, 32> pair{};
        std::copy(left.begin(), left.end(), pair.begin());
        std::copy(right.begin(), right.end(), pair.begin() + 16);
        return hash(address(2, 0, height, index), pair.data(), pair.size());
    }
};

struct Result {
    Node root{}, first_root{};
    Cache cache{};
    unsigned calls = 0, writes = 0;
};

Node build_tree(const Byte* secret_seed, const Byte* public_seed, Cache* output, Result& stats) {
    TopTreeHash h(public_seed);
    std::array<Node, 10> stack{};
    for (unsigned leaf = 0; leaf < 512; ++leaf) {
        Node n = h.leaf(secret_seed, leaf);
        unsigned index = leaf;
        for (unsigned height = 0; ; ++height) {
            if (height == 4 && output) {
                (*output)[index] = n;
                ++stats.writes;
            }
            if ((index & 1) == 0) { stack[height] = n; break; }
            index >>= 1;
            n = h.parent(stack[height], n, height + 1, index);
        }
    }
    stats.calls += h.calls;
    return stack[9];
}

enum Mode { RootOnly, Separate, Fused };
int64_t measure(Mode mode, const Bytes& sk, Result& r) {
    const Byte* secret_seed = sk.data();
    const Byte* public_seed = sk.data() + 32;
    int64_t start = cpu_ns();
    if (mode == Separate)
        r.first_root = build_tree(secret_seed, public_seed, nullptr, r);
    r.root = build_tree(secret_seed, public_seed, mode == RootOnly ? nullptr : &r.cache, r);
    return cpu_ns() - start;
}

// Rebuild heights 5..9 from the captured roots, retaining all siblings for
// comparison with the final five authentication nodes in stock signatures.
using Levels = std::vector<std::vector<Node>>;
Levels upper_tree(const Cache& cache, const Byte* public_seed) {
    TopTreeHash h(public_seed);
    Levels levels{std::vector<Node>(cache.begin(), cache.end())};
    for (unsigned height = 5; height <= 9; ++height) {
        const auto& last = levels.back();
        std::vector<Node> next;
        for (unsigned i = 0; i < last.size(); i += 2)
            next.push_back(h.parent(last[i], last[i + 1], height, i / 2));
        levels.push_back(std::move(next));
    }
    return levels;
}

void check_stock_paths(const OQS_SIG* alg, const Bytes& pk, const Bytes& sk,
                       const Cache& cache, const Node& root, unsigned key) {
    const Levels levels = upper_tree(cache, pk.data());
    require(levels.back()[0] == root, "cache does not open the enrolled root");
    for (unsigned sample = 0; sample < 4; ++sample) {
        std::array<Byte, 32> digest{};
        digest[0] = Byte(key); digest[31] = Byte(sample);
        Bytes sig(alg->length_signature);
        size_t len = 0;
        require(OQS_SIG_sign(alg, sig.data(), &len, digest.data(), digest.size(), sk.data()) == OQS_SUCCESS,
                "stock signing failed");
        require(len == 7856 && OQS_SIG_verify(alg, digest.data(), digest.size(), sig.data(), len, pk.data()) == OQS_SUCCESS,
                "stock signature verification failed");
        unsigned matches = 0;
        for (unsigned group = 0; group < cache.size(); ++group) {
            bool match = true;
            for (unsigned j = 0; j < 5; ++j) {
                const Node& sibling = levels[j][(group >> j) ^ 1];
                match &= std::memcmp(sibling.data(), sig.data() + len - (5 - j) * 16, 16) == 0;
            }
            matches += match;
        }
        require(matches == 1, "stock signature path does not identify one captured subtree");
    }
    for (unsigned i = 0; i < cache.size(); ++i) {
        Cache edited = cache;
        edited[i][0] ^= 1;
        require(upper_tree(edited, pk.data()).back()[0] != root, "edited cache opened enrolled root");
    }
}

double median_ms(std::vector<int64_t> values) {
    std::sort(values.begin(), values.end());
    size_t k = values.size() / 2;
    return (values[k] + values[(values.size() - 1) / 2]) / 2000000.0;
}

void run() {
    const int cpu = pin_cpu();
    OQS_SIG* raw = OQS_SIG_new("SLH_DSA_PURE_SHA2_128S");
    if (!raw) raw = OQS_SIG_new("SLH-DSA-SHA2-128s");
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg(raw, &OQS_SIG_free);
    require(alg && alg->length_public_key == 32 && alg->length_secret_key == 64 && alg->length_signature == 7856,
            "stock pure SLH-DSA-SHA2-128s unavailable");
    std::vector<int64_t> collection_cost, traversal_saved;
    std::cout << std::fixed << std::setprecision(6);
    for (unsigned key = 0; key < 4; ++key) {
        Bytes pk(32), sk(64);
        require(OQS_SIG_keypair(alg.get(), pk.data(), sk.data()) == OQS_SUCCESS, "key generation failed");
        require(std::equal(pk.begin(), pk.end(), sk.begin() + 32), "unexpected stock key layout");
        Node root{};
        std::copy_n(pk.begin() + 16, 16, root.begin());
        Result warm;
        require(build_tree(sk.data(), pk.data(), nullptr, warm) == root, "warm-up root differs from stock");
        std::array<Mode, 3> order{RootOnly, Separate, Fused};
        unsigned round = 0;
        do {
            std::array<Result, 3> results{};
            std::array<int64_t, 3> ns{};
            for (Mode m : order) ns[m] = measure(m, sk, results[m]);
            for (const auto& r : results) require(r.root == root, "timed root differs from stock");
            require(results[Separate].first_root == root, "separate first pass differs from stock");
            require(results[Fused].cache == results[Separate].cache, "cache bytes differ");
            require(results[RootOnly].writes == 0 && results[Fused].writes == 32 && results[Separate].writes == 32,
                    "cache capture count differs");
            const unsigned calls = results[RootOnly].calls;
            require(calls == 287743 && results[Fused].calls == calls && results[Separate].calls == 2 * calls,
                    "address-bound hash counts differ");
            collection_cost.push_back(ns[Fused] - ns[RootOnly]);
            traversal_saved.push_back(ns[Separate] - ns[Fused]);
            std::cout << "{\"key\":" << key << ",\"round\":" << round << ",\"order\":[" << order[0] << ',' << order[1] << ',' << order[2]
                      << "],\"root_only_ns\":" << ns[RootOnly] << ",\"separate_ns\":" << ns[Separate] << ",\"fused_ns\":" << ns[Fused]
                      << ",\"fused_hash_calls\":" << results[Fused].calls << ",\"separate_hash_calls\":" << results[Separate].calls << "}\n";
            if (round == 5) check_stock_paths(alg.get(), pk, sk, results[Fused].cache, root, key);
            ++round;
        } while (std::next_permutation(order.begin(), order.end()));
        require(round == 6, "timing order coverage failed");
        OQS_MEM_cleanse(sk.data(), sk.size());
    }
    std::cout << "{\"status\":\"passed\",\"algorithm\":\"" << alg->method_name << "\",\"liboqs\":\"" << OQS_version()
              << "\",\"cpu\":" << cpu << ",\"clock\":\"thread CPU\",\"paired_rounds\":" << collection_cost.size()
              << ",\"stock_signature_paths\":16,\"edited_cache_checks\":128,\"cache_root_payload_B\":" << sizeof(Cache)
              << ",\"median_fused_minus_root_only_ms\":" << median_ms(collection_cost)
              << ",\"median_separate_minus_fused_ms\":" << median_ms(traversal_saved)
              << ",\"scope\":\"Native top-tree derivation on identical seeds. RNG, cache framing, flash writes and stock keypair API latency excluded.\"}\n";
}
} // namespace

int main() {
    try { run(); return 0; }
    catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
