// Measure a bounded positive cache for detached PQ signature checks.
// All fixtures are valid synthetic authorizations. Each pair uses identical input order.
#include <oqs/oqs.h>
#include <openssl/crypto.h>
#include <openssl/rand.h>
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
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Digest = std::array<unsigned char, 32>;
using Bytes = std::vector<unsigned char>;
constexpr int payments = 32;
constexpr int rounds = 8;
constexpr unsigned order_seed = 213103;

void check(bool ok, const char* detail) {
    if (!ok) throw std::runtime_error(detail);
}

int pin_thread() {
    cpu_set_t allowed;
    check(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &allowed)) continue;
        cpu_set_t one;
        CPU_ZERO(&one);
        CPU_SET(cpu, &one);
        check(sched_setaffinity(0, sizeof(one), &one) == 0, "pin benchmark thread");
        return cpu;
    }
    throw std::runtime_error("empty affinity mask");
}

int64_t cpu_ns() {
    timespec t{};
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "read thread CPU clock");
    return int64_t(t.tv_sec) * 1000000000 + t.tv_nsec;
}

std::string normalized(const char* name) {
    std::string out;
    for (unsigned char c : std::string(name)) {
        if (std::isalnum(c)) out += char(std::tolower(c));
    }
    return out;
}

using Scheme = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
Scheme open_scheme(const std::vector<std::string>& aliases) {
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char* name = OQS_SIG_alg_identifier(i);
        if (!OQS_SIG_alg_is_enabled(name)) continue;
        if (std::find(aliases.begin(), aliases.end(), normalized(name)) == aliases.end()) continue;
        Scheme scheme(OQS_SIG_new(name), OQS_SIG_free);
        check(bool(scheme), "create signature verifier");
        return scheme;
    }
    throw std::runtime_error("missing enabled scheme: " + aliases.front());
}

struct Payment { Digest message; Bytes key, sig; };

Payment make_payment(const OQS_SIG& scheme, int index) {
    Payment p{};
    const auto label = std::string("Sitoshi/synthetic-payment/") + std::to_string(index);
    SHA256(reinterpret_cast<const unsigned char*>(label.data()), label.size(), p.message.data());
    p.key.resize(scheme.length_public_key);
    Bytes secret(scheme.length_secret_key);
    check(OQS_SIG_keypair(&scheme, p.key.data(), secret.data()) == OQS_SUCCESS, "key generation");
    p.sig.resize(scheme.length_signature);
    size_t written = 0;
    auto result = OQS_SIG_sign(&scheme, p.sig.data(), &written, p.message.data(), p.message.size(), secret.data());
    OPENSSL_cleanse(secret.data(), secret.size());
    check(result == OQS_SUCCESS && written > 0 && written <= p.sig.size(), "sign fixture");
    p.sig.resize(written);
    return p;
}

bool valid(const OQS_SIG& scheme, const Payment& p) {
    return OQS_SIG_verify(&scheme, p.message.data(), p.message.size(), p.sig.data(), p.sig.size(), p.key.data()) == OQS_SUCCESS;
}

Digest cache_key(const Digest& salt, const char* scheme, const Payment& p) {
    // The name is NUL-terminated, the digest is 32 bytes, the scheme fixes the
    // public-key width, and the complete signature occupies the remaining bytes.
    static constexpr char domain[] = "Sitoshi/detached-verify-cache/v1";
    SHA256_CTX h;
    SHA256_Init(&h);
    SHA256_Update(&h, domain, sizeof(domain));
    SHA256_Update(&h, salt.data(), salt.size());
    SHA256_Update(&h, scheme, std::strlen(scheme) + 1);
    SHA256_Update(&h, p.message.data(), p.message.size());
    SHA256_Update(&h, p.key.data(), p.key.size());
    SHA256_Update(&h, p.sig.data(), p.sig.size());
    Digest out{};
    SHA256_Final(out.data(), &h);
    return out;
}

void controls(const OQS_SIG& scheme, const Digest& salt, const Payment& original) {
    check(valid(scheme, original), "valid payment rejected");
    const auto id = cache_key(salt, scheme.method_name, original);
    check(cache_key(salt, "test-other-domain", original) != id, "scheme missing from cache key");
    for (int field = 0; field < 3; ++field) {
        Payment changed = original;
        if (field == 0) changed.message.front() ^= 1;
        if (field == 1) changed.key.back() ^= 1;
        if (field == 2) changed.sig.front() ^= 1;
        check(cache_key(salt, scheme.method_name, changed) != id, "altered field hit original cache key");
        check(!valid(scheme, changed), "altered fixture verified");
    }
}

struct Timing { int64_t admission_ns, block_ns; int block_calls, hits; };
Timing trial(const OQS_SIG& scheme, const Digest& salt, const std::vector<Payment>& corpus,
             const std::vector<int>& mempool, const std::vector<int>& block, bool cache) {
    std::set<Digest> entries;
    int calls = 0, hits = 0;
    const auto start = cpu_ns();
    for (int i : mempool) {
        const auto& p = corpus.at(i);
        check(valid(scheme, p), "mempool signature rejected");
        if (cache) check(entries.insert(cache_key(salt, scheme.method_name, p)).second, "duplicate admission");
    }
    const auto admitted = cpu_ns();
    for (int i : block) {
        const auto& p = corpus.at(i);
        if (cache && entries.erase(cache_key(salt, scheme.method_name, p))) {
            ++hits;
            continue;
        }
        check(valid(scheme, p), "block signature rejected");
        ++calls;
    }
    const auto end = cpu_ns();
    check(entries.size() == size_t(cache ? payments - hits : 0), "cache occupancy mismatch");
    return {admitted - start, end - admitted, calls, hits};
}

void timing_json(const Timing& t) {
    std::cout << "{\"admission_ns\":" << t.admission_ns << ",\"block_ns\":" << t.block_ns
              << ",\"block_verifier_calls\":" << t.block_calls << ",\"cache_hits\":" << t.hits << '}';
}

void panel(const OQS_SIG& scheme, const Digest& salt, bool& first) {
    std::mt19937 rng(order_seed);
    std::vector<Payment> corpus;
    for (int i = 0; i < 2 * payments; ++i) corpus.push_back(make_payment(scheme, i));
    for (const auto& p : corpus) check(valid(scheme, p), "corpus validation");
    controls(scheme, salt, corpus.front());
    std::vector<int> admitted(payments), fresh(payments);
    std::iota(admitted.begin(), admitted.end(), 0);
    std::iota(fresh.begin(), fresh.end(), payments);
    trial(scheme, salt, corpus, admitted, admitted, false);
    trial(scheme, salt, corpus, admitted, admitted, true);
    for (int r = 0; r < rounds; ++r) {
        std::array<int, 5> overlaps{0, 8, 16, 24, 32};
        std::shuffle(overlaps.begin(), overlaps.end(), rng);
        for (int overlap : overlaps) {
            std::shuffle(admitted.begin(), admitted.end(), rng);
            std::shuffle(fresh.begin(), fresh.end(), rng);
            std::vector<int> block(admitted.begin(), admitted.begin() + overlap);
            block.insert(block.end(), fresh.begin(), fresh.begin() + payments - overlap);
            std::shuffle(block.begin(), block.end(), rng);
            const bool cache_first = (r + overlap / 8) % 2 == 0;
            auto a = trial(scheme, salt, corpus, admitted, block, cache_first);
            auto b = trial(scheme, salt, corpus, admitted, block, !cache_first);
            const auto& cached = cache_first ? a : b;
            const auto& direct = cache_first ? b : a;
            check(cached.hits == overlap && cached.block_calls == payments - overlap, "cached call accounting");
            check(direct.hits == 0 && direct.block_calls == payments, "direct call accounting");
            if (!first) std::cout << ',';
            first = false;
            std::cout << "{\"scheme\":\"" << scheme.method_name << "\",\"round\":" << r
                      << ",\"overlap\":" << overlap << ",\"cache_first\":" << (cache_first ? "true" : "false")
                      << ",\"direct\":";
            timing_json(direct);
            std::cout << ",\"cached\":";
            timing_json(cached);
            std::cout << '}';
        }
    }
}

int main() {
    try {
        const int cpu = pin_thread();
        Digest salt{};
        check(RAND_bytes(salt.data(), salt.size()) == 1, "cache salt");
        std::cout << "{\"benchmark\":\"pq_mempool_block_signature_cache\",\"cpu\":" << cpu
                  << ",\"liboqs\":\"" << OQS_version() << "\",\"compiler\":\"" << __VERSION__
                  << "\",\"payments_per_phase\":" << payments << ",\"order_seed\":" << order_seed
                  << ",\"scope\":\"Native detached checks over synthetic 32-byte payment digests on one logical CPU. Each admission is verified. The experimental ordered set holds up to 32 positive entries and consumes block hits. Timings include insertion, lookup and hit removal. Remaining entries persist conceptually beyond the timed block. Bitcoin Core script validation, cache eviction at production occupancy and IBD are outside this measurement.\",\"rows\":[";
        bool first = true;
        for (const std::vector<std::string>& aliases : std::vector<std::vector<std::string>>{
                 {"falconpadded512"}, {"mldsa44"}, {"slhdsapuresha2128s", "slhdsasha2128s"}}) {
            auto scheme = open_scheme(aliases);
            panel(*scheme, salt, first);
        }
        std::cout << "],\"status\":\"PASS\"}\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
