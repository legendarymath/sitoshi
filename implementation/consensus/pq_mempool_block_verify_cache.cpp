// Measure reuse of successful pure-signature checks between admission and block validation.
// Each trial starts with an empty process-local cache. There is no eviction in this fixture.
// Digest construction, script execution and transaction parsing are outside both timers.
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <sched.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <memory>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<uint8_t>;
using Digest = std::array<uint8_t, 32>;
using Provider = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
using Clock = std::chrono::steady_clock;
constexpr unsigned schemes = 3, per_scheme = 16, rounds = 8;

static void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

static int pin_cpu() {
    cpu_set_t allowed, chosen;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "cannot read CPU affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &allowed)) continue;
        CPU_ZERO(&chosen);
        CPU_SET(cpu, &chosen);
        require(sched_setaffinity(0, sizeof(chosen), &chosen) == 0, "cannot pin benchmark CPU");
        return cpu;
    }
    throw std::runtime_error("empty CPU affinity mask");
}

struct Check {
    uint8_t scheme;
    const OQS_SIG* provider;
    Digest message;
    Bytes public_key, signature;
};

static bool verify(const Check& c) {
    return OQS_SIG_verify(c.provider, c.message.data(), c.message.size(), c.signature.data(),
                          c.signature.size(), c.public_key.data()) == OQS_SUCCESS;
}

static Provider open_provider(unsigned scheme) {
    const std::array<std::vector<const char*>, schemes> names = {{
        {"ML-DSA-44"}, {"Falcon-padded-512"}, {"SLH_DSA_PURE_SHA2_128S", "SLH-DSA-SHA2-128s"}
    }};
    for (const char* name : names.at(scheme)) {
        Provider provider(OQS_SIG_new(name), OQS_SIG_free);
        if (provider) return provider;
    }
    throw std::runtime_error(std::string("missing provider for ") + names.at(scheme).front());
}

static void make_checks(unsigned scheme, const OQS_SIG* provider, std::vector<Check>& checks) {
    const size_t expected_pk[] = {1312, 897, 32};
    const size_t expected_sig[] = {2420, 666, 7856};
    require(provider->length_public_key == expected_pk[scheme], "unexpected public key width");
    for (unsigned key = 0; key < 2; ++key) {
        Bytes pk(provider->length_public_key), sk(provider->length_secret_key);
        require(OQS_SIG_keypair(provider, pk.data(), sk.data()) == OQS_SUCCESS, "keygen failed");
        for (unsigned i = 0; i < per_scheme / 2; ++i) {
            Check c{static_cast<uint8_t>(scheme), provider, {}, pk, Bytes(provider->length_signature)};
            c.message[0] = static_cast<uint8_t>(scheme);
            c.message[1] = static_cast<uint8_t>(key);
            c.message[2] = static_cast<uint8_t>(i);
            size_t written = 0;
            require(OQS_SIG_sign(provider, c.signature.data(), &written, c.message.data(),
                                 c.message.size(), sk.data()) == OQS_SUCCESS, "sign failed");
            require(written == expected_sig[scheme] && written <= c.signature.size(), "unexpected signature width");
            c.signature.resize(written);
            require(verify(c), "fixture did not verify");
            checks.push_back(std::move(c));
        }
        OQS_MEM_cleanse(sk.data(), sk.size());
    }
}

static void hash_field(SHA256_CTX& hash, const Bytes& data) {
    require(data.size() <= UINT32_MAX, "cache field too long");
    const uint32_t n = static_cast<uint32_t>(data.size());
    const uint8_t width[4] = {uint8_t(n), uint8_t(n >> 8), uint8_t(n >> 16), uint8_t(n >> 24)};
    SHA256_Update(&hash, width, sizeof(width));
    SHA256_Update(&hash, data.data(), data.size());
}

static Digest cache_key(const Check& c) {
    static constexpr char domain[] = "Sitoshi/bench/pure-empty-context/v1";
    SHA256_CTX hash;
    SHA256_Init(&hash);
    SHA256_Update(&hash, domain, sizeof(domain) - 1);
    SHA256_Update(&hash, &c.scheme, 1);
    SHA256_Update(&hash, c.message.data(), c.message.size());
    hash_field(hash, c.public_key);
    hash_field(hash, c.signature);
    Digest out;
    SHA256_Final(out.data(), &hash);
    return out;
}

struct Phase {
    unsigned calls = 0, hits = 0;
    int64_t ns = 0;
};
using Cache = std::set<Digest>;

static bool check_one(const Check& c, Cache* cache, Phase& phase) {
    Digest id;
    if (cache) {
        id = cache_key(c);
        if (cache->count(id)) {
            ++phase.hits;
            return true;
        }
    }
    ++phase.calls;
    if (!verify(c)) return false;
    if (cache) cache->insert(id);
    return true;
}

static void self_test(const Check& valid) {
    Cache cache;
    Phase phase;
    require(check_one(valid, &cache, phase) && check_one(valid, &cache, phase), "valid replay failed");
    Check changed = valid;
    changed.message.back() ^= 1;
    require(!check_one(changed, &cache, phase) && !check_one(changed, &cache, phase), "changed message accepted");
    require(cache.size() == 1 && phase.calls == 3 && phase.hits == 1, "positive cache accounting failed");
    changed = valid;
    changed.public_key.back() ^= 1;
    require(cache_key(changed) != cache_key(valid), "public key missing from cache identity");
    changed = valid;
    changed.signature.back() ^= 1;
    require(cache_key(changed) != cache_key(valid), "signature missing from cache identity");
    changed = valid;
    changed.scheme ^= 1;
    require(cache_key(changed) != cache_key(valid), "scheme missing from cache identity");
}

static Phase measure(const std::vector<Check>& checks, const std::vector<unsigned>& order, Cache* cache) {
    Phase result;
    const auto start = Clock::now();
    for (unsigned i : order) require(check_one(checks[i], cache, result), "valid input rejected during trial");
    result.ns = std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - start).count();
    return result;
}

static void trial(const std::vector<Check>& checks, const std::vector<unsigned>& admission,
                  const std::vector<unsigned>& block, unsigned round, bool cached) {
    Cache entries;
    Cache* cache = cached ? &entries : nullptr;
    const Phase a = measure(checks, admission, cache);
    const Phase b = measure(checks, block, cache);
    const size_t expected_hits = cached ? admission.size() : 0;
    require(a.calls == admission.size() && a.hits == 0, "admission accounting mismatch");
    require(b.hits == expected_hits && b.calls == block.size() - expected_hits, "block accounting mismatch");
    require(entries.size() == (cached ? block.size() : 0), "unexpected cache occupancy");
    require(b.ns > 0 && (admission.empty() || a.ns > 0), "invalid clock reading");
    std::cout << "{\"round\":" << round << ",\"prior_inputs\":" << admission.size()
              << ",\"mode\":\"" << (cached ? "cache" : "direct") << "\",\"admission_ns\":" << a.ns
              << ",\"block_ns\":" << b.ns << ",\"admission_calls\":" << a.calls
              << ",\"block_calls\":" << b.calls << ",\"block_hits\":" << b.hits << "}\n";
}

int main() {
    try {
        const int cpu = pin_cpu();
        std::vector<Provider> providers;
        std::vector<Check> checks;
        for (unsigned s = 0; s < schemes; ++s) {
            providers.push_back(open_provider(s));
            make_checks(s, providers.back().get(), checks);
            self_test(checks.back());
        }
        std::cout << "{\"cpu\":" << cpu << ",\"liboqs\":\"" << OQS_version() << "\",\"providers\":[";
        for (unsigned s = 0; s < schemes; ++s)
            std::cout << (s ? ",\"" : "\"") << providers[s]->method_name << "\"";
        std::cout << "]}\n";
        std::mt19937 rng(59003);
        for (unsigned round = 0; round < rounds; ++round) {
            std::vector<unsigned> block(checks.size());
            std::iota(block.begin(), block.end(), 0u);
            std::shuffle(block.begin(), block.end(), rng);
            for (unsigned prior : {0u, per_scheme / 2, per_scheme}) {
                std::vector<unsigned> admission;
                for (unsigned i : block)
                    if ((i % per_scheme + round) % per_scheme < prior) admission.push_back(i);
                std::shuffle(admission.begin(), admission.end(), rng);
                for (unsigned arm = 0; arm < 2; ++arm)
                    trial(checks, admission, block, round, (round + arm) % 2 == 1);
            }
        }
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
