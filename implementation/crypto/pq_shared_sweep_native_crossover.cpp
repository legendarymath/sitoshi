// Measure the PQ authorization component of a single-wallet sweep on Linux.
// The transcript and serialized authorization section are benchmark fixtures.
// All four methods receive the same input and output data. The per-input control
// discloses its Falcon key once, giving it the same key-sharing benefit.
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using Bytes = std::vector<uint8_t>;
using Digest = std::array<uint8_t, 32>;
using Handle = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
constexpr int arms = 4, intents = 3, rounds = 8;
const std::array<const char*, arms> labels = {"falcon_per_input", "falcon_shared", "mldsa_shared", "sqisign_shared"};

void require(bool ok, const std::string& message) {
    if (!ok) throw std::runtime_error(message);
}

void little(Bytes& out, uint64_t value, unsigned count) {
    for (unsigned i = 0; i < count; ++i) {
        out.push_back(static_cast<uint8_t>(value));
        value >>= 8;
    }
}

void compact(Bytes& out, uint64_t value) {
    if (value < 253) { little(out, value, 1); return; }
    unsigned width = value <= 65535 ? 2 : value <= UINT32_MAX ? 4 : 8;
    out.push_back(width == 2 ? 253 : width == 4 ? 254 : 255);
    little(out, value, width);
}

void item(Bytes& out, const Bytes& value) {
    compact(out, value.size());
    out.insert(out.end(), value.begin(), value.end());
}

Digest hash(const Bytes& data) {
    Digest d{};
    require(SHA256(data.data(), data.size(), d.data()) != nullptr, "SHA256 failed");
    return d;
}

Bytes domain(const std::string& s) { return Bytes(s.begin(), s.end()); }

struct Input { Digest txid; uint32_t vout; uint64_t amount; };
struct Sweep { std::vector<Input> inputs; Digest recipient; uint64_t amount; };

Sweep fixture(int n, int trial) {
    Sweep s{};
    Bytes seed = domain("Sitoshi/survey/sweep-fixture/v1");
    little(seed, n, 4);
    little(seed, trial, 4);
    s.recipient = hash(seed);
    for (int i = 0; i < n; ++i) {
        Bytes id = seed;
        little(id, i, 4);
        uint64_t amount = 10000u + i;
        s.inputs.push_back({hash(id), 0, amount});
        s.amount += amount;
    }
    s.amount -= 1000;
    return s;
}

Digest commitment(const Sweep& s) {
    Bytes data = domain("Sitoshi/survey/sweep-intent/v1");
    compact(data, s.inputs.size());
    for (const auto& in : s.inputs) {
        data.insert(data.end(), in.txid.begin(), in.txid.end());
        little(data, in.vout, 4);
        little(data, in.amount, 8);
    }
    data.insert(data.end(), s.recipient.begin(), s.recipient.end());
    little(data, s.amount, 8);
    return hash(data);
}

Digest authorization(const Digest& root, bool shared, uint32_t index = 0) {
    Bytes data = domain(shared ? "Sitoshi/survey/shared/v1" : "Sitoshi/survey/input/v1");
    data.insert(data.end(), root.begin(), root.end());
    if (!shared) little(data, index, 4);
    return hash(data);
}

std::string sqisign_method() {
    std::vector<std::tuple<size_t, size_t, std::string>> candidates;
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        std::string name = OQS_SIG_alg_identifier(i), upper = name;
        for (char& c : upper) c = static_cast<char>(std::toupper(static_cast<unsigned char>(c)));
        if (upper.find("SQISIGN") == std::string::npos || !OQS_SIG_alg_is_enabled(name.c_str())) continue;
        Handle h(OQS_SIG_new(name.c_str()), OQS_SIG_free);
        require(bool(h), "failed to open " + name);
        if (h->claimed_nist_level == 1) candidates.emplace_back(h->length_signature, h->length_public_key, name);
    }
    require(!candidates.empty(), "no enabled SQIsign method claiming NIST level 1 in this liboqs build");
    return std::get<2>(*std::min_element(candidates.begin(), candidates.end()));
}

struct Key {
    Handle h;
    Bytes pk, sk;
    explicit Key(const std::string& method) : h(OQS_SIG_new(method.c_str()), OQS_SIG_free) {
        require(bool(h), "missing liboqs method " + method);
        pk.resize(h->length_public_key);
        sk.resize(h->length_secret_key);
        require(OQS_SIG_keypair(h.get(), pk.data(), sk.data()) == OQS_SUCCESS, "key generation failed");
    }
    ~Key() { OQS_MEM_cleanse(sk.data(), sk.size()); }
    Bytes sign(const Digest& m) const {
        Bytes sig(h->length_signature);
        size_t size = 0;
        require(OQS_SIG_sign(h.get(), sig.data(), &size, m.data(), m.size(), sk.data()) == OQS_SUCCESS, "sign failed");
        require(size > 0 && size <= sig.size(), "invalid signature length");
        sig.resize(size);
        return sig;
    }
    bool accepts(const Digest& m, const Bytes& sig) const {
        return OQS_SIG_verify(h.get(), m.data(), m.size(), sig.data(), sig.size(), pk.data()) == OQS_SUCCESS;
    }
};

struct Check { Digest message; Bytes sig; };
struct Panel { std::vector<Check> checks; size_t serialized_bytes; };

Panel prepare(const Key& key, const Sweep& s, bool shared) {
    Digest root = commitment(s);
    size_t count = shared ? 1 : s.inputs.size();
    Bytes section;
    compact(section, count + 1);
    item(section, key.pk);
    Panel p{};
    for (size_t i = 0; i < count; ++i) {
        Digest m = authorization(root, shared, static_cast<uint32_t>(i));
        Bytes sig = key.sign(m);
        item(section, sig);
        p.checks.push_back({m, std::move(sig)});
    }
    p.serialized_bytes = section.size();
    auto reject_change = [&](const Sweep& changed) {
        Digest m = authorization(commitment(changed), shared, 0);
        require(!key.accepts(m, p.checks.front().sig), "accepted changed sweep");
    };
    Sweep changed = s;
    ++changed.inputs.back().amount;
    reject_change(changed);
    changed = s;
    changed.recipient[0] ^= 1;
    reject_change(changed);
    changed = s;
    --changed.amount;
    reject_change(changed);
    if (count > 1) require(!key.accepts(p.checks[1].message, p.checks[0].sig), "accepted wrong input index");
    require(!key.accepts(authorization(root, !shared, 0), p.checks[0].sig), "accepted wrong authorization domain");
    return p;
}

uint64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock failed");
    return uint64_t(t.tv_sec) * 1000000000ULL + t.tv_nsec;
}

int pin_core() {
    cpu_set_t allowed, one;
    CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "affinity query failed");
    for (int i = 0; i < CPU_SETSIZE; ++i) if (CPU_ISSET(i, &allowed)) {
        CPU_ZERO(&one);
        CPU_SET(i, &one);
        require(sched_setaffinity(0, sizeof(one), &one) == 0, "pin failed");
        return i;
    }
    throw std::runtime_error("empty CPU affinity");
}

uint64_t verify_three(const Key& key, const std::vector<Panel>& corpus) {
    uint64_t start = cpu_ns();
    size_t failed = 0;
    for (const auto& p : corpus) for (const auto& c : p.checks) failed += !key.accepts(c.message, c.sig);
    uint64_t elapsed = cpu_ns() - start;
    require(failed == 0 && elapsed > 0, "native verification or timing failed");
    return elapsed;
}

template<class T, size_t N> double median(std::array<T, N> sorted) {
    std::sort(sorted.begin(), sorted.end());
    return (double(sorted[(N-1)/2]) + double(sorted[N/2])) / 2;
}

int main() try {
    int cpu = pin_core();
    OQS_init();
    Key falcon("Falcon-padded-512"), ml("ML-DSA-44"), sq(sqisign_method());
    std::array<const Key*, arms> keys = {&falcon, &falcon, &ml, &sq};
    std::cout << std::setprecision(10);
    std::cout << "{\"liboqs\":" << std::quoted(OQS_version()) << ",\"cpu\":" << cpu
              << ",\"sqisign_method\":" << std::quoted(sq.h->method_name) << ",\"sqisign_implementation_version\":"
              << std::quoted(sq.h->alg_version) << ",\"sqisign_claimed_level\":" << int(sq.h->claimed_nist_level) << "}\n";
    int first_time = 0, first_bytes = 0;
    for (int n : {1, 16, 64, 256, 1024}) {
        std::array<std::vector<Panel>, arms> corpus;
        for (int trial = 0; trial < intents; ++trial) {
            Sweep s = fixture(n, trial);
            for (int a = 0; a < arms; ++a) corpus[a].push_back(prepare(*keys[a], s, a != 0));
        }
        for (int a = 0; a < arms; ++a) verify_three(*keys[a], corpus[a]);
        std::array<std::array<uint64_t, rounds>, arms> times{};
        for (int r = 0; r < rounds; ++r) for (int j = 0; j < arms; ++j) {
            int a = (r % arms + (r < arms ? j : arms - 1 - j)) % arms;
            times[a][r] = verify_three(*keys[a], corpus[a]);
        }
        for (int a = 0; a < arms; ++a) {
            std::array<double, rounds> ratios{};
            int wins = 0, byte_wins = 0;
            for (int r = 0; r < rounds; ++r) {
                ratios[r] = double(times[a][r]) / times[0][r];
                wins += times[a][r] < times[0][r];
            }
            std::cout << "{\"inputs\":" << n << ",\"arm\":" << std::quoted(labels[a]) << ",\"authorization_section_B\":[";
            for (int t = 0; t < intents; ++t) {
                std::cout << (t ? "," : "") << corpus[a][t].serialized_bytes;
                byte_wins += corpus[a][t].serialized_bytes < corpus[0][t].serialized_bytes;
            }
            std::cout << "],\"cpu_ns_for_three_sweeps\":[";
            for (int r = 0; r < rounds; ++r) std::cout << (r ? "," : "") << times[a][r];
            std::cout << "],\"median_cpu_us_per_sweep\":" << median(times[a]) / (1000.0 * intents)
                      << ",\"median_paired_ratio_to_per_input_falcon\":" << median(ratios)
                      << ",\"faster_rounds\":" << wins << "}\n";
            if (a == 3 && wins >= 7 && !first_time) first_time = n;
            if (a == 3 && byte_wins == intents && !first_bytes) first_bytes = n;
        }
    }
    auto result = [](int n) { return n ? std::to_string(n) : std::string("null"); };
    std::cout << "{\"status\":\"PASS\",\"first_tested_n_sqisign_faster_in_at_least_7_of_8\":" << result(first_time)
              << ",\"first_tested_n_sqisign_smaller_on_all_three\":" << result(first_bytes)
              << ",\"scope\":\"Warm native PQ verification of precomputed fixture digests. Bitcoin framing, Schnorr checks, transcript hashing, signer resources and consensus pricing are outside the timing.\"}\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "FAIL: " << e.what() << '\n';
    return 1;
}
