// Measure Falcon-padded-512 references on valid, transaction-local fixtures.
// Build and run with the verify_cmd accompanying this file. JSON goes to stdout.
// Each lookup consumes a ready 32-byte handle. Enrollment, wire commitment
// validation, disclosure recovery and transaction parsing are outside the timer.
#include <oqs/oqs.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <sys/utsname.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int n = 512, q = 12289, norm_limit = 34034726;
constexpr int payments = 256, passes = 12, paths = 6;
using Bytes32 = std::array<uint8_t, 32>;
using Packed = std::array<uint8_t, 897>;
using Signature = std::array<uint8_t, 666>;
using Poly = std::array<uint16_t, n>;
using Md = std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)>;
using Algorithm = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
constexpr std::array<const char*, paths> names = {{"stock_direct", "stock_lookup", "stock_build_lookup", "eval_direct", "eval_lookup", "eval_build_lookup"}};

void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}
uint64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + t.tv_nsec;
}
int pin_thread() {
    cpu_set_t allowed;
    CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &allowed)) continue;
        cpu_set_t one;
        CPU_ZERO(&one);
        CPU_SET(i, &one);
        require(sched_setaffinity(0, sizeof(one), &one) == 0, "set affinity");
        return i;
    }
    throw std::runtime_error("empty affinity");
}
std::string cpu_model() {
    std::ifstream in("/proc/cpuinfo");
    std::string line;
    while (std::getline(in, line)) {
        if (line.compare(0, 10, "model name") != 0) continue;
        auto sep = line.find(':');
        if (sep != std::string::npos) return line.substr(line.find_first_not_of(" \t", sep + 1));
    }
    return "unreported";
}
int modpow(int a, int e) {
    int r = 1;
    while (e) {
        if (e & 1) r = r * a % q;
        a = a * a % q;
        e >>= 1;
    }
    return r;
}

// Store h at the odd powers of psi in ordinary modular representation.
// All forward and inverse transforms below use this same internal ordering.
struct Transform {
    Poly twist{}, untwist{}, forward{}, inverse{}, rev{};
    Transform() {
        constexpr int psi = 49;
        require(modpow(psi, n) == q - 1, "negacyclic root order");
        int inv_n = modpow(n, q - 2);
        for (int i = 0; i < n; ++i) {
            twist[i] = modpow(psi, i);
            untwist[i] = inv_n * modpow(psi, 2 * n - i) % q;
            rev[i] = (rev[i >> 1] >> 1) | ((i & 1) * (n >> 1));
        }
        for (int half = 1; half < n; half *= 2) {
            for (int j = 0; j < half; ++j) {
                int e = (n / half) * j;
                forward[half + j] = modpow(psi, e);
                inverse[half + j] = modpow(psi, 2 * n - e);
            }
        }
    }
    void cyclic(Poly& a, const Poly& roots) const {
        for (int i = 0; i < n; ++i) if (i < rev[i]) std::swap(a[i], a[rev[i]]);
        for (int half = 1; half < n; half *= 2) {
            for (int start = 0; start < n; start += 2 * half) {
                for (int j = 0; j < half; ++j) {
                    int i = start + j;
                    int u = a[i], v = a[i + half] * roots[half + j] % q;
                    int sum = u + v, diff = u - v;
                    a[i] = sum >= q ? sum - q : sum;
                    a[i + half] = diff < 0 ? diff + q : diff;
                }
            }
        }
    }
    void evaluate(Poly& a) const {
        for (int i = 0; i < n; ++i) a[i] = a[i] * twist[i] % q;
        cyclic(a, forward);
    }
    Poly public_key(const Packed& pk) const {
        require(pk[0] == 9, "Falcon public key header");
        Poly h{};
        uint32_t bits = 0;
        unsigned available = 0;
        size_t offset = 1;
        for (auto& coefficient : h) {
            while (available < 14) {
                require(offset < pk.size(), "short public key");
                bits = (bits << 8) | pk[offset++];
                available += 8;
            }
            available -= 14;
            coefficient = (bits >> available) & 16383;
            require(coefficient < q, "noncanonical public key");
        }
        require(offset == pk.size() && available == 0, "public key framing");
        evaluate(h);
        return h;
    }
};

bool unpack_signature(const Signature& sig, Poly& s, uint64_t& norm) {
    if (sig[0] != 0x39) return false;
    size_t pos = 41 * 8;
    const size_t end = sig.size() * 8;
    auto next_bit = [&]() {
        auto k = pos++;
        return (sig[k >> 3] >> (7 - (k & 7))) & 1;
    };
    for (auto& coefficient : s) {
        if (end - pos < 8) return false;
        unsigned lead = sig[pos >> 3];
        unsigned shift = pos & 7;
        if (shift) lead = (((lead << 8) | sig[(pos >> 3) + 1]) >> (8 - shift)) & 255;
        pos += 8;
        int mag = lead & 127;
        for (;;) {
            if (pos == end) return false;
            if (next_bit()) break;
            mag += 128;
            if (mag > 2047) return false;
        }
        if ((lead & 128) && mag == 0) return false;
        norm += unsigned(mag * mag);
        coefficient = (lead & 128) ? q - mag : mag;
    }
    while ((pos & 7) && pos < end) if (next_bit()) return false;
    return std::all_of(sig.begin() + pos / 8, sig.end(), [](uint8_t x) { return x == 0; });
}

size_t challenge_prefix(const Signature& sig, const Bytes32& msg, uint8_t* buf, size_t len, Poly& c) {
    Md ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
    require(ctx && EVP_DigestInit_ex(ctx.get(), EVP_shake256(), nullptr) == 1 &&
            EVP_DigestUpdate(ctx.get(), sig.data() + 1, 40) == 1 &&
            EVP_DigestUpdate(ctx.get(), msg.data(), msg.size()) == 1 &&
            EVP_DigestFinalXOF(ctx.get(), buf, len) == 1, "SHAKE256");
    size_t count = 0;
    for (size_t i = 0; i + 1 < len && count < c.size(); i += 2) {
        int v = (int(buf[i]) << 8) | buf[i + 1];
        if (v < 5 * q) c[count++] = v % q;
    }
    return count;
}
bool eval_verify(const Transform& transform, const Poly& h, const Bytes32& msg, const Signature& sig) {
    Poly s{}, c{};
    uint64_t norm = 0;
    if (!unpack_signature(sig, s, norm)) return false;
    std::array<uint8_t, 1360> prefix;
    if (challenge_prefix(sig, msg, prefix.data(), prefix.size(), c) != n) {
        // Stop if this fixture needs a different expansion profile. Do not time
        // a partial challenge or silently classify a signature as invalid.
        throw std::runtime_error("fixture exhausted the measured SHAKE prefix");
    }
    transform.evaluate(s);
    for (int i = 0; i < n; ++i) s[i] = s[i] * h[i] % q;
    transform.cyclic(s, transform.inverse);
    for (int i = 0; i < n; ++i) {
        int d = int(c[i]) - s[i] * transform.untwist[i] % q;
        if (d > q / 2) d -= q;
        if (d < -(q / 2)) d += q;
        norm += unsigned(d * d);
    }
    return norm <= norm_limit;
}
bool stock_verify(const OQS_SIG* alg, const Packed& pk, const Bytes32& msg, const Signature& sig) {
    return OQS_SIG_verify(alg, msg.data(), msg.size(), sig.data(), sig.size(), pk.data()) == OQS_SUCCESS;
}

struct Key { Bytes32 handle{}; Packed pk{}; Poly evaluations{}; };
struct Payment { size_t key_index{}; Bytes32 handle{}, msg{}; Signature sig{}; };
using PackedTable = std::map<Bytes32, Packed>;
using EvalTable = std::map<Bytes32, Poly>;
struct Fixture {
    std::vector<Key> keys;
    std::vector<Payment> spends;
    std::vector<int> order;
    PackedTable packed;
    EvalTable evaluations;
    std::string digest;
};
Fixture make_fixture(const OQS_SIG* alg, const Transform& transform, int count) {
    Fixture f;
    f.keys.resize(count);
    f.spends.resize(payments);
    f.order.resize(payments);
    Md receipt(EVP_MD_CTX_new(), EVP_MD_CTX_free);
    require(receipt && EVP_DigestInit_ex(receipt.get(), EVP_sha256(), nullptr) == 1, "receipt init");
    auto record = [&](const auto& value) {
        require(EVP_DigestUpdate(receipt.get(), value.data(), value.size()) == 1, "receipt update");
    };
    std::vector<uint8_t> secret(alg->length_secret_key);
    for (int k = 0; k < count; ++k) {
        auto& key = f.keys[k];
        require(OQS_SIG_keypair(alg, key.pk.data(), secret.data()) == OQS_SUCCESS, "key generation");
        // Opaque fixture handle. This is not the proposed FE-1 wire commitment.
        require(SHA256(key.pk.data(), key.pk.size(), key.handle.data()) != nullptr, "handle hash");
        key.evaluations = transform.public_key(key.pk);
        require(f.packed.emplace(key.handle, key.pk).second, "duplicate fixture key");
        require(f.evaluations.emplace(key.handle, key.evaluations).second, "duplicate fixture handle");
        record(key.pk);
        for (int i = k; i < payments; i += count) {
            auto& p = f.spends[i];
            p.key_index = k;
            p.handle = key.handle;
            auto label = std::string("sitoshi-fe1-reference/") + std::to_string(count) + "/" + std::to_string(i);
            require(SHA256(reinterpret_cast<const uint8_t*>(label.data()), label.size(), p.msg.data()) != nullptr, "payment hash");
            size_t len = 0;
            require(OQS_SIG_sign(alg, p.sig.data(), &len, p.msg.data(), p.msg.size(), secret.data()) == OQS_SUCCESS && len == p.sig.size(), "padded signature");
            require(stock_verify(alg, key.pk, p.msg, p.sig) && eval_verify(transform, key.evaluations, p.msg, p.sig), "valid payment disagreement");
            auto changed = p.msg;
            changed[0] ^= 1;
            require(!stock_verify(alg, key.pk, changed, p.sig) && !eval_verify(transform, key.evaluations, changed, p.sig), "changed payment accepted");
            record(p.msg);
            record(p.sig);
        }
        OQS_MEM_cleanse(secret.data(), secret.size());
    }
    const auto& first = f.keys.front();
    Poly replacement = first.evaluations;
    replacement[0] ^= 1;
    EvalTable next_transaction;
    require(next_transaction.find(first.handle) == next_transaction.end(), "table survived transaction boundary");
    require(!f.evaluations.emplace(first.handle, replacement).second && f.evaluations.at(first.handle) == first.evaluations, "duplicate replaced first disclosure");
    Bytes32 absent = first.handle;
    absent[0] ^= 1;
    require(f.evaluations.count(absent) == 0, "missing-handle control");
    std::iota(f.order.begin(), f.order.end(), 0);
    std::mt19937 rng(1107 + count);
    std::shuffle(f.order.begin(), f.order.end(), rng);
    Bytes32 hash{};
    unsigned int hash_len = 0;
    require(EVP_DigestFinal_ex(receipt.get(), hash.data(), &hash_len) == 1 && hash_len == hash.size(), "receipt final");
    std::ostringstream hex;
    for (auto b : hash) hex << std::setfill('0') << std::setw(2) << std::hex << unsigned(b);
    f.digest = hex.str();
    return f;
}

// 'build_lookup' includes copying already-prepared keys into a new ordered
// table, duplicate checks, all lookup/verifications and table destruction.
void run_path(int path, const Fixture& f, const Transform& t, const OQS_SIG* alg) {
    PackedTable local_packed;
    EvalTable local_eval;
    if (path == 2) for (const auto& k : f.keys) require(local_packed.emplace(k.handle, k.pk).second, "packed insert");
    if (path == 5) for (const auto& k : f.keys) require(local_eval.emplace(k.handle, k.evaluations).second, "eval insert");
    const auto& packed = path == 2 ? local_packed : f.packed;
    const auto& evals = path == 5 ? local_eval : f.evaluations;
    int accepted = 0;
    for (int i : f.order) {
        const auto& p = f.spends[i];
        if (path < 3) {
            const auto& key = path == 0 ? f.keys[p.key_index].pk : packed.at(p.handle);
            accepted += stock_verify(alg, key, p.msg, p.sig);
        } else {
            const auto& h = path == 3 ? f.keys[p.key_index].evaluations : evals.at(p.handle);
            accepted += eval_verify(t, h, p.msg, p.sig);
        }
    }
    require(accepted == payments, "timed verification disagreement");
}
double median(std::array<double, passes> x) {
    std::sort(x.begin(), x.end());
    return (x[passes / 2 - 1] + x[passes / 2]) / 2;
}
void measure(const OQS_SIG* alg, const Transform& transform, int count) {
    auto f = make_fixture(alg, transform, count);
    std::array<std::array<uint64_t, passes>, paths> elapsed{};
    for (int p = 0; p < paths; ++p) run_path(p, f, transform, alg);
    for (int r = 0; r < passes; ++r) {
        for (int j = 0; j < paths; ++j) {
            int path = (r % paths + (r < paths ? j : paths - 1 - j)) % paths;
            auto start = cpu_ns();
            run_path(path, f, transform, alg);
            elapsed[path][r] = cpu_ns() - start;
            require(elapsed[path][r] > 0, "zero timing sample");
        }
    }
    std::cout << "{\"distinct_keys\":" << count << ",\"payments\":" << payments << ",\"valid_controls\":" << payments << ",\"changed_message_controls\":" << payments << ",\"duplicate_preserved_first\":true,\"fresh_table_empty\":true,\"fixture_sha256\":" << std::quoted(f.digest) << ",\"paths\":{";
    for (int path = 0; path < paths; ++path) {
        if (path) std::cout << ',';
        std::cout << std::quoted(names[path]) << ":{\"thread_cpu_ns\":[";
        std::array<double, passes> ratios{}, us{};
        for (int r = 0; r < passes; ++r) {
            if (r) std::cout << ',';
            std::cout << elapsed[path][r];
            ratios[r] = double(elapsed[path][r]) / elapsed[0][r];
            us[r] = double(elapsed[path][r]) / (1000.0 * payments);
        }
        std::cout << "],\"median_us_per_payment\":" << median(us) << ",\"paired_median_vs_stock_direct\":" << median(ratios) << ",\"paired_max_vs_stock_direct\":" << *std::max_element(ratios.begin(), ratios.end()) << '}';
    }
    std::cout << "}}";
}
} // namespace

int main() {
    try {
        const int cpu = pin_thread();
        Algorithm alg(OQS_SIG_new("Falcon-padded-512"), OQS_SIG_free);
        require(alg && alg->length_public_key == Packed{}.size() && alg->length_signature == Signature{}.size(), "Falcon-padded-512 parameters unavailable");
        utsname host{};
        require(uname(&host) == 0, "uname");
        Transform transform;
        std::cout << std::setprecision(10) << "{\"schema_version\":1,\"algorithm\":\"Falcon-padded-512\",\"pinned_cpu\":" << cpu << ",\"cpu_model\":" << std::quoted(cpu_model()) << ",\"architecture\":" << std::quoted(host.machine) << ",\"compiler\":" << std::quoted(__VERSION__) << ",\"build_flags\":\"-std=c++17 -O3\",\"liboqs\":" << std::quoted(OQS_version()) << ",\"openssl\":" << std::quoted(OpenSSL_version(OPENSSL_VERSION)) << ",\"paired_passes\":" << passes << ",\"scope\":\"Warm valid references in a dedicated ordered table. Opaque fixture handles and precomputed evaluations. Build paths include insertion and destruction. Disclosure recovery, commitment validation, wire parsing and block-level bounds are unmeasured.\",\"fixtures\":[";
        bool first = true;
        for (int count : {1, 32, 256}) {
            if (!first) std::cout << ',';
            first = false;
            measure(alg.get(), transform, count);
        }
        std::cout << "],\"status\":\"PASS\"}\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "FE-1 benchmark failed: " << e.what() << '\n';
        return 1;
    }
}
