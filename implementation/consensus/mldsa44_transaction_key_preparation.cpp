// Transaction-local public-key preparation for FIPS 204 ML-DSA-44.
// Research benchmark. Input widths and reference indices come from a fixed fixture.
// The two scalar paths call the same signature verification routine.
#include <oqs/oqs.h>
#include <openssl/evp.h>
#include <openssl/crypto.h>
#include <sched.h>
#include <sys/utsname.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Byte = unsigned char;
template<size_t N> using Bytes = std::array<Byte, N>;
using Poly = std::array<int32_t, 256>;
using PublicKey = Bytes<1312>;
using Signature = Bytes<2420>;
using Message = Bytes<32>;
constexpr int Q = 8380417;
constexpr int GAMMA1 = 1 << 17;
constexpr int GAMMA2 = (Q - 1) / 88;
constexpr size_t NINPUTS = 64;
struct Prepared {
    std::array<std::array<Poly, 4>, 4> matrix;
    std::array<Poly, 4> scaled_t1_ntt;
    Bytes<64> tr;
};
struct Key { PublicKey pk; std::vector<Byte> sk; };
struct Input { size_t key; Message msg; Signature sig; };

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}
void xof(const EVP_MD* md, const Byte* src, size_t n, Byte* dst, size_t count) {
    std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)> ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
    require(ctx && EVP_DigestInit_ex(ctx.get(), md, nullptr) == 1 &&
            EVP_DigestUpdate(ctx.get(), src, n) == 1 &&
            EVP_DigestFinalXOF(ctx.get(), dst, count) == 1, "SHAKE failed");
}
int mul(int a, int b) { return static_cast<int>(static_cast<int64_t>(a) * b % Q); }
int add(int a, int b) { int s = a + b; return s >= Q ? s - Q : s; }
int sub(int a, int b) { int s = a - b; return s < 0 ? s + Q : s; }
int power(int a, int n) {
    int r = 1;
    while (n) { if (n & 1) r = mul(r, a); a = mul(a, a); n >>= 1; }
    return r;
}
const auto roots = [] {
    std::array<int, 256> z{};
    for (int i = 1; i < 256; ++i) {
        int rev = 0;
        for (int b = 0; b < 8; ++b) rev = 2 * rev + ((i >> b) & 1);
        z[i] = power(1753, rev);
    }
    return z;
}();
const int inv256 = power(256, Q - 2);
void ntt(Poly& p) {
    int k = 0;
    for (int len = 128; len; len /= 2) {
        for (int start = 0; start < 256; start += 2 * len) {
            const int z = roots[++k];
            for (int j = start; j < start + len; ++j) {
                const int a = p[j], t = mul(z, p[j + len]);
                p[j] = add(a, t); p[j + len] = sub(a, t);
            }
        }
    }
}
void invntt(Poly& p) {
    int k = 256;
    for (int len = 1; len <= 128; len *= 2) {
        for (int start = 0; start < 256; start += 2 * len) {
            const int z = Q - roots[--k];
            for (int j = start; j < start + len; ++j) {
                const int a = p[j], b = p[j + len];
                p[j] = add(a, b); p[j + len] = mul(z, sub(a, b));
            }
        }
    }
    for (auto& a : p) a = mul(a, inv256);
}
void unpack(const Byte* src, unsigned width, Poly& p) {
    uint32_t acc = 0;
    unsigned bits = 0;
    for (auto& a : p) {
        while (bits < width) { acc |= uint32_t(*src++) << bits; bits += 8; }
        a = static_cast<int>(acc & ((1u << width) - 1));
        acc >>= width; bits -= width;
    }
}
void matrix_entry(const Bytes<34>& seed, Poly& out) {
    // Five SHAKE128 rate blocks are the initial allocation. Rejection sampling
    // extends the same XOF prefix when more bytes are required.
    for (size_t bytes = 5 * 168; ; bytes *= 2) {
        std::vector<Byte> stream(bytes);
        xof(EVP_shake128(), seed.data(), seed.size(), stream.data(), bytes);
        size_t used = 0;
        for (size_t i = 0; i + 2 < bytes; i += 3) {
            const int a = stream[i] | (int(stream[i + 1]) << 8) | ((stream[i + 2] & 127) << 16);
            if (a < Q) { out[used++] = a; if (used == out.size()) return; }
        }
    }
}
void prepare(const PublicKey& pk, Prepared& key) {
    xof(EVP_shake256(), pk.data(), pk.size(), key.tr.data(), key.tr.size());
    Bytes<34> seed{};
    std::copy_n(pk.begin(), 32, seed.begin());
    for (int r = 0; r < 4; ++r) {
        for (int c = 0; c < 4; ++c) {
            seed[32] = static_cast<Byte>(c); seed[33] = static_cast<Byte>(r);
            matrix_entry(seed, key.matrix[r][c]);
        }
        Poly& t = key.scaled_t1_ntt[r];
        unpack(pk.data() + 32 + 320 * r, 10, t);
        for (auto& a : t) a <<= 13;
        ntt(t);
    }
}
Poly challenge(const Byte* seed) {
    for (size_t bytes = 136; ; bytes *= 2) {
        std::vector<Byte> stream(bytes);
        xof(EVP_shake256(), seed, 32, stream.data(), bytes);
        uint64_t signs = 0;
        for (int i = 0; i < 8; ++i) signs |= uint64_t(stream[i]) << (8 * i);
        size_t at = 8;
        Poly c{};
        for (int i = 256 - 39; i < 256; ++i) {
            while (at < bytes && stream[at] > i) ++at;
            if (at == bytes) break;
            const unsigned j = stream[at++];
            c[i] = c[j]; c[j] = (signs & 1) ? Q - 1 : 1;
            signs >>= 1;
            if (i == 255) return c;
        }
    }
}
int use_hint(int a, bool hint) {
    const int hi = ((a + GAMMA2 - 1) / (2 * GAMMA2)) % 44;
    if (!hint) return hi;
    int lo = a - hi * (2 * GAMMA2);
    if (lo > (Q - 1) / 2) lo -= Q;
    return (hi + (lo > 0 ? 1 : 43)) % 44;
}
bool verify_prepared(const Prepared& key, const Message& msg, const Signature& sig) {
    const Byte* h = sig.data() + 32 + 4 * 576;
    std::array<Bytes<256>, 4> hints{};
    size_t at = 0;
    for (int r = 0; r < 4; ++r) {
        const size_t end = h[80 + r];
        if (end < at || end > 80) return false;
        int last = -1;
        while (at < end) {
            const int index = h[at++];
            if (index <= last) return false;
            hints[r][index] = 1; last = index;
        }
    }
    while (at < 80) if (h[at++] != 0) return false;
    std::array<Poly, 4> z;
    for (int c = 0; c < 4; ++c) {
        unpack(sig.data() + 32 + c * 576, 18, z[c]);
        for (auto& a : z[c]) {
            a = GAMMA1 - a;
            if (std::abs(a) >= GAMMA1 - 78) return false;
            if (a < 0) a += Q;
        }
        ntt(z[c]);
    }
    Poly cp = challenge(sig.data());
    ntt(cp);
    Bytes<98> domain{};
    std::copy(key.tr.begin(), key.tr.end(), domain.begin());
    // Pure ML-DSA, empty context: tr || 0x00 || 0x00 || message.
    std::copy(msg.begin(), msg.end(), domain.begin() + 66);
    Bytes<64 + 4 * 192> hash_input{};
    xof(EVP_shake256(), domain.data(), domain.size(), hash_input.data(), 64);
    for (int r = 0; r < 4; ++r) {
        Poly w;
        for (int j = 0; j < 256; ++j) {
            int64_t sum = 0;
            for (int c = 0; c < 4; ++c) sum += int64_t(key.matrix[r][c][j]) * z[c][j];
            w[j] = sub(static_cast<int>(sum % Q), mul(cp[j], key.scaled_t1_ntt[r][j]));
        }
        invntt(w);
        Byte* packed = hash_input.data() + 64 + r * 192;
        for (int j = 0; j < 256; j += 4) {
            uint32_t word = 0;
            for (int b = 0; b < 4; ++b) word |= uint32_t(use_hint(w[j + b], hints[r][j + b])) << (6 * b);
            *packed++ = static_cast<Byte>(word); *packed++ = static_cast<Byte>(word >> 8);
            *packed++ = static_cast<Byte>(word >> 16);
        }
    }
    Bytes<32> check;
    xof(EVP_shake256(), hash_input.data(), hash_input.size(), check.data(), check.size());
    return std::equal(check.begin(), check.end(), sig.begin());
}

bool stock(const OQS_SIG* alg, const PublicKey& pk, const Message& msg, const Signature& sig) {
    return OQS_SIG_verify(alg, msg.data(), msg.size(), sig.data(), sig.size(), pk.data()) == OQS_SUCCESS;
}
int pin_cpu() {
    cpu_set_t mask;
    require(sched_getaffinity(0, sizeof(mask), &mask) == 0, "get affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) if (CPU_ISSET(cpu, &mask)) {
        CPU_ZERO(&mask); CPU_SET(cpu, &mask);
        require(sched_setaffinity(0, sizeof(mask), &mask) == 0, "pin CPU");
        return cpu;
    }
    throw std::runtime_error("no allowed CPU");
}
int64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return int64_t(t.tv_sec) * 1000000000 + t.tv_nsec;
}
std::vector<Input> sign_inputs(const OQS_SIG* alg, const std::vector<Key>& keys, size_t distinct) {
    std::vector<Input> inputs(NINPUTS);
    for (size_t i = 0; i < inputs.size(); ++i) {
        auto& in = inputs[i];
        in.key = i % distinct;
        const std::string label = "Sitoshi/MLDSA44/transaction-key-preparation/" + std::to_string(i);
        xof(EVP_shake256(), reinterpret_cast<const Byte*>(label.data()), label.size(), in.msg.data(), in.msg.size());
        size_t n = 0;
        require(OQS_SIG_sign(alg, in.sig.data(), &n, in.msg.data(), in.msg.size(), keys[in.key].sk.data()) == OQS_SUCCESS && n == in.sig.size(), "sign");
    }
    return inputs;
}
void controls(const OQS_SIG* alg, const std::vector<Key>& keys, const std::vector<Input>& inputs) {
    for (const auto& in : inputs) {
        Prepared p;
        const auto& pk = keys[in.key].pk;
        prepare(pk, p);
        require(stock(alg, pk, in.msg, in.sig) && verify_prepared(p, in.msg, in.sig), "positive differential");
        auto msg = in.msg; msg[0] ^= 1;
        require(!stock(alg, pk, msg, in.sig) && !verify_prepared(p, msg, in.sig), "changed message");
        auto sig = in.sig; sig.back() = 81;
        require(!stock(alg, pk, in.msg, sig) && !verify_prepared(p, in.msg, sig), "hint count");
        sig = in.sig; sig[0] ^= 1;
        require(!stock(alg, pk, in.msg, sig) && !verify_prepared(p, in.msg, sig), "changed challenge");
        const auto& other = keys[(in.key + 1) % keys.size()].pk;
        prepare(other, p);
        require(!stock(alg, other, in.msg, in.sig) && !verify_prepared(p, in.msg, in.sig), "wrong key");
    }
}
enum Path { STOCK, EXPAND_EACH, EXPAND_ONCE };
void transaction(Path path, const OQS_SIG* alg, const std::vector<Key>& keys,
                 const std::vector<Input>& inputs, size_t distinct) {
    // Fixture references are dense authenticated indices in first-disclosure order.
    // Reserve and release storage within this call so timing includes both.
    std::vector<Prepared> cache;
    if (path == EXPAND_ONCE) cache.reserve(distinct);
    Prepared scratch;
    for (const auto& in : inputs) {
        const auto& pk = keys[in.key].pk;
        bool valid;
        if (path == STOCK) valid = stock(alg, pk, in.msg, in.sig);
        else if (path == EXPAND_EACH) {
            prepare(pk, scratch); valid = verify_prepared(scratch, in.msg, in.sig);
        } else {
            if (in.key == cache.size()) { cache.emplace_back(); prepare(pk, cache.back()); }
            valid = verify_prepared(cache.at(in.key), in.msg, in.sig);
        }
        require(valid, "timed verification");
    }
    if (path == EXPAND_ONCE) require(cache.size() == distinct, "prepared key count");
}
std::string corpus_id(const std::vector<Key>& keys, const std::vector<Input>& inputs) {
    std::vector<Byte> data;
    for (const auto& in : inputs) {
        const auto& pk = keys[in.key].pk;
        data.insert(data.end(), pk.begin(), pk.end()); data.insert(data.end(), in.msg.begin(), in.msg.end());
        data.insert(data.end(), in.sig.begin(), in.sig.end());
    }
    Bytes<32> digest;
    xof(EVP_shake256(), data.data(), data.size(), digest.data(), digest.size());
    std::ostringstream hex;
    for (Byte b : digest) hex << std::hex << std::setw(2) << std::setfill('0') << unsigned(b);
    return hex.str();
}
void cell(std::ostream& out, const OQS_SIG* alg, const std::vector<Key>& keys, size_t distinct) {
    const auto inputs = sign_inputs(alg, keys, distinct);
    controls(alg, keys, inputs);
    for (Path path : {STOCK, EXPAND_EACH, EXPAND_ONCE}) transaction(path, alg, keys, inputs, distinct);
    out << "{\"distinct_keys\":" << distinct << ",\"signatures\":" << inputs.size()
        << ",\"prepared_object_bytes_live\":" << distinct * sizeof(Prepared)
        << ",\"corpus_shake256_32\":\"" << corpus_id(keys, inputs) << "\",\"rounds\":[";
    std::array<int, 3> order{{0, 1, 2}};
    std::vector<double> once_each, once_stock;
    do {
        std::array<int64_t, 3> times{};
        for (int id : order) {
            const auto start = cpu_ns();
            transaction(static_cast<Path>(id), alg, keys, inputs, distinct);
            times[id] = cpu_ns() - start;
            require(times[id] > 0, "zero CPU duration");
        }
        if (!once_each.empty()) out << ',';
        out << "{\"order\":[" << order[0] << ',' << order[1] << ',' << order[2]
            << "],\"cpu_ns_by_path\":[" << times[0] << ',' << times[1] << ',' << times[2] << "]}";
        once_each.push_back(double(times[2]) / times[1]);
        once_stock.push_back(double(times[2]) / times[0]);
    } while (std::next_permutation(order.begin(), order.end()));
    const auto median = [](std::vector<double> values) {
        require(values.size() == 6, "timing orders"); std::sort(values.begin(), values.end());
        return (values[2] + values[3]) / 2;
    };
    out << "],\"median_paired_once_over_each\":" << median(once_each)
        << ",\"median_paired_once_over_stock\":" << median(once_stock) << '}';
}
} // namespace

int main() {
    try {
        const int cpu = pin_cpu();
        utsname host{}; require(uname(&host) == 0, "uname");
        std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg(OQS_SIG_new("ML-DSA-44"), OQS_SIG_free);
        require(alg && alg->length_public_key == PublicKey{}.size() && alg->length_signature == Signature{}.size(), "ML-DSA-44 sizes");
        Poly test;
        for (int i = 0; i < 256; ++i) test[i] = (i * i + 1) % Q;
        Poly roundtrip = test; ntt(roundtrip); invntt(roundtrip);
        require(roundtrip == test, "NTT inverse");
        std::vector<Key> keys(NINPUTS);
        for (auto& k : keys) {
            k.sk.resize(alg->length_secret_key);
            require(OQS_SIG_keypair(alg.get(), k.pk.data(), k.sk.data()) == OQS_SUCCESS, "keypair");
        }
        std::ostringstream out;
        out << std::setprecision(10) << "{\"status\":\"passed\",\"liboqs\":" << std::quoted(OQS_version())
            << ",\"openssl\":" << std::quoted(OpenSSL_version(OPENSSL_VERSION)) << ",\"compiler\":" << std::quoted(__VERSION__)
            << ",\"arch\":" << std::quoted(host.machine) << ",\"kernel\":" << std::quoted(host.release)
            << ",\"cpu\":" << cpu << ",\"prepared_object_bytes\":" << sizeof(Prepared)
            << ",\"clock\":\"CLOCK_THREAD_CPUTIME_ID\",\"paths\":[\"stock_liboqs\",\"scalar_expand_each\",\"scalar_expand_once\"],\"cells\":[";
        for (size_t n : {1u, 8u, 64u}) { if (n > 1) out << ','; cell(out, alg.get(), keys, n); }
        out << "],\"scope\":\"Warm process, empty transaction-local cache at entry. Round-robin synthetic inputs use resolved key indices. Each stock call receives the full public key. Scalar paths share arithmetic and SHAKE implementation. Object bytes count live cached public-key objects only. Parsing a Bitcoin transaction, matching commitments, peak RAM and block validation are outside this fixture.\"}";
        std::cout << out.str() << '\n';
    } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
    return 0;
}
