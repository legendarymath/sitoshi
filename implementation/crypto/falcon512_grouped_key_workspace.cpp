// Verify independent, already-resolved Falcon-padded-512 checks by enrolled key.
// The input table is immutable during a batch. Each output bit belongs to the
// original input. This experiment does not move or defer script execution.
#include <oqs/oqs.h>
#include <openssl/evp.h>
#include <openssl/sha.h>
#include <sched.h>
#include <sys/utsname.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = uint8_t;
using Bytes = std::vector<Byte>;
constexpr int n = 512, q = 12289, width = 64;
using Poly = std::array<uint16_t, n>;
using Digest = std::array<Byte, 32>;
using Samples = std::array<std::array<uint64_t, 6>, 3>;
constexpr uint64_t all_valid = UINT64_MAX;

static void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

static int mod(int x) {
    int r = x % q;
    return r < 0 ? r + q : r;
}

static int power(int a, int e) {
    int value = 1;
    for (; e; e >>= 1) {
        if (e & 1) value = value * a % q;
        a = a * a % q;
    }
    return value;
}

struct Ring {
    Poly twist{}, untwist{};
    std::array<int, 9> forward{}, backward{};
    Ring() {
        int psi = 0;
        for (int a = 2; a < q && !psi; ++a) {
            int r = power(a, (q - 1) / (2 * n));
            if (power(r, n) == q - 1) psi = r;
        }
        require(psi != 0, "negacyclic root");
        int inv = power(psi, q - 2);
        twist[0] = 1;
        untwist[0] = power(n, q - 2);
        for (int i = 1; i < n; ++i) {
            twist[i] = twist[i - 1] * psi % q;
            untwist[i] = untwist[i - 1] * inv % q;
        }
        for (int stage = 0, len = 2; len <= n; ++stage, len *= 2) {
            forward[stage] = power(psi, 2 * n / len);
            backward[stage] = power(inv, 2 * n / len);
        }
    }
    void transform(Poly& v, bool inverse) const {
        if (!inverse) for (int i = 0; i < n; ++i) v[i] = v[i] * twist[i] % q;
        for (int i = 1, j = 0; i < n; ++i) {
            int bit = n >> 1;
            while (j & bit) { j ^= bit; bit >>= 1; }
            j ^= bit;
            if (i < j) std::swap(v[i], v[j]);
        }
        for (int stage = 0, len = 2; len <= n; ++stage, len *= 2) {
            int root = inverse ? backward[stage] : forward[stage];
            for (int start = 0; start < n; start += len) {
                int w = 1;
                for (int j = 0; j < len / 2; ++j) {
                    int a = v[start + j], b = v[start + j + len / 2] * w % q;
                    v[start + j] = mod(a + b);
                    v[start + j + len / 2] = mod(a - b);
                    w = w * root % q;
                }
            }
        }
        if (inverse) for (int i = 0; i < n; ++i) v[i] = v[i] * untwist[i] % q;
    }
};

struct Bits {
    const Byte* data;
    size_t pos, end;
    bool take(unsigned count, unsigned& value) {
        if (count > end - pos) return false;
        value = 0;
        for (unsigned i = 0; i < count; ++i, ++pos)
            value = 2 * value + ((data[pos / 8] >> (7 - pos % 8)) & 1);
        return true;
    }
};

static void prepare(const Ring& ring, const Bytes& pk, Poly& out) {
    require(pk.size() == 897 && pk[0] == 9, "fixture public key header");
    Bits bits{pk.data(), 8, pk.size() * 8};
    for (auto& coeff : out) {
        unsigned t;
        require(bits.take(14, t) && t < q, "fixture public key coefficient");
        coeff = t;
    }
    require(bits.pos == bits.end, "public key length");
    ring.transform(out, false);
}

struct Input { Byte key; Digest message; Bytes signature; };
struct Batch { std::vector<Bytes> keys; std::array<Input, width> inputs; };

static Poly hash_point(const Input& input) {
    // Recompute a longer SHAKE prefix if the first allocation supplies too few
    // accepted words. The prefix length does not change the sampled polynomial.
    for (size_t bytes = 1280; ; bytes *= 2) {
        std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)> ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
        Bytes out(bytes);
        require(ctx && EVP_DigestInit_ex(ctx.get(), EVP_shake256(), nullptr) == 1 &&
            EVP_DigestUpdate(ctx.get(), input.signature.data() + 1, 40) == 1 &&
            EVP_DigestUpdate(ctx.get(), input.message.data(), input.message.size()) == 1 &&
            EVP_DigestFinalXOF(ctx.get(), out.data(), out.size()) == 1, "SHAKE256");
        Poly point;
        size_t used = 0;
        for (size_t j = 0; j < bytes; j += 2) {
            unsigned v = (unsigned(out[j]) << 8) | out[j + 1];
            if (v < 5 * q) {
                point[used++] = v % q;
                if (used == point.size()) return point;
            }
        }
        require(bytes <= SIZE_MAX / 2, "SHAKE prefix overflow");
    }
}

static bool verify_prepared(const Ring& ring, const Poly& key, const Input& input) {
    const Bytes& sig = input.signature;
    if (sig.size() != 666 || sig[0] != 0x39) return false;
    Bits bits{sig.data(), 41 * 8, sig.size() * 8};
    Poly s2;
    uint64_t squared_norm = 0;
    for (auto& coeff : s2) {
        unsigned sign, mag, stop;
        if (!bits.take(1, sign) || !bits.take(7, mag)) return false;
        for (;;) {
            if (!bits.take(1, stop)) return false;
            if (stop) break;
            mag += 128;
            if (mag > 2047) return false;
        }
        if (sign && mag == 0) return false;
        squared_norm += mag * mag;
        coeff = sign ? q - mag : mag;
    }
    while (bits.pos < bits.end) {
        unsigned pad;
        if (!bits.take(1, pad) || pad) return false;
    }
    Poly point = hash_point(input);
    ring.transform(s2, false);
    for (int i = 0; i < n; ++i) s2[i] = s2[i] * key[i] % q;
    ring.transform(s2, true);
    for (int i = 0; i < n; ++i) {
        int v = mod(int(point[i]) - int(s2[i]));
        if (v > q / 2) v -= q;
        squared_norm += uint64_t(v * v);
    }
    return squared_norm <= 34034726;
}

static Batch make_batch(OQS_SIG* alg, int count, bool interleaved) {
    Batch batch;
    std::vector<Bytes> secrets(count, Bytes(alg->length_secret_key));
    batch.keys.resize(count, Bytes(alg->length_public_key));
    for (int k = 0; k < count; ++k)
        require(OQS_SIG_keypair(alg, batch.keys[k].data(), secrets[k].data()) == OQS_SUCCESS, "keypair");
    for (int i = 0; i < width; ++i) {
        Input& in = batch.inputs[i];
        in.key = interleaved ? i % count : i / (width / count);
        Byte label[] = {'F','K','G',1, Byte(count), Byte(interleaved), Byte(i), in.key};
        SHA256(label, sizeof(label), in.message.data());
        in.signature.resize(alg->length_signature);
        size_t length = 0;
        require(OQS_SIG_sign(alg, in.signature.data(), &length, in.message.data(), in.message.size(),
                             secrets[in.key].data()) == OQS_SUCCESS && length == 666, "padded signature");
    }
    for (auto& secret : secrets) OQS_MEM_cleanse(secret.data(), secret.size());
    return batch;
}

struct Plan { std::array<Byte, width> head, next; };
constexpr Byte end_list = 255;

static uint64_t run(int method, const OQS_SIG* alg, const Ring& ring, const Batch& batch) {
    uint64_t accepted = 0;
    auto record = [&](int i, bool ok) { if (ok) accepted |= UINT64_C(1) << i; };
    if (method == 0) {
        for (int i = 0; i < width; ++i) {
            const auto& in = batch.inputs[i];
            record(i, OQS_SIG_verify(alg, in.message.data(), in.message.size(), in.signature.data(),
                                     in.signature.size(), batch.keys[in.key].data()) == OQS_SUCCESS);
        }
    } else if (method == 1) {
        std::vector<Poly> cached(batch.keys.size());
        for (size_t k = 0; k < cached.size(); ++k) prepare(ring, batch.keys[k], cached[k]);
        for (int i = 0; i < width; ++i)
            record(i, verify_prepared(ring, cached[batch.inputs[i].key], batch.inputs[i]));
    } else {
        Plan plan;
        plan.head.fill(end_list);
        for (int i = width - 1; i >= 0; --i) {
            Byte k = batch.inputs[i].key;
            plan.next[i] = plan.head[k];
            plan.head[k] = Byte(i);
        }
        Poly working_key;
        for (size_t k = 0; k < batch.keys.size(); ++k) {
            prepare(ring, batch.keys[k], working_key);
            for (Byte i = plan.head[k]; i != end_list; i = plan.next[i])
                record(i, verify_prepared(ring, working_key, batch.inputs[i]));
        }
    }
    return accepted;
}

static uint64_t thread_ns() {
    timespec ts{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread CPU clock");
    return uint64_t(ts.tv_sec) * 1000000000ULL + uint64_t(ts.tv_nsec);
}

static int pin_cpu() {
    cpu_set_t allowed;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "available CPUs");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) if (CPU_ISSET(cpu, &allowed)) {
        cpu_set_t one;
        CPU_ZERO(&one);
        CPU_SET(cpu, &one);
        require(sched_setaffinity(0, sizeof(one), &one) == 0, "pin one CPU");
        return cpu;
    }
    throw std::runtime_error("empty CPU affinity");
}

static void panel(OQS_SIG* alg, const Ring& ring, int count, bool interleaved) {
    Batch batch = make_batch(alg, count, interleaved);
    // Two nonadjacent changed messages exercise the bit-to-input mapping.
    constexpr auto changed = (UINT64_C(1) << 3) | (UINT64_C(1) << 48);
    for (int i : {3, 48}) batch.inputs[i].message[0] ^= 1;
    for (int m = 0; m < 3; ++m) require(run(m, alg, ring, batch) == (all_valid ^ changed), "changed-message mask");
    for (int i : {3, 48}) batch.inputs[i].message[0] ^= 1;
    for (int m = 0; m < 3; ++m) require(run(m, alg, ring, batch) == all_valid, "valid warmup");
    Samples times{};
    std::array<int, 3> order{0, 1, 2};
    int round = 0;
    do {
        for (int m : order) {
            uint64_t start = thread_ns();
            uint64_t result = run(m, alg, ring, batch);
            times[m][round] = thread_ns() - start;
            require(result == all_valid, "timed verification");
        }
        ++round;
    } while (std::next_permutation(order.begin(), order.end()));
    require(round == 6, "timing permutations");
    std::cout << "{\"keys\":" << count << ",\"input_order\":\"" << (interleaved ? "interleaved" : "grouped")
              << "\",\"eager_prepared_key_B\":" << count * sizeof(Poly)
              << ",\"grouped_prepared_key_B\":" << sizeof(Poly) << ",\"group_index_B\":" << sizeof(Plan)
              << ",\"thread_ns_by_method\":[";
    for (int m = 0; m < 3; ++m) {
        std::cout << (m ? ",[" : "[");
        for (int r = 0; r < round; ++r) std::cout << (r ? "," : "") << times[m][r];
        std::cout << ']';
    }
    std::cout << "]}";
}

int main() {
    try {
        int cpu = pin_cpu();
        std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg(OQS_SIG_new("Falcon-padded-512"), OQS_SIG_free);
        require(alg && alg->length_public_key == 897 && alg->length_signature == 666, "liboqs padded Falcon-512");
        Ring ring;
        // In this ring x^(n-1) times x equals -1. Exercise the wrap before timing.
        Poly a{}, b{};
        a[n - 1] = b[1] = 1;
        ring.transform(a, false);
        ring.transform(b, false);
        for (int i = 0; i < n; ++i) a[i] = a[i] * b[i] % q;
        ring.transform(a, true);
        require(a[0] == q - 1 && std::all_of(a.begin() + 1, a.end(), [](auto v){ return v == 0; }), "ring wrap");
        utsname host{};
        require(uname(&host) == 0, "uname");
        std::cout << "{\"cpu\":" << cpu << ",\"machine\":\"" << host.machine << "\",\"liboqs\":\"" << OQS_version()
                  << "\",\"inputs\":64,\"methods\":[\"stock_liboqs\",\"eager_native\",\"grouped_native\"],\"cells\":[";
        bool first = true;
        for (int keys : {1, 8, 32, 64}) for (bool interleaved : {false, true}) {
            if (!first) std::cout << ',';
            first = false;
            panel(alg.get(), ring, keys, interleaved);
        }
        std::cout << "],\"status\":\"passed\",\"scope\":\"Warm independent checks on synthetic 32-byte messages and pre-resolved key IDs. Timings include key preparation and scheduling where applicable. Byte fields count transformed-key and index payloads only. Input storage, verification scratch, hash contexts and allocator overhead are excluded.\"}\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
