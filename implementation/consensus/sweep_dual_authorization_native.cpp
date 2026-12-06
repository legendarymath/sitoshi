// Native verification benchmark for the SIT-BIP-0103 ownership comparison.
// Fixtures use public test deposit secrets and fresh PQ keys. The transcript is
// synthetic. This measures signature verification, not a consensus sighash.
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
#include <secp256k1_schnorrsig.h>
#include <sched.h>
#include <time.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<uint8_t>;
using Digest = std::array<uint8_t, 32>;
constexpr size_t Deposits = 64;
constexpr int Repeats = 3;
using Secp = std::unique_ptr<secp256k1_context, decltype(&secp256k1_context_destroy)>;
using Scheme = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;

void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

Digest hash(const Bytes& data) {
    Digest out{};
    require(SHA256(data.data(), data.size(), out.data()) != nullptr, "SHA256");
    return out;
}

template<class Container>
void append(Bytes& into, const Container& data) {
    into.insert(into.end(), data.begin(), data.end());
}

void append_u64(Bytes& into, uint64_t n) {
    for (int i = 0; i < 8; ++i) {
        into.push_back(static_cast<uint8_t>(n));
        n >>= 8;
    }
}

Digest authorization(const Digest& manifest, uint8_t role, uint64_t members) {
    Bytes data{role};
    append(data, manifest);
    append_u64(data, members);
    return hash(data);
}

uint64_t item_bytes(size_t n) {
    if (n < 253) return 1 + n;
    if (n <= UINT16_MAX) return 3 + n;
    if (n <= UINT32_MAX) return 5 + n;
    return 9 + n;
}

int pin_thread() {
    cpu_set_t allowed;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read CPU affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &allowed)) continue;
        cpu_set_t one;
        CPU_ZERO(&one);
        CPU_SET(i, &one);
        require(sched_setaffinity(0, sizeof(one), &one) == 0, "pin benchmark thread");
        return i;
    }
    throw std::runtime_error("empty CPU affinity");
}

std::string cpu_model() {
    std::ifstream in("/proc/cpuinfo");
    std::string line;
    while (std::getline(in, line)) {
        if (line.rfind("model name", 0) == 0 && line.find(": ") != std::string::npos)
            return line.substr(line.find(": ") + 2);
    }
    return "unreported";
}

uint64_t thread_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + t.tv_nsec;
}

struct Owner {
    Bytes pk, sk;
    uint64_t members = 0;
};
struct Deposit {
    secp256k1_keypair keypair{};
    Digest xonly{}, message{};
    std::array<uint8_t, 64> sig{};
    size_t owner = 0;
};
struct PQCheck {
    size_t owner;
    Digest message;
    Bytes sig;
};
using Checks = std::vector<PQCheck>;

bool schnorr_ok(const secp256k1_context* ctx, const Deposit& d, const Digest& message) {
    secp256k1_xonly_pubkey parsed;
    return secp256k1_xonly_pubkey_parse(ctx, &parsed, d.xonly.data()) &&
           secp256k1_schnorrsig_verify(ctx, d.sig.data(), message.data(), message.size(), &parsed);
}

bool pq_ok(const OQS_SIG* alg, const PQCheck& check, const Bytes& pk, const Digest& message) {
    return OQS_SIG_verify(alg, message.data(), message.size(), check.sig.data(),
                          check.sig.size(), pk.data()) == OQS_SUCCESS;
}

PQCheck sign_pq(const OQS_SIG* alg, size_t index, const Owner& o, const Digest& message) {
    PQCheck check{index, message, Bytes(alg->length_signature)};
    size_t n = 0;
    require(OQS_SIG_sign(alg, check.sig.data(), &n, message.data(), message.size(), o.sk.data()) == OQS_SUCCESS,
            "PQ fixture signing");
    require(n > 0 && n <= check.sig.size(), "PQ signature length");
    check.sig.resize(n);
    return check;
}

Digest changed(Digest message) {
    message[0] ^= 1;
    return message;
}

uint64_t signature_items(const Checks& checks) {
    uint64_t sum = 0;
    for (const auto& check : checks) sum += item_bytes(check.sig.size());
    return sum;
}

void panel(const secp256k1_context* ctx, const char* name, const std::vector<size_t>& counts) {
    Scheme alg(OQS_SIG_new(name), OQS_SIG_free);
    require(bool(alg), "requested liboqs signature unavailable");
    std::vector<Owner> owners;
    std::array<Deposit, Deposits> deposits{};
    Bytes manifest;
    append(manifest, std::string("Sitoshi/0103/benchmark/v1"));
    append(manifest, std::string(name));
    manifest.push_back(0);
    append_u64(manifest, counts.size());
    size_t index = 0;
    uint64_t key_item_bytes = 0;
    for (size_t count : counts) {
        require(count > 0 && count <= Deposits - index, "ownership partition");
        Owner o{Bytes(alg->length_public_key), Bytes(alg->length_secret_key)};
        require(OQS_SIG_keypair(alg.get(), o.pk.data(), o.sk.data()) == OQS_SUCCESS, "PQ key generation");
        key_item_bytes += item_bytes(o.pk.size());
        append(manifest, hash(o.pk));
        append_u64(manifest, count);
        for (size_t j = 0; j < count; ++j, ++index) {
            auto& d = deposits[index];
            d.owner = owners.size();
            o.members |= uint64_t{1} << index;
            Digest test_secret{};
            test_secret.back() = static_cast<uint8_t>(index + 1);
            secp256k1_xonly_pubkey key;
            require(secp256k1_keypair_create(ctx, &d.keypair, test_secret.data()) &&
                    secp256k1_keypair_xonly_pub(ctx, &key, nullptr, &d.keypair) &&
                    secp256k1_xonly_pubkey_serialize(ctx, d.xonly.data(), &key), "deposit key");
            append_u64(manifest, index);
            append(manifest, d.xonly);
        }
        owners.push_back(std::move(o));
    }
    require(index == Deposits, "incomplete ownership partition");
    append(manifest, std::string("synthetic sweep output A"));
    const Digest root = hash(manifest);
    Checks individual, grouped;
    for (size_t i = 0; i < Deposits; ++i) {
        auto& d = deposits[i];
        const uint64_t bit = uint64_t{1} << i;
        d.message = authorization(root, 1, bit);
        Digest aux{};
        require(secp256k1_schnorrsig_sign32(ctx, d.sig.data(), d.message.data(), &d.keypair, aux.data()), "Schnorr signing");
        require(schnorr_ok(ctx, d, d.message) && !schnorr_ok(ctx, d, changed(d.message)), "Schnorr fixture control");
        individual.push_back(sign_pq(alg.get(), d.owner, owners[d.owner], authorization(root, 2, bit)));
    }
    size_t first = 0;
    for (size_t i = 0; i < owners.size(); ++i) {
        const Digest message = authorization(root, 2, owners[i].members);
        if (counts[i] == 1) {
            require(individual[first].message == message && individual[first].owner == i, "singleton control");
            grouped.push_back(individual[first]);
        } else {
            grouped.push_back(sign_pq(alg.get(), i, owners[i], message));
        }
        first += counts[i];
    }
    require(individual.size() == Deposits && grouped.size() == counts.size(), "PQ check counts");
    for (const Checks* path : {&individual, &grouped}) {
        for (const auto& check : *path) {
            const auto& pk = owners[check.owner].pk;
            require(pq_ok(alg.get(), check, pk, check.message) &&
                    !pq_ok(alg.get(), check, pk, changed(check.message)), "PQ message binding");
            if (owners.size() > 1)
                require(!pq_ok(alg.get(), check, owners[(check.owner + 1) % owners.size()].pk, check.message), "PQ owner binding");
        }
    }
    if (owners.size() == Deposits) {
        for (size_t i = 0; i < Deposits; ++i)
            require(individual[i].sig == grouped[i].sig && individual[i].message == grouped[i].message &&
                    individual[i].owner == grouped[i].owner, "64-owner byte identity");
    }

    // All paths parse and verify the same deposit keys and signatures in order.
    // PQ public keys are resident. Sighash construction and signing are untimed.
    const Checks empty;
    const std::array<const Checks*, 3> paths{&empty, &individual, &grouped};
    auto run = [&](size_t id) {
        for (const auto& d : deposits) require(schnorr_ok(ctx, d, d.message), "timed Schnorr verify");
        for (const auto& check : *paths[id])
            require(pq_ok(alg.get(), check, owners[check.owner].pk, check.message), "timed PQ verify");
    };
    for (size_t id = 0; id < paths.size(); ++id) run(id);
    std::cout << "{\"algorithm\":" << std::quoted(std::string(name)) << ",\"deposits_per_owner\":[";
    for (size_t i = 0; i < counts.size(); ++i) std::cout << (i ? "," : "") << counts[i];
    std::cout << "],\"individual_pq_signature_items_B\":" << signature_items(individual)
              << ",\"grouped_pq_signature_items_B\":" << signature_items(grouped)
              << ",\"key_items_B_if_disclosed_once_per_owner\":" << key_item_bytes << ",\"trials\":[";
    std::array<int, 3> order{0, 1, 2};
    std::vector<double> ratios;
    for (int trial = 0; trial < 18; ++trial) {
        std::array<uint64_t, 3> times{};
        for (int id : order) {
            const auto start = thread_ns();
            for (int r = 0; r < Repeats; ++r) run(id);
            times[id] = thread_ns() - start;
            require(times[id] > 0, "invalid CPU interval");
        }
        ratios.push_back(double(times[2]) / times[1]);
        std::cout << (trial ? "," : "") << "{\"order\":[" << order[0] << ',' << order[1] << ',' << order[2]
                  << "],\"thread_ns\":[" << times[0] << ',' << times[1] << ',' << times[2] << "]}";
        std::next_permutation(order.begin(), order.end());
    }
    std::sort(ratios.begin(), ratios.end());
    const double ratio = (ratios[8] + ratios[9]) / 2;
    std::cout << "],\"median_paired_grouped_over_individual\":" << ratio << '}';
    std::cerr << name << " owners=" << owners.size() << " grouped/individual CPU=" << ratio << '\n';
}

int main(int argc, char** argv) {
    try {
        require(argc == 2, "supply the linked libsecp256k1 version or commit");
        const int cpu = pin_thread();
        OQS_init();
        Secp ctx(secp256k1_context_create(SECP256K1_CONTEXT_NONE), secp256k1_context_destroy);
        require(bool(ctx), "secp256k1 context");
        std::cout << std::setprecision(10) << "{\"benchmark\":\"sit-bip-0103-native-dual-authorization-v1\","
                  << "\"liboqs\":" << std::quoted(std::string(OQS_version()))
                  << ",\"libsecp256k1\":" << std::quoted(std::string(argv[1]))
                  << ",\"compiler\":" << std::quoted(std::string(__VERSION__))
                  << ",\"cpu_model\":" << std::quoted(cpu_model()) << ",\"logical_cpu\":" << cpu
                  << ",\"sweeps_per_interval\":" << Repeats
                  << ",\"path_order\":[\"schnorr_only\",\"schnorr_plus_individual_pq\",\"schnorr_plus_grouped_pq\"],"
                  << "\"scope\":\"Warm one-thread native verification of synthetic 32-byte payment digests. Each sweep includes 64 x-only parses and Schnorr checks. Byte counts cover named CompactSize-prefixed items. Excludes transaction decoding, sighash construction, I/O and consensus charging.\",\"panels\":[";
        bool first = true;
        for (const char* name : {"ML-DSA-44", "MAYO-2"}) {
            for (const auto& counts : std::vector<std::vector<size_t>>{{64}, {32,16,8,4,2,1,1}, std::vector<size_t>(64,1)}) {
                if (!first) std::cout << ',';
                panel(ctx.get(), name, counts);
                first = false;
            }
        }
        std::cout << "],\"status\":\"PASS\"}\n";
        OQS_destroy();
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "benchmark failed: " << e.what() << '\n';
        return 1;
    }
}
