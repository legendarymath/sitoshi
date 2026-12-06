// Measure transaction-local public-key commitment reuse on fully signed fixtures.
// Build with C++17, liboqs and libcrypto. A successful run writes JSON to stdout.
#include <oqs/oqs.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<uint8_t>;
using Hash = std::array<uint8_t, SHA256_DIGEST_LENGTH>;
constexpr size_t transactions = 8;
constexpr size_t inputs_per_tx = 126;
constexpr size_t pairs = 8;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

Hash hash_bytes(const uint8_t* data, size_t size) {
    Hash result{};
    require(SHA256(data, size, result.data()) != nullptr, "SHA256 failed");
    return result;
}

struct Input {
    Hash expected_key;
    Hash digest;
    Bytes signature;
};

struct Transaction {
    Bytes public_key;
    std::vector<Input> inputs;
};

std::vector<Transaction> build_fixture(const OQS_SIG& suite) {
    std::vector<Transaction> batch;
    for (size_t tx = 0; tx < transactions; ++tx) {
        Transaction item;
        item.public_key.resize(suite.length_public_key);
        Bytes secret(suite.length_secret_key);
        require(OQS_SIG_keypair(&suite, item.public_key.data(), secret.data()) == OQS_SUCCESS, "key generation failed");
        const Hash expected = hash_bytes(item.public_key.data(), item.public_key.size());
        for (const auto& previous : batch) {
            require(previous.inputs.front().expected_key != expected, "duplicate fixture key");
        }
        for (size_t index = 0; index < inputs_per_tx; ++index) {
            // Synthetic payment digests. This benchmark starts after sighash construction.
            const std::string label = std::string("sitoshi/key-commitment-reuse/v1/") + suite.method_name + "/" + std::to_string(tx) + "/" + std::to_string(index);
            Input in{expected, hash_bytes(reinterpret_cast<const uint8_t*>(label.data()), label.size()), Bytes(suite.length_signature)};
            size_t used = 0;
            require(OQS_SIG_sign(&suite, in.signature.data(), &used, in.digest.data(), in.digest.size(), secret.data()) == OQS_SUCCESS, "signing failed");
            require(used > 0 && used <= in.signature.size(), "invalid signature length");
            in.signature.resize(used);
            item.inputs.push_back(std::move(in));
        }
        OQS_MEM_cleanse(secret.data(), secret.size());
        batch.push_back(std::move(item));
    }
    return batch;
}

enum class Mode { per_input, per_transaction };
struct Counts {
    size_t hashes = 0;
    size_t signatures = 0;
};

bool verify_transaction(const OQS_SIG& suite, const Transaction& tx, Mode mode, Counts& counts) {
    Hash disclosed{};
    for (size_t i = 0; i < tx.inputs.size(); ++i) {
        const auto& in = tx.inputs[i];
        if (i == 0 || mode == Mode::per_input) {
            disclosed = hash_bytes(tx.public_key.data(), tx.public_key.size());
            ++counts.hashes;
        }
        if (disclosed != in.expected_key) return false;
        if (OQS_SIG_verify(&suite, in.digest.data(), in.digest.size(), in.signature.data(), in.signature.size(), tx.public_key.data()) != OQS_SUCCESS) return false;
        ++counts.signatures;
    }
    return true;
}

void check_rejections(const OQS_SIG& suite, std::vector<Transaction>& batch) {
    // Change a later reference after the disclosure and an earlier reference succeeded.
    auto& tx = batch.front();
    auto& reference = tx.inputs.at(2);
    for (Mode mode : {Mode::per_input, Mode::per_transaction}) {
        const Hash original = reference.expected_key;
        reference.expected_key = batch.at(1).inputs.front().expected_key;
        Counts wrong_key;
        require(!verify_transaction(suite, tx, mode, wrong_key) && wrong_key.signatures == 2, "incorrect reference commitment accepted or wrong rejection position");
        reference.expected_key = original;
        reference.digest[0] ^= 1;
        Counts changed_payment;
        require(!verify_transaction(suite, tx, mode, changed_payment) && changed_payment.signatures == 2, "changed signed digest accepted or wrong rejection position");
        reference.digest[0] ^= 1;
    }
}

int64_t nanos(clockid_t clock) {
    timespec t{};
    require(clock_gettime(clock, &t) == 0, "clock_gettime failed");
    return static_cast<int64_t>(t.tv_sec) * 1000000000LL + t.tv_nsec;
}

struct Trial {
    double cpu_ms;
    double wall_ms;
    Counts counts;
};

Trial measure(const OQS_SIG& suite, const std::vector<Transaction>& batch, Mode mode) {
    Counts counts;
    const auto wall = nanos(CLOCK_MONOTONIC);
    const auto cpu = nanos(CLOCK_THREAD_CPUTIME_ID);
    for (const auto& tx : batch) require(verify_transaction(suite, tx, mode, counts), "valid payment rejected");
    const auto cpu_ns = nanos(CLOCK_THREAD_CPUTIME_ID) - cpu;
    const auto wall_ns = nanos(CLOCK_MONOTONIC) - wall;
    const size_t expected_hashes = mode == Mode::per_input ? transactions * inputs_per_tx : transactions;
    require(counts.hashes == expected_hashes && counts.signatures == transactions * inputs_per_tx, "work count mismatch");
    require(cpu_ns > 0 && wall_ns > 0, "invalid clock sample");
    return {cpu_ns / 1e6, wall_ns / 1e6, counts};
}

void print_trial(std::ostream& out, const Trial& trial, size_t key_bytes) {
    out << "{\"cpu_ms\":" << trial.cpu_ms << ",\"wall_ms\":" << trial.wall_ms
        << ",\"key_hashes\":" << trial.counts.hashes << ",\"key_bytes_hashed\":" << trial.counts.hashes * key_bytes
        << ",\"signatures_verified\":" << trial.counts.signatures << '}';
}

std::string panel(const char* name) {
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> suite(OQS_SIG_new(name), OQS_SIG_free);
    require(suite != nullptr, "requested liboqs suite unavailable");
    auto batch = build_fixture(*suite);
    check_rejections(*suite, batch);
    measure(*suite, batch, Mode::per_input);
    measure(*suite, batch, Mode::per_transaction);
    std::ostringstream out;
    out << std::fixed << std::setprecision(6);
    out << "{\"suite\":" << std::quoted(suite->method_name) << ",\"public_key_B\":" << suite->length_public_key
        << ",\"wrong_reference_and_changed_digest_rejected_in_both_modes\":true,\"pairs\":[";
    std::array<double, pairs> ratios{};
    std::array<double, pairs> deltas{};
    for (size_t i = 0; i < pairs; ++i) {
        Trial repeat{}, reuse{};
        const bool repeat_first = i % 2 == 0;
        if (repeat_first) {
            repeat = measure(*suite, batch, Mode::per_input);
            reuse = measure(*suite, batch, Mode::per_transaction);
        } else {
            reuse = measure(*suite, batch, Mode::per_transaction);
            repeat = measure(*suite, batch, Mode::per_input);
        }
        ratios[i] = repeat.cpu_ms / reuse.cpu_ms;
        deltas[i] = repeat.cpu_ms - reuse.cpu_ms;
        if (i) out << ',';
        out << "{\"first\":" << std::quoted(repeat_first ? "per_input" : "per_transaction") << ",\"per_input\":";
        print_trial(out, repeat, suite->length_public_key);
        out << ",\"per_transaction\":";
        print_trial(out, reuse, suite->length_public_key);
        out << '}';
    }
    std::sort(ratios.begin(), ratios.end());
    std::sort(deltas.begin(), deltas.end());
    out << "],\"median_paired_cpu_ratio_per_input_over_per_transaction\":" << (ratios[3] + ratios[4]) / 2
        << ",\"median_paired_cpu_ms_saved\":" << (deltas[3] + deltas[4]) / 2 << '}';
    return out.str();
}

int main() {
    try {
        const int cpu = sched_getcpu();
        require(cpu >= 0 && cpu < CPU_SETSIZE, "could not identify current CPU");
        cpu_set_t affinity;
        CPU_ZERO(&affinity);
        CPU_SET(cpu, &affinity);
        require(sched_setaffinity(0, sizeof(affinity), &affinity) == 0, "could not pin verifier");
        std::ifstream cpuinfo("/proc/cpuinfo");
        std::string line, model = "unreported";
        while (std::getline(cpuinfo, line)) {
            if (line.rfind("model name", 0) == 0 && line.find(':') != std::string::npos) {
                model = line.substr(line.find(':') + 1);
                break;
            }
        }
        OQS_init();
        const auto ov = panel("OV-Ip");
        const auto ml = panel("ML-DSA-44");
        require(sched_getcpu() == cpu, "affinity changed");
        std::cout << "{\"status\":\"PASS\",\"scope\":\"Warm single-thread liboqs verification of synthetic payment digests. Each transaction binds one immutable public key with SHA256(pk). Timings cover key hashing, commitment comparison and signature verification. Key generation, signing, sighash construction, script parsing and Core validation are outside the timer.\",\"transactions_per_suite\":" << transactions
                  << ",\"references_per_transaction\":" << inputs_per_tx - 1 << ",\"cpu\":" << cpu
                  << ",\"cpu_model\":" << std::quoted(model) << ",\"compiler\":" << std::quoted(__VERSION__)
                  << ",\"liboqs\":" << std::quoted(OQS_version()) << ",\"openssl\":" << std::quoted(OpenSSL_version(OPENSSL_VERSION))
                  << ",\"panels\":[" << ov << ',' << ml << "]}\n";
        OQS_destroy();
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
