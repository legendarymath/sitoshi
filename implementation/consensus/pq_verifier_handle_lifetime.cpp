// Compare native liboqs verifier handle lifetimes on the same signed inputs.
// Run from the repository root using the verification command supplied with this file.
#include <oqs/oqs.h>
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

namespace {
constexpr unsigned key_count = 4;
constexpr unsigned messages_per_key = 4;
constexpr unsigned corpus_size = key_count * messages_per_key;
constexpr unsigned repeats = 16;
constexpr unsigned checks = corpus_size * repeats;
constexpr unsigned pair_count = 12;
using Bytes = std::vector<uint8_t>;
using Handle = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;

void require(bool ok, const std::string& message) {
    if (!ok) throw std::runtime_error(message);
}

Handle open_handle(const char* name) {
    Handle handle(OQS_SIG_new(name), &OQS_SIG_free);
    if (!handle) throw std::runtime_error(std::string("liboqs could not open ") + name);
    return handle;
}

int pin_one_cpu() {
    cpu_set_t allowed;
    CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "sched_getaffinity failed");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &allowed)) continue;
        cpu_set_t target;
        CPU_ZERO(&target);
        CPU_SET(cpu, &target);
        require(sched_setaffinity(0, sizeof(target), &target) == 0, "sched_setaffinity failed");
        require(sched_getcpu() == cpu, "CPU pin was not applied");
        return cpu;
    }
    throw std::runtime_error("empty CPU affinity mask");
}

std::string cpu_model() {
    std::ifstream info("/proc/cpuinfo");
    std::string line;
    while (std::getline(info, line)) {
        if (line.compare(0, 10, "model name") != 0) continue;
        const auto colon = line.find(':');
        if (colon == std::string::npos) continue;
        const auto start = line.find_first_not_of(" \t", colon + 1);
        if (start != std::string::npos) return line.substr(start);
    }
    return "unavailable";
}

uint64_t now_ns(clockid_t clock) {
    timespec value{};
    if (clock_gettime(clock, &value) != 0) throw std::runtime_error("clock_gettime failed");
    return static_cast<uint64_t>(value.tv_sec) * 1000000000ULL + value.tv_nsec;
}

struct Input {
    unsigned key_index{};
    std::array<uint8_t, 32> message{};
    Bytes signature;
};
struct Corpus {
    std::array<Bytes, key_count> keys;
    std::array<Input, corpus_size> inputs;
};

Corpus sign_corpus(const OQS_SIG* signer) {
    Corpus corpus;
    for (unsigned k = 0; k < key_count; ++k) {
        auto& pk = corpus.keys[k];
        pk.resize(signer->length_public_key);
        Bytes sk(signer->length_secret_key);
        require(OQS_SIG_keypair(signer, pk.data(), sk.data()) == OQS_SUCCESS, "key generation failed");
        for (unsigned m = 0; m < messages_per_key; ++m) {
            const unsigned i = m * key_count + k;
            auto& input = corpus.inputs[i];
            input.key_index = k;
            for (unsigned j = 0; j < input.message.size(); ++j)
                input.message[j] = static_cast<uint8_t>(31 * i + j);
            input.signature.resize(signer->length_signature);
            size_t size = 0;
            require(OQS_SIG_sign(signer, input.signature.data(), &size, input.message.data(),
                                 input.message.size(), sk.data()) == OQS_SUCCESS, "signing failed");
            require(size > 0 && size <= input.signature.size(), "invalid returned signature length");
            input.signature.resize(size);
        }
        OQS_MEM_cleanse(sk.data(), sk.size());
    }
    return corpus;
}

bool verify(const OQS_SIG* sig, const Input& input, const Bytes& pk) {
    return OQS_SIG_verify(sig, input.message.data(), input.message.size(), input.signature.data(),
                          input.signature.size(), pk.data()) == OQS_SUCCESS;
}

struct Sample { uint64_t cpu_ns, wall_ns; };

template<class Verify>
Sample measure(const Corpus& corpus, Verify verify_one) {
    unsigned accepted = 0;
    const auto wall_start = now_ns(CLOCK_MONOTONIC);
    const auto cpu_start = now_ns(CLOCK_THREAD_CPUTIME_ID);
    for (unsigned pass = 0; pass < repeats; ++pass)
        for (const auto& input : corpus.inputs)
            accepted += verify_one(input, corpus.keys[input.key_index]);
    const auto cpu = now_ns(CLOCK_THREAD_CPUTIME_ID) - cpu_start;
    const auto wall = now_ns(CLOCK_MONOTONIC) - wall_start;
    require(accepted == checks && cpu > 0 && wall > 0, "invalid timed sample");
    return {cpu, wall};
}

void emit_sample(const Sample& sample) {
    std::cout << "{\"cpu_ns\":" << sample.cpu_ns << ",\"wall_ns\":" << sample.wall_ns << '}';
}

void run_algorithm(const char* name, int cpu) {
    auto shared = open_handle(name);
    const auto corpus = sign_corpus(shared.get());
    auto reused = [&](const Input& in, const Bytes& pk) { return verify(shared.get(), in, pk); };
    auto fresh = [&](const Input& in, const Bytes& pk) {
        auto handle = open_handle(name);
        return verify(handle.get(), in, pk);
    };
    for (const auto& in : corpus.inputs) {
        const auto& pk = corpus.keys[in.key_index];
        require(reused(in, pk) && fresh(in, pk), "valid control refused");
        auto changed = in;
        changed.message[0] ^= 1;
        require(!reused(changed, pk) && !fresh(changed, pk), "changed message accepted");
        const auto& other_pk = corpus.keys[(in.key_index + 1) % key_count];
        require(!reused(in, other_pk) && !fresh(in, other_pk), "wrong key accepted");
    }
    measure(corpus, fresh);
    measure(corpus, reused);
    std::array<double, pair_count> deltas{};
    std::cout << "{\"algorithm\":" << std::quoted(shared->method_name) << ",\"pairs\":[";
    for (unsigned i = 0; i < pair_count; ++i) {
        const bool fresh_first = i % 2 == 0;
        Sample f{}, r{};
        if (fresh_first) {
            f = measure(corpus, fresh);
            r = measure(corpus, reused);
        } else {
            r = measure(corpus, reused);
            f = measure(corpus, fresh);
        }
        require(sched_getcpu() == cpu, "unexpected CPU after pair");
        deltas[i] = (static_cast<double>(f.cpu_ns) - static_cast<double>(r.cpu_ns)) / checks;
        if (i) std::cout << ',';
        std::cout << "{\"pair\":" << i + 1 << ",\"first\":" << std::quoted(fresh_first ? "fresh" : "reused")
                  << ",\"fresh\":";
        emit_sample(f);
        std::cout << ",\"reused\":";
        emit_sample(r);
        std::cout << '}';
    }
    std::sort(deltas.begin(), deltas.end());
    const auto middle = pair_count / 2;
    std::cout << "],\"median_paired_fresh_minus_reused_cpu_ns_per_check\":"
              << (deltas[middle - 1] + deltas[middle]) / 2.0 << '}';
}
} // namespace

int main() {
    try {
        const int cpu = pin_one_cpu();
        OQS_init();
        std::cout << std::setprecision(17) << "{\"schema\":\"sitoshi/pq-verifier-handle-lifetime/1\","
                  << "\"liboqs_version\":" << std::quoted(OQS_version()) << ",\"compiler\":" << std::quoted(__VERSION__)
                  << ",\"cpu\":" << cpu << ",\"cpu_model\":" << std::quoted(cpu_model())
                  << ",\"keys\":" << key_count << ",\"messages_per_key\":" << messages_per_key
                  << ",\"checks_per_sample\":" << checks << ",\"algorithms\":[";
        const char* names[] = {"ML-DSA-44", "Falcon-padded-512", "SLH_DSA_PURE_SHA2_128S"};
        bool first = true;
        for (const auto* name : names) {
            if (!first) std::cout << ',';
            run_algorithm(name, cpu);
            first = false;
        }
        OQS_destroy();
        std::cout << "]}\n" << std::flush;
        require(std::cout.good(), "dataset write failed");
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
