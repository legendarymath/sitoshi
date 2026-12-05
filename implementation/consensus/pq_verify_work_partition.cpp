// Compare two ways of scheduling the same independent signature checks.
// Run from the repository root. The JSON receipt is published only after all checks pass.
#include <oqs/oqs.h>
#include <omp.h>
#include <pthread.h>
#include <sched.h>
#include <time.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cctype>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace fs = std::filesystem;
using Clock = std::chrono::steady_clock;
using Bytes = std::vector<uint8_t>;
using Handle = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
constexpr int suites = 3, per_suite = 64, total = suites * per_suite;
constexpr int keys_per_suite = 8, repetitions = 8;
using Order = std::array<int, total>;
using Handles = std::vector<Handle>;

struct SignedInput {
    int suite, key;
    Bytes message, signature;
};
struct Fixture {
    std::array<std::vector<Bytes>, suites> public_keys;
    std::vector<SignedInput> inputs;
};
struct alignas(64) Worker {
    std::bitset<total> seen;
    std::array<int, suites> count{};
    int failures = 0, pin_error = 0;
    long long cpu_ns = 0;
};
struct Sample {
    long long wall_ns = 0;
    std::vector<Worker> workers;
};

void require(bool ok, const std::string& reason) {
    if (!ok) throw std::runtime_error(reason);
}
std::string normalized(const std::string& name) {
    std::string out;
    for (unsigned char c : name) if (std::isalnum(c)) out.push_back(char(std::tolower(c)));
    return out;
}
std::array<std::string, suites> find_suites() {
    std::array<std::string, suites> names{};
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char* name = OQS_SIG_alg_identifier(i);
        if (!name || !OQS_SIG_alg_is_enabled(name)) continue;
        const auto id = normalized(name);
        if (id == "mldsa44") names[0] = name;
        if (id == "falconpadded512") names[1] = name;
        if (id == "slhdsasha2128s" || id == "slhdsapuresha2128s" || id == "slhdsasha2128spure") names[2] = name;
    }
    for (int i = 0; i < suites; ++i) require(!names[i].empty(), "missing enabled signature suite at index " + std::to_string(i));
    return names;
}
Handles make_handles(const std::array<std::string, suites>& names) {
    Handles handles;
    for (const auto& name : names) {
        handles.emplace_back(OQS_SIG_new(name.c_str()), OQS_SIG_free);
        require(bool(handles.back()), "cannot initialize " + name);
    }
    return handles;
}
Fixture make_fixture(const Handles& handles) {
    Fixture fixture;
    for (int alg = 0; alg < suites; ++alg) {
        auto* sig = handles[alg].get();
        for (int k = 0; k < keys_per_suite; ++k) {
            Bytes pk(sig->length_public_key), sk(sig->length_secret_key);
            require(OQS_SIG_keypair(sig, pk.data(), sk.data()) == OQS_SUCCESS, "key generation failed");
            fixture.public_keys[alg].push_back(pk);
            for (int j = 0; j < per_suite / keys_per_suite; ++j) {
                Bytes message(32, 0);
                message[0] = uint8_t(alg);
                message[1] = uint8_t(k);
                message[2] = uint8_t(j);
                Bytes signature(sig->length_signature);
                size_t length = 0;
                require(OQS_SIG_sign(sig, signature.data(), &length, message.data(), message.size(), sk.data()) == OQS_SUCCESS, "signing failed");
                require(length > 0 && length <= signature.size(), "unexpected signature length");
                signature.resize(length);
                fixture.inputs.push_back({alg, k, std::move(message), std::move(signature)});
            }
            OQS_MEM_cleanse(sk.data(), sk.size());
        }
    }
    require(fixture.inputs.size() == total, "incomplete fixture");
    return fixture;
}
bool verify(const Handles& handles, const Fixture& fixture, const SignedInput& in) {
    const auto& pk = fixture.public_keys[in.suite][in.key];
    return OQS_SIG_verify(handles[in.suite].get(), in.message.data(), in.message.size(), in.signature.data(), in.signature.size(), pk.data()) == OQS_SUCCESS;
}
long long thread_time() {
    timespec ts{};
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) != 0) return -1;
    return ts.tv_sec * 1000000000LL + ts.tv_nsec;
}
Sample run_pass(const Fixture& fixture, const Order& order, bool cyclic,
                const std::vector<int>& cpus, const std::vector<Handles>& handles) {
    const int n = int(cpus.size());
    Sample result{0, std::vector<Worker>(n)};
    Clock::time_point start;
    int team_size = 0;
    #pragma omp parallel num_threads(n)
    {
        const int t = omp_get_thread_num();
        Worker& w = result.workers[t];
        cpu_set_t mask;
        CPU_ZERO(&mask);
        CPU_SET(cpus[t], &mask);
        w.pin_error = pthread_setaffinity_np(pthread_self(), sizeof(mask), &mask);
        const int begin = cyclic ? t : total * t / n;
        const int end = cyclic ? total : total * (t + 1) / n;
        const int stride = cyclic ? n : 1;
        #pragma omp barrier
        #pragma omp master
        {
            team_size = omp_get_num_threads();
            start = Clock::now();
        }
        #pragma omp barrier
        const long long before = thread_time();
        for (int p = begin; p < end; p += stride) {
            const int index = order[p];
            const auto& in = fixture.inputs[index];
            if (!verify(handles[t], fixture, in)) ++w.failures;
            w.seen.set(index);
            ++w.count[in.suite];
        }
        const long long after = thread_time();
        w.cpu_ns = before < 0 || after < before ? -1 : after - before;
        #pragma omp barrier
        #pragma omp master
        {
            result.wall_ns = std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - start).count();
        }
    }
    require(team_size == n && result.wall_ns > 0, "incomplete timed team");
    std::bitset<total> visited;
    std::array<int, suites> counts{};
    for (const auto& w : result.workers) {
        require(w.pin_error == 0 && w.failures == 0 && w.cpu_ns > 0, "affinity, signature or CPU clock check failed");
        require((visited & w.seen).none(), "signature assigned to two workers");
        visited |= w.seen;
        for (int a = 0; a < suites; ++a) counts[a] += w.count[a];
    }
    require(visited.all(), "signature skipped");
    for (int count : counts) require(count == per_suite, "unexpected call count");
    return result;
}
std::string cpu_model() {
    std::ifstream in("/proc/cpuinfo");
    std::string line;
    while (std::getline(in, line)) {
        if (line.rfind("model name", 0) == 0 && line.find(':') != std::string::npos) return line.substr(line.find(':') + 2);
    }
    return "unknown";
}
int benchmark() {
    cpu_set_t allowed;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "cannot read CPU affinity");
    std::vector<int> cpus;
    for (int i = 0; i < CPU_SETSIZE && cpus.size() < 4; ++i) if (CPU_ISSET(i, &allowed)) cpus.push_back(i);
    require(cpus.size() >= 2, "parallel benchmark requires two available CPUs");
    omp_set_dynamic(0);
    auto names = find_suites();
    auto baseline = make_handles(names);
    auto fixture = make_fixture(baseline);
    for (const auto& in : fixture.inputs) require(verify(baseline, fixture, in), "preflight signature failed");
    for (int a = 0; a < suites; ++a) {
        auto altered = fixture.inputs[a * per_suite];
        altered.message.back() ^= 1;
        require(!verify(baseline, fixture, altered), "wrong-message control accepted");
    }
    std::vector<Handles> handles;
    for (size_t i = 0; i < cpus.size(); ++i) handles.push_back(make_handles(names));
    std::array<Order, 2> orders{};
    for (int i = 0; i < total; ++i) {
        orders[0][i] = i;
        orders[1][i] = (i % suites) * per_suite + i / suites;
    }
    const std::array<std::string, 4> labels{"grouped_contiguous", "grouped_round_robin", "interleaved_contiguous", "interleaved_round_robin"};
    for (int c = 0; c < 4; ++c) run_pass(fixture, orders[c / 2], c % 2, cpus, handles);
    std::ostringstream out;
    out << "{\"result\":\"PASS\",\"liboqs\":" << std::quoted(OQS_version()) << ",\"cpu_model\":" << std::quoted(cpu_model()) << ",\"worker_cpus\":[";
    for (size_t i = 0; i < cpus.size(); ++i) out << (i ? "," : "") << cpus[i];
    out << "],\"algorithms\":[";
    for (int a = 0; a < suites; ++a) out << (a ? "," : "") << std::quoted(names[a]);
    out << "],\"inputs_per_algorithm\":" << per_suite << ",\"keys_per_algorithm\":" << keys_per_suite << ",\"message_bytes\":32,\"warmup_passes_per_case\":1,\"samples\":[";
    const std::array<int, 4> positions{0, 1, 3, 2};
    std::array<std::vector<long long>, 4> wall;
    for (int round = 0; round < repetitions; ++round) {
        for (int slot = 0; slot < 4; ++slot) {
            const int c = (round + positions[round < 4 ? slot : 3 - slot]) % 4;
            const auto sample = run_pass(fixture, orders[c / 2], c % 2, cpus, handles);
            wall[c].push_back(sample.wall_ns);
            out << (round || slot ? "," : "") << "{\"round\":" << round << ",\"case\":" << std::quoted(labels[c]) << ",\"wall_ns\":" << sample.wall_ns << ",\"workers\":[";
            for (size_t t = 0; t < cpus.size(); ++t) {
                const auto& w = sample.workers[t];
                out << (t ? "," : "") << "{\"cpu\":" << cpus[t] << ",\"cpu_ns\":" << w.cpu_ns << ",\"verified_by_algorithm\":[" << w.count[0] << ',' << w.count[1] << ',' << w.count[2] << "]}";
            }
            out << "]}";
        }
    }
    std::ostringstream medians;
    medians << '{';
    for (int c = 0; c < 4; ++c) {
        auto& times = wall[c];
        require(times.size() == repetitions, "missing timed round");
        std::sort(times.begin(), times.end());
        medians << (c ? "," : "") << std::quoted(labels[c]) << ':' << std::fixed << std::setprecision(1) << (times[3] + times[4]) / 2.0;
    }
    medians << '}';
    out << "],\"median_wall_ns\":" << medians.str() << "}\n";
    const fs::path target = "benchmarks/pq_verify_work_partition.json";
    fs::create_directories(target.parent_path());
    auto tmp = target.string() + "." + std::to_string(getpid()) + ".tmp";
    try {
        std::ofstream file;
        file.exceptions(std::ios::failbit | std::ios::badbit);
        file.open(tmp);
        file << out.str();
        file.close();
        fs::rename(tmp, target);
    } catch (...) {
        std::error_code ignored;
        fs::remove(tmp, ignored);
        throw;
    }
    std::cout << "{\"result\":\"PASS\",\"dataset\":" << std::quoted(target.string()) << ",\"workers\":" << cpus.size() << ",\"median_wall_ns\":" << medians.str() << "}\n";
    return 0;
}
int main() {
    OQS_init();
    try {
        const int rc = benchmark();
        OQS_destroy();
        return rc;
    } catch (const std::exception& e) {
        std::cerr << "Benchmark failed: " << e.what() << '\n';
        OQS_destroy();
        return 1;
    }
}
