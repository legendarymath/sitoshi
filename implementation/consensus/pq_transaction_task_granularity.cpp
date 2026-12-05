// Measure how transaction task boundaries affect independent native PQ checks.
// Run the executable to emit a JSON receipt. Arguments and fixture files are unnecessary.
#include <oqs/oqs.h>
#include <pthread.h>
#include <sched.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <bitset>
#include <cctype>
#include <chrono>
#include <condition_variable>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <mutex>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>

namespace {
constexpr int workers = 4, algorithms = 3, checks = 96, rounds = 8;
using Clock = std::chrono::steady_clock;
using Bytes = std::vector<uint8_t>;
using Handle = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
using Handles = std::vector<Handle>;
using Names = std::array<std::string, algorithms>;
using Layout = std::array<int, workers>;
const std::array<Layout, 2> layouts = {{{24, 24, 24, 24}, {69, 9, 9, 9}}};

void require(bool ok, const std::string& message) {
    if (!ok) throw std::runtime_error(message);
}

std::string normalized(const std::string& name) {
    std::string result;
    for (unsigned char c : name) if (std::isalnum(c)) result += char(std::tolower(c));
    return result;
}

Names provider_names() {
    Names names{};
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char* name = OQS_SIG_alg_identifier(i);
        if (!name || !OQS_SIG_alg_is_enabled(name)) continue;
        const auto n = normalized(name);
        if (n == "mldsa44") names[0] = name;
        if (n == "falconpadded512") names[1] = name;
        if (n == "slhdsapuresha2128s" || n == "slhdsasha2128s" || n == "slhdsasha2128spure") names[2] = name;
    }
    for (int k = 0; k < algorithms; ++k) require(!names[k].empty(), "missing liboqs algorithm at index " + std::to_string(k));
    return names;
}

Handles handles_for(const Names& names) {
    Handles result;
    for (const auto& name : names) {
        result.emplace_back(OQS_SIG_new(name.c_str()), &OQS_SIG_free);
        require(bool(result.back()), "cannot open " + name);
    }
    return result;
}

struct Check { std::array<uint8_t, 32> digest{}; Bytes signature; };
struct Fixture { std::array<Bytes, algorithms> public_keys; std::array<Check, checks> jobs; };

Fixture make_fixture(const Names& names) {
    auto handles = handles_for(names);
    Fixture f;
    std::mt19937 rng(582);
    for (auto& job : f.jobs) for (auto& byte : job.digest) byte = static_cast<uint8_t>(rng());
    const std::array<size_t, algorithms> signature_lengths = {2420, 666, 7856};
    for (int k = 0; k < algorithms; ++k) {
        auto* h = handles[k].get();
        auto& pk = f.public_keys[k];
        pk.resize(h->length_public_key);
        Bytes sk(h->length_secret_key);
        require(OQS_SIG_keypair(h, pk.data(), sk.data()) == OQS_SUCCESS, "key generation failed");
        for (int i = k; i < checks; i += algorithms) {
            auto& job = f.jobs[i];
            job.signature.resize(h->length_signature);
            size_t len = 0;
            require(OQS_SIG_sign(h, job.signature.data(), &len, job.digest.data(), job.digest.size(), sk.data()) == OQS_SUCCESS, "sign failed");
            require(len == signature_lengths[k], "unexpected signature length for " + names[k]);
            job.signature.resize(len);
            auto wrong = job.digest;
            wrong[0] ^= 1;
            require(OQS_SIG_verify(h, wrong.data(), wrong.size(), job.signature.data(), len, pk.data()) != OQS_SUCCESS, "changed digest accepted");
        }
        OQS_MEM_cleanse(sk.data(), sk.size());
    }
    return f;
}

int topology(int cpu, const char* field) {
    std::ifstream in("/sys/devices/system/cpu/cpu" + std::to_string(cpu) + "/topology/" + field);
    int value = -1;
    in >> value;
    return value;
}

Layout choose_cpus() {
    cpu_set_t allowed;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "cannot read CPU affinity");
    Layout selected{};
    std::set<std::pair<int, int>> cores;
    int count = 0;
    for (int cpu = 0; cpu < CPU_SETSIZE && count < workers; ++cpu) {
        if (!CPU_ISSET(cpu, &allowed)) continue;
        const int package = topology(cpu, "physical_package_id"), core = topology(cpu, "core_id");
        if (package >= 0 && core >= 0 && cores.emplace(package, core).second) selected[count++] = cpu;
    }
    require(count == workers, "four distinct allowed cores with Linux topology are required");
    return selected;
}

using Task = std::pair<int, int>;
std::vector<Task> make_tasks(const Layout& layout, bool split) {
    std::vector<Task> tasks;
    int begin = 0;
    for (int length : layout) {
        const int end = begin + length;
        while (begin < end) {
            const int next = split ? std::min(begin + 6, end) : end;
            tasks.emplace_back(begin, next);
            begin = next;
        }
    }
    require(begin == checks, "layout does not cover fixture");
    return tasks;
}

struct Outcome {
    std::bitset<checks> seen;
    int verified = 0;
    bool pinned = false;
    Clock::time_point finished;
};
struct Sample { long long wall_ns; Layout per_worker; };

Sample measure(const Fixture& f, std::array<Handles, workers>& handles, const Layout& cpus,
               const std::vector<Task>& tasks) {
    std::array<Outcome, workers> results{};
    std::vector<std::thread> pool;
    std::atomic<size_t> cursor{0};
    std::mutex mutex;
    std::condition_variable cv;
    int ready = 0;
    bool start = false;
    for (int w = 0; w < workers; ++w) {
        pool.emplace_back([&, w] {
            Outcome local{};
            cpu_set_t mask;
            CPU_ZERO(&mask);
            CPU_SET(cpus[w], &mask);
            local.pinned = pthread_setaffinity_np(pthread_self(), sizeof(mask), &mask) == 0;
            {
                std::unique_lock<std::mutex> lock(mutex);
                ++ready;
                cv.notify_all();
                cv.wait(lock, [&] { return start; });
            }
            for (;;) {
                const auto t = cursor.fetch_add(1, std::memory_order_relaxed);
                if (t >= tasks.size()) break;
                for (int i = tasks[t].first; i < tasks[t].second; ++i) {
                    const int k = i % algorithms;
                    const auto& j = f.jobs[i];
                    const auto ok = OQS_SIG_verify(handles[w][k].get(), j.digest.data(), j.digest.size(), j.signature.data(), j.signature.size(), f.public_keys[k].data());
                    local.verified += ok == OQS_SUCCESS;
                    local.seen.set(i);
                }
            }
            local.finished = Clock::now();
            results[w] = local;
        });
    }
    Clock::time_point begin;
    {
        std::unique_lock<std::mutex> lock(mutex);
        cv.wait(lock, [&] { return ready == workers; });
        begin = Clock::now();
        start = true;
    }
    cv.notify_all();
    for (auto& thread : pool) thread.join();
    std::bitset<checks> covered;
    Sample sample{};
    for (int w = 0; w < workers; ++w) {
        const auto& r = results[w];
        require(r.pinned && r.verified == int(r.seen.count()) && (covered & r.seen).none(), "affinity, verification or coverage failure");
        covered |= r.seen;
        sample.per_worker[w] = r.verified;
        const long long ns = std::chrono::duration_cast<std::chrono::nanoseconds>(r.finished - begin).count();
        sample.wall_ns = std::max(sample.wall_ns, ns);
    }
    require(covered.all() && sample.wall_ns > 0, "incomplete sample");
    return sample;
}

template<class T, size_t N> void numbers(const std::array<T, N>& a) {
    std::cout << '[';
    for (size_t i = 0; i < N; ++i) std::cout << (i ? "," : "") << a[i];
    std::cout << ']';
}

void run() {
    const auto names = provider_names();
    const auto cpus = choose_cpus();
    const auto fixture = make_fixture(names);
    std::array<Handles, workers> contexts;
    for (auto& h : contexts) h = handles_for(names);
    std::array<std::array<std::vector<Task>, 2>, 2> plans;
    for (int l = 0; l < 2; ++l) for (int s = 0; s < 2; ++s) {
        plans[l][s] = make_tasks(layouts[l], s != 0);
        measure(fixture, contexts, cpus, plans[l][s]);
    }
    std::cout << "{\"schema_version\":1,\"fixture_seed\":582,\"scope\":\"Independent liboqs checks on prepared 32-byte messages; modeled transaction boundaries. Clock covers worker wakeup through last completion.\",\"liboqs\":" << std::quoted(OQS_version()) << ",\"algorithms\":[";
    for (int i = 0; i < algorithms; ++i) std::cout << (i ? "," : "") << std::quoted(names[i]);
    std::cout << "],\"logical_cpus\":";
    numbers(cpus);
    std::cout << ",\"changed_digests_refused\":" << checks << ",\"samples\":[";
    bool first = true;
    for (int r = 0; r < rounds; ++r) for (int a = 0; a < 2; ++a) for (int b = 0; b < 2; ++b) {
        const int l = a ^ ((r / 2) % 2), s = b ^ (r % 2);
        const auto sample = measure(fixture, contexts, cpus, plans[l][s]);
        std::cout << (first ? "" : ",") << "{\"round\":" << r << ",\"layout\":";
        numbers(layouts[l]);
        std::cout << ",\"mode\":\"" << (s ? "up_to_six" : "whole_transaction") << "\",\"tasks\":" << plans[l][s].size() << ",\"wall_ns\":" << sample.wall_ns << ",\"verified_by_worker\":";
        numbers(sample.per_worker);
        std::cout << '}';
        first = false;
    }
    std::cout << "]}\n";
}
} // namespace

int main() {
    try {
        OQS_init();
        run();
        OQS_destroy();
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
