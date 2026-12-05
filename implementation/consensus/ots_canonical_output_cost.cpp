// SIT-BIP-0413 O4 matching microbenchmark. Linux, C++17, no external libraries.
// Claims arrive in rule evaluation order. The signature binds the amount and
// scriptPubKey at the named index. Digest construction and signature checks
// are outside this benchmark. Unclaimed transaction outputs are permitted.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <sched.h>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using Index = std::size_t;
using Claims = std::vector<Index>;
using Bytes = std::vector<std::uint8_t>;
struct Output {
    std::int64_t sats;
    Bytes script;
    bool operator==(const Output& other) const {
        return sats == other.sats && script == other.script;
    }
    bool operator<(const Output& other) const {
        return std::tie(sats, script) < std::tie(other.sats, other.script);
    }
};
using Outputs = std::vector<Output>;
using Matcher = bool (*)(const Outputs&, const Claims&);

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

bool scan(const Outputs& outputs, const Claims& claims) {
    std::vector<std::uint8_t> used(outputs.size());
    for (Index named : claims) {
        if (named >= outputs.size()) return false;
        Index first = 0;
        while (first < outputs.size() &&
               (used[first] || !(outputs[first] == outputs[named]))) ++first;
        if (first != named) return false;
        used[named] = 1;
    }
    return true;
}

bool indexed(const Outputs& outputs, const Claims& claims) {
    if (claims.empty()) return true;
    const Index none = outputs.size();
    std::vector<Index> previous(outputs.size(), none);
    std::map<Output, Index> last;
    for (Index j = 0; j < outputs.size(); ++j) {
        auto [it, inserted] = last.try_emplace(outputs[j], j);
        if (!inserted) {
            previous[j] = it->second;
            it->second = j;
        }
    }
    // Accepted claims form a prefix of each equal-output group. Extending
    // that prefix requires only the immediate predecessor and a reuse check.
    std::vector<std::uint8_t> used(outputs.size());
    for (Index j : claims) {
        if (j >= outputs.size() || used[j]) return false;
        if (previous[j] != none && !used[previous[j]]) return false;
        used[j] = 1;
    }
    return true;
}

Output payout(Index id) {
    // P2TR-shaped script bytes. Equality here is bytewise and needs no curve operations.
    Bytes script(34, 0x5a);
    script[0] = 0x51;
    script[1] = 32;
    for (unsigned i = 0; i < 4; ++i) script[33-i] = (id >> (8*i)) & 255;
    return {50000, script};
}

void compare_prefixes(const Outputs& outputs, Claims& claims, Index remaining,
                      std::uint64_t& checked) {
    require(scan(outputs, claims) == indexed(outputs, claims), "O4 differential mismatch");
    ++checked;
    if (!remaining) return;
    // Include one out-of-range index as well as every actual output.
    for (Index j = 0; j <= outputs.size(); ++j) {
        claims.push_back(j);
        compare_prefixes(outputs, claims, remaining-1, checked);
        claims.pop_back();
    }
}

std::uint64_t self_test() {
    Output a = payout(0), b = payout(1), c = a;
    ++c.sats;
    Outputs outputs{a, b, c, a};
    for (Matcher match : {scan, indexed}) {
        require(match(outputs, {2,1,0,3}), "distinct amount or script conflated");
        require(match(outputs, {0,3}), "unclaimed unrelated outputs must be allowed");
        require(!match(outputs, {3}), "skipped earlier identical payout");
        require(!match(outputs, {0,0}), "same payout claimed twice");
        require(!match(outputs, {4}), "out-of-range index accepted");
    }
    std::uint64_t checked = 0;
    for (Index n = 0; n <= 4; ++n) {
        for (Index mask = 0; mask < (Index{1} << n); ++mask) {
            Outputs small;
            for (Index j = 0; j < n; ++j) small.push_back((mask >> j) & 1 ? a : b);
            Claims claims;
            compare_prefixes(small, claims, n+1, checked);
        }
    }
    return checked;
}

struct Fixture { Outputs outputs; Claims claims; };
Fixture fixture(Index n, const std::string& kind) {
    Fixture f;
    const Index groups = kind == "identical" ? 1 : kind == "mixed" ? 8 : n;
    std::vector<Index> labels(n);
    for (Index j = 0; j < n; ++j) labels[j] = j % groups;
    std::mt19937 rng(413u + static_cast<unsigned>(n));
    std::shuffle(labels.begin(), labels.end(), rng);
    std::vector<Claims> positions(groups);
    for (Index j = 0; j < n; ++j) {
        f.outputs.push_back(payout(labels[j]));
        positions[labels[j]].push_back(j);
    }
    if (kind == "one_claim") {
        f.claims.push_back(n-1);
    } else {
        std::shuffle(labels.begin(), labels.end(), rng);
        std::vector<Index> next(groups);
        for (Index label : labels) f.claims.push_back(positions[label][next[label]++]);
    }
    require(scan(f.outputs, f.claims) && indexed(f.outputs, f.claims), "invalid timing fixture");
    return f;
}

int pin_cpu() {
    cpu_set_t available, selected;
    CPU_ZERO(&available);
    require(sched_getaffinity(0, sizeof(available), &available) == 0, "read CPU affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &available)) continue;
        CPU_ZERO(&selected);
        CPU_SET(cpu, &selected);
        require(sched_setaffinity(0, sizeof(selected), &selected) == 0, "pin benchmark thread");
        return cpu;
    }
    throw std::runtime_error("empty CPU affinity");
}

std::uint64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "read thread CPU clock");
    return std::uint64_t(t.tv_sec)*1000000000ULL + t.tv_nsec;
}

std::uint64_t batch(Matcher match, const Fixture& f, unsigned repeats) {
    const auto start = cpu_ns();
    for (unsigned i = 0; i < repeats; ++i) {
        // GCC compiler barrier keeps whole-transaction evaluations independent.
        asm volatile("" ::: "memory");
        require(match(f.outputs, f.claims), "valid fixture rejected during timing");
    }
    return cpu_ns() - start;
}

struct Timing {
    unsigned repeats = 1;
    std::vector<std::uint64_t> totals;
};
void print_timing(const Timing& timing) {
    auto sorted = timing.totals;
    std::sort(sorted.begin(), sorted.end());
    std::cout << "{\"evaluations_per_batch\":" << timing.repeats
              << ",\"median_ns_per_evaluation\":" << sorted.at(4)/timing.repeats
              << ",\"batch_thread_cpu_ns\":[";
    for (Index i = 0; i < timing.totals.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << timing.totals[i];
    }
    std::cout << "]}";
}

void measure(Index n, const std::string& kind) {
    const Fixture f = fixture(n, kind);
    const std::array<Matcher,2> methods{scan, indexed};
    std::array<Timing,2> times;
    for (Index k = 0; k < methods.size(); ++k) {
        auto& repeats = times[k].repeats;
        while (batch(methods[k], f, repeats) < 1000000 && repeats < 16384) repeats *= 2;
    }
    for (unsigned round = 0; round < 9; ++round) {
        for (unsigned step = 0; step < 2; ++step) {
            const unsigned k = (round+step)%2;
            times[k].totals.push_back(batch(methods[k], f, times[k].repeats));
        }
    }
    std::cout << "{\"outputs\":" << n << ",\"layout\":\"" << kind
              << "\",\"claims\":" << f.claims.size() << ",\"scan\":";
    print_timing(times[0]);
    std::cout << ",\"indexed\":";
    print_timing(times[1]);
    std::cout << '}';
}

int main() {
    try {
        const auto tests = self_test();
        const int cpu = pin_cpu();
        std::cout << "{\"status\":\"PASS\",\"scope\":\"SIT-BIP-0413 O4 output matching including fresh state construction and destruction\","
                  << "\"compiler\":\"" << __VERSION__ << "\",\"flags\":\"-std=c++17 -O2\",\"cpu\":" << cpu
                  << ",\"differential_cases\":" << tests << ",\"rows\":[";
        bool first = true;
        for (Index n : {16,64,256,1024}) {
            for (const char* kind : {"distinct","identical","mixed","one_claim"}) {
                if (!first) std::cout << ',';
                first = false;
                measure(n, kind);
            }
        }
        std::cout << "]}\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return EXIT_FAILURE;
    }
}
