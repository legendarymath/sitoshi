// Compare two storage layouts for an ordered funding-output lookup.
// Input consists of wallet-ordered outpoints and a transport streaming distinct
// stripped funding bodies in ascending raw txid order. Fixture buffers model
// the external input source. Only the lookup workspace is charged to sizeof.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#include <openssl/sha.h>
#include <openssl/opensslv.h>
#include <sched.h>
#include <time.h>

using Byte = unsigned char;
template<size_t N> using Bytes = std::array<Byte, N>;
using Digest = Bytes<32>;
using Outpoint = Bytes<36>;
using Record = Bytes<40>; // little-endian amount followed by the P2TR output key
using Wire = std::vector<Byte>;
constexpr size_t capacity = 1024;

struct Refusal : std::runtime_error { using std::runtime_error::runtime_error; };
void check(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
void require(bool ok, const char* why) { if (!ok) throw Refusal(why); }

struct Hash {
    SHA256_CTX ctx;
    Hash() { check(SHA256_Init(&ctx) == 1, "SHA256_Init"); }
    void add(const Byte* p, size_t n) { check(SHA256_Update(&ctx, p, n) == 1, "SHA256_Update"); }
    Digest finish() {
        Digest d;
        check(SHA256_Final(d.data(), &ctx) == 1, "SHA256_Final");
        return d;
    }
};
Digest hash(const Byte* p, size_t n) { Hash h; h.add(p, n); return h.finish(); }
Digest hash_again(const Digest& d) { return hash(d.data(), d.size()); }
std::string hex(const Digest& d) {
    const char* digits = "0123456789abcdef";
    std::string result;
    for (Byte b : d) { result += digits[b >> 4]; result += digits[b & 15]; }
    return result;
}

void put_le(Byte* dst, uint64_t v, size_t n) {
    for (size_t i = 0; i < n; ++i) { dst[i] = Byte(v); v >>= 8; }
}
uint64_t get_le(const Byte* src, size_t n) {
    uint64_t v = 0;
    for (size_t i = n; i > 0; --i) v = (v << 8) | src[i-1];
    return v;
}
void append_le(Wire& w, uint64_t v, size_t n) {
    size_t old = w.size(); w.resize(old + n); put_le(w.data() + old, v, n);
}
void append_count(Wire& w, unsigned v) {
    if (v < 253) w.push_back(Byte(v));
    else { w.push_back(253); append_le(w, v, 2); }
}
struct Frame { Digest id; Wire body; };
struct Fixture {
    std::vector<Frame> frames;
    std::vector<Outpoint> requests;
    Digest expected;
    size_t body_bytes = 0;
};
Fixture make_fixture(unsigned parents) {
    Fixture f;
    std::vector<std::pair<Outpoint, Record>> pairs;
    unsigned per_parent = capacity / parents;
    for (unsigned parent = 0; parent < parents; ++parent) {
        Wire body;
        append_le(body, 2, 4); body.push_back(1);
        Bytes<32> prev{}; put_le(prev.data(), parent + 1, 4);
        body.insert(body.end(), prev.begin(), prev.end());
        append_le(body, 0, 4); body.push_back(0); append_le(body, 0xfffffffeU, 4);
        append_count(body, 2 * per_parent);
        size_t first = pairs.size();
        for (unsigned i = 0; i < per_parent; ++i) {
            // Interleave an unrequested script and a requested P2TR output.
            append_le(body, 700, 8); body.push_back(1); body.push_back(0x51);
            Bytes<8> seed{}; put_le(seed.data(), parent, 4); put_le(seed.data()+4, i, 4);
            Digest key = hash(seed.data(), seed.size());
            Record record{};
            put_le(record.data(), 10000ULL + parent * per_parent + i, 8);
            std::copy(key.begin(), key.end(), record.begin()+8);
            body.insert(body.end(), record.begin(), record.begin()+8);
            body.insert(body.end(), {34, 0x51, 32});
            body.insert(body.end(), key.begin(), key.end());
            Outpoint op{}; put_le(op.data()+32, 2*i + 1, 4);
            pairs.emplace_back(op, record);
        }
        append_le(body, 0, 4);
        Digest id = hash_again(hash(body.data(), body.size()));
        for (size_t i = first; i < pairs.size(); ++i)
            std::copy(id.begin(), id.end(), pairs[i].first.begin());
        f.body_bytes += body.size();
        f.frames.push_back({id, std::move(body)});
    }
    std::sort(f.frames.begin(), f.frames.end(), [](const Frame& a, const Frame& b) { return a.id < b.id; });
    std::mt19937 rng(613 + parents);
    std::shuffle(pairs.begin(), pairs.end(), rng);
    Hash oracle;
    for (const auto& pair : pairs) {
        f.requests.push_back(pair.first);
        oracle.add(pair.second.data(), pair.second.size());
    }
    f.expected = oracle.finish();
    return f;
}

// A forward-only cursor. Each consumed span enters the first txid hash once.
struct Reader {
    const Wire& body;
    size_t pos = 0;
    Hash first;
    explicit Reader(const Wire& b) : body(b) {}
    const Byte* take(uint64_t n) {
        require(n <= body.size() - pos, "truncated body");
        const Byte* p = body.data() + pos;
        first.add(p, size_t(n)); pos += size_t(n);
        return p;
    }
    uint64_t count() {
        Byte prefix = *take(1);
        if (prefix < 253) return prefix;
        size_t width = prefix == 253 ? 2 : (prefix == 254 ? 4 : 8);
        uint64_t value = get_le(take(width), width);
        uint64_t minimum = width == 2 ? 253 : (width == 4 ? 65536 : (1ULL << 32));
        require(value >= minimum, "noncanonical CompactSize");
        return value;
    }
};

template<bool reuse> struct Workspace {
    std::array<Bytes<reuse ? 40 : 36>, capacity> requests;
    std::array<Record, reuse ? 0 : capacity> recovered;
    std::array<uint16_t, capacity> order;
    Record& output(size_t i) {
        if constexpr (reuse) return requests[i];
        else return recovered[i];
    }
};
struct Receipt { Digest ordered; size_t bytes; size_t parents; };

template<bool reuse> Receipt lookup(const std::vector<Outpoint>& manifest, const std::vector<Frame>& frames) {
    Workspace<reuse> w;
    size_t n = manifest.size();
    require(n && n <= capacity, "request count");
    for (size_t i = 0; i < n; ++i) {
        std::copy(manifest[i].begin(), manifest[i].end(), w.requests[i].begin());
        w.order[i] = uint16_t(i);
    }
    auto index = [&](size_t i) { return get_le(w.requests[i].data()+32, 4); };
    std::sort(w.order.begin(), w.order.begin()+n, [&](uint16_t a, uint16_t b) {
        int cmp = std::memcmp(w.requests[a].data(), w.requests[b].data(), 32);
        return cmp == 0 ? index(a) < index(b) : cmp < 0;
    });
    for (size_t i = 1; i < n; ++i)
        require(std::memcmp(w.requests[w.order[i-1]].data(), w.requests[w.order[i]].data(), 36) != 0, "duplicate outpoint");
    size_t next = 0, bytes = 0;
    for (const Frame& frame : frames) {
        // Fix the group boundary before any slot is overwritten.
        size_t end = next;
        while (end < n && std::memcmp(w.requests[w.order[end]].data(), frame.id.data(), 32) == 0) ++end;
        require(next < end, "unexpected parent");
        Reader r(frame.body);
        r.take(4);
        uint64_t inputs = r.count();
        require(inputs > 0, "stripped inputs required");
        for (uint64_t i = 0; i < inputs; ++i) { r.take(36); r.take(r.count()); r.take(4); }
        uint64_t outputs = r.count();
        for (uint64_t vout = 0; vout < outputs; ++vout) {
            const Byte* amount = r.take(8);
            uint64_t length = r.count();
            const Byte* script = r.take(length);
            if (next == end || index(w.order[next]) != vout) continue;
            require(length == 34 && script[0] == 0x51 && script[1] == 32, "selected output type");
            Record& dest = w.output(w.order[next++]);
            std::copy_n(amount, 8, dest.begin()); std::copy_n(script+2, 32, dest.begin()+8);
        }
        require(next == end, "missing output");
        r.take(4);
        require(r.pos == frame.body.size(), "trailing bytes");
        require(hash_again(r.first.finish()) == frame.id, "funding txid");
        bytes += r.pos;
    }
    require(next == n, "missing parent");
    // The caller can receive a result only after every funding txid passes.
    Hash released;
    for (size_t i = 0; i < n; ++i) released.add(w.output(i).data(), 40);
    return {released.finish(), bytes, frames.size()};
}

void expect_refusal(const Fixture& f, const char* why) {
    for (bool reuse : {false, true}) {
        try {
            if (reuse) lookup<true>(f.requests, f.frames);
            else lookup<false>(f.requests, f.frames);
        } catch (const Refusal& e) {
            check(std::string(e.what()) == why, "incorrect refusal reason");
            continue;
        }
        throw std::runtime_error(std::string("unexpected acceptance: ") + why);
    }
}
void negative_checks() {
    const Fixture clean = make_fixture(16);
    Fixture bad = clean;
    bad.frames.back().body.back() ^= 1; expect_refusal(bad, "funding txid");
    bad = clean; bad.frames.back().body.pop_back(); expect_refusal(bad, "truncated body");
    bad = clean; bad.frames.pop_back(); expect_refusal(bad, "missing parent");
    bad = clean; std::swap(bad.frames[0], bad.frames[1]); expect_refusal(bad, "unexpected parent");
    bad = clean; bad.requests.back() = bad.requests.front(); expect_refusal(bad, "duplicate outpoint");
    bad = clean; put_le(bad.requests[0].data()+32, 0xffffffffU, 4); expect_refusal(bad, "missing output");
    bad = clean; put_le(bad.requests[0].data()+32, 0, 4); expect_refusal(bad, "selected output type");
}
uint64_t cpu_ns() {
    timespec ts; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread clock");
    return uint64_t(ts.tv_sec)*1000000000ULL + ts.tv_nsec;
}
int pin_cpu() {
    cpu_set_t allowed; CPU_ZERO(&allowed);
    check(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "read affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) if (CPU_ISSET(cpu, &allowed)) {
        cpu_set_t one; CPU_ZERO(&one); CPU_SET(cpu, &one);
        check(sched_setaffinity(0, sizeof one, &one) == 0, "pin CPU");
        return cpu;
    }
    throw std::runtime_error("empty CPU set");
}
int main() try {
    int cpu = pin_cpu(); negative_checks();
    std::cout << "{\"schema\":\"sitoshi/sweep-outpoint-reuse/1\",\"cpu\":" << cpu
              << ",\"compiler\":\"" << __VERSION__ << "\",\"openssl_headers\":\"" << OPENSSL_VERSION_TEXT
              << "\",\"scope\":\"Synthetic stripped funding bodies, externally txid-sorted. Fixed workspace excludes external transport, hash contexts, call stack and firmware. CPU includes manifest import, sort, parse, txid checks and ordered receipt.\",\"rows\":[";
    bool first = true;
    for (unsigned parents : {1U, 16U, 1024U}) {
        Fixture f = make_fixture(parents);
        for (int round = -1; round < 8; ++round) {
            for (int position = 0; position < 2; ++position) {
                bool reuse = (position + round + 1) % 2 != 0;
                uint64_t start = cpu_ns();
                Receipt receipt = reuse ? lookup<true>(f.requests, f.frames) : lookup<false>(f.requests, f.frames);
                uint64_t elapsed = cpu_ns() - start;
                check(receipt.ordered == f.expected, "wallet order or recovered record mismatch");
                check(receipt.bytes == f.body_bytes && receipt.parents == parents, "body accounting");
                if (round < 0) continue;
                size_t bytes = reuse ? sizeof(Workspace<true>) : sizeof(Workspace<false>);
                if (!first) std::cout << ',';
                first = false;
                std::cout << "{\"parents\":" << parents << ",\"requests\":" << f.requests.size()
                          << ",\"layout\":\"" << (reuse ? "reuse" : "separate") << "\",\"round\":" << round
                          << ",\"position\":" << position << ",\"thread_cpu_ns\":" << elapsed
                          << ",\"fixed_workspace_bytes\":" << bytes << ",\"workspace_within_64_kib\":" << (bytes <= 65536 ? "true" : "false")
                          << ",\"funding_bytes_hashed\":" << receipt.bytes << ",\"ordered_records_sha256\":\"" << hex(receipt.ordered) << "\"}";
            }
        }
    }
    std::cout << "],\"refusal_cases_per_layout\":7,\"result\":\"PASS\"}\n";
    return 0;
} catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
