// Compare three transport representations of the same stock ML-DSA-44 signatures.
// A peer has already selected one representation for the stream. Each signature
// is a CompactSize-prefixed item. Reconstruction precedes stock verification.
#include <oqs/oqs.h>
#include <sched.h>
#include <sys/utsname.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = uint8_t;
using Bytes = std::vector<Byte>;
constexpr unsigned prefix = 2336, omega = 80, polys = 4, universe = 1024;
constexpr unsigned stock_size = prefix + omega + polys;
constexpr unsigned key_count = 16, corpus_size = 1024;
using Stock = std::array<Byte, stock_size>;
using Message = std::array<Byte, 32>;

enum Mode { stock, trimmed, elias_fano };
const char* names[] = {"stock", "trimmed", "elias_fano"};

void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

struct Hints {
    std::array<unsigned, omega> points{};
    unsigned count = 0;
};

Hints read_stock_hints(const Stock& sig) {
    Hints hints;
    for (unsigned p = 0; p < polys; ++p) {
        unsigned end = sig[prefix + omega + p];
        unsigned start = hints.count;
        require(start <= end && end <= omega, "invalid stock delimiter");
        for (unsigned j = start; j < end; ++j) {
            Byte coefficient = sig[prefix + j];
            require(j == start || sig[prefix + j - 1] < coefficient, "unordered stock hints");
            hints.points[hints.count++] = 256 * p + coefficient;
        }
    }
    for (unsigned j = hints.count; j < omega; ++j)
        require(sig[prefix + j] == 0, "nonzero stock padding");
    return hints;
}

struct Layout { unsigned low_width, high_bits, bits; };

Layout layout(unsigned count) {
    require(count <= omega, "hint count exceeds stock capacity");
    if (count == 0) return {0, 0, 0};
    unsigned width = 0;
    while ((1u << (width + 1)) * count <= universe) ++width;
    unsigned high_bits = ((universe - 1) >> width) + count;
    return {width, high_bits, count * width + high_bits};
}

void set_bit(Byte* data, unsigned bit) { data[bit / 8] |= Byte(1u << (bit % 8)); }
unsigned get_bit(const Byte* data, unsigned bit) { return (data[bit / 8] >> (bit % 8)) & 1u; }

Bytes encode(const Stock& sig, Mode mode) {
    if (mode == stock) return Bytes(sig.begin(), sig.end());
    Hints hints = read_stock_hints(sig);
    Bytes out(sig.begin(), sig.begin() + prefix);
    if (mode == trimmed) {
        out.insert(out.end(), sig.begin() + prefix, sig.begin() + prefix + hints.count);
        out.insert(out.end(), sig.end() - polys, sig.end());
        return out;
    }
    // The count fixes the low width and both stream lengths. Low bits are
    // little-endian. In the upper bitmap, point i sets (point >> width) + i.
    Layout l = layout(hints.count);
    out.push_back(Byte(hints.count));
    out.resize(prefix + 1 + (l.bits + 7) / 8, 0);
    Byte* data = out.data() + prefix + 1;
    for (unsigned i = 0; i < hints.count; ++i) {
        unsigned value = hints.points[i];
        for (unsigned b = 0; b < l.low_width; ++b)
            if ((value >> b) & 1u) set_bit(data, i * l.low_width + b);
        set_bit(data, hints.count * l.low_width + (value >> l.low_width) + i);
    }
    return out;
}

void expand(const Bytes& wire, Mode mode, Stock& out) {
    require(mode == trimmed || mode == elias_fano, "unknown packed mode");
    require(wire.size() > prefix && wire.size() <= stock_size, "invalid packed length");
    std::copy_n(wire.data(), prefix, out.data());
    std::fill(out.begin() + prefix, out.end(), 0);
    if (mode == trimmed) {
        require(wire.size() >= prefix + polys, "truncated delimiters");
        unsigned count = wire.size() - prefix - polys;
        require(count == wire.back() && count <= omega, "trim count mismatch");
        std::copy_n(wire.data() + prefix, count, out.data() + prefix);
        std::copy(wire.end() - polys, wire.end(), out.end() - polys);
        (void)read_stock_hints(out);
        return;
    }
    unsigned count = wire[prefix];
    Layout l = layout(count);
    require(wire.size() == prefix + 1 + (l.bits + 7) / 8, "Elias-Fano length mismatch");
    const Byte* data = wire.data() + prefix + 1;
    if (l.bits % 8) require((wire.back() >> (l.bits % 8)) == 0, "nonzero final padding");
    unsigned seen = 0, previous = 0;
    for (unsigned pos = 0; pos < l.high_bits; ++pos) {
        if (!get_bit(data, count * l.low_width + pos)) continue;
        require(seen < count, "extra upper bit");
        unsigned value = (pos - seen) << l.low_width;
        for (unsigned b = 0; b < l.low_width; ++b)
            value |= get_bit(data, seen * l.low_width + b) << b;
        require(value < universe && (seen == 0 || previous < value), "invalid hint position");
        out[prefix + seen] = Byte(value % 256);
        ++out[prefix + omega + value / 256];
        previous = value;
        ++seen;
    }
    require(seen == count, "missing upper bit");
    auto first_end = out.begin() + prefix + omega;
    std::partial_sum(first_end, out.end(), first_end);
}

void must_reject(const Bytes& wire, Mode mode) {
    Stock recovered;
    try { expand(wire, mode, recovered); }
    catch (const std::runtime_error&) { return; }
    throw std::runtime_error("invalid transport accepted");
}

void check_codec() {
    for (unsigned count = 0; count <= omega; ++count) {
        for (unsigned pattern = 0; pattern < 3; ++pattern) {
            Stock sample{};
            for (unsigned i = 0; i < count; ++i) {
                unsigned point = i;
                if (pattern == 1) point = universe - count + i;
                if (pattern == 2 && count > 1) point = i * (universe - 1) / (count - 1);
                sample[prefix + i] = Byte(point % 256);
                for (unsigned p = point / 256; p < polys; ++p) ++sample[prefix + omega + p];
            }
            for (Mode mode : {trimmed, elias_fano}) {
                Bytes wire = encode(sample, mode);
                Stock recovered;
                expand(wire, mode, recovered);
                require(sample == recovered, "boundary round trip");
                Bytes extra = wire;
                extra.push_back(0);
                must_reject(extra, mode);
                wire.pop_back();
                must_reject(wire, mode);
            }
        }
    }
    Stock one{};
    std::fill(one.end() - polys, one.end(), 1);
    Bytes wire = encode(one, elias_fano);
    wire.back() |= 0x80;
    must_reject(wire, elias_fano);
    wire = encode(one, elias_fano);
    std::fill(wire.begin() + prefix + 1, wire.end(), 0);
    must_reject(wire, elias_fano);
    wire[prefix] = omega + 1;
    must_reject(wire, elias_fano);
}

int pin_cpu() {
    cpu_set_t allowed, only;
    CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read CPU affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &allowed)) continue;
        CPU_ZERO(&only);
        CPU_SET(cpu, &only);
        require(sched_setaffinity(0, sizeof(only), &only) == 0, "pin verifier thread");
        return cpu;
    }
    throw std::runtime_error("no allowed CPU");
}

uint64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "read thread CPU clock");
    return uint64_t(t.tv_sec) * 1000000000ull + t.tv_nsec;
}

struct Key { Bytes pk, sk; };
struct Record { unsigned key; Message msg{}; std::array<Bytes, 3> wire; };

size_t framed_bytes(const std::vector<Record>& records, unsigned n, Mode mode) {
    Bytes stream;
    for (unsigned i = 0; i < n; ++i) {
        const Bytes& body = records[i].wire[mode];
        require(body.size() >= 253 && body.size() <= 65535, "CompactSize form changed");
        stream.push_back(253);
        stream.push_back(Byte(body.size() & 255));
        stream.push_back(Byte(body.size() >> 8));
        stream.insert(stream.end(), body.begin(), body.end());
    }
    return stream.size();
}

uint64_t verify_panel(const OQS_SIG* alg, const std::vector<Key>& keys,
                      const std::vector<Record>& records, Mode mode) {
    Stock restored;
    uint64_t begin = cpu_ns();
    for (const Record& r : records) {
        const Bytes& item = r.wire[mode];
        const Byte* sig = item.data();
        if (mode != stock) {
            expand(item, mode, restored);
            sig = restored.data();
        }
        require(OQS_SIG_verify(alg, r.msg.data(), r.msg.size(), sig, stock_size,
                               keys[r.key].pk.data()) == OQS_SUCCESS, "panel verification failed");
    }
    return cpu_ns() - begin;
}

double median(std::vector<double> values) {
    std::sort(values.begin(), values.end());
    size_t n = values.size();
    return (values[(n - 1) / 2] + values[n / 2]) / 2;
}

void run() {
    int cpu = pin_cpu();
    check_codec();
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg(OQS_SIG_new("ML-DSA-44"), OQS_SIG_free);
    require(alg && alg->length_signature == stock_size && alg->length_public_key == 1312,
            "ML-DSA-44 unavailable or unexpected dimensions");
    std::vector<Key> keys(key_count);
    for (Key& key : keys) {
        key.pk.resize(alg->length_public_key);
        key.sk.resize(alg->length_secret_key);
        require(OQS_SIG_keypair(alg.get(), key.pk.data(), key.sk.data()) == OQS_SUCCESS, "keygen");
    }
    std::vector<Record> records(corpus_size);
    std::array<unsigned, omega + 1> histogram{};
    for (unsigned i = 0; i < records.size(); ++i) {
        Record& r = records[i];
        r.key = i % key_count;
        const char label[] = "Sitoshi hint relay";
        std::memcpy(r.msg.data(), label, sizeof(label) - 1);
        r.msg[30] = Byte(i >> 8);
        r.msg[31] = Byte(i & 255);
        Stock sig;
        size_t len = 0;
        require(OQS_SIG_sign(alg.get(), sig.data(), &len, r.msg.data(), r.msg.size(),
                             keys[r.key].sk.data()) == OQS_SUCCESS && len == sig.size(), "sign");
        ++histogram[read_stock_hints(sig).count];
        for (Mode mode : {stock, trimmed, elias_fano}) {
            r.wire[mode] = encode(sig, mode);
            if (mode == stock) continue;
            Stock restored;
            expand(r.wire[mode], mode, restored);
            require(restored == sig && encode(restored, mode) == r.wire[mode], "live round trip");
        }
        if (i < key_count) {
            Message changed = r.msg;
            changed[0] ^= 1;
            require(OQS_SIG_verify(alg.get(), changed.data(), changed.size(), sig.data(), len,
                                   keys[r.key].pk.data()) != OQS_SUCCESS, "changed message accepted");
        }
    }
    for (Key& key : keys) OQS_MEM_cleanse(key.sk.data(), key.sk.size());
    std::array<Mode, 3> order = {stock, trimmed, elias_fano};
    for (Mode mode : order) (void)verify_panel(alg.get(), keys, records, mode);
    struct Round { std::array<Mode, 3> order; std::array<uint64_t, 3> ns{}; };
    std::vector<Round> rounds;
    for (unsigned repeat = 0; repeat < 2; ++repeat) {
        do {
            Round round{order};
            for (Mode mode : order) round.ns[mode] = verify_panel(alg.get(), keys, records, mode);
            rounds.push_back(round);
        } while (std::next_permutation(order.begin(), order.end()));
    }
    utsname host{};
    require(uname(&host) == 0, "read host architecture");
    std::cout << "{\"schema\":\"sitoshi-mldsa44-hint-relay/1\",\"status\":\"passed\","
              << "\"arch\":\"" << host.machine << "\",\"liboqs\":\"" << OQS_version()
              << "\",\"cpu\":" << cpu << ",\"keys\":" << keys.size() << ",\"signatures\":"
              << records.size() << ",\"hint_count_histogram\":{";
    bool comma = false;
    for (unsigned h = 0; h <= omega; ++h) if (histogram[h]) {
        if (comma) std::cout << ',';
        std::cout << '\"' << h << "\":" << histogram[h];
        comma = true;
    }
    std::cout << "},\"framed_bytes\":[";
    for (unsigned n : {16u, 64u, 256u, 1024u}) {
        if (n != 16) std::cout << ',';
        std::cout << "{\"signatures\":" << n;
        for (Mode mode : order)
            std::cout << ",\"" << names[mode] << "\":" << framed_bytes(records, n, mode);
        std::cout << '}';
    }
    std::cout << "],\"rounds\":[";
    for (size_t i = 0; i < rounds.size(); ++i) {
        if (i) std::cout << ',';
        const Round& r = rounds[i];
        std::cout << "{\"order\":[\"" << names[r.order[0]] << "\",\"" << names[r.order[1]]
                  << "\",\"" << names[r.order[2]] << "\"],\"panel_cpu_ns\":{";
        for (Mode mode : order) {
            if (mode != stock) std::cout << ',';
            std::cout << '\"' << names[mode] << "\":" << r.ns[mode];
        }
        std::cout << "}}";
    }
    std::cout << "],\"median_paired_cpu_ratio_to_stock\":{";
    for (Mode mode : {trimmed, elias_fano}) {
        std::vector<double> ratios;
        for (const Round& r : rounds) ratios.push_back(double(r.ns[mode]) / r.ns[stock]);
        if (mode != trimmed) std::cout << ',';
        std::cout << '\"' << names[mode] << "\":" << median(ratios);
    }
    std::cout << "},\"scope\":\"Fresh keys and stock signatures on distinct synthetic 32-byte messages. Byte panels are nested prefixes of one corpus. Framing includes each CompactSize length and assumes a negotiated mode. Warm single-thread CPU covers complete hint reconstruction and stock signature verification from resident item bodies. Handshake, network I/O, CompactSize parsing, sighash construction and block validation are outside the timer.\"}\n";
}

int main() {
    try { run(); return 0; }
    catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
