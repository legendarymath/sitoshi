// Negotiated relay of stock ML-DSA-44 signatures. Run on Linux with liboqs.
// Each record is CompactSize(payload length) followed by the payload. Both codecs
// preserve the stock signature prefix and the signed digest.
#include <oqs/oqs.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <utility>
#include <vector>

using Byte = std::uint8_t;
using Bytes = std::vector<Byte>;
using std::size_t;
using std::uint64_t;
constexpr unsigned signature_size = 2420, prefix_size = 2336, omega = 80;
constexpr unsigned domain = 1024, samples = 1024, key_count = 16;
using Signature = std::array<Byte, signature_size>;
using Digest = std::array<Byte, 32>;
enum Mode { stock, elias_fano, rice };
constexpr std::array<const char*, 3> names{{"stock", "elias_fano", "rice_k3"}};

void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}
void wire(bool ok) {
    if (!ok) throw std::invalid_argument("invalid ML-DSA hint frame");
}

class View {
    const Byte* first_;
    size_t size_;
    View(const Byte* first, size_t size) : first_(first), size_(size) {}
public:
    View(const Bytes& bytes) : View(bytes.data(), bytes.size()) {}
    View(const Signature& sig) : View(sig.data(), sig.size()) {}
    const Byte* data() const { return first_; }
    size_t size() const { return size_; }
    const Byte* begin() const { return first_; }
    const Byte* end() const { return first_ + size_; }
    Byte operator[](size_t i) const { return first_[i]; }
    View subspan(size_t offset) const {
        wire(offset <= size_);
        return View(first_ + offset, size_ - offset);
    }
};

void set_length(Bytes& frame) {
    const size_t n = frame.size() - 3;
    check(n >= 253 && n <= 65535, "CompactSize fixture range");
    frame[0] = 253;
    frame[1] = static_cast<Byte>(n);
    frame[2] = static_cast<Byte>(n >> 8);
}
View payload(View frame) {
    wire(frame.size() >= 3 && frame[0] == 253);
    const unsigned n = frame[1] | (unsigned(frame[2]) << 8);
    wire(n >= 253 && n == frame.size() - 3);
    return frame.subspan(3);
}

struct Writer {
    Bytes& bytes;
    size_t bit;
    explicit Writer(Bytes& b) : bytes(b), bit(b.size() * 8) {}
    void put(unsigned v, unsigned width) {
        while (width) {
            if (bit / 8 == bytes.size()) bytes.push_back(0);
            const unsigned offset = bit % 8;
            const unsigned take = std::min(width, 8u - offset);
            bytes[bit / 8] |= (v & ((1u << take) - 1)) << offset;
            bit += take;
            width -= take;
            v >>= take;
        }
    }
    void unary(unsigned zeros) {
        bit += zeros;
        bytes.resize((bit + 7) / 8, 0);
        put(1, 1);
    }
};
struct Reader {
    View bytes;
    size_t bit = 0;
    explicit Reader(View input) : bytes(input) {}
    unsigned get(unsigned width) {
        wire(bit + width <= bytes.size() * 8);
        unsigned v = 0, shift = 0;
        while (width) {
            const unsigned offset = bit % 8;
            const unsigned take = std::min(width, 8u - offset);
            v |= ((unsigned(bytes[bit / 8]) >> offset) & ((1u << take) - 1)) << shift;
            bit += take;
            width -= take;
            shift += take;
        }
        return v;
    }
    unsigned unary() {
        unsigned zeros = 0;
        while (bit < bytes.size() * 8) {
            const unsigned offset = bit % 8;
            const unsigned rest = unsigned(bytes[bit / 8]) >> offset;
            if (rest) {
                const unsigned z = static_cast<unsigned>(__builtin_ctz(rest));
                bit += z + 1;
                return zeros + z;
            }
            zeros += 8 - offset;
            bit += 8 - offset;
        }
        throw std::invalid_argument("missing unary terminator");
    }
    void finish() {
        const size_t remaining = bytes.size() * 8 - bit;
        wire(remaining < 8 && get(static_cast<unsigned>(remaining)) == 0);
    }
};

unsigned low_width(unsigned count) {
    if (count == 0) return 0;
    // Callers bound count by omega, so domain / count is nonzero.
    return std::numeric_limits<unsigned>::digits - 1 - __builtin_clz(domain / count);
}
Bytes encode(const Signature& sig, Mode mode) {
    Bytes frame(3);
    if (mode == stock) {
        frame.insert(frame.end(), sig.begin(), sig.end());
    } else {
        std::array<unsigned, omega> pos{};
        unsigned count = 0;
        for (unsigned poly = 0; poly < 4; ++poly) {
            const unsigned end = sig[prefix_size + omega + poly];
            wire(count <= end && end <= omega);
            const unsigned start = count;
            while (count < end) {
                const unsigned x = 256 * poly + sig[prefix_size + count];
                wire(count == start || pos[count - 1] < x);
                pos[count++] = x;
            }
        }
        for (unsigned i = count; i < omega; ++i) wire(sig[prefix_size + i] == 0);
        frame.insert(frame.end(), sig.begin(), sig.begin() + prefix_size);
        frame.push_back(static_cast<Byte>(count));
        Writer out(frame);
        if (mode == rice) {
            unsigned next = 0;
            for (unsigned i = 0; i < count; ++i) {
                const unsigned gap = pos[i] - next;
                out.unary(gap >> 3);
                out.put(gap & 7, 3);
                next = pos[i] + 1;
            }
        } else {
            // All low parts first. End the high stream at its last one bit.
            const unsigned width = low_width(count);
            for (unsigned i = 0; i < count; ++i) out.put(pos[i], width);
            unsigned previous_high = 0;
            for (unsigned i = 0; i < count; ++i) {
                const unsigned high = pos[i] >> width;
                out.unary(high - previous_high);
                previous_high = high;
            }
        }
    }
    set_length(frame);
    return frame;
}

View decode(View frame, Mode mode, Signature& scratch) {
    const View body = payload(frame);
    if (mode == stock) {
        wire(body.size() == signature_size);
        return body;
    }
    wire(body.size() >= prefix_size + 1 && body.size() <= prefix_size + 1 + 128);
    const unsigned count = body[prefix_size];
    wire(count <= omega);
    std::copy_n(body.begin(), prefix_size, scratch.begin());
    std::fill(scratch.begin() + prefix_size, scratch.end(), 0);
    Reader in(body.subspan(prefix_size + 1));
    std::array<unsigned, omega> lows;
    const unsigned width = low_width(count);
    if (mode == elias_fano) {
        for (unsigned i = 0; i < count; ++i) lows[i] = in.get(width);
    }
    unsigned next = 0, high = 0, poly = 0;
    for (unsigned i = 0; i < count; ++i) {
        const unsigned q = in.unary();
        unsigned pos;
        if (mode == rice) {
            pos = next + (q << 3) + in.get(3);
        } else {
            high += q;
            pos = (high << width) | lows[i];
        }
        wire(pos >= next && pos < domain);
        while (poly < pos / 256) scratch[prefix_size + omega + poly++] = static_cast<Byte>(i);
        scratch[prefix_size + i] = static_cast<Byte>(pos % 256);
        next = pos + 1;
    }
    while (poly < 4) scratch[prefix_size + omega + poly++] = static_cast<Byte>(count);
    in.finish();
    return scratch;
}

bool refused(const Bytes& frame, Mode mode) {
    Signature scratch;
    try { decode(frame, mode, scratch); }
    catch (const std::invalid_argument&) { return true; }
    return false;
}
void codec_controls() {
    for (Mode mode : {elias_fano, rice}) {
        for (const auto& positions : std::vector<std::vector<unsigned>>{
                 {}, {0}, {1023}, {0, 7, 8, 255, 256, 511, 512, 767, 768, 1023}}) {
            Signature sig{};
            unsigned n = 0;
            for (unsigned p = 0; p < 4; ++p) {
                while (n < positions.size() && positions[n] / 256 == p) {
                    sig[prefix_size + n] = static_cast<Byte>(positions[n] % 256);
                    ++n;
                }
                sig[prefix_size + omega + p] = static_cast<Byte>(n);
            }
            auto frame = encode(sig, mode);
            Signature scratch;
            decode(frame, mode, scratch);
            check(scratch == sig, "boundary round trip");
            auto extra = frame;
            extra.push_back(0);
            set_length(extra);
            check(refused(extra, mode), "redundant byte accepted");
            frame.pop_back();
            set_length(frame);
            check(refused(frame, mode), "truncated fixture accepted");
        }
        Signature full{};
        for (unsigned i = 0; i < omega; ++i) full[prefix_size + i] = static_cast<Byte>(i);
        std::fill(full.end() - 4, full.end(), omega);
        auto frame = encode(full, mode);
        Signature scratch;
        decode(frame, mode, scratch);
        check(scratch == full, "maximum hint count");
        frame[3 + prefix_size] = omega + 1;
        check(refused(frame, mode), "over-count fixture accepted");
    }
}

uint64_t cpu_ns() {
    timespec ts{};
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread clock");
    return uint64_t(ts.tv_sec) * 1000000000 + ts.tv_nsec;
}
int pin_cpu() {
    cpu_set_t mask;
    CPU_ZERO(&mask);
    check(sched_getaffinity(0, sizeof(mask), &mask) == 0, "get affinity");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &mask)) ++cpu;
    check(cpu < CPU_SETSIZE, "empty affinity");
    CPU_ZERO(&mask);
    CPU_SET(cpu, &mask);
    check(sched_setaffinity(0, sizeof(mask), &mask) == 0, "set affinity");
    return cpu;
}
struct Key { Bytes pk, sk; };
struct Payment { Digest digest{}; std::array<Bytes, 3> frames; };
double median(std::vector<double> v) {
    std::sort(v.begin(), v.end());
    return (v[(v.size() - 1) / 2] + v[v.size() / 2]) / 2;
}
int main() try {
    const int cpu = pin_cpu();
    codec_controls();
    OQS_init();
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg(OQS_SIG_new("ML-DSA-44"), OQS_SIG_free);
    check(alg && alg->length_signature == signature_size && alg->length_public_key == 1312, "ML-DSA-44 parameters");
    std::vector<Key> keys;
    for (unsigned i = 0; i < key_count; ++i) {
        Key k{Bytes(alg->length_public_key), Bytes(alg->length_secret_key)};
        check(OQS_SIG_keypair(alg.get(), k.pk.data(), k.sk.data()) == OQS_SUCCESS, "keygen");
        keys.push_back(std::move(k));
    }
    std::vector<Payment> payments(samples);
    std::array<unsigned, omega + 1> histogram{};
    for (unsigned i = 0; i < samples; ++i) {
        auto& payment = payments[i];
        payment.digest[0] = 0x53;
        payment.digest[30] = static_cast<Byte>(i >> 8);
        payment.digest[31] = static_cast<Byte>(i & 255);
        auto& key = keys[i % key_count];
        Signature sig;
        size_t size = 0;
        check(OQS_SIG_sign(alg.get(), sig.data(), &size, payment.digest.data(), payment.digest.size(), key.sk.data()) == OQS_SUCCESS && size == sig.size(), "sign");
        check(sig.back() <= omega, "stock hint count");
        ++histogram[sig.back()];
        for (Mode mode : {stock, elias_fano, rice}) {
            auto& frame = payment.frames[mode];
            frame = encode(sig, mode);
            Signature scratch;
            const View restored = decode(frame, mode, scratch);
            check(std::equal(restored.begin(), restored.end(), sig.begin(), sig.end()), "stock signature round trip");
            if (i < key_count) {
                Digest changed = payment.digest;
                changed[0] ^= 1;
                check(OQS_SIG_verify(alg.get(), changed.data(), changed.size(), restored.data(), restored.size(), key.pk.data()) != OQS_SUCCESS, "changed payment accepted");
            }
        }
    }
    auto measure = [&](Mode mode) {
        Signature scratch;
        const uint64_t start = cpu_ns();
        for (unsigned i = 0; i < samples; ++i) {
            const auto& p = payments[i];
            const View signature = decode(p.frames[mode], mode, scratch);
            check(OQS_SIG_verify(alg.get(), p.digest.data(), p.digest.size(), signature.data(), signature.size(), keys[i % key_count].pk.data()) == OQS_SUCCESS, "payment verification");
        }
        const uint64_t end = cpu_ns();
        check(end > start, "nonpositive thread CPU time");
        return end - start;
    };
    for (Mode m : {stock, elias_fano, rice}) measure(m);
    std::array<std::array<uint64_t, 3>, 12> rounds{};
    std::array<std::array<int, 3>, 12> orders{};
    std::array<int, 3> order{{0, 1, 2}};
    unsigned round = 0;
    for (unsigned pass = 0; pass < 2; ++pass) {
        do {
            orders[round] = order;
            for (int m : order) rounds[round][m] = measure(static_cast<Mode>(m));
            ++round;
        } while (std::next_permutation(order.begin(), order.end()));
    }
    check(round == rounds.size(), "timing grid");
    std::cout << "{\"schema\":\"sitoshi-mldsa44-hint-gap-relay/1\",\"status\":\"passed\",\"cpu\":" << cpu << ",\"liboqs\":\"" << OQS_version() << "\",\"keys\":" << key_count << ",\"signatures\":" << samples << ",\"hint_count_histogram\":[";
    for (unsigned i = 0; i <= omega; ++i) std::cout << (i ? "," : "") << histogram[i];
    std::cout << "],\"framed_bytes\":[";
    for (unsigned n : {16u, 64u, 256u, 1024u}) {
        std::cout << (n == 16 ? "" : ",") << "{\"signatures\":" << n;
        for (Mode m : {stock, elias_fano, rice}) {
            uint64_t bytes = 0;
            for (unsigned i = 0; i < n; ++i) bytes += payments[i].frames[m].size();
            std::cout << ",\"" << names[m] << "\":" << bytes;
        }
        std::cout << '}';
    }
    std::cout << "],\"timing_columns\":[\"stock\",\"elias_fano\",\"rice_k3\"],\"rounds\":[";
    for (unsigned r = 0; r < round; ++r) {
        const auto& o = orders[r];
        const auto& t = rounds[r];
        std::cout << (r ? "," : "") << "{\"order\":[" << o[0] << ',' << o[1] << ',' << o[2] << "],\"thread_cpu_ns\":[" << t[0] << ',' << t[1] << ',' << t[2] << "]}";
    }
    std::cout << "],\"median_paired_cpu_ratios\":{";
    const Mode pairs[][2] = {{elias_fano, stock}, {rice, stock}, {rice, elias_fano}};
    bool first = true;
    for (const auto& pair : pairs) {
        const Mode candidate = pair[0], reference = pair[1];
        std::vector<double> ratios;
        for (const auto& t : rounds) ratios.push_back(double(t[candidate]) / t[reference]);
        std::cout << (first ? "" : ",") << '"' << names[candidate] << "_to_" << names[reference] << "\":" << median(ratios);
        first = false;
    }
    std::cout << "},\"scope\":\"Fresh keys and synthetic 32-byte payment digests. Each transport record includes its CompactSize length. CPU covers parsing and stock signature verification on one warm Linux thread. The Elias-Fano control uses a high stream ending at the final set bit. Excludes keys on the wire, Bitcoin transaction framing and socket I/O.\"}\n";
    return EXIT_SUCCESS;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return EXIT_FAILURE;
}
