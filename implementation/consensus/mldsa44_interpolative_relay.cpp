// Optional ML-DSA-44 signature transport. Each frame carries a CompactSize
// payload length. Peers select the codec out of band. The verifier always
// consumes standard signature bytes. Build with C++14, liboqs and pthread.
#include <oqs/oqs.h>
#include <sched.h>
#include <time.h>
#include <sys/utsname.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

namespace {
using Byte = uint8_t;
constexpr int prefix = 2336, omega = 80, degrees = 1024;
constexpr int sig_size = prefix + omega + 4, samples = 1024, key_count = 16;
using Signature = std::array<Byte, sig_size>;
using Positions = std::array<int, omega>;
enum Mode { Stock, Rice, Interpolative };
const char* names[] = {"stock", "rice_k3", "interpolative"};

void require(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}
struct Frame {
    std::array<Byte, 2600> data{};
    int size = 0;
};
struct Writer {
    Frame& frame;
    unsigned pending = 0;
    int bits = 0;
    void put(unsigned value, int width) {
        pending = (pending << width) | value;
        bits += width;
        while (bits >= 8) {
            bits -= 8;
            require(frame.size < int(frame.data.size()), "frame capacity");
            frame.data[frame.size++] = Byte(pending >> bits);
        }
        pending &= (1u << bits) - 1;
    }
    void finish() { if (bits) put(0, 8 - bits); }
};
struct Reader {
    const Frame& frame;
    int offset;
    unsigned pending = 0;
    int bits = 0;
    unsigned take(int width) {
        while (bits < width) {
            require(offset < frame.size, "incomplete bit stream");
            pending = (pending << 8) | frame.data[offset++];
            bits += 8;
        }
        bits -= width;
        unsigned value = pending >> bits;
        pending &= (1u << bits) - 1;
        return value;
    }
    void finish() const {
        require(offset == frame.size && pending == 0, "noncanonical tail");
    }
};

// Truncated binary over exactly 'choices' alternatives. Singleton ranges
// consume no bits. choices never exceeds the 1,024 coefficient positions.
int width_for(int choices) {
    return choices == 1 ? 0 : 32 - __builtin_clz(unsigned(choices - 1));
}
void put_choice(Writer& out, int value, int choices) {
    if (choices == 1) return;
    int width = width_for(choices), cutoff = (1 << width) - choices;
    if (value < cutoff) out.put(unsigned(value), width - 1);
    else out.put(unsigned(value + cutoff), width);
}
int get_choice(Reader& in, int choices) {
    if (choices == 1) return 0;
    int width = width_for(choices), cutoff = (1 << width) - choices;
    int value = int(in.take(width - 1));
    if (value < cutoff) return value;
    return 2 * value + int(in.take(1)) - cutoff;
}
void put_range(Writer& out, const Positions& pos, int first, int end, int low, int high) {
    if (first == end) return;
    int mid = (first + end) / 2;
    int smallest = low + mid - first, largest = high - (end - mid - 1);
    int value = pos[mid];
    put_choice(out, value - smallest, largest - smallest + 1);
    put_range(out, pos, first, mid, low, value - 1);
    put_range(out, pos, mid + 1, end, value + 1, high);
}
void get_range(Reader& in, Positions& pos, int first, int end, int low, int high) {
    if (first == end) return;
    int mid = (first + end) / 2;
    int smallest = low + mid - first, largest = high - (end - mid - 1);
    int value = smallest + get_choice(in, largest - smallest + 1);
    pos[mid] = value;
    get_range(in, pos, first, mid, low, value - 1);
    get_range(in, pos, mid + 1, end, value + 1, high);
}

int unpack_hint(const Signature& sig, Positions& pos) {
    int used = 0;
    for (int poly = 0; poly < 4; ++poly) {
        int end = sig[prefix + omega + poly];
        require(used <= end && end <= omega, "hint boundary");
        int previous = -1;
        while (used < end) {
            int coefficient = sig[prefix + used];
            require(coefficient > previous, "unsorted hint");
            pos[used++] = 256 * poly + coefficient;
            previous = coefficient;
        }
    }
    for (int i = used; i < omega; ++i) require(sig[prefix + i] == 0, "hint padding");
    return used;
}
void pack_hint(Signature& sig, const Positions& pos, int count) {
    std::fill(sig.begin() + prefix, sig.end(), 0);
    int i = 0;
    for (int poly = 0; poly < 4; ++poly) {
        while (i < count && pos[i] < (poly + 1) * 256) {
            sig[prefix + i] = Byte(pos[i] % 256);
            ++i;
        }
        sig[prefix + omega + poly] = Byte(i);
    }
    require(i == count, "coefficient range");
}
void encode(Mode mode, const Signature& sig, Frame& frame) {
    frame.size = 3;
    if (mode == Stock) {
        std::memcpy(frame.data.data() + 3, sig.data(), sig_size);
        frame.size += sig_size;
    } else {
        Positions pos;
        int count = unpack_hint(sig, pos);
        std::memcpy(frame.data.data() + 3, sig.data(), prefix);
        frame.size += prefix;
        frame.data[frame.size++] = Byte(count);
        Writer out{frame};
        if (mode == Interpolative) {
            put_range(out, pos, 0, count, 0, degrees - 1);
        } else {
            int previous = -1;
            for (int i = 0; i < count; ++i) {
                int gap = pos[i] - previous - 1;
                for (int q = gap >> 3; q > 0; --q) out.put(0, 1);
                out.put(1, 1);
                out.put(unsigned(gap & 7), 3);
                previous = pos[i];
            }
        }
        out.finish();
    }
    int length = frame.size - 3;
    frame.data[0] = 253;
    frame.data[1] = Byte(length);
    frame.data[2] = Byte(length >> 8);
}
const Byte* decode(Mode mode, const Frame& frame, Signature& scratch) {
    int length = frame.data[1] + 256 * frame.data[2];
    require(frame.data[0] == 253 && length >= 253 && frame.size == length + 3,
            "CompactSize mismatch");
    if (mode == Stock) {
        require(length == sig_size, "stock length");
        return frame.data.data() + 3;
    }
    require(length >= prefix + 1, "missing hint count");
    std::memcpy(scratch.data(), frame.data.data() + 3, prefix);
    int count = frame.data[3 + prefix];
    require(count <= omega, "hint count");
    Reader in{frame, 4 + prefix};
    Positions pos;
    if (mode == Interpolative) {
        get_range(in, pos, 0, count, 0, degrees - 1);
    } else {
        int previous = -1;
        for (int i = 0; i < count; ++i) {
            int gap = 0;
            while (!in.take(1)) {
                gap += 8;
                require(previous + 1 + gap < degrees, "Rice quotient");
            }
            previous += 1 + gap + int(in.take(3));
            require(previous < degrees, "Rice position");
            pos[i] = previous;
        }
    }
    in.finish();
    pack_hint(scratch, pos, count);
    return scratch.data();
}
void test_boundaries() {
    for (int count = 0; count <= omega; ++count) {
        for (int layout = 0; layout < 3; ++layout) {
            Positions pos;
            for (int i = 0; i < count; ++i) {
                if (layout == 0) pos[i] = i;
                else if (layout == 1) pos[i] = degrees - count + i;
                else pos[i] = i * (degrees - 1) / std::max(1, count - 1);
            }
            Signature source{}, scratch;
            pack_hint(source, pos, count);
            for (Mode mode : {Rice, Interpolative}) {
                Frame frame;
                encode(mode, source, frame);
                require(std::memcmp(decode(mode, frame, scratch), source.data(), sig_size) == 0,
                        "boundary round trip");
            }
        }
    }
}
uint64_t cpu_ns() {
    timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + t.tv_nsec;
}
struct Key { std::vector<Byte> pub, secret; };
struct Payment {
    std::array<Byte, 32> message{};
    Signature sig;
    std::array<Frame, 3> frames;
};
struct Timing { uint64_t sender = 0, receiver = 0; };
void run() {
    cpu_set_t allowed, one;
    CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "get affinity");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "empty affinity");
    CPU_ZERO(&one);
    CPU_SET(cpu, &one);
    require(sched_setaffinity(0, sizeof(one), &one) == 0, "pin CPU");
    utsname host;
    require(uname(&host) == 0, "uname");
    test_boundaries();
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> oqs(OQS_SIG_new("ML-DSA-44"), OQS_SIG_free);
    require(oqs && oqs->length_signature == sig_size, "ML-DSA-44 availability or size");
    std::array<Key, key_count> keys;
    for (Key& key : keys) {
        key.pub.resize(oqs->length_public_key);
        key.secret.resize(oqs->length_secret_key);
        require(OQS_SIG_keypair(oqs.get(), key.pub.data(), key.secret.data()) == OQS_SUCCESS, "keygen");
    }
    std::vector<Payment> payments(samples);
    for (int i = 0; i < samples; ++i) {
        Payment& p = payments[i];
        std::memcpy(p.message.data(), "Sitoshi relay bench", 19);
        p.message[30] = Byte(i >> 8);
        p.message[31] = Byte(i);
        size_t size = 0;
        require(OQS_SIG_sign(oqs.get(), p.sig.data(), &size, p.message.data(), p.message.size(),
                            keys[i % key_count].secret.data()) == OQS_SUCCESS && size == sig_size, "sign");
        for (Mode mode : {Stock, Rice, Interpolative}) {
            Signature scratch;
            encode(mode, p.sig, p.frames[mode]);
            const Byte* recovered = decode(mode, p.frames[mode], scratch);
            require(std::memcmp(recovered, p.sig.data(), size) == 0, "payment round trip");
            require(OQS_SIG_verify(oqs.get(), p.message.data(), p.message.size(), recovered, size,
                                  keys[i % key_count].pub.data()) == OQS_SUCCESS, "warm verification");
        }
    }
    // One preallocated sender destination per payment, reused by all codecs.
    // Compare every output after stopping the clock to keep writes observable.
    std::vector<Frame> outbound(samples);
    std::array<std::array<Timing, 3>, 6> timings{};
    std::array<Mode, 3> order{Stock, Rice, Interpolative};
    int round = 0;
    do {
        for (Mode mode : order) {
            uint64_t start = cpu_ns();
            for (int i = 0; i < samples; ++i) encode(mode, payments[i].sig, outbound[i]);
            timings[round][mode].sender = cpu_ns() - start;
            for (int i = 0; i < samples; ++i) {
                const Frame& expected = payments[i].frames[mode];
                require(expected.size == outbound[i].size &&
                        !std::memcmp(expected.data.data(), outbound[i].data.data(), expected.size), "sender output");
            }
            Signature scratch;
            start = cpu_ns();
            for (int i = 0; i < samples; ++i) {
                const Payment& p = payments[i];
                const Byte* bytes = decode(mode, outbound[i], scratch);
                require(OQS_SIG_verify(oqs.get(), p.message.data(), p.message.size(), bytes, sig_size,
                                      keys[i % key_count].pub.data()) == OQS_SUCCESS, "timed verification");
            }
            timings[round][mode].receiver = cpu_ns() - start;
        }
        ++round;
    } while (std::next_permutation(order.begin(), order.end()));
    require(round == 6, "timing orders");
    std::cout << "{\"status\":\"passed\",\"architecture\":\"" << host.machine
              << "\",\"liboqs\":\"" << OQS_version() << "\",\"cpu\":" << cpu
              << ",\"keys\":16,\"signatures\":1024,\"clock\":\"CLOCK_THREAD_CPUTIME_ID\",\"framed_bytes\":[";
    for (int n : {16, 64, 256, 1024}) {
        if (n != 16) std::cout << ',';
        std::cout << "{\"signatures\":" << n;
        for (Mode mode : {Stock, Rice, Interpolative}) {
            int total = 0;
            for (int i = 0; i < n; ++i) total += payments[i].frames[mode].size;
            std::cout << ",\"" << names[mode] << "\":" << total;
        }
        std::cout << '}';
    }
    std::cout << "],\"timings_ns_per_1024\":[";
    order = {Stock, Rice, Interpolative};
    for (int r = 0; r < round; ++r) {
        if (r) std::cout << ',';
        std::cout << "{\"order\":[\"" << names[order[0]] << "\",\"" << names[order[1]]
                  << "\",\"" << names[order[2]] << "\"]";
        for (Mode mode : order) {
            std::cout << ",\"" << names[mode] << "\":{\"encode\":" << timings[r][mode].sender
                      << ",\"receive_verify\":" << timings[r][mode].receiver << '}';
        }
        std::cout << '}';
        std::next_permutation(order.begin(), order.end());
    }
    std::cout << "],\"scope\":\"Negotiated signature-only transport on one warm Linux CPU. All frames include CompactSize. Fresh liboqs keys and synthetic messages. Sender encodes into preallocated memory. Receiver parses and verifies. Network I/O, signing, transaction parsing and consensus charging are outside the timers.\"}\n";
}
} // namespace
int main() {
    try { OQS_init(); run(); return 0; }
    catch (const std::exception& error) { std::cerr << error.what() << '\n'; return 1; }
}
