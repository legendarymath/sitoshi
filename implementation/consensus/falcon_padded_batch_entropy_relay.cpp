// Research relay codec for the fixed Falcon-padded-512 signature field.
// Build with C++17, liboqs and OpenSSL libcrypto on Linux.
// All modes start with mode:u8 and count:u16le. Keys and messages are supplied by
// the caller in payment order. The decoder restores the exact stock signatures.
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <memory>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Bytes = std::vector<uint8_t>;
using Batch = std::vector<Bytes>;
using Clock = uint64_t;
using Wide = unsigned __int128;
constexpr size_t width = 666, prefix = 41, degree = 512, max_count = 1024;
constexpr unsigned scale = 4096, lower = 1u << 23;
using Poly = std::array<int, degree>;

void need(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
Clock cpu_ns() {
    timespec t{};
    need(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return uint64_t(t.tv_sec) * 1000000000ull + t.tv_nsec;
}
int pin_cpu() {
    cpu_set_t available, chosen;
    CPU_ZERO(&available);
    need(sched_getaffinity(0, sizeof available, &available) == 0, "get affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) if (CPU_ISSET(i, &available)) {
        CPU_ZERO(&chosen); CPU_SET(i, &chosen);
        need(sched_setaffinity(0, sizeof chosen, &chosen) == 0, "pin CPU");
        return i;
    }
    throw std::runtime_error("empty CPU set");
}
struct Reader {
    const Bytes& data;
    size_t pos = 0;
    unsigned byte() { need(pos < data.size(), "truncated frame"); return data[pos++]; }
};
struct BitsIn {
    Reader& r;
    size_t start;
    unsigned value = 0, left = 0;
    unsigned bit() {
        if (!left) {
            need(r.pos - start < width - prefix, "coefficient field exceeds padded width");
            value = r.byte(); left = 8;
        }
        return (value >> --left) & 1u;
    }
    void finish() const { need((value & ((1u << left) - 1)) == 0, "nonzero final bits"); }
};
Poly read_poly(Reader& r) {
    BitsIn bits{r, r.pos}; Poly p{};
    for (auto& coefficient : p) {
        unsigned negative = bits.bit(), magnitude = 0;
        for (int i = 0; i < 7; ++i) magnitude = 2 * magnitude + bits.bit();
        while (!bits.bit()) { magnitude += 128; need(magnitude <= 2047, "Falcon coefficient range"); }
        need(!negative || magnitude, "negative zero");
        coefficient = negative ? -int(magnitude) : int(magnitude);
    }
    bits.finish(); return p;
}
void write_poly(Bytes& sig, const Poly& p) {
    unsigned value = 0, used = 0;
    auto bit = [&](unsigned b) {
        value = (value << 1) | b;
        if (++used == 8) { sig.push_back(uint8_t(value)); used = value = 0; }
    };
    for (int a : p) {
        unsigned m = unsigned(a < 0 ? -a : a);
        need(m <= 2047, "recovered coefficient range");
        bit(a < 0);
        for (int k = 6; k >= 0; --k) bit((m >> k) & 1);
        for (unsigned k = 0; k < (m >> 7); ++k) bit(0);
        bit(1);
    }
    if (used) sig.push_back(uint8_t(value << (8 - used)));
    need(sig.size() <= width, "recovered signature exceeds padded width");
    sig.resize(width, 0);
}
// Fixed public frequency model. For quotient q, the weight is C(101,51+q).
// Every symbol gets one slot, then exact largest-remainder apportionment fills
// the table. Index breaks ties. There is no training corpus or per-panel table.
struct Model {
    std::array<unsigned,64> f{}, start{};
    std::array<uint8_t,scale> inverse{};
    Model() {
        std::array<Wide,64> weight{}, remainder{};
        Wide choose = 1, total = 0;
        for (unsigned k = 0; k <= 101; ++k) {
            if (k >= 51) { weight[k-51] = choose; total += choose; }
            if (k < 101) choose = choose * (101-k) / (k+1);
        }
        need(total == (Wide(1) << 100), "binomial model");
        std::array<unsigned,64> order{}; std::iota(order.begin(), order.end(), 0);
        unsigned assigned = 0;
        for (unsigned q : order) {
            Wide x = weight[q] * (scale - 64);
            f[q] = 1 + unsigned(x / total); remainder[q] = x % total; assigned += f[q];
        }
        std::stable_sort(order.begin(), order.end(), [&](unsigned a, unsigned b) { return remainder[a] > remainder[b]; });
        for (unsigned i = 0; i < scale - assigned; ++i) ++f[order[i]];
        unsigned offset = 0;
        for (unsigned q = 0; q < 64; ++q) {
            start[q] = offset;
            std::fill_n(inverse.begin() + offset, f[q], uint8_t(q)); offset += f[q];
        }
        need(offset == scale, "frequency sum");
    }
};
void put_state(Bytes& out, unsigned s) {
    for (int i = 0; i < 4; ++i) { out.push_back(uint8_t(s)); s >>= 8; }
}
void entropy_tail(Bytes& out, const Bytes& symbols, const Model& m) {
    unsigned state = lower; Bytes emitted;
    for (auto it = symbols.rbegin(); it != symbols.rend(); ++it) {
        unsigned q = *it, freq = m.f[q];
        while (state >= ((lower / scale) << 8) * freq) {
            emitted.push_back(uint8_t(state)); state >>= 8;
        }
        state = (state / freq) * scale + state % freq + m.start[q];
    }
    put_state(out, state); out.insert(out.end(), emitted.rbegin(), emitted.rend());
}
Bytes encode(unsigned mode, const Batch& batch, const Model& model) {
    need(mode <= 2 && !batch.empty() && batch.size() <= max_count, "encode frame header");
    Bytes out{uint8_t(mode), uint8_t(batch.size()), uint8_t(batch.size() >> 8)}, quotients;
    for (const Bytes& sig : batch) {
        need(sig.size() == width && sig[0] == 0x39, "stock Falcon signature profile");
        if (mode == 0) { out.insert(out.end(), sig.begin(), sig.end()); continue; }
        if (mode == 1) {
            // The last coefficient ends in a one bit, so the last native byte is nonzero.
            size_t end = width;
            while (end > prefix && sig[end-1] == 0) --end;
            out.insert(out.end(), sig.begin(), sig.begin() + end); continue;
        }
        Reader r{sig, prefix}; Poly p = read_poly(r);
        need(std::all_of(sig.begin() + r.pos, sig.end(), [](uint8_t b) { return b == 0; }), "stock padding");
        out.insert(out.end(), sig.begin(), sig.begin() + prefix);
        for (size_t i = 0; i < degree; i += 4) {
            unsigned packed = 0;
            for (size_t j = 0; j < 4; ++j) {
                int a = p[i+j]; unsigned z = a < 0 ? unsigned(-2*a-1) : unsigned(2*a);
                quotients.push_back(uint8_t(z >> 6)); packed = (packed << 6) | (z & 63);
            }
            out.push_back(uint8_t(packed >> 16)); out.push_back(uint8_t(packed >> 8)); out.push_back(uint8_t(packed));
        }
    }
    if (mode == 2) entropy_tail(out, quotients, model);
    return out;
}
Batch decode(const Bytes& wire, size_t expected, const Model& model) {
    Reader r{wire}; unsigned mode = r.byte(), count = r.byte(); count |= r.byte() << 8;
    need(mode <= 2 && count && count <= max_count && count == expected, "decode frame header");
    Batch result(count); Bytes lows;
    for (Bytes& sig : result) {
        for (size_t i = 0; i < prefix; ++i) sig.push_back(uint8_t(r.byte()));
        need(sig[0] == 0x39, "signature header");
        if (mode == 0) { while (sig.size() < width) sig.push_back(uint8_t(r.byte())); }
        if (mode == 1) {
            size_t start = r.pos; read_poly(r);
            sig.insert(sig.end(), wire.begin() + start, wire.begin() + r.pos); sig.resize(width, 0);
        }
        if (mode == 2) {
            for (size_t j = 0; j < degree; j += 4) {
                unsigned v = r.byte() << 16; v |= r.byte() << 8; v |= r.byte();
                for (int k = 18; k >= 0; k -= 6) lows.push_back(uint8_t((v >> k) & 63));
            }
        }
    }
    if (mode == 2) {
        unsigned state = 0;
        for (int i = 0; i < 4; ++i) state |= r.byte() << (8*i);
        need(state >= lower && state < lower * 256u, "initial entropy state");
        size_t i = 0;
        for (Bytes& sig : result) {
            Poly p{};
            for (auto& a : p) {
                unsigned slot = state % scale, q = model.inverse[slot];
                state = model.f[q] * (state / scale) + slot - model.start[q];
                while (state < lower) state = (state << 8) | r.byte();
                unsigned z = (q << 6) | lows[i++]; a = (z & 1) ? -int((z+1)/2) : int(z/2);
            }
            write_poly(sig, p);
        }
        need(state == lower, "terminal entropy state");
    }
    need(r.pos == wire.size(), "trailing frame bytes"); return result;
}
struct Corpus {
    Batch signatures, keys, messages;
    explicit Corpus(OQS_SIG* alg) {
        Batch secret;
        for (int i = 0; i < 16; ++i) {
            keys.emplace_back(alg->length_public_key); secret.emplace_back(alg->length_secret_key);
            need(OQS_SIG_keypair(alg, keys.back().data(), secret.back().data()) == OQS_SUCCESS, "key generation");
        }
        for (size_t i = 0; i < max_count; ++i) {
            std::string label = "Sitoshi/Falcon/relay-fixture/" + std::to_string(i);
            messages.emplace_back(SHA256_DIGEST_LENGTH);
            SHA256(reinterpret_cast<const unsigned char*>(label.data()), label.size(), messages.back().data());
            signatures.emplace_back(alg->length_signature); size_t n = 0;
            need(OQS_SIG_sign(alg, signatures.back().data(), &n, messages.back().data(), messages.back().size(), secret[i%16].data()) == OQS_SUCCESS && n == width, "sign");
        }
        for (auto& sk : secret) OQS_MEM_cleanse(sk.data(), sk.size());
    }
    void verify(OQS_SIG* alg, const Batch& batch) const {
        for (size_t i = 0; i < batch.size(); ++i) {
            const Bytes& m = messages[i]; const Bytes& s = batch[i];
            need(OQS_SIG_verify(alg, m.data(), m.size(), s.data(), s.size(), keys[i%16].data()) == OQS_SUCCESS, "stock verification");
        }
    }
};
std::string digest(const Bytes& bytes) {
    unsigned char h[SHA256_DIGEST_LENGTH]; SHA256(bytes.data(), bytes.size(), h);
    std::ostringstream os; os << std::hex << std::setfill('0');
    for (auto x : h) os << std::setw(2) << unsigned(x);
    return os.str();
}
void reject(const Bytes& wire, size_t n, const Model& model) {
    try { (void)decode(wire, n, model); }
    catch (const std::runtime_error&) { return; }
    throw std::runtime_error("malformed wire accepted");
}
void samples(std::ostream& os, const std::vector<Clock>& v) {
    os << '['; for (size_t i = 0; i < v.size(); ++i) { if (i) os << ','; os << v[i]; } os << ']';
}
void run() {
    int cpu = pin_cpu(); Model model;
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> alg(OQS_SIG_new("Falcon-padded-512"), OQS_SIG_free);
    need(alg && alg->length_signature == width, "Falcon-padded-512 unavailable");
    Corpus corpus(alg.get()); corpus.verify(alg.get(), corpus.signatures);
    const auto& first = corpus.signatures.front();
    need(OQS_SIG_verify(alg.get(), corpus.messages[1].data(), corpus.messages[1].size(), first.data(), first.size(), corpus.keys[0].data()) != OQS_SUCCESS, "changed payment verified");
    std::ostringstream json;
    json << "{\"schema\":1,\"status\":\"verified\",\"liboqs\":\"" << OQS_version() << "\",\"logical_cpu\":" << cpu << ",\"corpus_keys\":16,\"corpus_key_schedule\":\"round robin\",\"scope\":\"Signature fields and three-byte batch header only. Receiver has ordered keys and payment digests. Native liboqs verifies every reconstructed signature. Timings include allocation, exclude network I/O and FE-1 key recovery.\",\"panels\":[";
    bool comma = false;
    for (size_t n : {1,16,64,256,1024}) {
        Batch source(corpus.signatures.begin(), corpus.signatures.begin() + n);
        std::array<Bytes,3> wire; std::array<std::vector<Clock>,3> enc, dec_verify;
        for (unsigned m = 0; m < 3; ++m) {
            wire[m] = encode(m, source, model); auto restored = decode(wire[m], n, model);
            need(restored == source, "byte identity"); corpus.verify(alg.get(), restored);
            Bytes bad = wire[m]; bad.pop_back(); reject(bad, n, model);
            bad = wire[m]; bad.push_back(0); reject(bad, n, model);
            bad = wire[m]; bad[3] ^= 1; reject(bad, n, model);
            reject(wire[m], n+1, model);
        }
        need(wire[0].size() == 3 + n*width, "fixed width accounting");
        auto invalid_state = wire[2]; size_t state_offset = 3 + n*(prefix + degree*6/8);
        std::fill_n(invalid_state.begin() + state_offset, 4, 0); reject(invalid_state, n, model);
        for (unsigned trial = 0; trial < 6; ++trial) for (unsigned step = 0; step < 3; ++step) {
            unsigned m = (trial + (trial < 3 ? step : 2-step)) % 3;
            Clock t0 = cpu_ns(); auto sent = encode(m, source, model); Clock t1 = cpu_ns();
            auto received = decode(sent, n, model); corpus.verify(alg.get(), received); Clock t2 = cpu_ns();
            need(sent == wire[m] && received == source, "timed path drift");
            enc[m].push_back(t1-t0); dec_verify[m].push_back(t2-t1);
        }
        if (comma) json << ',';
        comma = true;
        json << "{\"signatures\":" << n << ",\"fixed_frame_sha256\":\"" << digest(wire[0]) << "\",\"entropy_saved_vs_trimmed_B\":" << int64_t(wire[1].size()) - int64_t(wire[2].size()) << ",\"formats\":[";
        const char* names[] = {"padded", "native_trimmed", "fixed_model_rans"};
        for (unsigned m = 0; m < 3; ++m) {
            if (m) json << ',';
            json << "{\"format\":\"" << names[m] << "\",\"wire_B\":" << wire[m].size() << ",\"encode_thread_cpu_ns\":"; samples(json, enc[m]);
            json << ",\"receive_and_stock_verify_thread_cpu_ns\":"; samples(json, dec_verify[m]); json << '}';
        }
        json << "]}";
    }
    json << "]}"; std::cout << json.str() << '\n';
}
int main() {
    try {
        run();
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
