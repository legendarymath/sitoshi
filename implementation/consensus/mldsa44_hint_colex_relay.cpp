// Negotiated relay profiles for stock ML-DSA-44 signatures. Linux, C++14, liboqs.
// All profiles use the same minimal CompactSize frame. The batch selects the profile.
// Compact bodies retain the 2336-byte prefix and carry a one-byte count. Colex
// uses a little-endian rank of width ceil(log_256(C(1024,count))). Rice uses
// zero-based gaps, unary quotient (zeros then one), and three low bits LSB first.
#include <oqs/oqs.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <vector>

namespace {
using Byte = uint8_t;
using Bytes = std::vector<Byte>;
using Digest = std::array<Byte,32>;
using Signature = std::array<Byte,2420>;
using Positions = std::array<int,80>;
using Integer = std::array<uint32_t,13>;  // most significant limb first
constexpr int prefix = 2336, universe = 1024, limit = 80, samples = 1024;
enum Profile { Stock, Rice, Colex };
const char* names[] = {"stock", "rice_k3", "colex"};
Integer choose[universe+1][limit+1]{};
int widths[limit+1]{};

void require(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}
Integer add(Integer a, const Integer& b) {
    uint64_t carry = 0;
    for (int i = int(a.size())-1; i >= 0; --i) {
        uint64_t sum = uint64_t(a[i]) + b[i] + carry;
        a[i] = uint32_t(sum);
        carry = sum >> 32;
    }
    require(!carry, "binomial table overflow");
    return a;
}
void subtract(Integer& a, const Integer& b) {
    uint64_t borrow = 0;
    for (int i = int(a.size())-1; i >= 0; --i) {
        uint64_t rhs = uint64_t(b[i]) + borrow;
        uint64_t lhs = a[i];
        a[i] = uint32_t(lhs-rhs);
        borrow = lhs < rhs;
    }
    require(!borrow, "rank subtraction underflow");
}
Byte digit(const Integer& a, int i) {
    return Byte(a[a.size()-1-i/4] >> (8*(i%4)));
}
void init_table() {
    Integer one{};
    one.back() = 1;
    for (int n = 0; n <= universe; ++n) {
        choose[n][0] = one;
        for (int j = 1; j <= std::min(n,limit); ++j)
            choose[n][j] = add(choose[n-1][j],choose[n-1][j-1]);
    }
    for (int k = 0; k <= limit; ++k) {
        Integer largest = choose[universe][k];
        subtract(largest,one);
        int w = int(sizeof(Integer));
        while (w && !digit(largest,w-1)) --w;
        widths[k] = w;
    }
}

int stock_positions(const Signature& sig, Positions& p) {
    const Byte* h = sig.data()+prefix;
    int start = 0;
    for (int poly = 0; poly < 4; ++poly) {
        int end = h[limit+poly];
        require(start <= end && end <= limit, "stock hint delimiter");
        for (int i = start; i < end; ++i) {
            require(i == start || h[i-1] < h[i], "stock hint order");
            p[i] = 256*poly+h[i];
        }
        start = end;
    }
    for (int i = start; i < limit; ++i) require(!h[i], "stock hint padding");
    return start;
}
void write_hints(Signature& sig, const Positions& p, int k) {
    Byte* h = sig.data()+prefix;
    std::memset(h,0,limit+4);
    int i = 0;
    for (int poly = 0; poly < 4; ++poly) {
        while (i < k && p[i] < 256*(poly+1)) {
            h[i] = Byte(p[i]);
            ++i;
        }
        h[limit+poly] = Byte(i);
    }
    require(i == k, "position outside universe");
}
void encode_colex(Bytes& out, const Positions& p, int k) {
    Integer rank{};
    for (int i = 0; i < k; ++i) rank = add(rank,choose[p[i]][i+1]);
    for (int i = 0; i < widths[k]; ++i) out.push_back(digit(rank,i));
}
void decode_colex(const Byte* src, size_t len, Positions& p, int k) {
    require(len == size_t(widths[k]), "rank width");
    Integer rank{};
    for (int i = 0; i < widths[k]; ++i)
        rank[rank.size()-1-i/4] |= uint32_t(src[i]) << (8*(i%4));
    require(rank < choose[universe][k], "rank outside cardinality");
    int upper = universe;
    for (int j = k; j > 0; --j) {
        int lo = j-1, hi = upper;
        while (hi-lo > 1) {
            int mid = lo+(hi-lo)/2;
            if (choose[mid][j] <= rank) lo = mid;
            else hi = mid;
        }
        p[j-1] = lo;
        subtract(rank,choose[lo][j]);
        upper = lo;
    }
    require(rank == Integer{}, "unconsumed rank");
}
void encode_rice(Bytes& out, const Positions& p, int k) {
    unsigned bits = 0;
    auto put = [&](unsigned value) {
        if (!(bits%8)) out.push_back(0);
        out.back() |= Byte((value&1u) << (bits%8));
        ++bits;
    };
    int prev = -1;
    for (int i = 0; i < k; ++i) {
        int gap = p[i]-prev-1;
        for (int q = gap/8; q; --q) put(0);
        put(1);
        for (int bit = 0; bit < 3; ++bit) put(unsigned(gap)>>bit);
        prev = p[i];
    }
}
void decode_rice(const Byte* src, size_t len, Positions& p, int k) {
    size_t bits = 0;
    auto get = [&]() -> int {
        require(bits/8 < len, "short Rice payload");
        size_t at = bits++;
        return (src[at/8] >> (at%8)) & 1;
    };
    int prev = -1;
    for (int i = 0; i < k; ++i) {
        int q = 0;
        while (!get()) require(++q <= (universe-2-prev)/8, "Rice quotient range");
        int gap = 8*q;
        for (int bit = 0; bit < 3; ++bit) gap |= get()<<bit;
        prev += 1+gap;
        require(prev < universe, "Rice position range");
        p[i] = prev;
    }
    require((bits+7)/8 == len, "extra Rice bytes");
    if (bits%8) require(!(src[len-1] >> (bits%8)), "nonzero Rice padding");
}
Bytes frame(const Signature& sig, Profile profile) {
    Bytes out(3);
    if (profile == Stock) out.insert(out.end(),sig.begin(),sig.end());
    else {
        Positions p{};
        int k = stock_positions(sig,p);
        out.insert(out.end(),sig.begin(),sig.begin()+prefix);
        out.push_back(Byte(k));
        if (profile == Rice) encode_rice(out,p,k);
        else encode_colex(out,p,k);
    }
    size_t len = out.size()-3;
    require(len >= 253 && len <= 65535, "CompactSize width");
    out[0] = 253; out[1] = Byte(len); out[2] = Byte(len>>8);
    return out;
}
const Byte* unpack(const Bytes& f, Profile profile, Signature& scratch) {
    require(f.size() >= 3 && f[0] == 253, "frame header");
    size_t len = f.size()-3;
    require(len == size_t(f[1]+256*f[2]) && len >= 253, "frame length");
    if (profile == Stock) {
        require(len == scratch.size(), "stock length");
        return f.data()+3;
    }
    require(len >= prefix+1, "short compact body");
    int k = f[3+prefix];
    require(k <= limit, "hint count");
    Positions p;
    const Byte* payload = f.data()+4+prefix;
    size_t payload_size = len-prefix-1;
    if (profile == Rice) decode_rice(payload,payload_size,p,k);
    else decode_colex(payload,payload_size,p,k);
    std::memcpy(scratch.data(),f.data()+3,prefix);
    write_hints(scratch,p,k);
    return scratch.data();
}
void expect_reject(const Bytes& f, Profile profile) {
    Signature scratch;
    try { unpack(f,profile,scratch); }
    catch (const std::runtime_error&) { return; }
    throw std::runtime_error("accepted malformed control");
}
void codec_tests() {
    for (int k = 0; k <= limit; ++k) {
        for (int shape = 0; shape < 3; ++shape) {
            Positions p{};
            for (int i = 0; i < k; ++i) {
                if (shape == 0) p[i] = i;
                else if (shape == 1) p[i] = universe-k+i;
                else p[i] = i*(universe-1)/std::max(1,k-1);
            }
            Signature sig{}, restored;
            write_hints(sig,p,k);
            for (Profile mode : {Rice,Colex}) {
                Bytes f = frame(sig,mode);
                unpack(f,mode,restored);
                require(restored == sig, "boundary round trip");
            }
        }
    }
    Positions pair{};
    pair[0] = 1; pair[1] = 4;
    Bytes rank;
    encode_colex(rank,pair,2);
    require(rank == Bytes({7,0,0}), "rank({1,4}) must equal seven");
    Signature sig{};
    Positions single{};
    write_hints(sig,single,1);
    Bytes invalid = frame(sig,Colex);
    invalid.back() = 4;  // little endian 0x0400 is outside [0,1024)
    expect_reject(invalid,Colex);
    invalid = frame(sig,Colex);
    invalid[3+prefix] = 81;
    expect_reject(invalid,Colex);
    invalid = frame(sig,Rice);
    require(invalid.back() == 1, "Rice singleton-zero fixture");
    invalid.back() |= 128;
    expect_reject(invalid,Rice);
    for (Profile mode : {Stock,Rice,Colex}) {
        invalid = frame(sig,mode);
        invalid.pop_back();
        expect_reject(invalid,mode);
        invalid[1] = Byte(invalid.size()-3);
        invalid[2] = Byte((invalid.size()-3)>>8);
        expect_reject(invalid,mode);
    }
}

int pin_cpu() {
    cpu_set_t allowed;
    require(sched_getaffinity(0,sizeof allowed,&allowed) == 0, "read affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) if (CPU_ISSET(cpu,&allowed)) {
        cpu_set_t single;
        CPU_ZERO(&single); CPU_SET(cpu,&single);
        require(sched_setaffinity(0,sizeof single,&single) == 0, "pin CPU");
        return cpu;
    }
    throw std::runtime_error("empty affinity mask");
}
uint64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t) == 0, "thread CPU clock");
    return uint64_t(t.tv_sec)*1000000000ULL+uint64_t(t.tv_nsec);
}
struct Payment { Digest digest{}; std::array<Bytes,3> frames; };
void run() {
    int cpu = pin_cpu();
    init_table(); codec_tests();
    OQS_init();
    std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)> alg(OQS_SIG_new("ML-DSA-44"),OQS_SIG_free);
    require(alg && alg->length_signature == 2420 && alg->length_public_key == 1312, "ML-DSA-44 backend");
    std::array<Bytes,16> pk,sk;
    for (size_t i = 0; i < pk.size(); ++i) {
        pk[i].resize(alg->length_public_key); sk[i].resize(alg->length_secret_key);
        require(OQS_SIG_keypair(alg.get(),pk[i].data(),sk[i].data()) == OQS_SUCCESS, "key generation");
    }
    std::vector<Payment> payments(samples);
    std::array<int,81> histogram{};
    for (int i = 0; i < samples; ++i) {
        auto& payment = payments[i];
        auto& d = payment.digest;
        const char domain[] = "Sitoshi/MLDSA/relay/v1";
        std::memcpy(d.data(),domain,sizeof(domain)-1);
        for (int j = 0; j < 4; ++j) d[28+j] = Byte(unsigned(i)>>(8*j));
        Signature sig, scratch;
        size_t written = 0;
        require(OQS_SIG_sign(alg.get(),sig.data(),&written,d.data(),d.size(),sk[i%16].data()) == OQS_SUCCESS && written == sig.size(), "fixture signing");
        Positions positions;
        ++histogram[stock_positions(sig,positions)];
        for (Profile mode : {Stock,Rice,Colex}) {
            auto& f = payment.frames[mode];
            f = frame(sig,mode);
            const Byte* result = unpack(f,mode,scratch);
            require(std::memcmp(result,sig.data(),sig.size()) == 0, "fresh signature byte mismatch");
        }
        if (i < 16) {
            Digest changed = d; changed[0] ^= 1;
            require(OQS_SIG_verify(alg.get(),changed.data(),changed.size(),sig.data(),sig.size(),pk[i].data()) != OQS_SUCCESS, "changed payment verified");
        }
    }
    for (auto& key : sk) OQS_MEM_cleanse(key.data(),key.size());
    auto verify_batch = [&](Profile mode) {
        Signature scratch;
        uint64_t start = cpu_ns();
        for (int i = 0; i < samples; ++i) {
            const auto& payment = payments[i];
            const Byte* sig = unpack(payment.frames[mode],mode,scratch);
            require(OQS_SIG_verify(alg.get(),payment.digest.data(),payment.digest.size(),sig,scratch.size(),pk[i%16].data()) == OQS_SUCCESS, "valid payment rejected");
        }
        uint64_t end = cpu_ns();
        require(end > start, "nonpositive CPU interval");
        return end-start;
    };
    for (Profile mode : {Stock,Rice,Colex}) verify_batch(mode);
    std::array<Profile,3> order{{Stock,Rice,Colex}};
    std::array<std::array<uint64_t,3>,12> times{};
    std::array<std::array<Profile,3>,12> orders{};
    for (size_t r = 0; r < times.size(); ++r) {
        orders[r] = order;
        for (Profile mode : order) times[r][mode] = verify_batch(mode);
        std::next_permutation(order.begin(),order.end());
    }
    auto ratio = [&](Profile a, Profile b) {
        std::array<double,12> pairs;
        for (size_t i = 0; i < pairs.size(); ++i) pairs[i] = double(times[i][a])/double(times[i][b]);
        std::sort(pairs.begin(),pairs.end());
        return (pairs[5]+pairs[6])/2;
    };
    auto& out = std::cout;
    out << std::setprecision(10) << "{\"schema\":\"sitoshi-mldsa44-colex-relay/1\",\"status\":\"passed\",\"liboqs\":" << std::quoted(OQS_version()) << ",\"compiler\":" << std::quoted(__VERSION__) << ",\"cpu\":" << cpu << ",\"keys\":16,\"signatures\":" << samples << ",\"binomial_table_B\":" << sizeof(choose) << ",\"hint_count_histogram_0_to_80\":[";
    for (size_t k = 0; k < histogram.size(); ++k) out << (k ? "," : "") << histogram[k];
    out << "],\"framed_bytes\":[";
    for (int n : {16,64,256,1024}) {
        if (n != 16) out << ',';
        out << "{\"signatures\":" << n;
        for (Profile mode : {Stock,Rice,Colex}) {
            size_t total = 0;
            for (int i = 0; i < n; ++i) total += payments[i].frames[mode].size();
            out << ',' << std::quoted(names[mode]) << ':' << total;
        }
        out << '}';
    }
    out << "],\"clock\":\"CLOCK_THREAD_CPUTIME_ID\",\"rounds\":[";
    for (size_t r = 0; r < times.size(); ++r) {
        if (r) out << ',';
        out << "{\"order\":[";
        for (int j = 0; j < 3; ++j) out << (j ? "," : "") << std::quoted(names[orders[r][j]]);
        out << "],\"batch_ns\":{";
        for (Profile mode : {Stock,Rice,Colex}) out << (mode == Stock ? "" : ",") << std::quoted(names[mode]) << ':' << times[r][mode];
        out << "}}";
    }
    out << "],\"median_paired_cpu_ratios\":{\"rice_to_stock\":" << ratio(Rice,Stock) << ",\"colex_to_stock\":" << ratio(Colex,Stock) << ",\"colex_to_rice\":" << ratio(Colex,Rice) << "},\"scope\":\"Warm native receive, decode and stock verification\"}\n";
}
}  // namespace

int main() {
    try {
        run();
        OQS_destroy();
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
