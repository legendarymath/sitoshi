// Research-only Falcon signature transport. See verify_cmd for the native build.
#include <oqs/oqs.h>
#include <sched.h>
#include <time.h>
#include <sys/utsname.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = uint8_t;
using Bytes = std::vector<Byte>;
using Coeffs = std::array<int, 512>;
using Sig = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
constexpr size_t prefix = 41, padded_size = 666, low_bytes = 384;
constexpr uint32_t scale = 4096, lower = 1u << 23;

void check(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }

struct Reader {
    const Bytes& data;
    size_t pos = prefix * 8;
    unsigned bit() {
        check(pos / 8 < data.size(), "truncated coefficient stream");
        unsigned v = (data[pos / 8] >> (7 - pos % 8)) & 1;
        ++pos;
        return v;
    }
};
struct Writer {
    Bytes data;
    size_t pos;
    explicit Writer(const Bytes& source) : data(source.begin(), source.begin() + prefix), pos(prefix * 8) {}
    void bit(unsigned v) {
        if (pos % 8 == 0) data.push_back(0);
        data.back() |= static_cast<Byte>(v << (7 - pos % 8));
        ++pos;
    }
};

size_t unpack_stock(const Bytes& sig, Coeffs& out) {
    check(sig.size() == padded_size && sig[0] == 0x39, "padded Falcon-512 framing");
    Reader r{sig};
    for (int& value : out) {
        unsigned sign = r.bit(), mag = 0;
        for (int i = 0; i < 7; ++i) mag = 2 * mag + r.bit();
        while (!r.bit()) { mag += 128; check(mag <= 2047, "coefficient range"); }
        check(!sign || mag != 0, "negative zero");
        value = sign ? -int(mag) : int(mag);
    }
    size_t used = (r.pos + 7) / 8;
    while (r.pos % 8) check(r.bit() == 0, "nonzero final bits");
    check(std::all_of(sig.begin() + used, sig.end(), [](Byte b){return b == 0;}), "nonzero padding");
    return used;
}
Bytes pack_stock(const Bytes& source, const Coeffs& values) {
    Writer w(source);
    for (int v : values) {
        unsigned mag = v < 0 ? unsigned(-v) : unsigned(v);
        check(mag <= 2047, "decoded coefficient range");
        w.bit(v < 0);
        for (int i = 6; i >= 0; --i) w.bit((mag >> i) & 1);
        for (unsigned i = 0; i < mag / 128; ++i) w.bit(0);
        w.bit(1);
    }
    check(w.data.size() <= padded_size, "reconstructed stock signature exceeds cap");
    w.data.resize(padded_size, 0);
    return w.data;
}

// Fixed integer distribution for the high six bits of a zigzag coefficient.
// Each symbol receives one slot. Cumulative integer division allocates the rest.
struct Model {
    std::array<uint32_t, 65> start{};
    std::array<Byte, scale> symbol{};
    Model() {
        std::array<uint64_t, 64> weights{};
        uint64_t weight = 1ull << 32, ratio = 63232, total = 0, cumulative = 0;
        for (auto& w : weights) {
            w = weight; total += w;
            weight = weight * ratio / 65536;
            ratio = ratio * 247 / 256;
        }
        for (unsigned i = 0; i < weights.size(); ++i) {
            cumulative += weights[i];
            start[i+1] = uint32_t(i + 1 + (scale - 64) * cumulative / total);
            check(start[i+1] > start[i] && start[i+1] <= scale, "invalid frequency table");
            std::fill(symbol.begin() + start[i], symbol.begin() + start[i+1], Byte(i));
        }
        check(start.back() == scale, "incomplete frequency table");
    }
};

Bytes encode(const Bytes& stock, const Coeffs& c, const Model& m) {
    Bytes out(stock.begin(), stock.begin() + prefix), emitted;
    out.resize(prefix + low_bytes, 0);
    std::array<unsigned, 512> high{};
    for (size_t i = 0; i < c.size(); ++i) {
        unsigned z = c[i] < 0 ? unsigned(-2*c[i]-1) : unsigned(2*c[i]);
        high[i] = z >> 6;
        for (unsigned j = 0; j < 6; ++j) {
            size_t bit = i*6+j;
            out[prefix+bit/8] |= Byte(((z >> j) & 1) << (bit%8));
        }
    }
    uint32_t state = lower;
    for (size_t i = high.size(); i-- > 0;) {
        unsigned h = high[i], f = m.start[h+1] - m.start[h];
        while (state >= ((lower / scale) << 8) * f) {
            emitted.push_back(Byte(state)); state >>= 8;
        }
        state = (state/f)*scale + state%f + m.start[h];
    }
    for (unsigned j = 0; j < 4; ++j) out.push_back(Byte(state >> (8*j)));
    out.insert(out.end(), emitted.rbegin(), emitted.rend());
    // The research codec has its own external algorithm identifier. Length 666
    // selects the stock representation within that codec. No per-item mode byte.
    return out.size() < padded_size ? out : stock;
}
Bytes decode(const Bytes& wire, const Model& m) {
    check(wire.size() >= prefix+low_bytes+4 && wire.size() <= padded_size && wire[0] == 0x39, "codec framing");
    if (wire.size() == padded_size) {
        Coeffs c; unpack_stock(wire, c);
        check(encode(wire, c, m) == wire, "noncanonical stock fallback");
        return wire;
    }
    size_t p = prefix + low_bytes;
    uint32_t state = 0;
    for (unsigned j = 0; j < 4; ++j) state |= uint32_t(wire[p++]) << (8*j);
    check(state >= lower && state < (lower << 8), "invalid initial state");
    Coeffs c;
    for (size_t i = 0; i < c.size(); ++i) {
        unsigned slot = state % scale, h = m.symbol[slot];
        unsigned z = h << 6;
        for (unsigned j = 0; j < 6; ++j) {
            size_t bit = i*6+j;
            z |= unsigned((wire[prefix+bit/8] >> (bit%8)) & 1) << j;
        }
        check(z <= 4094, "reserved coefficient");
        c[i] = (z & 1) ? -int((z+1)/2) : int(z/2);
        state = (m.start[h+1]-m.start[h])*(state/scale) + slot-m.start[h];
        while (state < lower) { check(p < wire.size(), "missing normalization byte"); state = (state << 8) | wire[p++]; }
    }
    check(state == lower && p == wire.size(), "noncanonical entropy stream");
    return pack_stock(wire, c);
}

Bytes witness_item(const Bytes& sig) {
    check(sig.size() >= 253 && sig.size() <= 65535, "CompactSize fixture range");
    Bytes item{253, Byte(sig.size()), Byte(sig.size() >> 8)};
    item.insert(item.end(), sig.begin(), sig.end());
    return item;
}
uint64_t cpu_ns() {
    timespec t{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return uint64_t(t.tv_sec)*1000000000ull + uint64_t(t.tv_nsec);
}
int pin_cpu() {
    cpu_set_t cpus; CPU_ZERO(&cpus);
    check(sched_getaffinity(0,sizeof(cpus),&cpus) == 0, "read affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) if (CPU_ISSET(i,&cpus)) {
        CPU_ZERO(&cpus); CPU_SET(i,&cpus);
        check(sched_setaffinity(0,sizeof(cpus),&cpus) == 0, "set affinity"); return i;
    }
    throw std::runtime_error("empty CPU mask");
}
struct Fixture { Bytes pk, msg, stock, ordinary, coded; };
bool verify(const OQS_SIG* scheme, const Fixture& f, const Bytes& sig) {
    return OQS_SIG_verify(scheme, f.msg.data(), f.msg.size(), sig.data(), sig.size(), f.pk.data()) == OQS_SUCCESS;
}
void require_decode_failure(const Bytes& bad, const Model& m) {
    try { (void)decode(bad, m); } catch (const std::runtime_error&) { return; }
    throw std::runtime_error("malformed wire accepted");
}
uint64_t median(std::vector<uint64_t> v) { std::sort(v.begin(),v.end()); return v.at(v.size()/2); }

int main() try {
    int cpu = pin_cpu(); Model model;
    Sig padded(OQS_SIG_new("Falcon-padded-512"), OQS_SIG_free);
    Sig ordinary(OQS_SIG_new("Falcon-512"), OQS_SIG_free);
    check(padded && ordinary, "both liboqs Falcon variants required");
    check(padded->length_signature == padded_size && padded->length_public_key == ordinary->length_public_key, "Falcon dimensions");
    // Codec controls exercise both branches even when no real signature needs fallback.
    Bytes header(padded_size,0); header[0]=0x39;
    Coeffs zeros{};
    auto zero_stock=pack_stock(header,zeros), zero_wire=encode(zero_stock,zeros,model);
    check(zero_wire.size()<padded_size && decode(zero_wire,model)==zero_stock,"zero codec control");
    require_decode_failure(zero_stock,model);
    auto truncated=zero_wire; truncated.pop_back(); require_decode_failure(truncated,model);
    auto extra=zero_wire; extra.push_back(0); require_decode_failure(extra,model);
    auto invalid=zero_wire; std::fill_n(invalid.begin()+prefix+low_bytes,4,0); require_decode_failure(invalid,model);
    Coeffs tail_control{}; for (size_t i=0;i<tail_control.size();i+=8) tail_control[i]=512;
    // This sparse vector gives the fixed model a large coding penalty while still
    // fitting stock. Use a separate all-128 vector if it saves space instead.
    bool covered=false;
    for (int v : {512,128,127,255,383,511,1023,2047}) {
        for (int stride : {1,2,4,8,16,32}) {
            tail_control.fill(0); for (size_t i=0;i<tail_control.size();i+=stride) tail_control[i]=v;
            size_t bits=9*512 + (512/stride)*size_t(v/128);
            if (prefix+(bits+7)/8>padded_size) continue;
            auto stock=pack_stock(header,tail_control), wire=encode(stock,tail_control,model);
            check(decode(wire,model)==stock,"synthetic coefficient round trip");
            covered |= wire.size()==padded_size;
        }
    }
    // Exercise a stock fallback close to the stock bit cap. Each magnitude 127
    // costs nine stock bits, regardless of sign; choose rare high buckets using
    // the remaining unary-bit allowance.
    for (int v : {255,383,511,767,1023,1535,2047}) {
        size_t count=std::min<size_t>(512,((padded_size-prefix)*8-9*512)/(v/128));
        tail_control.fill(127);
        std::fill_n(tail_control.begin(), count, v);
        auto stock=pack_stock(header,tail_control), wire=encode(stock,tail_control,model);
        check(decode(wire,model)==stock,"near-cap coefficient round trip"); covered |= wire.size()==padded_size;
    }
    check(covered,"stock fallback control missing");
    std::vector<Fixture> panel;
    for (unsigned k=0;k<16;++k) {
        Bytes pk(padded->length_public_key), sk(padded->length_secret_key);
        check(OQS_SIG_keypair(padded.get(),pk.data(),sk.data())==OQS_SUCCESS,"keygen");
        for (unsigned j=0;j<16;++j) {
            Fixture f{pk, Bytes(32), Bytes(padded_size), {}, {}};
            f.msg[0]=0x53; f.msg[1]=Byte(k); f.msg[2]=Byte(j);
            size_t n=0; check(OQS_SIG_sign(padded.get(),f.stock.data(),&n,f.msg.data(),f.msg.size(),sk.data())==OQS_SUCCESS && n==padded_size,"sign");
            Coeffs c; size_t used=unpack_stock(f.stock,c);
            f.ordinary.assign(f.stock.begin(),f.stock.begin()+used);
            f.coded=encode(f.stock,c,model);
            auto rebuilt=decode(f.coded,model);
            check(rebuilt==f.stock && pack_stock(f.stock,c)==f.stock,"signed byte round trip");
            check(verify(ordinary.get(),f,f.ordinary) && verify(padded.get(),f,rebuilt),"independent native verification");
            f.msg.back() ^= 1;
            check(!verify(ordinary.get(),f,f.ordinary) && !verify(padded.get(),f,rebuilt),"changed digest accepted");
            f.msg.back() ^= 1; panel.push_back(std::move(f));
        }
        OQS_MEM_cleanse(sk.data(),sk.size());
    }
    const std::array<std::array<int,3>,6> orders{{{{0,1,2}},{{1,2,0}},{{2,0,1}},{{2,1,0}},{{1,0,2}},{{0,2,1}}}};
    std::array<std::vector<uint64_t>,3> times;
    for (unsigned r=0;r<9;++r) for (int mode : orders[r%orders.size()]) {
        uint64_t begin=cpu_ns();
        for (size_t i=0;i<panel.size();++i) {
            const auto& f=panel[(i+29*r)%panel.size()];
            bool ok=mode==0 ? verify(padded.get(),f,f.stock) : mode==1 ? verify(ordinary.get(),f,f.ordinary) : verify(padded.get(),f,decode(f.coded,model));
            check(ok,"timed verification");
        }
        times[mode].push_back(cpu_ns()-begin);
    }
    utsname host{}; check(uname(&host)==0,"uname");
    std::cout << "{\"status\":\"PASS\",\"schema\":1,\"cpu\":"<<cpu<<",\"arch\":\""<<host.machine<<"\",\"liboqs\":\""<<OQS_version()<<"\",\"keys\":16,\"digests_per_key\":16,\"modes\":[\"stock_padded\",\"ordinary_unpadded\",\"integer_codec_then_stock_verify\"],\"witness_item_bytes_by_key_then_digest\":[";
    std::array<uint64_t,3> totals{}; size_t wins=0,fallbacks=0;
    for (size_t i=0;i<panel.size();++i) {
        auto& f=panel[i]; std::array<size_t,3> sizes{witness_item(f.stock).size(),witness_item(f.ordinary).size(),witness_item(f.coded).size()};
        for(size_t m=0;m<3;++m) totals[m]+=sizes[m];
        wins+=sizes[2]<sizes[1]; fallbacks+=f.coded.size()==padded_size;
        std::cout<<(i?",":"")<<"["<<sizes[0]<<","<<sizes[1]<<","<<sizes[2]<<"]";
    }
    std::cout<<"],\"witness_item_byte_totals\":["<<totals[0]<<","<<totals[1]<<","<<totals[2]<<"],\"coded_smaller_than_ordinary_count\":"<<wins<<",\"stock_fallback_count\":"<<fallbacks<<",\"paired_thread_cpu_ns_per_panel\":[";
    for(size_t r=0;r<9;++r) std::cout<<(r?",":"")<<"["<<times[0][r]<<","<<times[1][r]<<","<<times[2][r]<<"]";
    std::cout<<"],\"median_thread_cpu_ns_per_panel\":["<<median(times[0])<<","<<median(times[1])<<","<<median(times[2])<<"],\"scope\":\"Synthetic digests. CompactSize-prefixed signature items only. Candidate assumes a dedicated external algorithm identifier. CPU includes codec reconstruction and native verification for the candidate. Signing uses stock liboqs. No block, fee-floor, firmware or activation measurement.\"}\n";
    return 0;
} catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
