// Public FRI stopping-depth benchmark. Requires C++17, Linux and libcrypto.
// Each profile has an externally fixed depth and the same initial root per owner.
// The first layer discloses all four values. Later layers reuse every incoming
// evaluation. A verifier checks the final polynomial at every surviving position.
// No wallet seed, private trace, recovery AIR or zero-knowledge mask is present.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <iostream>
#include <map>
#include <random>
#include <sched.h>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <openssl/sha.h>

using Byte = unsigned char;
using Word = std::uint64_t;
using Bytes = std::vector<Byte>;
using Hash = std::array<Byte, 32>;
using Quad = std::array<Word, 4>;
using Positions = std::set<unsigned>;
using Poly = std::vector<Word>;
constexpr Word P = 0xffffffff00000001ULL;
constexpr unsigned DOMAIN = 1u << 21;
constexpr unsigned COEFFS = 1u << 15;
constexpr unsigned QUERIES = 121, OWNERS = 12, DEPTHS = 5, REPS = 7;

static void require(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}
static Word add(Word a, Word b) { return a >= P-b ? a-(P-b) : a+b; }
static Word sub(Word a, Word b) { return a >= b ? a-b : P-(b-a); }
static Word mul(Word a, Word b) { return static_cast<Word>((__uint128_t(a)*b) % P); }
static Word power(Word x, Word exponent) {
    Word result = 1;
    while (exponent) {
        if (exponent & 1) result = mul(result, x);
        x = mul(x, x);
        exponent >>= 1;
    }
    return result;
}
static Word generator(unsigned n) { return power(7, (P-1)/n); }
static Word evaluate(const Poly& poly, Word x) {
    Word y = 0;
    for (auto it = poly.rbegin(); it != poly.rend(); ++it) y = add(mul(y, x), *it);
    return y;
}
static Poly evaluations(const Poly& poly, unsigned n) {
    Poly values = poly;
    values.resize(n);
    for (unsigned i=1, j=0; i<n; ++i) {
        unsigned bit = n >> 1;
        while (j & bit) { j ^= bit; bit >>= 1; }
        j ^= bit;
        if (i < j) std::swap(values[i], values[j]);
    }
    for (unsigned span=2; span<=n; span*=2) {
        Word step = generator(span);
        for (unsigned start=0; start<n; start+=span) {
            Word w = 1;
            for (unsigned k=0; k<span/2; ++k) {
                Word a = values[start+k];
                Word b = mul(w, values[start+k+span/2]);
                values[start+k] = add(a,b);
                values[start+k+span/2] = sub(a,b);
                w = mul(w,step);
            }
        }
    }
    return values;
}
static Poly fold_coefficients(const Poly& poly, Word alpha) {
    Poly next(poly.size()/4);
    for (unsigned i=0; i<next.size(); ++i) {
        Word y = poly[4*i+3];
        for (int k=2; k>=0; --k) y = add(mul(y,alpha),poly[4*i+k]);
        next[i] = y;
    }
    return next;
}
// Inverse four-point DFT on a coset, followed by evaluation at alpha/x.
static Word fold_evaluations(const Quad& v, Word ratio) {
    static const Word inv_i = power(generator(4),3);
    static const Word inv_four = power(4,P-2);
    Word even = add(v[0],v[2]), odd = add(v[1],v[3]);
    Word diff = sub(v[0],v[2]), twist = mul(sub(v[1],v[3]),inv_i);
    Word y = sub(diff,twist);
    y = add(mul(y,ratio), sub(even,odd));
    y = add(mul(y,ratio), add(diff,twist));
    return mul(inv_four, add(mul(y,ratio),add(even,odd)));
}
static void put_word(Byte* dest, Word x) {
    for (unsigned j=0; j<8; ++j) { dest[j] = static_cast<Byte>(x); x >>= 8; }
}
static Word get_word(const Byte* src) {
    Word x = 0;
    for (int j=7; j>=0; --j) x = (x<<8) | src[j];
    return x;
}
static void append(Bytes& out, Word x) {
    auto offset = out.size();
    out.resize(offset+8);
    put_word(out.data()+offset,x);
}
static void append(Bytes& out, const Hash& h) { out.insert(out.end(),h.begin(),h.end()); }
static Hash digest(const Byte* p, std::size_t n) {
    Hash h;
    SHA256(p,n,h.data());
    return h;
}
static Hash digest(const Bytes& b) { return digest(b.data(), b.size()); }
static Hash leaf(const Quad& v) {
    std::array<Byte,33> bytes{};
    for (unsigned k=0; k<4; ++k) put_word(bytes.data()+1+8*k,v[k]);
    return digest(bytes.data(),bytes.size());
}
static Hash branch(const Hash& left, const Hash& right) {
    std::array<Byte,65> bytes;
    bytes[0] = 1;
    std::memcpy(bytes.data()+1,left.data(),32);
    std::memcpy(bytes.data()+33,right.data(),32);
    return digest(bytes.data(),bytes.size());
}
static Hash initial_state(unsigned owner) {
    std::string label = "Sitoshi/public-fri-cutover/v1";
    Bytes b(label.begin(),label.end());
    append(b,owner); append(b,DOMAIN); append(b,COEFFS); append(b,QUERIES);
    return digest(b);
}
static Hash absorb_root(const Hash& state, const Hash& root, unsigned round) {
    Bytes b{2}; append(b,state); append(b,round); append(b,root);
    return digest(b);
}
static Word sample_field(const Hash& state) {
    for (Word counter=0;; ++counter) {
        Bytes b{3}; append(b,state); append(b,counter);
        Word x = get_word(digest(b).data());
        if (x < P) return x;
    }
}
static Positions sample_positions(const Hash& state, unsigned depth, const Poly& terminal) {
    Bytes b{4}; append(b,state); append(b,depth);
    for (Word c : terminal) append(b,c);
    const Hash seed = digest(b);
    Positions pos;
    for (Word count=0; pos.size()<QUERIES; ++count) {
        Bytes input{5}; append(input,seed); append(input,count);
        pos.insert(static_cast<unsigned>(get_word(digest(input).data()) & (DOMAIN/4-1)));
    }
    return pos;
}
static Positions groups(const Positions& current, unsigned width) {
    Positions result;
    for (unsigned pos : current) result.insert(pos % width);
    return result;
}
struct Layer {
    Poly values;
    unsigned width;
    std::vector<Hash> tree;
    Layer(const Poly& poly, unsigned n) : values(evaluations(poly,n)), width(n/4), tree(2*width) {
        for (unsigned i=0; i<width; ++i) {
            Quad v;
            for (unsigned j=0; j<4; ++j) v[j]=values[i+j*width];
            tree[width+i]=leaf(v);
        }
        for (unsigned i=width-1; i>0; --i) tree[i]=branch(tree[2*i],tree[2*i+1]);
    }
    void open(Bytes& out, const Positions& indices) const {
        Positions level;
        for (unsigned i : indices) level.insert(width+i);
        while (*level.begin()>1) {
            Positions parents;
            for (unsigned i : level) {
                if (!level.count(i^1)) append(out,tree[i^1]);
                parents.insert(i/2);
            }
            level.swap(parents);
        }
    }
};
struct Fixture {
    std::vector<Layer> layers;
    std::vector<Hash> states;
    std::vector<Poly> terminals;
    explicit Fixture(unsigned owner) {
        std::mt19937_64 rng(0x5349544f534849ULL+owner);
        Poly poly(COEFFS);
        for (auto& x : poly) { do { x=rng(); } while (x>=P); }
        auto state=initial_state(owner);
        unsigned n=DOMAIN;
        layers.reserve(DEPTHS);
        for (unsigned round=0; round<DEPTHS; ++round) {
            layers.emplace_back(poly,n);
            state=absorb_root(state,layers.back().tree[1],round);
            states.push_back(state);
            poly=fold_coefficients(poly,sample_field(state));
            terminals.push_back(poly);
            n/=4;
        }
    }
};
struct Wire {
    Bytes bytes;
    Word field_bytes=0, sibling_bytes=0;
};
static Wire encode(const Fixture& fixture, unsigned depth, bool wrong_terminal=false) {
    Wire wire;
    auto& out=wire.bytes;
    out.push_back(static_cast<Byte>(depth));
    for (unsigned r=0; r<depth; ++r) append(out,fixture.layers[r].tree[1]);
    Poly terminal=fixture.terminals[depth-1];
    if (wrong_terminal) terminal[0]=add(terminal[0],1);
    for (Word c : terminal) append(out,c);
    auto current=sample_positions(fixture.states[depth-1],depth,terminal);
    for (unsigned r=0; r<depth; ++r) {
        const Layer& layer=fixture.layers[r];
        auto opened=groups(current,layer.width);
        auto start=out.size();
        for (unsigned i : opened) {
            for (unsigned k=0; k<4; ++k) {
                unsigned index=i+k*layer.width;
                if (r==0 || !current.count(index)) append(out,layer.values[index]);
            }
        }
        wire.field_bytes+=out.size()-start;
        start=out.size();
        layer.open(out,opened);
        wire.sibling_bytes+=out.size()-start;
        current.swap(opened);
    }
    require(out.size()==1+32*depth+8*terminal.size()+wire.field_bytes+wire.sibling_bytes,"wire accounting");
    return wire;
}
struct Reader {
    const Bytes& bytes;
    std::size_t cursor=0;
    const Byte* take(std::size_t count) {
        require(count<=bytes.size()-cursor,"truncated proof");
        auto p=bytes.data()+cursor;
        cursor+=count;
        return p;
    }
    Hash hash() { Hash h; std::memcpy(h.data(),take(h.size()),h.size()); return h; }
    Word field() { Word x=get_word(take(8)); require(x<P,"noncanonical field element"); return x; }
};
static Hash read_root(Reader& reader, std::map<unsigned,Hash> nodes) {
    while (nodes.begin()->first>1) {
        std::map<unsigned,Hash> parents;
        for (const auto& item : nodes) {
            unsigned i=item.first;
            auto sibling=nodes.find(i^1);
            if ((i&1) && sibling!=nodes.end()) continue;
            Hash other=sibling==nodes.end() ? reader.hash() : sibling->second;
            parents.emplace(i/2,(i&1) ? branch(other,item.second) : branch(item.second,other));
        }
        parents.swap(nodes);
    }
    return nodes.at(1);
}
// The verifier receives only the wire and the public owner, depth and initial root.
static void verify(const Bytes& proof, unsigned owner, unsigned depth, const Hash& initial_root) {
    Reader reader{proof};
    require(depth>=1 && depth<=DEPTHS && *reader.take(1)==depth,"unexpected profile");
    auto state=initial_state(owner);
    std::vector<Hash> roots(depth);
    Poly alphas(depth);
    for (unsigned r=0; r<depth; ++r) {
        roots[r]=reader.hash();
        if (r==0) require(roots[r]==initial_root,"different initial commitment");
        state=absorb_root(state,roots[r],r);
        alphas[r]=sample_field(state);
    }
    unsigned divisor=1u<<(2*depth);
    Poly terminal(COEFFS/divisor);
    for (auto& x : terminal) x=reader.field();
    auto current=sample_positions(state,depth,terminal);
    std::map<unsigned,Word> incoming;
    unsigned n=DOMAIN;
    for (unsigned r=0; r<depth; ++r) {
        unsigned width=n/4;
        auto opened=groups(current,width);
        std::map<unsigned,Word> next;
        std::map<unsigned,Hash> nodes;
        Word inverse_step=power(generator(n),P-2);
        for (unsigned i : opened) {
            Quad v;
            for (unsigned j=0; j<4; ++j) {
                auto found=incoming.find(i+j*width);
                v[j]=found==incoming.end() ? reader.field() : found->second;
            }
            nodes.emplace(width+i,leaf(v));
            next.emplace(i,fold_evaluations(v,mul(alphas[r],power(inverse_step,i))));
        }
        require(read_root(reader,std::move(nodes))==roots[r],"Merkle root mismatch");
        incoming.swap(next);
        current.swap(opened);
        n=width;
    }
    require(reader.cursor==proof.size(),"trailing data");
    Word step=generator(n);
    for (const auto& item : incoming) {
        require(evaluate(terminal,power(step,item.first))==item.second,"terminal polynomial mismatch");
    }
}
static void expect_rejection(const Bytes& bytes, unsigned owner, unsigned depth, const Hash& root, const char* expected) {
    try { verify(bytes,owner,depth,root); }
    catch (const std::runtime_error& err) {
        require(std::string(err.what())==expected,"unexpected rejection stage");
        return;
    }
    throw std::runtime_error("accepted negative control");
}
static Word cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread CPU clock");
    return Word(t.tv_sec)*1000000000ULL+t.tv_nsec;
}
static int pin() {
    cpu_set_t mask;
    require(sched_getaffinity(0,sizeof(mask),&mask)==0,"get affinity");
    for (int i=0; i<CPU_SETSIZE; ++i) if (CPU_ISSET(i,&mask)) {
        CPU_ZERO(&mask); CPU_SET(i,&mask);
        require(sched_setaffinity(0,sizeof(mask),&mask)==0,"set affinity");
        return i;
    }
    throw std::runtime_error("empty CPU affinity");
}
static std::string hex(const Hash& h) {
    const char* digits="0123456789abcdef";
    std::string result;
    for (Byte b : h) { result+=digits[b>>4]; result+=digits[b&15]; }
    return result;
}
template<class Range> static void array_json(const Range& samples) {
    bool first=true;
    std::cout<<'[';
    for (auto v : samples) { if (!first) std::cout<<','; std::cout<<v; first=false; }
    std::cout<<']';
}
int main() {
    try {
        int cpu=pin();
        require(power(generator(DOMAIN),DOMAIN/2)==P-1,"domain order");
        std::array<Word,DEPTHS> panel_bytes{};
        std::array<std::array<Word,REPS>,DEPTHS> panel_times{};
        std::cout<<"{\"benchmark\":\"sr1_fri_terminal_cutover_v1\",\"scope\":\"public FRI opening and low-degree checks only\",\"pinned_cpu\":"<<cpu<<",\"domain\":"<<DOMAIN<<",\"coefficient_count\":"<<COEFFS<<",\"queries\":"<<QUERIES<<",\"rows\":[";
        for (unsigned owner=0; owner<OWNERS; ++owner) {
            Fixture fixture(owner);
            const Hash root=fixture.layers.front().tree[1];
            std::array<Wire,DEPTHS> wires;
            std::array<std::array<Word,REPS>,DEPTHS> times{};
            for (unsigned d=1; d<=DEPTHS; ++d) {
                auto& wire=wires[d-1];
                wire=encode(fixture,d);
                verify(wire.bytes,owner,d,root);
                auto wrong=encode(fixture,d,true);
                expect_rejection(wrong.bytes,owner,d,root,"terminal polynomial mismatch");
                Bytes changed=wire.bytes;
                changed.push_back(0);
                expect_rejection(changed,owner,d,root,"trailing data");
                changed.resize(wire.bytes.size()-1);
                expect_rejection(changed,owner,d,root,"truncated proof");
                changed=wire.bytes;
                changed.back()^=1;
                expect_rejection(changed,owner,d,root,"Merkle root mismatch");
            }
            for (unsigned rep=0; rep<REPS; ++rep) {
                for (unsigned slot=0; slot<DEPTHS; ++slot) {
                    unsigned column=(owner+rep+((rep&1) ? DEPTHS-1-slot : slot))%DEPTHS;
                    Word start=cpu_ns();
                    verify(wires[column].bytes,owner,column+1,root);
                    Word elapsed=cpu_ns()-start;
                    times[column][rep]=elapsed;
                    panel_times[column][rep]+=elapsed;
                }
            }
            for (unsigned d=1; d<=DEPTHS; ++d) {
                const Wire& w=wires[d-1];
                if (owner || d!=1) std::cout<<',';
                panel_bytes[d-1]+=w.bytes.size();
                std::cout<<"{\"owner\":"<<owner<<",\"folds\":"<<d<<",\"initial_root\":\""<<hex(root)<<"\",\"wire_sha256\":\""<<hex(digest(w.bytes))<<"\",\"wire_B\":"<<w.bytes.size()<<",\"header_B\":1,\"roots_B\":"<<32*d<<",\"terminal_B\":"<<8*fixture.terminals[d-1].size()<<",\"field_opening_B\":"<<w.field_bytes<<",\"siblings_B\":"<<w.sibling_bytes<<",\"verify_thread_ns\":";
                array_json(times[d-1]); std::cout<<'}';
            }
        }
        std::cout<<"],\"panels\":[";
        for (unsigned k=0; k<DEPTHS; ++k) {
            if (k) std::cout<<',';
            auto sorted=panel_times[k];
            std::sort(sorted.begin(),sorted.end());
            std::cout<<"{\"folds\":"<<k+1<<",\"wire_B\":"<<panel_bytes[k]<<",\"median_panel_thread_ns\":"<<sorted[REPS/2]<<",\"panel_thread_ns\":";
            array_json(panel_times[k]); std::cout<<'}';
        }
        std::cout<<"],\"controls_per_row\":[\"false terminal with fresh openings\",\"trailing byte\",\"truncation\",\"changed final sibling\"],\"status\":\"PASS\"}\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr<<"FRI cutover benchmark failed: "<<e.what()<<'\n';
        return 1;
    }
}
