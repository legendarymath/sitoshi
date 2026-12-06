// First-use authorization stacks for independent, disposable payment fixtures.
// The spend condition supplies the suite and expected disclosure codec. Experimental
// tags are local to this fixture. The commitment always hashes the stock key bytes.
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = uint8_t;
using Bytes = std::vector<Byte>;
using Digest = std::array<Byte, 32>;
constexpr uint32_t Q = 12289;
constexpr uint64_t Q3 = uint64_t(Q) * Q * Q;
constexpr unsigned Owners = 64, Passes = 12;
enum Mode { Stock, Whole, Triplets };
constexpr std::array<const char*, 3> names = {"stock", "whole_radix", "triplets"};
struct Invalid : std::runtime_error { using std::runtime_error::runtime_error; };
void check(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }
void valid(bool ok, const char* msg) { if (!ok) throw Invalid(msg); }
Digest hash(const Byte* p, size_t n) { Digest h{}; check(SHA256(p,n,h.data()) != nullptr,"SHA256"); return h; }
std::string hex(const Digest& h) { std::ostringstream s; for (auto b : h) s << std::hex << std::setw(2) << std::setfill('0') << unsigned(b); return s.str(); }
uint64_t cpu_ns() { timespec ts{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"thread clock"); return uint64_t(ts.tv_sec)*1000000000 + ts.tv_nsec; }
int pin() { cpu_set_t allowed; CPU_ZERO(&allowed); check(sched_getaffinity(0,sizeof(allowed),&allowed)==0,"read affinity"); for (int i=0;i<CPU_SETSIZE;++i) if (CPU_ISSET(i,&allowed)) { cpu_set_t one; CPU_ZERO(&one); CPU_SET(i,&one); check(sched_setaffinity(0,sizeof(one),&one)==0,"pin core"); return i; } throw std::runtime_error("empty affinity"); }
std::string cpu_model() { std::ifstream f("/proc/cpuinfo"); std::string line; while (std::getline(f,line)) if (line.rfind("model name",0)==0 && line.find(':')!=line.npos) return line.substr(line.find(':')+1); return "unreported"; }

// Big-endian bit streams. At entry to put/get, fewer than eight bits are buffered.
struct Writer {
    Bytes out; uint64_t acc=0; unsigned bits=0;
    void put(uint64_t v,unsigned width) {
        check(width<=41 && v<(uint64_t(1)<<width),"writer range");
        acc=(acc<<width)|v; bits+=width;
        while (bits>=8) { bits-=8; out.push_back(Byte(acc>>bits)); }
        acc &= (uint64_t(1)<<bits)-1;
    }
    Bytes finish() { if (bits) out.push_back(Byte(acc<<(8-bits))); return std::move(out); }
};
struct Reader {
    const Byte* data; size_t size,pos=0; uint64_t acc=0; unsigned bits=0;
    uint64_t get(unsigned width) {
        while (bits<width) { valid(pos<size,"short bit stream"); acc=(acc<<8)|data[pos++]; bits+=8; }
        bits-=width; auto v=acc>>bits; acc &= (uint64_t(1)<<bits)-1; return v;
    }
    void finish() const { valid(pos==size && acc==0,"trailing data or nonzero padding"); }
};
using Coeffs = std::array<uint16_t,512>;
Coeffs stock_coeffs(const Bytes& pk) {
    valid(pk.size()==897 && pk[0]==9,"stock Falcon key header"); Reader r{pk.data()+1,pk.size()-1}; Coeffs c{};
    for (auto& v:c) { v=uint16_t(r.get(14)); valid(v<Q,"stock coefficient range"); } r.finish(); return c;
}
Bytes encode(const Coeffs& c,Mode mode) {
    for (auto v:c) check(v<Q,"encoder coefficient range");
    if (mode==Whole) {
        Bytes out(871,0); out[0]=0xd4;
        for (auto v:c) { uint32_t carry=v; for (size_t j=out.size()-1;j>0;--j) { carry+=uint32_t(out[j])*Q; out[j]=Byte(carry); carry>>=8; } check(carry==0,"whole-key capacity"); }
        return out;
    }
    Writer w; w.out.reserve(897); w.out.push_back(mode==Stock ? 9 : 0xd3);
    if (mode==Stock) { for (auto v:c) w.put(v,14); }
    else {
        for (size_t j=0;j<510;j+=3) w.put((uint64_t(c[j])*Q+c[j+1])*Q+c[j+2],41);
        w.put(c[510],14); w.put(c[511],14);
    }
    return w.finish();
}
Bytes decode(const Bytes& key,Mode mode) {
    Coeffs c{};
    if (mode==Whole) {
        valid(key.size()==871 && key[0]==0xd4,"whole-key length or tag"); Bytes digits(key.begin()+1,key.end()); size_t first=0;
        for (size_t j=c.size();j>0;--j) {
            uint32_t rem=0;
            for (size_t k=first;k<digits.size();++k) { uint32_t v=(rem<<8)|digits[k]; digits[k]=Byte(v/Q); rem=v%Q; }
            c[j-1]=uint16_t(rem); while (first<digits.size() && digits[first]==0) ++first;
        }
        valid(first==digits.size(),"whole-key value out of range");
    } else {
        valid(mode==Triplets && key.size()==876 && key[0]==0xd3,"triplet length or tag"); Reader r{key.data()+1,key.size()-1};
        for (size_t j=0;j<510;j+=3) {
            uint64_t v=r.get(41); valid(v<Q3,"triplet range"); c[j+2]=v%Q; v/=Q; c[j+1]=v%Q; c[j]=v/Q;
        }
        for (size_t j=510;j<512;++j) { c[j]=uint16_t(r.get(14)); valid(c[j]<Q,"tail coefficient range"); } r.finish();
    }
    return encode(c,Stock);
}
template<class F> void must_reject(F f) { try { f(); } catch (const Invalid&) { return; } throw std::runtime_error("invalid fixture accepted"); }
void test_codecs() {
    uint32_t seed=731; Coeffs c{};
    for (int sample=0;sample<64;++sample) {
        for (auto& v:c) { seed=1664525u*seed+1013904223u; v=sample==0 ? 0 : sample==1 ? Q-1 : seed%Q; }
        auto raw=encode(c,Stock); check(c==stock_coeffs(raw),"stock packing");
        for (Mode m:{Whole,Triplets}) check(decode(encode(c,m),m)==raw,"key round trip");
    }
    Bytes bad(871,255); bad[0]=0xd4; must_reject([&]{decode(bad,Whole);});
    auto t=encode(c,Triplets); t.back()|=1; must_reject([&]{decode(t,Triplets);});
    t=encode(c,Triplets); std::fill_n(t.begin()+1,6,255); must_reject([&]{decode(t,Triplets);});
    t=encode(c,Triplets); t[t.size()-2]=255; t.back()=252; must_reject([&]{decode(t,Triplets);});
    t=encode(c,Triplets); t[0]=0xd4; must_reject([&]{decode(t,Triplets);});
    t=encode(c,Triplets); t.pop_back(); must_reject([&]{decode(t,Triplets);});
}

using Alg = std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)>;
struct Owner { Digest msg{},commit{}; Bytes sig; std::array<Bytes,3> keys; };
Owner make_owner(OQS_SIG* alg,unsigned index,bool falcon) {
    Owner o; const std::string label="Sitoshi/first-use-triplet/payment/"+std::to_string(index);
    o.msg=hash(reinterpret_cast<const Byte*>(label.data()),label.size());
    auto& pk=o.keys[Stock]; pk.resize(alg->length_public_key); Bytes sk(alg->length_secret_key);
    check(OQS_SIG_keypair(alg,pk.data(),sk.data())==OQS_SUCCESS,"keygen"); o.sig.resize(alg->length_signature); size_t n=0;
    auto rc=OQS_SIG_sign(alg,o.sig.data(),&n,o.msg.data(),o.msg.size(),sk.data()); OQS_MEM_cleanse(sk.data(),sk.size());
    check(rc==OQS_SUCCESS && n>0 && n<=o.sig.size(),"sign"); o.sig.resize(n); o.commit=hash(pk.data(),pk.size());
    check(OQS_SIG_verify(alg,o.msg.data(),o.msg.size(),o.sig.data(),n,pk.data())==OQS_SUCCESS,"stock verify");
    if (falcon) {
        check(n==666,"expected padded Falcon"); auto c=stock_coeffs(pk);
        for (Mode m:{Whole,Triplets}) { o.keys[m]=encode(c,m); check(decode(o.keys[m],m)==pk,"real key reconstruction"); }
    }
    return o;
}
void compact(Bytes& b,size_t n) {
    if (n<253) b.push_back(Byte(n)); else { check(n<=65535,"fixture item too large"); b.push_back(253); b.push_back(Byte(n)); b.push_back(Byte(n>>8)); }
}
void item(Bytes& wire,const Bytes& value) { compact(wire,value.size()); wire.insert(wire.end(),value.begin(),value.end()); }
struct View {const Byte* p; size_t n;};
struct Cursor {
    const Bytes& b; size_t pos=0;
    unsigned number() { valid(pos<b.size(),"short CompactSize"); unsigned n=b[pos++]; if (n<253) return n; valid(n==253 && b.size()-pos>=2,"oversize or short CompactSize"); n=unsigned(b[pos])|(unsigned(b[pos+1])<<8); pos+=2; valid(n>=253,"nonminimal CompactSize"); return n; }
    View take() { auto n=number(); valid(n<=b.size()-pos,"truncated stack item"); View v{b.data()+pos,n}; pos+=n; return v; }
};
using Group=std::vector<Owner>;
Bytes panel(const Group& f,const Group& s,unsigned count,Mode m) {
    Bytes b; for (unsigned i=0;i<Owners;++i) { bool sq=i<count; const auto& o=sq?s[i]:f[i]; compact(b,2); item(b,o.sig); item(b,o.keys[sq?Stock:m]); } return b;
}
void verify(const Bytes& wire,const Group& f,const Group& s,unsigned count,Mode m,OQS_SIG* fa,OQS_SIG* sa) {
    Cursor r{wire};
    for (unsigned i=0;i<Owners;++i) {
        bool sq=i<count; const auto& o=sq?s[i]:f[i]; valid(r.number()==2,"stack count"); auto sig=r.take(),key=r.take(); Bytes raw;
        if (!sq && m!=Stock) { raw=decode(Bytes(key.p,key.p+key.n),m); key={raw.data(),raw.size()}; }
        auto* alg=sq?sa:fa; valid(key.n==alg->length_public_key && sig.n==o.sig.size(),"suite lengths");
        valid(hash(key.p,key.n)==o.commit,"funding key commitment"); valid(OQS_SIG_verify(alg,o.msg.data(),o.msg.size(),sig.p,sig.n,key.p)==OQS_SUCCESS,"payment signature");
    }
    valid(r.pos==wire.size(),"trailing stack data");
}
void run() {
    static_assert(sizeof(uint64_t)==8); int core=pin(); test_codecs();
    Alg fa(OQS_SIG_new("Falcon-padded-512"),OQS_SIG_free), sa(OQS_SIG_new("SQIsign-p324-3"),OQS_SIG_free); check(fa && sa,"required liboqs suites unavailable");
    Group f,s; for (unsigned i=0;i<Owners;++i) { f.push_back(make_owner(fa.get(),i,true)); s.push_back(make_owner(sa.get(),i,false)); }
    std::array<int,3> first{-1,-1,-1}; std::ostringstream rows,timings;
    for (unsigned n=0;n<=Owners;++n) {
        if (n) rows<<',';
        rows<<"{\"sqisign\":"<<n<<",\"layouts\":{";
        for (Mode m:{Stock,Whole,Triplets}) { auto b=panel(f,s,n,m); verify(b,f,s,n,m,fa.get(),sa.get()); if (m!=Stock) rows<<',';
            rows<<std::quoted(names[m])<<":{\"bytes\":"<<b.size()<<",\"sha256\":"<<std::quoted(hex(hash(b.data(),b.size())))<<'}';
            if (b.size()<50000 && first[m]<0) first[m]=int(n);
            if (m==Stock && n==39) check(b.size()==50404,"Turn 1519 framing mismatch");
        } rows<<"}}";
    }
    // Apply controls to the full reader as well as the isolated codec.
    for (Mode m:{Stock,Whole,Triplets}) {
        auto b=panel(f,s,0,m); auto original=b; b.push_back(0); must_reject([&]{verify(b,f,s,0,m,fa.get(),sa.get());});
        b=original; Cursor r{b}; check(r.number()==2,"control stack"); auto sig=r.take(); b[size_t(sig.p-b.data())+sig.n/2]^=1; must_reject([&]{verify(b,f,s,0,m,fa.get(),sa.get());});
        b=original; std::swap(f[0].commit,f[1].commit); must_reject([&]{verify(b,f,s,0,m,fa.get(),sa.get());}); std::swap(f[0].commit,f[1].commit);
    }
    std::set<unsigned> selected{0}; for (int v:first) { check(v>0 && v<=int(Owners),"cutoff missing"); selected.insert(unsigned(v-1)); selected.insert(unsigned(v)); }
    bool comma=false;
    for (auto n:selected) {
        std::array<Bytes,3> wires; std::array<std::vector<uint64_t>,3> ns;
        for (Mode m:{Stock,Whole,Triplets}) { wires[m]=panel(f,s,n,m); verify(wires[m],f,s,n,m,fa.get(),sa.get()); }
        // All six reader orders occur twice. Dataset sample indices remain paired.
        std::array<int,3> order{0,1,2};
        for (unsigned pass=0;pass<Passes;++pass) {
            for (int k:order) { Mode m=Mode(k); auto start=cpu_ns(); verify(wires[m],f,s,n,m,fa.get(),sa.get()); ns[m].push_back(cpu_ns()-start); }
            std::next_permutation(order.begin(),order.end());
        }
        if (comma) timings<<',';
        comma=true; timings<<"{\"sqisign\":"<<n<<",\"layouts\":{";
        for (Mode m:{Stock,Whole,Triplets}) {
            if (m!=Stock) timings<<',';
            timings<<std::quoted(names[m])<<":{\"thread_ns\":["; for (unsigned p=0;p<Passes;++p) { if (p) timings<<','; timings<<ns[m][p]; }
            auto sorted=ns[m]; std::sort(sorted.begin(),sorted.end()); timings<<"],\"median_thread_ns\":"<<std::fixed<<std::setprecision(1)<<0.5*(sorted[5]+sorted[6])<<'}';
        } timings<<"}}";
    }
    std::cout<<"{\"status\":\"PASS\",\"schema\":1,\"owners\":64,\"threshold_exclusive_B\":50000,\"scope\":\"concatenated independent two-item authorization stacks; suite and codec supplied by the spend condition; transaction envelopes excluded\",\"timed_region\":\"stack parsing, candidate key reconstruction, SHA256 funding commitment and stock liboqs verification; whole radix uses portable byte-array long division\",\"liboqs\":"<<std::quoted(OQS_version())<<",\"compiler\":"<<std::quoted(__VERSION__)<<",\"flags\":\"-O3 -std=c++17\",\"cpu\":"<<std::quoted(cpu_model())<<",\"pinned_cpu\":"<<core<<",\"first_under_limit\":{";
    for (Mode m:{Stock,Whole,Triplets}) { if (m!=Stock) std::cout<<','; std::cout<<std::quoted(names[m])<<':'<<first[m]; }
    std::cout<<"},\"panels\":["<<rows.str()<<"],\"timings\":["<<timings.str()<<"]}\n";
}
int main() { try { run(); return 0; } catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; } }
