// Full verification of pure SLH-DSA-SHA2-128s. Compare WOTS+ schedules on identical signatures.
// Build on x86-64 Linux with GCC, -O3 -mavx2 -std=c++17 -loqs -lcrypto.
#include <oqs/oqs.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = uint8_t;
using Node = std::array<Byte,16>;
using Hash = std::array<Byte,32>;
using Addr = std::array<Byte,22>;
using Digits = std::array<unsigned,35>;
using Ends = std::array<Node,35>;
using Word = uint32_t __attribute__((vector_size(32)));
static_assert(sizeof(Node)==16 && sizeof(Ends)==560);
constexpr size_t SIG_BYTES = 7856;
constexpr unsigned PANEL = 32;
enum Mode { Stock, Scalar, Ordered, Grouped };

void require(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
uint32_t load32(const Byte* p) {
    return (uint32_t(p[0])<<24) | (uint32_t(p[1])<<16) | (uint32_t(p[2])<<8) | p[3];
}
void put32(Byte* p, uint32_t x) {
    for (int i=3; i>=0; --i) { p[i]=Byte(x); x>>=8; }
}
Addr address(unsigned layer, uint64_t tree, unsigned type, unsigned keypair, unsigned a=0, unsigned b=0) {
    Addr out{};
    out[0]=Byte(layer);
    for (int i=8; i>=1; --i) { out[i]=Byte(tree); tree>>=8; }
    out[9]=Byte(type);
    put32(out.data()+10,keypair); put32(out.data()+14,a); put32(out.data()+18,b);
    return out;
}
struct SeedHash {
    SHA256_CTX prefix;
    explicit SeedHash(const Byte* seed) {
        std::array<Byte,64> block{};
        std::copy_n(seed,16,block.begin());
        SHA256_Init(&prefix); SHA256_Update(&prefix,block.data(),block.size());
    }
    Node digest(const Addr& addr, const void* data, size_t size) const {
        SHA256_CTX ctx=prefix;
        SHA256_Update(&ctx,addr.data(),addr.size()); SHA256_Update(&ctx,data,size);
        Hash full{}; SHA256_Final(full.data(),&ctx);
        Node out{}; std::copy_n(full.begin(),16,out.begin()); return out;
    }
};
struct Payment {
    Hash pk{}, message{};
    std::array<Byte,SIG_BYTES> sig{};
};
Hash message_digest(const Payment& p) {
    const Byte pure_empty_context[2]={0,0};
    SHA256_CTX ctx;
    SHA256_Init(&ctx); SHA256_Update(&ctx,p.sig.data(),16); SHA256_Update(&ctx,p.pk.data(),32);
    SHA256_Update(&ctx,pure_empty_context,2); SHA256_Update(&ctx,p.message.data(),p.message.size());
    Hash inner{}; SHA256_Final(inner.data(),&ctx);
    std::array<Byte,68> mgf{}; // R || PK.seed || inner || I2OSP(0,4)
    std::copy_n(p.sig.begin(),16,mgf.begin()); std::copy_n(p.pk.begin(),16,mgf.begin()+16);
    std::copy(inner.begin(),inner.end(),mgf.begin()+32);
    Hash out{}; SHA256(mgf.data(),mgf.size(),out.data()); return out;
}
Node climb(const SeedHash& hash, Node value, const Byte*& cursor, unsigned levels,
           unsigned layer, uint64_t tree, unsigned type, unsigned keypair, unsigned index) {
    for (unsigned level=1; level<=levels; ++level) {
        std::array<Byte,32> pair{};
        const unsigned offset=(index&1)*16;
        std::copy(value.begin(),value.end(),pair.begin()+offset);
        std::copy_n(cursor,16,pair.begin()+16-offset); cursor+=16;
        index>>=1;
        value=hash.digest(address(layer,tree,type,keypair,level,index),pair.data(),pair.size());
    }
    return value;
}
Node fors_root(const SeedHash& hash, const Hash& md, const Byte*& cursor, uint64_t tree, unsigned leaf) {
    std::array<Node,14> roots{};
    for (unsigned i=0; i<roots.size(); ++i) {
        const unsigned off=3*(i/2);
        const unsigned local=(i&1) ? ((md[off+1]&15)<<8 | md[off+2]) : (md[off]<<4 | md[off+1]>>4);
        const unsigned index=(i<<12) + local;
        Node value=hash.digest(address(0,tree,3,leaf,0,index),cursor,16); cursor+=16;
        roots[i]=climb(hash,value,cursor,12,0,tree,3,leaf,index);
    }
    return hash.digest(address(0,tree,4,leaf),roots.data(),sizeof(roots));
}
Digits wots_digits(const Node& root) {
    Digits d{}; unsigned checksum=0;
    for (unsigned i=0; i<16; ++i) {
        d[2*i]=root[i]>>4; d[2*i+1]=root[i]&15;
        checksum+=30-d[2*i]-d[2*i+1];
    }
    d[32]=checksum>>8; d[33]=(checksum>>4)&15; d[34]=checksum&15;
    return d;
}
constexpr uint32_t K[64]={
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
Word broadcast(uint32_t x) { return Word{x,x,x,x,x,x,x,x}; }
template<int n> Word rotr(Word x) { return (x>>n)|(x<<(32-n)); }
// Compress eight SHA-256 blocks sharing the public-seed midstate. Return four digest words per lane.
void compress8(const Word initial[8], Word w[64], Word out[4]) {
    for (int i=16; i<64; ++i) {
        Word x=w[i-15], y=w[i-2];
        w[i]=w[i-16]+(rotr<7>(x)^rotr<18>(x)^(x>>3))+w[i-7]+(rotr<17>(y)^rotr<19>(y)^(y>>10));
    }
    Word a=initial[0],b=initial[1],c=initial[2],d=initial[3];
    Word e=initial[4],f=initial[5],g=initial[6],h=initial[7];
    for (int i=0; i<64; ++i) {
        Word t=h+(rotr<6>(e)^rotr<11>(e)^rotr<25>(e))+((e&f)^((~e)&g))+broadcast(K[i])+w[i];
        Word u=(rotr<2>(a)^rotr<13>(a)^rotr<22>(a))+((a&b)^(a&c)^(b&c));
        h=g; g=f; f=e; e=d+t; d=c; c=b; b=a; a=t+u;
    }
    out[0]=a+initial[0]; out[1]=b+initial[1]; out[2]=c+initial[2]; out[3]=d+initial[3];
}
std::array<unsigned,35> schedule(const Digits& digits, bool group) {
    std::array<unsigned,35> order{};
    if (!group) { for (unsigned i=0; i<35; ++i) order[i]=i; return order; }
    std::array<unsigned,16> next{};
    for (unsigned digit:digits) ++next[digit];
    unsigned offset=0;
    for (unsigned& n:next) { unsigned count=n; n=offset; offset+=count; }
    for (unsigned i=0; i<35; ++i) order[next[digits[i]]++]=i;
    return order;
}
Ends vector_chains(const SeedHash& hash, const Addr& base, const Digits& digits, const Byte* sig,
                   bool group, uint64_t* count) {
    const auto order=schedule(digits,group);
    Ends ends{}; Word initial[8];
    for (unsigned i=0; i<8; ++i) initial[i]=broadcast(hash.prefix.h[i]);
    for (unsigned first=0; first<35; first+=8) {
        Word w[64]{}, x[4]{}, starts{}, chains{};
        const unsigned used=std::min(8u,35-first);
        unsigned minimum=15;
        for (unsigned lane=0; lane<8; ++lane) {
            const unsigned chain=order[first+std::min(lane,used-1)];
            starts[lane]=digits[chain]; chains[lane]=chain;
            minimum=std::min(minimum,digits[chain]);
            for (unsigned j=0; j<4; ++j) x[j][lane]=load32(sig+16*chain+4*j);
        }
        if (count) *count+=15-minimum;
        for (unsigned j=0; j<4; ++j) w[j]=broadcast(load32(base.data()+4*j));
        // ADRSc is 22 bytes. Its chain and step fit in one byte each. Input starts midway through w[5].
        w[4]=chains<<16; w[15]=broadcast((64+22+16)*8);
        for (unsigned step=minimum; step<15; ++step) {
            w[5]=broadcast(step<<16)|(x[0]>>16);
            for (unsigned j=1; j<4; ++j) w[5+j]=(x[j-1]<<16)|(x[j]>>16);
            w[9]=(x[3]<<16)|broadcast(0x8000);
            Word updated[4]; compress8(initial,w,updated);
            Word mask=(Word)(starts<=broadcast(step));
            for (unsigned j=0; j<4; ++j) x[j]=(x[j]&~mask)|(updated[j]&mask);
        }
        for (unsigned lane=0; lane<used; ++lane)
            for (unsigned j=0; j<4; ++j) put32(ends[order[first+lane]].data()+4*j,x[j][lane]);
    }
    return ends;
}
Ends scalar_chains(const SeedHash& hash, Addr addr, const Digits& digits, const Byte* sig) {
    Ends ends{};
    for (unsigned i=0; i<35; ++i) {
        std::copy_n(sig+16*i,16,ends[i].begin()); put32(addr.data()+14,i);
        for (unsigned step=digits[i]; step<15; ++step) {
            put32(addr.data()+18,step); ends[i]=hash.digest(addr,ends[i].data(),16);
        }
    }
    return ends;
}
bool verify(OQS_SIG* alg, const Payment& p, Mode mode, uint64_t* count=nullptr) {
    if (mode==Stock) return OQS_SIG_verify(alg,p.message.data(),32,p.sig.data(),SIG_BYTES,p.pk.data())==OQS_SUCCESS;
    const SeedHash hash(p.pk.data()); const Hash md=message_digest(p);
    uint64_t tree=0;
    for (unsigned i=21; i<28; ++i) tree=(tree<<8)|md[i];
    tree&=(uint64_t(1)<<54)-1;
    unsigned leaf=((unsigned(md[28])<<8)|md[29])&511;
    const Byte* cursor=p.sig.data()+16;
    Node root=fors_root(hash,md,cursor,tree,leaf);
    for (unsigned layer=0; layer<7; ++layer) {
        const Digits digits=wots_digits(root);
        const Addr addr=address(layer,tree,0,leaf);
        Ends ends=mode==Scalar ? scalar_chains(hash,addr,digits,cursor)
                               : vector_chains(hash,addr,digits,cursor,mode==Grouped,count);
        cursor+=sizeof(ends);
        root=hash.digest(address(layer,tree,1,leaf),ends.data(),sizeof(ends));
        root=climb(hash,root,cursor,9,layer,tree,2,0,leaf);
        leaf=unsigned(tree&511); tree>>=9;
    }
    require(cursor==p.sig.data()+SIG_BYTES,"signature cursor");
    return std::equal(root.begin(),root.end(),p.pk.begin()+16);
}
void check_lanes() {
    Hash seed{}; std::array<Byte,560> signature{};
    for (unsigned i=0; i<signature.size(); ++i) signature[i]=Byte(37*i+i/16);
    for (unsigned i=0; i<seed.size(); ++i) seed[i]=Byte(i+1);
    SeedHash hash(seed.data()); const Addr addr=address(6,0x123456789abcULL,0,511);
    for (unsigned trial=0; trial<32; ++trial) {
        Digits digits{};
        for (unsigned i=0; i<35; ++i) digits[i]=trial<16 ? trial : (i*7+trial)%16;
        const Ends ref=scalar_chains(hash,addr,digits,signature.data());
        for (bool group:{false,true}) require(vector_chains(hash,addr,digits,signature.data(),group,nullptr)==ref,"chain endpoint differential");
    }
}
int pin_cpu() {
    cpu_set_t mask; CPU_ZERO(&mask);
    require(sched_getaffinity(0,sizeof(mask),&mask)==0,"get affinity");
    int cpu=0; while (cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&mask)) ++cpu;
    require(cpu<CPU_SETSIZE,"empty affinity"); CPU_ZERO(&mask); CPU_SET(cpu,&mask);
    require(sched_setaffinity(0,sizeof(mask),&mask)==0,"pin CPU"); return cpu;
}
uint64_t cpu_ns() {
    timespec t{}; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread CPU clock");
    return uint64_t(t.tv_sec)*1000000000ULL+t.tv_nsec;
}
std::string cpu_model() {
    std::ifstream f("/proc/cpuinfo"); std::string line;
    while (std::getline(f,line)) if (line.rfind("model name",0)==0) return line.substr(line.find(':')+2);
    return "unreported";
}
int run() {
    require(__builtin_cpu_supports("avx2"),"AVX2 CPU required");
    const int cpu=pin_cpu(); check_lanes(); OQS_init();
    const char* chosen=nullptr;
    for (const char* name:{"SLH_DSA_PURE_SHA2_128S","SLH-DSA-SHA2-128s"})
        if (OQS_SIG_alg_is_enabled(name)) { chosen=name; break; }
    require(chosen,"pure SLH-DSA-SHA2-128s missing");
    std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)> alg(OQS_SIG_new(chosen),OQS_SIG_free);
    require(alg && alg->length_public_key==32 && alg->length_signature==SIG_BYTES,"mechanism sizes");
    std::vector<Payment> panel(PANEL);
    for (unsigned i=0; i<PANEL; ++i) {
        Payment& p=panel[i];
        std::vector<Byte> sk(alg->length_secret_key); size_t len=0;
        require(OQS_SIG_keypair(alg.get(),p.pk.data(),sk.data())==OQS_SUCCESS,"keypair");
        for (unsigned j=0; j<i; ++j) require(p.pk!=panel[j].pk,"duplicate fixture key");
        const std::string label="Sitoshi/SLH-WOTS-schedule/payment/"+std::to_string(i);
        SHA256(reinterpret_cast<const Byte*>(label.data()),label.size(),p.message.data());
        auto rc=OQS_SIG_sign(alg.get(),p.sig.data(),&len,p.message.data(),32,sk.data());
        OQS_MEM_cleanse(sk.data(),sk.size()); require(rc==OQS_SUCCESS && len==SIG_BYTES,"sign");
    }
    uint64_t batches[2]{};
    for (const Payment& p:panel) {
        uint64_t per_sig[2]{};
        require(verify(alg.get(),p,Stock),"stock acceptance"); require(verify(alg.get(),p,Scalar),"scalar acceptance");
        require(verify(alg.get(),p,Ordered,&per_sig[0]),"ordered acceptance");
        require(verify(alg.get(),p,Grouped,&per_sig[1]),"grouped acceptance");
        require(per_sig[1]<=per_sig[0],"grouping increased vector batch count");
        for (unsigned j=0; j<2; ++j) batches[j]+=per_sig[j];
    }
    for (unsigned test=0; test<6; ++test) {
        Payment p=panel[test];
        if (test==0) p.message[0]^=1;
        if (test==1) p.pk=panel[test+1].pk;
        if (test==2) p.sig[0]^=1;
        if (test==3) p.sig[16]^=1;
        if (test==4) p.sig[16+14*13*16]^=1;
        if (test==5) p.sig.back()^=1;
        for (Mode m:{Stock,Scalar,Ordered,Grouped}) require(!verify(alg.get(),p,m),"altered fixture accepted");
    }
    uint64_t times[4][8]{};
    for (unsigned round=0; round<8; ++round) {
        for (unsigned slot=0; slot<4; ++slot) {
            Mode mode=Mode((round+(round<4 ? slot : 3-slot))%4);
            const uint64_t start=cpu_ns();
            unsigned accepted=0;
            for (unsigned i=0; i<PANEL; ++i) accepted+=verify(alg.get(),panel[(i+round)%PANEL],mode);
            times[mode][round]=cpu_ns()-start;
            require(accepted==PANEL && times[mode][round]>0,"timed verification");
        }
    }
    std::cout<<"{\"status\":\"PASS\",\"mechanism\":"<<std::quoted(chosen)<<",\"liboqs\":"<<std::quoted(OQS_version())
             <<",\"openssl\":"<<std::quoted(OpenSSL_version(OPENSSL_VERSION))<<",\"cpu\":"<<cpu<<",\"cpu_model\":"<<std::quoted(cpu_model())
             <<",\"compiler\":"<<std::quoted(__VERSION__)<<",\"independent_keys\":"<<PANEL<<",\"signature_bytes_each\":"<<SIG_BYTES
             <<",\"chain_differential_panels\":32,\"altered_fixtures\":6,\"wots_vector_compressions\":{\"ordered\":"<<batches[0]<<",\"grouped\":"<<batches[1]<<"},\"thread_cpu_ns_per_panel\":{";
    const char* names[]={"stock_liboqs","scalar_openssl","avx2_ordered","avx2_grouped"};
    for (unsigned m=0; m<4; ++m) {
        if (m) std::cout<<',';
        std::cout<<std::quoted(names[m])<<":[";
        for (unsigned r=0; r<8; ++r) { if (r) std::cout<<','; std::cout<<times[m][r]; }
        std::cout<<']';
    }
    std::cout<<"},\"median_paired_grouped_time_ratio\":{";
    for (unsigned m=0; m<3; ++m) {
        std::array<double,8> ratios{};
        for (unsigned r=0; r<8; ++r) ratios[r]=double(times[Grouped][r])/times[m][r];
        std::sort(ratios.begin(),ratios.end()); if (m) std::cout<<',';
        std::cout<<std::quoted(names[m])<<':'<<std::setprecision(9)<<(ratios[3]+ratios[4])/2;
    }
    std::cout<<"},\"scope\":\"Warm full signature verification over synthetic 32-byte payment digests. Key generation and signing excluded. Native paths share scalar FORS and Merkle routines. Single x86 host.\"}\n";
    return 0;
}
int main() {
    try { return run(); }
    catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
