// Compare Boolean circuits for BIP-32 master HMAC derivation from a 64-byte seed.
// Each execution evaluates 64 public fixtures in parallel, one per bit of a word.
// AND depth models multiplicative depth over GF(2). CPU samples time the circuit
// interpreter. Neither quantity directly measures a STARK prover or verifier.
#include <openssl/hmac.h>
#include <openssl/sha.h>
#include <openssl/crypto.h>
#include <sched.h>
#include <time.h>
#include <unistd.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint64_t;
using Word = std::array<int,64>;
using State = std::array<Word,8>;
using Digest = std::array<unsigned char,64>;
using Planes = std::array<U,512>;
static void check(bool ok, const char* message) { if (!ok) throw std::runtime_error(message); }
static constexpr U K[] = {
  0x428a2f98d728ae22ULL,0x7137449123ef65cdULL,0xb5c0fbcfec4d3b2fULL,0xe9b5dba58189dbbcULL,
  0x3956c25bf348b538ULL,0x59f111f1b605d019ULL,0x923f82a4af194f9bULL,0xab1c5ed5da6d8118ULL,
  0xd807aa98a3030242ULL,0x12835b0145706fbeULL,0x243185be4ee4b28cULL,0x550c7dc3d5ffb4e2ULL,
  0x72be5d74f27b896fULL,0x80deb1fe3b1696b1ULL,0x9bdc06a725c71235ULL,0xc19bf174cf692694ULL,
  0xe49b69c19ef14ad2ULL,0xefbe4786384f25e3ULL,0x0fc19dc68b8cd5b5ULL,0x240ca1cc77ac9c65ULL,
  0x2de92c6f592b0275ULL,0x4a7484aa6ea6e483ULL,0x5cb0a9dcbd41fbd4ULL,0x76f988da831153b5ULL,
  0x983e5152ee66dfabULL,0xa831c66d2db43210ULL,0xb00327c898fb213fULL,0xbf597fc7beef0ee4ULL,
  0xc6e00bf33da88fc2ULL,0xd5a79147930aa725ULL,0x06ca6351e003826fULL,0x142929670a0e6e70ULL,
  0x27b70a8546d22ffcULL,0x2e1b21385c26c926ULL,0x4d2c6dfc5ac42aedULL,0x53380d139d95b3dfULL,
  0x650a73548baf63deULL,0x766a0abb3c77b2a8ULL,0x81c2c92e47edaee6ULL,0x92722c851482353bULL,
  0xa2bfe8a14cf10364ULL,0xa81a664bbc423001ULL,0xc24b8b70d0f89791ULL,0xc76c51a30654be30ULL,
  0xd192e819d6ef5218ULL,0xd69906245565a910ULL,0xf40e35855771202aULL,0x106aa07032bbd1b8ULL,
  0x19a4c116b8d2d0c8ULL,0x1e376c085141ab53ULL,0x2748774cdf8eeb99ULL,0x34b0bcb5e19b48a8ULL,
  0x391c0cb3c5c95a63ULL,0x4ed8aa4ae3418acbULL,0x5b9cca4f7763e373ULL,0x682e6ff3d6b2b8a3ULL,
  0x748f82ee5defb2fcULL,0x78a5636f43172f60ULL,0x84c87814a1f0ab72ULL,0x8cc702081a6439ecULL,
  0x90befffa23631e28ULL,0xa4506cebde82bde9ULL,0xbef9a3f7b2c67915ULL,0xc67178f2e372532bULL,
  0xca273eceea26619cULL,0xd186b8c721c0c207ULL,0xeada7dd6cde0eb1eULL,0xf57d4f7fee6ed178ULL,
  0x06f067aa72176fbaULL,0x0a637dc5a2c898a6ULL,0x113f9804bef90daeULL,0x1b710b35131c471bULL,
  0x28db77f523047d84ULL,0x32caab7b40c72493ULL,0x3c9ebe0a15c9bebcULL,0x431d67c49c100d4cULL,
  0x4cc5d4becb3e42b6ULL,0x597f299cfc657e2aULL,0x5fcb6fab3ad6faecULL,0x6c44198c4a475817ULL
};
static_assert(sizeof(K)/sizeof(K[0]) == 80);
static Word constant(U x) {
    Word w{};
    for (int i=0;i<64;++i) w[i]=(x>>i)&1;
    return w;
}
static State midstate(unsigned char pad) {
    std::array<unsigned char,128> block;
    block.fill(pad);
    const std::string key="Bitcoin seed";
    for (size_t i=0;i<key.size();++i) block[i]^=key[i];
    SHA512_CTX ctx;
    check(SHA512_Init(&ctx)==1 && SHA512_Update(&ctx,block.data(),block.size())==1,"SHA-512 prefix");
    check(ctx.num==0,"prefix must end at a block boundary");
    State result;
    for (int i=0;i<8;++i) result[i]=constant(ctx.h[i]);
    return result;
}

enum Mode { SerialRipple, SavedRipple, SavedPrefix };
struct Gate { int a,b; bool nonlinear; };
struct Circuit {
    static constexpr int first_gate=514; // constant zero, constant one, 512 seed bits
    Mode mode;
    std::vector<Gate> gates;
    std::vector<int> live;
    std::vector<U> values;
    State output;
    size_t and_count=0;
    int depth=0;
    explicit Circuit(Mode m):mode(m) {
        State seed;
        for (int w=0;w<8;++w) for (int b=0;b<64;++b) seed[w][b]=2+64*w+b;
        auto inner=compress(midstate(0x36),seed);
        output=compress(midstate(0x5c),inner);
        finalize();
    }
    int gate(int a,int b,bool nonlinear) {
        gates.push_back({a,b,nonlinear});
        return first_gate+static_cast<int>(gates.size())-1;
    }
    int x(int a,int b) {
        if (a==b) return 0;
        if (a==0 || b==0) return a|b;
        return gate(a,b,false);
    }
    int product(int a,int b) {
        if (!a || !b) return 0;
        if (a==1 || a==b) return b;
        if (b==1) return a;
        return gate(a,b,true);
    }
    int majority(int a,int b,int c) { return x(a,product(x(a,b),x(a,c))); }
    Word sigma(const Word& a,int r,int s,int t,bool shift=false) {
        Word out;
        for (int i=0;i<64;++i) {
            int last=shift && i+t>=64 ? 0 : a[(i+t)%64];
            out[i]=x(x(a[(i+r)%64],a[(i+s)%64]),last);
        }
        return out;
    }
    Word add(const Word& a,const Word& b) {
        Word out;
        if (mode!=SavedPrefix) {
            int carry=0;
            for (int i=0;i<64;++i) {
                int p=x(a[i],b[i]);
                out[i]=x(p,carry);
                if (i<63) carry=x(a[i],product(p,x(a[i],carry)));
            }
            return out;
        }
        Word p{},g{},sum_bits;
        for (int i=0;i<64;++i) {
            sum_bits[i]=p[i]=x(a[i],b[i]);
            if (i<63) g[i]=product(a[i],b[i]);
        }
        // Brent-Kung prefix tree. Generate and propagated-generate are disjoint.
        auto join=[&](int i,int j) {
            g[i]=x(g[i],product(p[i],g[j]));
            p[i]=product(p[i],p[j]);
        };
        for (int d=1;d<=32;d*=2) for (int i=2*d-1;i<63;i+=2*d) join(i,i-d);
        for (int d=16;d>=1;d/=2) for (int i=3*d-1;i<63;i+=2*d) join(i,i-d);
        out[0]=sum_bits[0];
        for (int i=1;i<64;++i) out[i]=x(sum_bits[i],g[i-1]);
        return out;
    }
    std::array<Word,2> reduce(const Word& a,const Word& b,const Word& c) {
        Word sum,carry{};
        for (int i=0;i<64;++i) {
            int p=x(a[i],b[i]);
            sum[i]=x(p,c[i]);
            if (i<63) carry[i+1]=x(a[i],product(p,x(a[i],c[i])));
        }
        return {sum,carry};
    }
    Word sum4(const Word& a,const Word& b,const Word& c,const Word& d) {
        if (mode==SerialRipple) return add(add(add(a,b),c),d);
        auto u=reduce(a,b,c);
        auto v=reduce(u[0],u[1],d);
        return add(v[0],v[1]);
    }
    State compress(const State& iv,const State& message) {
        std::array<Word,80> w{};
        std::copy(message.begin(),message.end(),w.begin());
        w[8]=constant(U(1)<<63);
        w[15]=constant(1536); // 128-byte HMAC prefix and 64-byte seed or inner digest
        for (int i=16;i<80;++i) {
            auto small0=sigma(w[i-15],1,8,7,true);
            auto small1=sigma(w[i-2],19,61,6,true);
            w[i]=sum4(small1,w[i-7],small0,w[i-16]);
        }
        State h=iv;
        for (int i=0;i<80;++i) {
            Word ch,maj;
            for (int b=0;b<64;++b) {
                ch[b]=x(h[6][b],product(h[4][b],x(h[5][b],h[6][b])));
                maj[b]=majority(h[0][b],h[1][b],h[2][b]);
            }
            auto big0=sigma(h[0],28,34,39),big1=sigma(h[4],14,18,41);
            auto k=constant(K[i]);
            Word next_a,next_e;
            if (mode==SerialRipple) {
                auto t1=add(sum4(h[7],big1,ch,k),w[i]);
                next_e=add(h[3],t1);
                next_a=add(t1,add(big0,maj));
            } else {
                auto u=reduce(h[7],big1,ch);
                auto v=reduce(u[0],u[1],k);
                auto t1=reduce(v[0],v[1],w[i]);
                auto e=reduce(t1[0],t1[1],h[3]);
                next_e=add(e[0],e[1]);
                next_a=sum4(t1[0],t1[1],big0,maj);
            }
            h={next_a,h[0],h[1],h[2],next_e,h[4],h[5],h[6]};
        }
        for (int i=0;i<8;++i) h[i]=add(iv[i],h[i]);
        return h;
    }
    void finalize() {
        size_t n=first_gate+gates.size();
        std::vector<unsigned char> used(n);
        for (auto& w:output) for (int id:w) used[id]=1;
        for (int i=static_cast<int>(gates.size())-1;i>=0;--i) {
            if (!used[first_gate+i]) continue;
            used[gates[i].a]=used[gates[i].b]=1;
            live.push_back(i);
        }
        std::reverse(live.begin(),live.end());
        std::vector<int> levels(n);
        for (int i:live) {
            const auto& g=gates[i];
            levels[first_gate+i]=std::max(levels[g.a],levels[g.b])+int(g.nonlinear);
            and_count+=g.nonlinear;
        }
        for (auto& w:output) for (int id:w) depth=std::max(depth,levels[id]);
        values.resize(n);
        values[1]=~U(0);
    }
    Planes eval(const Planes& seed) {
        std::copy(seed.begin(),seed.end(),values.begin()+2);
        for (int i:live) {
            const auto& g=gates[i];
            U a=values[g.a],b=values[g.b];
            values[first_gate+i]=g.nonlinear ? (a&b) : (a^b);
        }
        Planes out;
        for (int w=0;w<8;++w) for (int b=0;b<64;++b) out[64*w+b]=values[output[w][b]];
        return out;
    }
};

static void pack(Planes& dst,const Digest& src,int lane) {
    for (int w=0;w<8;++w) for (int b=0;b<64;++b)
        dst[w*64+b]|=U((src[w*8+7-b/8]>>(b%8))&1)<<lane;
}
struct Panel { Planes seed{},expected{}; };
static std::array<Panel,3> fixtures() {
    std::array<Panel,3> panels{};
    for (int i=0;i<192;++i) {
        Digest seed{},digest{};
        auto label=std::string("Sitoshi/SR1/master-HMAC/carry/")+std::to_string(i);
        check(SHA512(reinterpret_cast<const unsigned char*>(label.data()),label.size(),seed.data())!=nullptr,"fixture seed");
        if (i==0) seed.fill(0);
        if (i==1) seed.fill(255);
        if (i==2) for (int j=0;j<64;++j) seed[j]=static_cast<unsigned char>(255-3*j);
        unsigned len=0;
        check(HMAC(EVP_sha512(),"Bitcoin seed",12,seed.data(),seed.size(),digest.data(),&len)!=nullptr && len==64,"OpenSSL HMAC");
        pack(panels[i/64].seed,seed,i%64);
        pack(panels[i/64].expected,digest,i%64);
    }
    return panels;
}
static U cpu_ns() {
    timespec ts{};
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"thread clock");
    return U(ts.tv_sec)*1000000000+ts.tv_nsec;
}
static int pin_cpu() {
    cpu_set_t available;
    CPU_ZERO(&available);
    check(sched_getaffinity(0,sizeof(available),&available)==0,"read affinity");
    for (int i=0;i<CPU_SETSIZE;++i) if (CPU_ISSET(i,&available)) {
        cpu_set_t one;
        CPU_ZERO(&one);
        CPU_SET(i,&one);
        check(sched_setaffinity(0,sizeof(one),&one)==0,"pin benchmark");
        return i;
    }
    throw std::runtime_error("empty affinity");
}
static void run() {
    int cpu=pin_cpu();
    auto panels=fixtures();
    std::array<Circuit,3> circuits={Circuit(SerialRipple),Circuit(SavedRipple),Circuit(SavedPrefix)};
    const char* names[]={"serial_ripple","carry_save_ripple","carry_save_brent_kung"};
    std::array<std::vector<U>,3> samples;
    for (auto& c:circuits) for (auto& p:panels) check(c.eval(p.seed)==p.expected,"HMAC warmup mismatch");
    // Rotate order independently of the fixture panel over each nine-round cycle.
    for (int r=0;r<21;++r) {
        auto& p=panels[r%3];
        for (int slot=0;slot<3;++slot) {
            int m=(slot+r+r/3)%3;
            U begin=cpu_ns();
            auto digest=circuits[m].eval(p.seed);
            U elapsed=cpu_ns()-begin;
            check(digest==p.expected && elapsed>0,"timed HMAC mismatch or clock failure");
            samples[m].push_back(elapsed);
        }
    }
    const std::string path="benchmarks/sr1_master_hmac_carry_circuits.json";
    auto tmp=path+"."+std::to_string(getpid())+".tmp";
    std::ofstream out(tmp);
    out.exceptions(std::ios::failbit|std::ios::badbit);
    out<<"{\n  \"status\":\"PASS\",\"seed_bytes\":64,\"fixtures\":192,\"lanes_per_evaluation\":64,\"pinned_logical_cpu\":"<<cpu
       <<",\"openssl\":\""<<OpenSSL_version(OPENSSL_VERSION)<<"\",\"compiler\":\""<<__VERSION__<<"\",\n"
       <<"  \"scope\":\"BIP-32 master HMAC Boolean circuits. Free XOR for AND-depth accounting. Times cover input load, live gate evaluation and output extraction.\",\n  \"circuits\":[\n";
    for (int m=0;m<3;++m) {
        auto& c=circuits[m];
        auto sorted=samples[m];
        std::sort(sorted.begin(),sorted.end());
        out<<"    {\"design\":\""<<names[m]<<"\",\"and_gates\":"<<c.and_count<<",\"xor_gates\":"<<c.live.size()-c.and_count
           <<",\"and_depth\":"<<c.depth<<",\"median_cpu_ns_per_64_seeds\":"<<sorted[sorted.size()/2]<<",\"raw_cpu_ns\":[";
        for (size_t j=0;j<samples[m].size();++j) out<<(j?",":"")<<samples[m][j];
        out<<"]}"<<(m==2?"\n":",\n");
        std::cout<<names[m]<<" and_gates="<<c.and_count<<" and_depth="<<c.depth<<" median_cpu_ns_per_64_seeds="<<sorted[sorted.size()/2]<<'\n';
    }
    out<<"  ]\n}\n";
    out.close();
    check(std::rename(tmp.c_str(),path.c_str())==0,"publish benchmark JSON");
    std::cout<<"PASS 192 full OpenSSL HMAC comparisons per circuit; dataset="<<path<<'\n';
}
int main() {
    try { run(); return 0; }
    catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
