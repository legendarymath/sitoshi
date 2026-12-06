// Single-core ML-DSA-44 verification of disposable 32-byte payment digests.
// The input is an already-resolved list of (public key, digest, signature).
// Script execution, signature hashing, wire parsing and chain state are outside the timer.
// Build with g++ -O3 -std=c++17 mldsa44_grouped_payment_verify.cpp -loqs -lcrypto -pthread
#include <oqs/oqs.h>
#include <openssl/evp.h>
#include <openssl/crypto.h>
#include <sched.h>
#include <time.h>
#include <sys/utsname.h>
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
#include <utility>
#include <vector>

using Byte = uint8_t;
template<size_t N> using Bytes = std::array<Byte,N>;
using Poly = std::array<int,256>;
constexpr int q = 8380417, gamma2 = (q-1)/88;
constexpr size_t payments = 1024;
using Key = Bytes<1312>;
using Msg = Bytes<32>;
using Sig = Bytes<2420>;
struct Payment { Key key; Msg msg; Sig sig; };
struct Expanded { std::array<std::array<Poly,4>,4> a; std::array<Poly,4> t; Bytes<64> tr; };
using Scheme = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
using Context = std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)>;
void require(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }

void xof(const EVP_MD* md, const Byte* input, size_t len, Byte* output, size_t outlen) {
    Context ctx(EVP_MD_CTX_new(),EVP_MD_CTX_free);
    require(ctx && EVP_DigestInit_ex(ctx.get(),md,nullptr)==1 &&
            EVP_DigestUpdate(ctx.get(),input,len)==1 &&
            EVP_DigestFinalXOF(ctx.get(),output,outlen)==1,"SHAKE failed");
}
int add(int a,int b) { int v=a+b; return v>=q ? v-q : v; }
int sub(int a,int b) { int v=a-b; return v<0 ? v+q : v; }
int mul(int a,int b) { return int(int64_t(a)*b%q); }
const auto roots = [] {
    std::array<int,256> out{};
    int p=1;
    for (unsigned i=0;i<256;++i) {
        unsigned r=0;
        for (unsigned b=0;b<8;++b) r=(r<<1)|((i>>b)&1);
        out[r]=p; p=mul(p,1753);
    }
    return out;
}();
void ntt(Poly& a) {
    int k=0;
    for (int len=128;len;len/=2) for (int i=0;i<256;i+=2*len) {
        int z=roots[++k];
        for (int j=i;j<i+len;++j) {
            int t=mul(z,a[j+len]), u=a[j]; a[j]=add(u,t); a[j+len]=sub(u,t);
        }
    }
}
void inverse_ntt(Poly& a) {
    int k=256;
    for (int len=1;len<=128;len*=2) for (int i=0;i<256;i+=2*len) {
        int z=q-roots[--k];
        for (int j=i;j<i+len;++j) {
            int u=a[j], v=a[j+len]; a[j]=add(u,v); a[j+len]=mul(z,sub(u,v));
        }
    }
    for (int& x:a) x=mul(x,q-(q-1)/256);
}
// Read exactly one 256-coefficient polynomial, LSB first, without overread.
Poly unpack(const Byte* data,int bits) {
    Poly out{}; uint32_t acc=0; int available=0;
    for (int& v:out) {
        while (available<bits) { acc|=uint32_t(*data++)<<available; available+=8; }
        v=int(acc & ((1u<<bits)-1)); acc>>=bits; available-=bits;
    }
    return out;
}
void matrix_entry(const Bytes<34>& seed,Poly& out) {
    for (size_t len=840;;len*=2) {
        std::vector<Byte> stream(len);
        xof(EVP_shake128(),seed.data(),seed.size(),stream.data(),len);
        size_t n=0;
        for (size_t i=0;i+2<len;i+=3) {
            int v=stream[i]+(int(stream[i+1])<<8)+(int(stream[i+2]&127)<<16);
            if (v<q) { out[n++]=v; if (n==256) return; }
        }
    }
}
void expand(const Key& pk,Expanded& e) {
    xof(EVP_shake256(),pk.data(),pk.size(),e.tr.data(),e.tr.size());
    Bytes<34> seed{}; std::copy_n(pk.begin(),32,seed.begin());
    for (int i=0;i<4;++i) {
        seed[33]=Byte(i);
        for (int j=0;j<4;++j) { seed[32]=Byte(j); matrix_entry(seed,e.a[i][j]); }
        e.t[i]=unpack(pk.data()+32+320*i,10);
        for (int& v:e.t[i]) v<<=13;
        ntt(e.t[i]);
    }
}
Poly challenge(const Byte* seed) {
    for (size_t len=136;;len*=2) {
        std::vector<Byte> stream(len);
        xof(EVP_shake256(),seed,32,stream.data(),len);
        Poly c{}; size_t pos=8; int i=217;
        for (;i<256;++i) {
            while (pos<len && stream[pos]>i) ++pos;
            if (pos==len) break;
            int slot=stream[pos++], n=i-217;
            c[i]=c[slot]; c[slot]=(stream[n/8]>>(n%8))&1 ? q-1 : 1;
        }
        if (i==256) { ntt(c); return c; }
    }
}
int high_bits(int r,bool hint) {
    constexpr int alpha=2*gamma2;
    int high=(r+gamma2-1)/alpha, low=r-high*alpha;
    if (high==44) { high=0; low=r-q; }
    if (!hint) return high;
    return low>0 ? (high+1)%44 : (high+43)%44;
}
bool verify_expanded(const Expanded& e,const Payment& p) {
    const Byte* h=p.sig.data()+32+4*576;
    std::array<std::array<bool,256>,4> hints{}; int start=0;
    for (int i=0;i<4;++i) {
        int end=h[80+i]; if (end<start || end>80) return false;
        for (int j=start;j<end;++j) {
            if (j>start && h[j]<=h[j-1]) return false;
            hints[i][h[j]]=true;
        }
        start=end;
    }
    for (int i=start;i<80;++i) if (h[i]) return false;
    std::array<Poly,4> z;
    for (int i=0;i<4;++i) {
        z[i]=unpack(p.sig.data()+32+576*i,18);
        for (int& v:z[i]) {
            v=(1<<17)-v;
            if (v<=-((1<<17)-78) || v>=((1<<17)-78)) return false;
            if (v<0) v+=q;
        }
        ntt(z[i]);
    }
    // Pure ML-DSA, empty context. Both domain-prefix bytes are zero.
    Bytes<98> pre{}; std::copy(e.tr.begin(),e.tr.end(),pre.begin());
    std::copy(p.msg.begin(),p.msg.end(),pre.begin()+66);
    Bytes<64+4*192> transcript{};
    xof(EVP_shake256(),pre.data(),pre.size(),transcript.data(),64);
    Poly c=challenge(p.sig.data()); size_t off=64;
    for (int i=0;i<4;++i) {
        Poly w{};
        for (int j=0;j<4;++j) for (int k=0;k<256;++k)
            w[k]=add(w[k],mul(e.a[i][j][k],z[j][k]));
        for (int k=0;k<256;++k) w[k]=sub(w[k],mul(c[k],e.t[i][k]));
        inverse_ntt(w);
        unsigned acc=0; int bits=0;
        for (int k=0;k<256;++k) {
            acc|=unsigned(high_bits(w[k],hints[i][k]))<<bits; bits+=6;
            if (bits>=8) { transcript[off++]=Byte(acc); acc>>=8; bits-=8; }
        }
    }
    Bytes<32> expected{};
    xof(EVP_shake256(),transcript.data(),off,expected.data(),expected.size());
    return std::equal(expected.begin(),expected.end(),p.sig.begin());
}
bool stock(const OQS_SIG* s,const Payment& p) {
    return OQS_SIG_verify(s,p.msg.data(),p.msg.size(),p.sig.data(),p.sig.size(),p.key.data())==OQS_SUCCESS;
}
std::vector<Payment> fixtures(const OQS_SIG* s,size_t distinct,const std::vector<Msg>& messages) {
    std::vector<Payment> out(payments); std::vector<Byte> secret(s->length_secret_key);
    for (size_t owner=0;owner<distinct;++owner) {
        Key key; require(OQS_SIG_keypair(s,key.data(),secret.data())==OQS_SUCCESS,"keygen");
        for (size_t i=owner;i<payments;i+=distinct) {
            Payment& p=out[i]; p.key=key; p.msg=messages[i]; size_t len=0;
            require(OQS_SIG_sign(s,p.sig.data(),&len,p.msg.data(),p.msg.size(),secret.data())==OQS_SUCCESS && len==p.sig.size(),"sign");
        }
        OQS_MEM_cleanse(secret.data(),secret.size());
    }
    return out;
}
uint64_t cpu_ns() {
    timespec t; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return uint64_t(t.tv_sec)*1000000000+t.tv_nsec;
}
const std::array<const char*,5> names={"stock_input_order","stock_grouped","reference_input_order","reference_grouped_reexpand","reference_grouped_reuse"};
struct Result { uint64_t ns; size_t expansions; std::vector<Byte> accepted; };
Result run(int mode,const OQS_SIG* s,const std::vector<Payment>& ps) {
    auto begin=cpu_ns(); std::vector<size_t> order(ps.size()); std::iota(order.begin(),order.end(),0);
    if (mode==1 || mode>=3) std::sort(order.begin(),order.end(),[&](size_t a,size_t b){ return ps[a].key<ps[b].key; });
    Expanded e; const Key* previous=nullptr; size_t expansions=0; std::vector<Byte> accepted(ps.size());
    for (size_t i:order) {
        const Payment& p=ps[i];
        if (mode<2) { accepted[i]=stock(s,p); continue; }
        if (mode!=4 || !previous || *previous!=p.key) { expand(p.key,e); ++expansions; }
        previous=&p.key; accepted[i]=verify_expanded(e,p);
    }
    auto end=cpu_ns(); return {end-begin,expansions,std::move(accepted)};
}
void check_controls(const OQS_SIG* s,const std::vector<Payment>& ps) {
    std::vector<Payment> cases={ps[0],ps[1],ps[0],ps[1],ps[0]};
    cases[1].msg[0]^=1; cases[2].key=ps[1].key; cases[3].sig.back()=81;
    const std::vector<Byte> expected={1,0,0,0,1};
    for (int mode=0;mode<5;++mode) require(run(mode,s,cases).accepted==expected,"mixed validity or index mismatch");
}
std::string fingerprint(const std::vector<Payment>& ps) {
    Context ctx(EVP_MD_CTX_new(),EVP_MD_CTX_free); Bytes<32> hash{}; unsigned len=0;
    require(ctx && EVP_DigestInit_ex(ctx.get(),EVP_sha256(),nullptr)==1,"digest init");
    for (const auto& p:ps) for (auto [data,n]:std::array<std::pair<const Byte*,size_t>,3>{{{p.key.data(),p.key.size()},{p.msg.data(),p.msg.size()},{p.sig.data(),p.sig.size()}}})
        require(EVP_DigestUpdate(ctx.get(),data,n)==1,"digest update");
    require(EVP_DigestFinal_ex(ctx.get(),hash.data(),&len)==1 && len==32,"digest final");
    std::ostringstream out; for (Byte b:hash) out<<std::hex<<std::setw(2)<<std::setfill('0')<<int(b); return out.str();
}
void panel(const OQS_SIG* s,size_t distinct,const std::vector<Msg>& messages) {
    auto ps=fixtures(s,distinct,messages); check_controls(s,ps);
    const std::vector<Byte> all(payments,1);
    for (int m=0;m<5;++m) require(run(m,s,ps).accepted==all,"warmup disagreement");
    std::array<std::array<uint64_t,5>,5> samples{};
    for (int r=0;r<5;++r) for (int j=0;j<5;++j) {
        int m=(r+j)%5; auto result=run(m,s,ps);
        require(result.accepted==all,"signature disagreement");
        if (m>=2) require(result.expansions==(m==4?distinct:payments),"expansion count");
        samples[m][r]=result.ns;
    }
    std::cout<<"{\"distinct_keys\":"<<distinct<<",\"payments\":"<<payments<<",\"fixture_sha256\":"<<std::quoted(fingerprint(ps))<<",\"grouped_expansions\":"<<distinct<<",\"thread_ns\":{";
    for (int m=0;m<5;++m) {
        if (m) std::cout<<',';
        std::cout<<std::quoted(names[m])<<":[";
        for (int r=0;r<5;++r) { if (r) std::cout<<','; std::cout<<samples[m][r]; }
        std::cout<<']';
    }
    auto paired_ratio=[&](int base) { std::array<double,5> v; for(int r=0;r<5;++r) v[r]=double(samples[4][r])/samples[base][r]; std::sort(v.begin(),v.end()); return v[2]; };
    std::cout<<"},\"median_reuse_over_grouped_reexpand\":"<<paired_ratio(3)<<",\"median_reuse_over_stock_input_order\":"<<paired_ratio(0)<<'}';
}
int main() try {
    cpu_set_t affinity; CPU_ZERO(&affinity); require(sched_getaffinity(0,sizeof affinity,&affinity)==0,"get affinity");
    int core=0; while(core<CPU_SETSIZE && !CPU_ISSET(core,&affinity)) ++core;
    require(core<CPU_SETSIZE,"empty affinity"); CPU_ZERO(&affinity); CPU_SET(core,&affinity);
    require(sched_setaffinity(0,sizeof affinity,&affinity)==0,"pin core");
    utsname u{}; require(uname(&u)==0,"uname"); OQS_init(); Scheme s(OQS_SIG_new("ML-DSA-44"),OQS_SIG_free);
    require(s && s->length_public_key==1312 && s->length_signature==2420,"ML-DSA-44 ABI");
    Poly input{}; for (int i=0;i<256;++i) input[i]=int((int64_t(i)*i*1753+9)%q);
    Poly tmp=input; ntt(tmp); inverse_ntt(tmp); require(tmp==input,"NTT inverse");
    std::vector<Msg> messages(payments); for (auto& m:messages) OQS_randombytes(m.data(),m.size());
    std::cout<<"{\"benchmark\":\"mldsa44_grouped_payment_verify\",\"arch\":"<<std::quoted(u.machine)<<",\"cpu\":"<<core<<",\"liboqs\":"<<std::quoted(OQS_version())<<",\"openssl\":"<<std::quoted(OpenSSL_version(OPENSSL_VERSION))<<",\"compiler\":"<<std::quoted(__VERSION__)<<",\"expanded_key_object_B\":"<<sizeof(Expanded)<<",\"order_index_B_per_payment\":"<<sizeof(size_t)<<",\"panels\":[";
    for (size_t k:{8u,128u,1024u}) { if (k!=8) std::cout<<','; panel(s.get(),k,messages); }
    std::cout<<"],\"status\":\"PASS\"}\n"; return 0;
} catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
