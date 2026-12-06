// Independent scalar ML-DSA-44 verification for the R6.29 key-reuse experiment.
// Each synthetic transaction has one disclosed key and seven references to it.
// Measures pure ML-DSA verification with empty context. Transaction parsing,
// sighash construction and tapleaf commitment checks are outside the timer.
#include <oqs/oqs.h>
#include <openssl/evp.h>
#include <openssl/crypto.h>
#include <sched.h>
#include <sys/utsname.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Byte = unsigned char;
template<size_t N> using Bytes = std::array<Byte, N>;
using Poly = std::array<int, 256>;
using Vector = std::array<Poly, 4>;
using Matrix = std::array<Vector, 4>;
using Public = Bytes<1312>;
using Signature = Bytes<2420>;
using Message = Bytes<32>;
constexpr int q = 8380417, gamma1 = 131072, gamma2 = 95232;
constexpr int groups = 128, spends = 8, rounds = 8;
struct Parts { Bytes<64> tr; Vector shifted_t1_ntt; };
struct Transaction { Public key; std::array<Message, spends> msg; std::array<Signature, spends> sig; };
using SigHandle = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}
void shake(const EVP_MD* md, const Byte* data, size_t length, Byte* out, size_t size) {
    using Ctx = std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)>;
    Ctx ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
    require(ctx && EVP_DigestInit_ex(ctx.get(), md, nullptr) == 1 &&
            EVP_DigestUpdate(ctx.get(), data, length) == 1 &&
            EVP_DigestFinalXOF(ctx.get(), out, size) == 1, "OpenSSL SHAKE failed");
}
int add(int a, int b) { int t = a + b; return t >= q ? t-q : t; }
int sub(int a, int b) { int t = a - b; return t < 0 ? t+q : t; }
int mul(int a, int b) { return int(int64_t(a)*b % q); }
int power(int a, int b) {
    int result = 1;
    for (; b; b >>= 1, a = mul(a,a)) if (b & 1) result = mul(result,a);
    return result;
}
const auto roots = [] {
    std::array<int,256> z{};
    for (int i=1; i<256; ++i) {
        int rev=0;
        for (int j=0; j<8; ++j) rev = 2*rev + ((i >> j)&1);
        z[i] = power(1753, rev);
    }
    return z;
}();
const int inv256 = power(256, q-2);
void ntt(Poly& a) {
    int k=0;
    for (int len=128; len; len/=2) for (int start=0; start<256; start+=2*len) {
        int z=roots[++k];
        for (int i=start; i<start+len; ++i) {
            int x=a[i], y=mul(z,a[i+len]); a[i]=add(x,y); a[i+len]=sub(x,y);
        }
    }
}
void inverse_ntt(Poly& a) {
    int k=256;
    for (int len=1; len<256; len*=2) for (int start=0; start<256; start+=2*len) {
        int z=q-roots[--k];
        for (int i=start; i<start+len; ++i) {
            int x=a[i], y=a[i+len]; a[i]=add(x,y); a[i+len]=mul(z,sub(x,y));
        }
    }
    for (int& x : a) x=mul(x,inv256);
}
int field(const Byte* p, int index, int width) {
    int bit=index*width, shift=bit%8, count=(shift+width+7)/8;
    unsigned word=0;
    for (int j=0; j<count; ++j) word |= unsigned(p[bit/8+j]) << (8*j);
    return int((word >> shift) & ((1u<<width)-1));
}
void expand_matrix(const Public& pk, Matrix& a) {
    Bytes<34> seed{}; std::copy_n(pk.begin(),32,seed.begin());
    std::vector<Byte> stream(5*168);
    for (int row=0; row<4; ++row) for (int col=0; col<4; ++col) {
        seed[32]=Byte(col); seed[33]=Byte(row);
        for (;;) {
            shake(EVP_shake128(),seed.data(),seed.size(),stream.data(),stream.size());
            int used=0;
            for (size_t i=0; i+2<stream.size() && used<256; i+=3) {
                int x=stream[i] | (int(stream[i+1])<<8) | ((stream[i+2]&127)<<16);
                if (x<q) a[row][col][used++]=x;
            }
            if (used==256) break;
            stream.resize(stream.size()+168);
        }
    }
}
void expand_parts(const Public& pk, Parts& parts) {
    shake(EVP_shake256(),pk.data(),pk.size(),parts.tr.data(),parts.tr.size());
    for (int row=0; row<4; ++row) {
        for (int i=0; i<256; ++i) parts.shifted_t1_ntt[row][i]=field(pk.data()+32+320*row,i,10)<<13;
        ntt(parts.shifted_t1_ntt[row]);
    }
}
Poly challenge(const Signature& sig) {
    std::vector<Byte> stream(136);
    for (;;) {
        shake(EVP_shake256(),sig.data(),32,stream.data(),stream.size());
        Poly c{}; size_t pos=8; int picked=0;
        for (int i=256-39; i<256; ++i) {
            while (pos<stream.size() && stream[pos]>i) ++pos;
            if (pos==stream.size()) break;
            int j=stream[pos++]; c[i]=c[j];
            c[j]=((stream[picked/8]>>(picked%8))&1) ? q-1 : 1;
            ++picked;
        }
        if (picked==39) return c;
        stream.resize(stream.size()+136);
    }
}
int use_hint(int x, bool hint) {
    int high=(x+gamma2-1)/(2*gamma2), low=x-high*(2*gamma2);
    if (high==44) { high=0; --low; }
    return hint ? (high+(low>0 ? 1 : 43))%44 : high;
}
bool verify_expanded(const Matrix& a, const Parts& parts, const Message& msg, const Signature& sig) {
    const Byte* tail=sig.data()+2336;
    std::array<Bytes<256>,4> hints{};
    int begin=0;
    for (int row=0; row<4; ++row) {
        int end=tail[80+row];
        if (end<begin || end>80) return false;
        for (int j=begin; j<end; ++j) {
            if (j>begin && tail[j]<=tail[j-1]) return false;
            hints[row][tail[j]]=1;
        }
        begin=end;
    }
    for (int j=begin; j<80; ++j) if (tail[j]) return false;
    Vector z;
    for (int row=0; row<4; ++row) {
        for (int i=0; i<256; ++i) {
            int v=gamma1-field(sig.data()+32+576*row,i,18);
            if (std::abs(v)>=gamma1-78) return false;
            z[row][i]=v<0 ? v+q : v;
        }
        ntt(z[row]);
    }
    Poly c=challenge(sig); ntt(c);
    Bytes<98> message_input{};
    std::copy(parts.tr.begin(),parts.tr.end(),message_input.begin());
    // FIPS 204 pure-signature domain byte and empty-context length occupy bytes 64 and 65.
    std::copy(msg.begin(),msg.end(),message_input.begin()+66);
    Bytes<64+4*192> transcript;
    shake(EVP_shake256(),message_input.data(),message_input.size(),transcript.data(),64);
    size_t offset=64;
    for (int row=0; row<4; ++row) {
        Poly w;
        for (int i=0; i<256; ++i) {
            int64_t acc=0;
            for (int col=0; col<4; ++col) acc+=int64_t(a[row][col][i])*z[col][i];
            w[i]=sub(int(acc%q),mul(c[i],parts.shifted_t1_ntt[row][i]));
        }
        inverse_ntt(w);
        for (int i=0; i<256; i+=4) {
            unsigned packed=0;
            for (int j=0; j<4; ++j) packed |= unsigned(use_hint(w[i+j],hints[row][i+j]!=0))<<(6*j);
            for (int j=0; j<3; ++j) transcript[offset++]=Byte(packed>>(8*j));
        }
    }
    Bytes<32> expected;
    shake(EVP_shake256(),transcript.data(),transcript.size(),expected.data(),expected.size());
    return std::equal(expected.begin(),expected.end(),sig.begin());
}
bool stock(const OQS_SIG* api, const Public& key, const Message& msg, const Signature& sig) {
    return OQS_SIG_verify(api,msg.data(),msg.size(),sig.data(),sig.size(),key.data())==OQS_SUCCESS;
}
std::vector<Transaction> fixtures(const OQS_SIG* api) {
    require(api->length_public_key==1312 && api->length_signature==2420,"unexpected ML-DSA-44 layout");
    std::vector<Transaction> panel(groups);
    std::vector<Byte> secret(api->length_secret_key);
    for (int g=0; g<groups; ++g) {
        auto& tx=panel[g];
        require(OQS_SIG_keypair(api,tx.key.data(),secret.data())==OQS_SUCCESS,"keygen failed");
        for (int j=0; j<spends; ++j) {
            auto& msg=tx.msg[j]; msg.fill(0); msg[0]=Byte(g); msg[1]=Byte(j);
            size_t n=0;
            require(OQS_SIG_sign(api,tx.sig[j].data(),&n,msg.data(),msg.size(),secret.data())==OQS_SUCCESS && n==2420,"sign failed");
        }
    }
    OQS_MEM_cleanse(secret.data(),secret.size());
    return panel;
}
void self_test(const OQS_SIG* api, const std::vector<Transaction>& panel) {
    Poly p;
    for (int i=0; i<256; ++i) p[i]=(i*7919+27)%q;
    auto original=p; ntt(p); inverse_ntt(p); require(p==original,"NTT round trip failed");
    for (int g=0; g<groups; ++g) {
        const auto& tx=panel[g]; Matrix a; Parts parts;
        expand_matrix(tx.key,a); expand_parts(tx.key,parts);
        auto check=[&](const Message& msg,const Signature& sig,bool expected) {
            require(stock(api,tx.key,msg,sig)==expected,"liboqs fixture expectation failed");
            require(verify_expanded(a,parts,msg,sig)==expected,"scalar verifier disagreement");
        };
        for (int j=0; j<spends; ++j) check(tx.msg[j],tx.sig[j],true);
        check(tx.msg[1],tx.sig[0],false);
        check(panel[(g+1)%groups].msg[0],panel[(g+1)%groups].sig[0],false);
        auto changed=tx.sig[0]; changed[0]^=1; check(tx.msg[0],changed,false);
        changed=tx.sig[0]; changed.back()=81; check(tx.msg[0],changed,false);
    }
}
enum class Mode { Stock, Fresh, MatrixOnly, Full };
constexpr std::array<const char*,4> names={"stock_liboqs","scalar_fresh","scalar_matrix_reuse","scalar_full_reuse"};
uint64_t cpu_ns() {
    timespec t{}; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock failed");
    return uint64_t(t.tv_sec)*1000000000ULL+uint64_t(t.tv_nsec);
}
struct Timing { uint64_t disclosure=0, references=0; };
Timing replay(const OQS_SIG* api,const std::vector<Transaction>& panel,Mode mode,int start) {
    Timing total;
    for (int n=0; n<groups; ++n) {
        const auto& tx=panel[(start+n)%groups];
        Matrix a; Parts parts;
        auto one=[&](int j) {
            if (mode==Mode::Stock) return stock(api,tx.key,tx.msg[j],tx.sig[j]);
            if (j==0 || mode==Mode::Fresh) expand_matrix(tx.key,a);
            if (j==0 || mode!=Mode::Full) expand_parts(tx.key,parts);
            return verify_expanded(a,parts,tx.msg[j],tx.sig[j]);
        };
        auto t0=cpu_ns(); require(one(0),"timed disclosure rejected"); auto t1=cpu_ns();
        for (int j=1; j<spends; ++j) require(one(j),"timed reference rejected");
        auto t2=cpu_ns(); total.disclosure+=t1-t0; total.references+=t2-t1;
    }
    return total;
}
int pin_cpu() {
    cpu_set_t available; CPU_ZERO(&available);
    require(sched_getaffinity(0,sizeof(available),&available)==0,"getaffinity failed");
    for (int id=0; id<CPU_SETSIZE; ++id) if (CPU_ISSET(id,&available)) {
        cpu_set_t one; CPU_ZERO(&one); CPU_SET(id,&one);
        require(sched_setaffinity(0,sizeof(one),&one)==0,"setaffinity failed"); return id;
    }
    throw std::runtime_error("empty affinity mask");
}
}
int main() try {
    int cpu=pin_cpu(); utsname host{}; require(uname(&host)==0,"uname failed");
    OQS_init(); SigHandle api(OQS_SIG_new("ML-DSA-44"),OQS_SIG_free); require(bool(api),"ML-DSA-44 unavailable");
    auto panel=fixtures(api.get()); self_test(api.get(),panel);
    std::array<std::array<Timing,4>,rounds> samples{};
    for (int k=0;k<4;++k) replay(api.get(),panel,Mode(k),0);
    for (int r=0;r<rounds;++r) for (int slot=0;slot<4;++slot) {
        int k=(r+slot)%4; samples[r][k]=replay(api.get(),panel,Mode(k),(17*r)%groups);
    }
    std::cout<<std::setprecision(9)<<"{\"status\":\"PASS\",\"experiment\":\"R6.29 transaction-local expanded ML-DSA-44 key\",\"arch\":"<<std::quoted(host.machine)
             <<",\"cpu\":"<<cpu<<",\"liboqs\":"<<std::quoted(OQS_version())<<",\"openssl\":"<<std::quoted(OpenSSL_version(OPENSSL_VERSION))
             <<",\"compiler\":"<<std::quoted(__VERSION__)<<",\"build_flags\":\"-std=c++17 -O3\",\"keys\":"<<groups
             <<",\"signatures_per_key\":"<<spends<<",\"positive_differential_checks\":"<<groups*spends<<",\"negative_differential_checks\":"<<4*groups
             <<",\"matrix_cache_B\":"<<sizeof(Matrix)<<",\"full_cache_B\":"<<sizeof(Matrix)+sizeof(Parts)
             <<",\"clock\":\"CLOCK_THREAD_CPUTIME_ID\",\"rounds\":[";
    for (int r=0;r<rounds;++r) {
        if(r) std::cout<<',';
        std::cout<<"{\"round\":"<<r<<",\"first_mode\":"<<std::quoted(names[r%4])<<",\"thread_cpu_ns\":{";
        for (int k=0;k<4;++k) {
            if(k) std::cout<<',';
            const auto& t=samples[r][k];
            std::cout<<std::quoted(names[k])<<":{\"disclosures\":"<<t.disclosure<<",\"references\":"<<t.references<<'}';
        }
        const auto& t=samples[r];
        auto ref_ratio=[&](int n,int d) {return double(t[n].references)/double(t[d].references);};
        std::cout<<"},\"matrix_ref_over_scalar_fresh\":"<<ref_ratio(2,1)<<",\"full_ref_over_scalar_fresh\":"<<ref_ratio(3,1)
                 <<",\"full_ref_over_stock_liboqs\":"<<ref_ratio(3,0)<<",\"full_transaction_over_stock_liboqs\":"
                 <<double(t[3].disclosure+t[3].references)/double(t[0].disclosure+t[0].references)<<'}';
    }
    std::cout<<"],\"scope\":\"Warm one-core valid-signature replay. Scalar paths use identical arithmetic and OpenSSL SHAKE. Each transaction starts with an empty expansion cache. Stock uses the public OQS_SIG_verify API throughout. Cache byte counts cover retained fields only. Consensus pricing, cross-host bounds and Bitcoin transaction validation are outside this experiment.\"}\n";
    return 0;
} catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
