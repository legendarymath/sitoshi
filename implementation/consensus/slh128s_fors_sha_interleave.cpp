// Compare three implementations of the FORS short hashes in pure SLH-DSA-SHA2-128s.
// Build and run from the repository root with the submitted verify_cmd.
#include <oqs/oqs.h>
#include <openssl/opensslv.h>
#include <openssl/sha.h>
#include <cpuid.h>
#include <immintrin.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = unsigned char;
using Node = std::array<Byte,16>;
using Block = std::array<Byte,64>;
using Address = std::array<Byte,22>;
using Key = std::array<Byte,32>;
using Message = std::array<Byte,32>;
constexpr int tree_count = 14, fors_height = 12, layers = 7, xmss_height = 9;
constexpr int fors_bytes = tree_count * (1 + fors_height) * 16;
constexpr int signature_bytes = 16 + fors_bytes + layers * (35 + xmss_height) * 16;
static_assert(signature_bytes == 7856);
using Signature = std::array<Byte,signature_bytes>;
struct Payment { Key pk{}; Message message{}; Signature signature{}; };
enum class Mode { openssl, sha_single, sha_pair };
static void require(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
static void put32(Byte* p, uint32_t x) { for (int i=3;i>=0;--i) { p[i]=Byte(x); x >>= 8; } }
static uint64_t read_be(const Byte* p, int count) { uint64_t x=0; while (count--) x=(x<<8)|*p++; return x; }
static Address address(int layer, uint64_t tree, int type, unsigned keypair) {
    Address a{}; a[0]=Byte(layer); a[9]=Byte(type);
    for (int i=8;i>=1;--i) { a[i]=Byte(tree); tree >>= 8; }
    put32(a.data()+10,keypair); return a;
}
static SHA256_CTX seeded(const Key& pk) {
    Block prefix{}; std::copy_n(pk.begin(),16,prefix.begin());
    SHA256_CTX base; SHA256_Init(&base); SHA256_Update(&base,prefix.data(),prefix.size()); return base;
}
static Node thash(SHA256_CTX base, const Address& a, const Byte* data, size_t size) {
    Byte out[32]; SHA256_Update(&base,a.data(),a.size()); SHA256_Update(&base,data,size);
    SHA256_Final(out,&base); Node root; std::copy_n(out,16,root.begin()); return root;
}
static Block tail_block(const Address& a, const Byte* data, unsigned size) {
    Block b{}; std::copy(a.begin(),a.end(),b.begin()); std::copy_n(data,size,b.begin()+22);
    b[22+size]=0x80; put32(b.data()+60,8*(64+22+size)); return b;
}
static Node openssl_block(SHA256_CTX base, const Block& b) {
    SHA256_Transform(&base,b.data()); Node out;
    for (int i=0;i<4;++i) put32(out.data()+4*i,base.h[i]);
    return out;
}

alignas(16) static constexpr uint32_t constants[64]={
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static __m128i load(const void* p) { return _mm_loadu_si128(reinterpret_cast<const __m128i*>(p)); }
static __m128i swap_words(__m128i x) {
    return _mm_shuffle_epi8(x,_mm_setr_epi8(3,2,1,0,7,6,5,4,11,10,9,8,15,14,13,12));
}
// Interleave the round dependency chains. The two blocks start at the same PK.seed midstate.
template<int N> static void sha_blocks(const SHA256_CTX& base,const Block* blocks,Node* outputs) {
    __m128i left=_mm_shuffle_epi32(load(base.h),0xb1);
    __m128i right=_mm_shuffle_epi32(load(base.h+4),0x1b);
    const __m128i init0=_mm_alignr_epi8(left,right,8), init1=_mm_blend_epi16(right,left,0xf0);
    __m128i a[N],b[N],w[N][4];
    for (int n=0;n<N;++n) {
        a[n]=init0; b[n]=init1;
        for (int j=0;j<4;++j) w[n][j]=swap_words(load(blocks[n].data()+16*j));
    }
    for (int round=0;round<16;++round) {
        const int j=round%4; const __m128i k=load(constants+4*round);
        for (int n=0;n<N;++n) {
            if (round>=4) {
                __m128i next=_mm_sha256msg1_epu32(w[n][j],w[n][(j+1)%4]);
                next=_mm_add_epi32(next,_mm_alignr_epi8(w[n][(j+3)%4],w[n][(j+2)%4],4));
                w[n][j]=_mm_sha256msg2_epu32(next,w[n][(j+3)%4]);
            }
            __m128i wk=_mm_add_epi32(w[n][j],k);
            b[n]=_mm_sha256rnds2_epu32(b[n],a[n],wk);
            a[n]=_mm_sha256rnds2_epu32(a[n],b[n],_mm_shuffle_epi32(wk,0x0e));
        }
    }
    for (int n=0;n<N;++n) {
        left=_mm_shuffle_epi32(_mm_add_epi32(a[n],init0),0x1b);
        right=_mm_shuffle_epi32(_mm_add_epi32(b[n],init1),0xb1);
        _mm_storeu_si128(reinterpret_cast<__m128i*>(outputs[n].data()),swap_words(_mm_blend_epi16(left,right,0xf0)));
    }
}
static void compress_pair(Mode mode,const SHA256_CTX& base,const Block (&blocks)[2],Node (&nodes)[2]) {
    if (mode==Mode::sha_pair) { sha_blocks<2>(base,blocks,nodes); return; }
    for (int n=0;n<2;++n) {
        if (mode==Mode::sha_single) sha_blocks<1>(base,blocks+n,nodes+n);
        else nodes[n]=openssl_block(base,blocks[n]);
    }
}
static std::array<Byte,32> message_digest(const Payment& p) {
    Byte inner[32]; const Byte domain[2]={0,0}; SHA256_CTX c;
    SHA256_Init(&c); SHA256_Update(&c,p.signature.data(),16); SHA256_Update(&c,p.pk.data(),32);
    SHA256_Update(&c,domain,sizeof(domain)); SHA256_Update(&c,p.message.data(),p.message.size()); SHA256_Final(inner,&c);
    const Byte counter[4]={}; std::array<Byte,32> digest;
    SHA256_Init(&c); SHA256_Update(&c,p.signature.data(),16); SHA256_Update(&c,p.pk.data(),16);
    SHA256_Update(&c,inner,sizeof(inner)); SHA256_Update(&c,counter,sizeof(counter)); SHA256_Final(digest.data(),&c);
    return digest;
}
static std::array<Byte,32> children(const Node& current,const Byte* sibling,unsigned index) {
    std::array<Byte,32> pair; const unsigned offset=16*(index&1);
    std::copy(current.begin(),current.end(),pair.begin()+offset);
    std::copy_n(sibling,16,pair.begin()+(16-offset)); return pair;
}
static Node fors(Mode mode,const SHA256_CTX& base,const Byte* sig,const Byte* digest,uint64_t tree,unsigned leaf) {
    std::array<Byte,tree_count*16> roots; Address a=address(0,tree,3,leaf);
    for (unsigned first=0;first<tree_count;first+=2) {
        // Two consecutive 12-bit message indices occupy exactly three bytes.
        unsigned packed=unsigned(read_be(digest+3*(first/2),3));
        unsigned index[2]={(first<<12)|(packed>>12),((first+1)<<12)|(packed&4095)};
        Block blocks[2]; Node nodes[2];
        for (int height=0;height<=fors_height;++height) {
            put32(a.data()+14,height);
            for (unsigned n=0;n<2;++n) {
                const Byte* record=sig+16*((first+n)*(1+fors_height)+height);
                if (height==0) {
                    put32(a.data()+18,index[n]); blocks[n]=tail_block(a,record,16);
                } else {
                    auto pair=children(nodes[n],record,index[n]); index[n]>>=1;
                    put32(a.data()+18,index[n]); blocks[n]=tail_block(a,pair.data(),32);
                }
            }
            compress_pair(mode,base,blocks,nodes);
        }
        for (unsigned n=0;n<2;++n) std::copy(nodes[n].begin(),nodes[n].end(),roots.begin()+16*(first+n));
    }
    return thash(base,address(0,tree,4,leaf),roots.data(),roots.size());
}
static Node xmss(const SHA256_CTX& base,Node root,const Byte* sig,int layer,uint64_t tree,unsigned leaf) {
    std::array<int,35> digits; unsigned checksum=0;
    for (int i=0;i<32;++i) { digits[i]=(root[i/2]>>(i%2?0:4))&15; checksum+=15-digits[i]; }
    digits[32]=checksum>>8; digits[33]=(checksum>>4)&15; digits[34]=checksum&15;
    Address a=address(layer,tree,0,leaf); std::array<Byte,35*16> endpoints;
    for (int i=0;i<35;++i) {
        Node chain; std::copy_n(sig+16*i,16,chain.begin()); put32(a.data()+14,i);
        for (int step=digits[i];step<15;++step) { put32(a.data()+18,step); chain=thash(base,a,chain.data(),16); }
        std::copy(chain.begin(),chain.end(),endpoints.begin()+16*i);
    }
    root=thash(base,address(layer,tree,1,leaf),endpoints.data(),endpoints.size());
    a=address(layer,tree,2,0);
    for (int h=1;h<=xmss_height;++h) {
        auto pair=children(root,sig+16*(35+h-1),leaf); leaf>>=1;
        put32(a.data()+14,h); put32(a.data()+18,leaf); root=thash(base,a,pair.data(),32);
    }
    return root;
}
static bool verify(const Payment& p,Mode mode) {
    const auto digest=message_digest(p); auto base=seeded(p.pk);
    uint64_t tree=read_be(digest.data()+21,7)&((uint64_t(1)<<54)-1);
    unsigned leaf=unsigned(read_be(digest.data()+28,2))&511;
    const Byte* sig=p.signature.data()+16;
    Node root=fors(mode,base,sig,digest.data(),tree,leaf); sig+=fors_bytes;
    for (int layer=0;layer<layers;++layer) {
        root=xmss(base,root,sig,layer,tree,leaf); sig+=16*(35+xmss_height); leaf=tree&511; tree>>=9;
    }
    return std::equal(root.begin(),root.end(),p.pk.begin()+16);
}
static uint64_t now() {
    timespec t; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return uint64_t(t.tv_sec)*1000000000ULL+t.tv_nsec;
}
static int pin() {
    cpu_set_t allowed; require(sched_getaffinity(0,sizeof(allowed),&allowed)==0,"get affinity");
    for (int i=0;i<CPU_SETSIZE;++i) if (CPU_ISSET(i,&allowed)) {
        cpu_set_t one; CPU_ZERO(&one); CPU_SET(i,&one);
        require(sched_setaffinity(0,sizeof(one),&one)==0,"set affinity"); return i;
    }
    throw std::runtime_error("empty affinity mask");
}
static bool supports_replay_instructions() {
    unsigned eax,ebx,ecx,edx;
    if (__get_cpuid_max(0,nullptr)<7) return false;
    __cpuid(1,eax,ebx,ecx,edx);
    constexpr unsigned required_ecx=(1u<<9)|(1u<<19); // SSSE3 and SSE4.1
    if ((ecx & required_ecx)!=required_ecx) return false;
    __cpuid_count(7,0,eax,ebx,ecx,edx);
    return (ebx & (1u<<29))!=0; // SHA extensions
}
static std::string mechanism() {
    for (size_t i=0;i<OQS_SIG_alg_count();++i) {
        const char* id=OQS_SIG_alg_identifier(i); std::string normalized;
        for (char c:std::string(id)) if (c!='-' && c!='_') normalized+=char(c>='a'&&c<='z'?c-'a'+'A':c);
        if ((normalized=="SLHDSAPURESHA2128S" || normalized=="SLHDSASHA2128S") && OQS_SIG_alg_is_enabled(id)) return id;
    }
    throw std::runtime_error("pure SLH-DSA-SHA2-128s unavailable");
}
static double median_ratio(const std::vector<uint64_t>& a,const std::vector<uint64_t>& b) {
    std::vector<double> ratios; for (size_t i=0;i<a.size();++i) ratios.push_back(double(a[i])/b[i]);
    std::sort(ratios.begin(),ratios.end()); return (ratios[5]+ratios[6])/2;
}
int main() try {
    const int cpu=pin();
    require(supports_replay_instructions(),"x86 SHA, SSSE3 and SSE4.1 required");
    OQS_init(); const auto id=mechanism();
    std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)> oqs(OQS_SIG_new(id.c_str()),OQS_SIG_free);
    require(oqs && oqs->length_public_key==32 && oqs->length_signature==signature_bytes,"parameter mismatch");
    auto stock=[&](const Payment& p) { return OQS_SIG_verify(oqs.get(),p.message.data(),p.message.size(),p.signature.data(),p.signature.size(),p.pk.data())==OQS_SUCCESS; };
    std::vector<Payment> panel(24); unsigned negatives=0;
    for (size_t i=0;i<panel.size();++i) {
        auto& p=panel[i]; std::vector<Byte> sk(oqs->length_secret_key); size_t written=0;
        std::string label="Sitoshi/FORS/interleave/payment/"+std::to_string(i);
        SHA256(reinterpret_cast<const Byte*>(label.data()),label.size(),p.message.data());
        require(OQS_SIG_keypair(oqs.get(),p.pk.data(),sk.data())==OQS_SUCCESS,"keygen");
        for (size_t j=0;j<i;++j) require(panel[j].pk!=p.pk,"duplicate fixture key");
        auto signed_ok=OQS_SIG_sign(oqs.get(),p.signature.data(),&written,p.message.data(),p.message.size(),sk.data());
        OQS_MEM_cleanse(sk.data(),sk.size()); require(signed_ok==OQS_SUCCESS && written==signature_bytes && stock(p),"stock fixture");
        for (int m=0;m<3;++m) require(verify(p,Mode(m)),"native root disagrees with signed payment");
        // Exercise each FORS tree, alternating secret values and authentication nodes, plus the other signed fields.
        if (i<18) {
            auto bad=p;
            if (i<14) bad.signature[16+16*(13*i+(i%2?1+i%12:0))]^=1;
            else if (i==14) bad.message[0]^=1;
            else if (i==15) bad.pk[0]^=1;
            else if (i==16) bad.signature[16+fors_bytes]^=1;
            else bad.signature.back()^=1;
            require(!stock(bad),"stock rejection control");
            for (int m=0;m<3;++m) require(!verify(bad,Mode(m)),"native rejection control");
            ++negatives;
        }
    }
    std::array<std::vector<uint64_t>,3> times;
    std::array<int,3> order{0,1,2};
    for (int round=0;round<12;++round) {
        for (int m:order) {
            const uint64_t start=now(); unsigned accepted=0;
            for (const auto& p:panel) accepted+=verify(p,Mode(m));
            const uint64_t elapsed=now()-start;
            require(accepted==panel.size() && elapsed>0,"timed replay"); times[m].push_back(elapsed);
        }
        std::next_permutation(order.begin(),order.end());
    }
    std::cout<<"{\"status\":\"PASS\",\"method\":\""<<id<<"\",\"liboqs\":\""<<OQS_version()<<"\",\"openssl\":\""<<OPENSSL_VERSION_TEXT<<"\",\"compiler\":\""<<__VERSION__<<"\",\"cpu_index\":"<<cpu<<",\"payments\":"<<panel.size()<<",\"negative_controls\":"<<negatives<<",\"signature_B\":"<<signature_bytes<<",\"fors_trees\":"<<tree_count<<",\"panel_thread_cpu_ns\":{";
    const char* names[]={"openssl_transform","sha_single","sha_pair"};
    for (int m=0;m<3;++m) {
        if (m) std::cout<<',';
        std::cout<<'"'<<names[m]<<"\":[";
        for (size_t i=0;i<times[m].size();++i) { if (i) std::cout<<','; std::cout<<times[m][i]; }
        std::cout<<']';
    }
    std::cout<<"},\"median_paired_full_verify_time_ratio\":{\"pair_over_single\":"<<median_ratio(times[2],times[1])
             <<",\"pair_over_openssl\":"<<median_ratio(times[2],times[0])
             <<"},\"scope\":\"Warm fixed-size full verification on one pinned thread. Only the FORS short-hash implementation varies.\"}\n";
    return 0;
} catch (const std::exception& error) {
    std::cerr<<error.what()<<'\n';
    return 1;
}
