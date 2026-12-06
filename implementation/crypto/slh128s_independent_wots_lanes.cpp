// One-core verification of pure FIPS 205 SLH-DSA-SHA2-128s.
// Only WOTS+ chain evaluation differs between the two local verifiers.
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <sched.h>
#include <time.h>

using Byte = unsigned char;
using Node = std::array<Byte,16>;
using Addr = std::array<Byte,22>;
using Block = std::array<Byte,64>;
using V = uint32_t __attribute__((vector_size(32)));
constexpr size_t SIG_BYTES = 7856;
static void need(bool ok, const char *why) { if (!ok) throw std::runtime_error(why); }
static void put32(Byte *p, uint32_t x) {
    for (int i=3; i>=0; --i) { p[i]=Byte(x); x >>= 8; }
}
static uint32_t get32(const Byte *p) {
    return (uint32_t(p[0])<<24) | (uint32_t(p[1])<<16) | (uint32_t(p[2])<<8) | p[3];
}
static Addr address(int layer, uint64_t tree, int type, unsigned keypair, unsigned field1=0, unsigned field2=0) {
    Addr a{};
    a[0]=Byte(layer);
    for (int i=8; i>=1; --i) { a[i]=Byte(tree); tree >>= 8; }
    a[9]=Byte(type); put32(a.data()+10,keypair); put32(a.data()+14,field1); put32(a.data()+18,field2);
    return a;
}
static Node read_node(const Byte *&p) { Node n; std::memcpy(n.data(),p,16); p+=16; return n; }
struct Seed {
    SHA256_CTX state;
    explicit Seed(const Byte *pk) {
        Block b{}; std::memcpy(b.data(),pk,16);
        SHA256_Init(&state); SHA256_Update(&state,b.data(),b.size());
    }
    Node hash(const Addr &a, const void *p, size_t n) const {
        SHA256_CTX s=state; Byte digest[32];
        SHA256_Update(&s,a.data(),a.size()); SHA256_Update(&s,p,n); SHA256_Final(digest,&s);
        Node out; std::memcpy(out.data(),digest,16); return out;
    }
};
static Node climb(const Seed &seed, const Byte *&p, int layer, uint64_t tree, int type,
                  unsigned keypair, unsigned index, int height, Node cur) {
    for (int h=1; h<=height; ++h) {
        Node sibling=read_node(p);
        std::array<Node,2> pair;
        pair[index&1]=cur; pair[1-(index&1)]=sibling; index >>= 1;
        cur=seed.hash(address(layer,tree,type,keypair,h,index),pair.data(),32);
    }
    return cur;
}
// With the 64-byte seed prefix already absorbed, F has one SHA-256 block left.
static Block chain_block(const Addr &a, const Node &n) {
    Block b{}; std::memcpy(b.data(),a.data(),22); std::memcpy(b.data()+22,n.data(),16);
    b[38]=0x80; put32(b.data()+60,(64+38)*8); return b;
}
static Node scalar_step(const Seed &seed, const Block &b) {
    SHA256_CTX s=seed.state; SHA256_Transform(&s,b.data());
    Node n; for (int i=0; i<4; ++i) put32(n.data()+4*i,s.h[i]); return n;
}
static constexpr uint32_t K[64]={
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static V broadcast(uint32_t x) { return V{}+x; }
static inline V rot(V x,int n) { return (x>>n)|(x<<(32-n)); }
static void eight_steps(const Seed &seed, const std::array<Block,8> &blocks, Node *const dest[8]) {
    V w[64],initial[8];
    for (int i=0; i<16; ++i) for (int lane=0; lane<8; ++lane) w[i][lane]=get32(blocks[lane].data()+4*i);
    for (int i=16; i<64; ++i) {
        V x=w[i-15], y=w[i-2];
        w[i]=w[i-16]+(rot(x,7)^rot(x,18)^(x>>3))+w[i-7]+(rot(y,17)^rot(y,19)^(y>>10));
    }
    for (int i=0; i<8; ++i) initial[i]=broadcast(seed.state.h[i]);
    V a=initial[0],b=initial[1],c=initial[2],d=initial[3],e=initial[4],f=initial[5],g=initial[6],h=initial[7];
    for (int i=0; i<64; ++i) {
        V t=h+(rot(e,6)^rot(e,11)^rot(e,25))+((e&f)^(~e&g))+broadcast(K[i])+w[i];
        V u=(rot(a,2)^rot(a,13)^rot(a,22))+((a&b)^(a&c)^(b&c));
        h=g; g=f; f=e; e=d+t; d=c; c=b; b=a; a=t+u;
    }
    V out[4]={a+initial[0],b+initial[1],c+initial[2],d+initial[3]};
    for (int lane=0; lane<8; ++lane) for (int i=0; i<4; ++i) put32(dest[lane]->data()+4*i,out[i][lane]);
}
static Node wots_leaf(const Seed &seed, const Byte *&p, int layer, uint64_t tree, unsigned leaf, const Node &msg, bool vectorized) {
    std::array<Node,35> chain;
    unsigned digit[35], checksum=0;
    for (int i=0; i<32; ++i) { digit[i]=(msg[i/2]>>(i%2?0:4))&15; checksum+=15-digit[i]; }
    digit[32]=checksum>>8; digit[33]=(checksum>>4)&15; digit[34]=checksum&15;
    for (auto &n:chain) n=read_node(p);
    for (unsigned step=0; step<15; ++step) {
        std::array<Block,8> blocks; Node *dest[8]; int used=0;
        for (int i=0; i<35; ++i) {
            if (step<digit[i]) continue;
            Block block=chain_block(address(layer,tree,0,leaf,i,step),chain[i]);
            if (!vectorized) { chain[i]=scalar_step(seed,block); continue; }
            blocks[used]=block; dest[used++]=&chain[i];
            if (used==8) { eight_steps(seed,blocks,dest); used=0; }
        }
        for (int i=0; i<used; ++i) *dest[i]=scalar_step(seed,blocks[i]);
    }
    return seed.hash(address(layer,tree,1,leaf),chain.data(),35*16);
}
struct Payment {
    std::array<Byte,32> pk{}, message{};
    std::array<Byte,SIG_BYTES> sig{};
};
static bool native_verify(const Payment &row,bool vectorized) {
    const Byte *p=row.sig.data(); Node r=read_node(p); const Byte empty_context[2]={0,0};
    SHA256_CTX h; SHA256_Init(&h); SHA256_Update(&h,r.data(),16); SHA256_Update(&h,row.pk.data(),32);
    SHA256_Update(&h,empty_context,2); SHA256_Update(&h,row.message.data(),32);
    Byte inner[32],digest[32]; SHA256_Final(inner,&h);
    const Byte counter[4]={}; SHA256_Init(&h); SHA256_Update(&h,r.data(),16); SHA256_Update(&h,row.pk.data(),16);
    SHA256_Update(&h,inner,32); SHA256_Update(&h,counter,4); SHA256_Final(digest,&h);
    uint64_t tree=0; for (int i=21; i<28; ++i) tree=(tree<<8)|digest[i]; tree&=(uint64_t(1)<<54)-1;
    unsigned leaf=((unsigned(digest[28])<<8)|digest[29])&511;
    Seed seed(row.pk.data()); std::array<Node,14> roots;
    for (unsigned i=0; i<14; ++i) {
        unsigned idx=0; for (unsigned j=12*i; j<12*i+12; ++j) idx=(idx<<1)|((digest[j/8]>>(7-j%8))&1);
        unsigned pos=(i<<12)|idx; Node secret=read_node(p);
        Node n=seed.hash(address(0,tree,3,leaf,0,pos),secret.data(),16);
        roots[i]=climb(seed,p,0,tree,3,leaf,pos,12,n);
    }
    Node root=seed.hash(address(0,tree,4,leaf),roots.data(),14*16);
    for (int layer=0; layer<7; ++layer) {
        Node n=wots_leaf(seed,p,layer,tree,leaf,root,vectorized);
        root=climb(seed,p,layer,tree,2,0,leaf,9,n); leaf=unsigned(tree&511); tree>>=9;
    }
    need(p==row.sig.data()+row.sig.size(),"signature consumption");
    return std::memcmp(root.data(),row.pk.data()+16,16)==0;
}
static bool verify(int mode,const Payment &row,const OQS_SIG *alg) {
    if (mode) return native_verify(row,mode==2);
    return OQS_SIG_verify(alg,row.message.data(),32,row.sig.data(),row.sig.size(),row.pk.data())==OQS_SUCCESS;
}
static uint64_t now_ns() {
    timespec t; need(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return uint64_t(t.tv_sec)*1000000000+t.tv_nsec;
}
static const char *method() {
    for (int i=0; i<OQS_SIG_alg_count(); ++i) {
        const char *name=OQS_SIG_alg_identifier(i); if (!name || !OQS_SIG_alg_is_enabled(name)) continue;
        std::string norm; for (unsigned char c:std::string(name)) if (std::isalnum(c)) norm+=char(std::toupper(c));
        if (norm=="SLHDSAPURESHA2128S" || norm=="SLHDSASHA2128S") return name;
    }
    throw std::runtime_error("enabled pure FIPS 205 SHA2-128s mechanism required");
}
int main() try {
    cpu_set_t allowed,one; need(sched_getaffinity(0,sizeof allowed,&allowed)==0,"get affinity");
    int cpu=0; while (cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&allowed)) ++cpu; need(cpu<CPU_SETSIZE,"no CPU");
    CPU_ZERO(&one); CPU_SET(cpu,&one); need(sched_setaffinity(0,sizeof one,&one)==0,"pin verifier");
    OQS_init(); const char *name=method();
    std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)> alg(OQS_SIG_new(name),OQS_SIG_free);
    need(alg && alg->length_public_key==32 && alg->length_signature==SIG_BYTES,"signature parameters");
    std::vector<Payment> panel(64); std::set<std::array<Byte,32>> keys;
    for (size_t i=0; i<panel.size(); ++i) {
        auto &row=panel[i]; std::vector<Byte> sk(alg->length_secret_key);
        need(OQS_SIG_keypair(alg.get(),row.pk.data(),sk.data())==OQS_SUCCESS,"keygen");
        need(keys.insert(row.pk).second,"duplicate key");
        std::string label="Sitoshi WOTS lane benchmark payment "+std::to_string(i);
        SHA256(reinterpret_cast<const Byte*>(label.data()),label.size(),row.message.data()); size_t len=0;
        auto status=OQS_SIG_sign(alg.get(),row.sig.data(),&len,row.message.data(),32,sk.data());
        OQS_MEM_cleanse(sk.data(),sk.size()); need(status==OQS_SUCCESS && len==SIG_BYTES,"sign");
        for (int m=0; m<3; ++m) need(verify(m,row,alg.get()),"valid signature disagrees with independent verifier");
    }
    unsigned controls=0;
    for (size_t i=0; i<panel.size(); ++i) {
        for (int change=0; change<6; ++change) {
            Payment bad=panel[i];
            if (change==0) bad.message[i%32]^=1;
            if (change==1) bad.pk=panel[(i+1)%panel.size()].pk;
            if (change==2) bad.sig[i%16]^=1;
            if (change==3) bad.sig[16+(37*i)%(14*13*16)]^=1;
            size_t layer_start=16+14*13*16+(i%7)*(35+9)*16;
            if (change==4) bad.sig[layer_start+(17*i)%(35*16)]^=1;
            if (change==5) bad.sig[layer_start+35*16+(19*i)%(9*16)]^=1;
            for (int m=0; m<3; ++m) need(!verify(m,bad,alg.get()),"altered payment accepted");
            ++controls;
        }
    }
    constexpr int trials=9; uint64_t times[3][trials]{}; std::array<double,trials> ratios;
    for (int t=0; t<trials; ++t) {
        for (int j=0; j<3; ++j) {
            int mode=(t+j)%3; uint64_t start=now_ns(); unsigned accepted=0;
            for (size_t i=0; i<panel.size(); ++i) accepted+=verify(mode,panel[(i+7*t)%panel.size()],alg.get());
            times[mode][t]=now_ns()-start; need(accepted==panel.size(),"timed panel verification");
        }
        ratios[t]=double(times[2][t])/double(times[1][t]);
    }
    std::sort(ratios.begin(),ratios.end());
    std::printf("{\"status\":\"PASS\",\"method\":\"%s\",\"liboqs\":\"%s\",\"cpu\":%d,\"payments\":%zu,\"distinct_keys\":%zu,\"altered_payments_rejected_by_all\":%u,\"signature_bytes_per_payment\":%zu,\"median_paired_eight_over_scalar\":%.6f,\"mode_order\":[\"stock\",\"scalar\",\"eight_lane\"],\"panel_thread_cpu_ms\":[",name,OQS_version(),cpu,panel.size(),keys.size(),controls,SIG_BYTES,ratios[trials/2]);
    for (int m=0; m<3; ++m) { std::printf("%s[",m?",":""); for (int t=0; t<trials; ++t) std::printf("%s%.6f",t?",":"",times[m][t]/1e6); std::printf("]"); }
    std::puts("]}"); return 0;
} catch(const std::exception &e) { std::fprintf(stderr,"FAIL: %s\n",e.what()); return 1; }
