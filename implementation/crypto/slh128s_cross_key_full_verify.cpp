// Independent SHA2-128s root reconstruction and paired liboqs benchmark.
// Compile as GNU C++14. AVX2 is used only for public verification data.
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <omp.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = unsigned char;
using Node = std::array<Byte,16>;
using Address = std::array<Byte,22>;
using Nodes = std::array<Node,8>;
using Addresses = std::array<Address,8>;
using Vector = uint32_t __attribute__((vector_size(32)));
using Algorithm = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
constexpr size_t sig_bytes = 7856;
constexpr unsigned fors_trees = 14, fors_height = 12, layers = 7, layer_height = 9, chains = 35;
static_assert(16 + fors_trees*(1+fors_height)*16 + layers*(chains+layer_height)*16 == sig_bytes, "signature layout");
struct Payment {
    std::array<Byte,32> key{}, message{};
    std::vector<Byte> signature;
};
using Panel = std::array<const Payment*,8>;
void require(bool ok, const char* message) { if (!ok) throw std::runtime_error(message); }
void put32(Byte* p, uint32_t x) { for (int i=3;i>=0;--i) { p[i]=Byte(x); x>>=8; } }
uint32_t word(const Byte* p) { return uint32_t(p[0])<<24 | uint32_t(p[1])<<16 | uint32_t(p[2])<<8 | p[3]; }
uint64_t integer(const Byte* p, unsigned n) { uint64_t x=0; while(n--) x=(x<<8)|*p++; return x; }
Address address(unsigned layer, uint64_t tree, unsigned type, unsigned leaf, unsigned a, unsigned b) {
    Address out{}; out[0]=Byte(layer); for(int i=8;i>=1;--i) { out[i]=Byte(tree); tree>>=8; }
    out[9]=Byte(type); put32(out.data()+10,leaf); put32(out.data()+14,a); put32(out.data()+18,b); return out;
}
Vector rotate(Vector x, int n) { return (x>>n)|(x<<(32-n)); }
static const uint32_t constants[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
void compress(Vector h[8], const Byte block[8][640], unsigned offset) {
    Vector w[64];
    for(unsigned t=0;t<16;++t) for(unsigned l=0;l<8;++l) w[t][l]=word(block[l]+offset+4*t);
    for(unsigned t=16;t<64;++t) {
        Vector x=w[t-15], y=w[t-2];
        w[t]=w[t-16]+(rotate(x,7)^rotate(x,18)^(x>>3))+w[t-7]+(rotate(y,17)^rotate(y,19)^(y>>10));
    }
    Vector a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],v=h[7];
    for(unsigned t=0;t<64;++t) {
        Vector one=v+(rotate(e,6)^rotate(e,11)^rotate(e,25))+(g^(e&(f^g)))+constants[t]+w[t];
        Vector two=(rotate(a,2)^rotate(a,13)^rotate(a,22))+((a&b)|(c&(a|b)));
        v=g; g=f; f=e; e=d+one; d=c; c=b; b=a; a=one+two;
    }
    h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=v;
}
struct Hash8 {
    Vector initial[8];
    explicit Hash8(const Panel& p) {
        for(unsigned l=0;l<8;++l) {
            Byte seed_block[64]{}; memcpy(seed_block,p[l]->key.data(),16);
            SHA256_CTX ctx; SHA256_Init(&ctx); SHA256_Update(&ctx,seed_block,64);
            for(unsigned j=0;j<8;++j) initial[j][l]=ctx.h[j];
        }
    }
    template<size_t N> Nodes hash(const Addresses& adr, const std::array<std::array<Byte,N>,8>& data) const {
        constexpr unsigned used=22+N, padded=(used+9+63)/64*64;
        static_assert(padded<=640,"SHA buffer bound");
        Byte blocks[8][640]; Vector state[8]; memcpy(state,initial,sizeof state);
        for(unsigned l=0;l<8;++l) {
            Byte* b=blocks[l]; memcpy(b,adr[l].data(),22); memcpy(b+22,data[l].data(),N);
            memset(b+used,0,padded-used); b[used]=0x80; put32(b+padded-4,(64+used)*8);
        }
        for(unsigned off=0;off<padded;off+=64) compress(state,blocks,off);
        Nodes result; for(unsigned l=0;l<8;++l) for(unsigned j=0;j<4;++j) put32(result[l].data()+4*j,state[j][l]);
        return result;
    }
};
struct Position { std::array<unsigned,fors_trees> fors{}; uint64_t tree=0; unsigned leaf=0; };
Position position(const Payment& p, const Byte* r, bool pure) {
    Byte inner[32], input[68]{}; SHA256_CTX ctx; SHA256_Init(&ctx); SHA256_Update(&ctx,r,16);
    SHA256_Update(&ctx,p.key.data(),32); const Byte empty_context[2]={0,0};
    if(pure) SHA256_Update(&ctx,empty_context,2);
    SHA256_Update(&ctx,p.message.data(),32); SHA256_Final(inner,&ctx);
    memcpy(input,r,16); memcpy(input+16,p.key.data(),16); memcpy(input+32,inner,32);
    Byte out[32]; SHA256(input,sizeof input,out); Position pos;
    for(unsigned t=0;t<fors_trees;++t) for(unsigned j=0;j<fors_height;++j) {
        unsigned k=t*fors_height+j;
        if(pure) pos.fors[t]=2*pos.fors[t]+((out[k/8]>>(7-k%8))&1);
        else pos.fors[t]|=((out[k/8]>>(k%8))&1U)<<j;
    }
    pos.tree=integer(out+21,7)&((uint64_t(1)<<54)-1); pos.leaf=integer(out+28,2)&511; return pos;
}
void siblings(Byte* dst,const Node& current,const Byte* sibling,unsigned index) {
    unsigned side=(index&1)*16; memcpy(dst+side,current.data(),16); memcpy(dst+(16-side),sibling,16);
}
std::array<unsigned,chains> digits(const Node& root) {
    std::array<unsigned,chains> out{}; unsigned checksum=0;
    for(unsigned j=0;j<32;++j) { out[j]=(root[j/2]>>(j%2?0:4))&15; checksum+=15-out[j]; }
    out[32]=checksum>>8; out[33]=(checksum>>4)&15; out[34]=checksum&15; return out;
}
unsigned verify8(const Panel& p,bool pure) {
    static const std::array<Byte,sig_bytes> blank{};
    const Byte* sig[8]; Position pos[8]; Addresses adr; Hash8 engine(p); Nodes current;
    std::array<std::array<Byte,32>,8> pairs;
    std::array<std::array<Byte,16*fors_trees>,8> fors_roots;
    for(unsigned l=0;l<8;++l) {
        sig[l]=p[l]->signature.size()==sig_bytes?p[l]->signature.data():blank.data(); pos[l]=position(*p[l],sig[l],pure);
    }
    size_t offset=16;
    for(unsigned t=0;t<fors_trees;++t) {
        unsigned index[8];
        for(unsigned l=0;l<8;++l) {
            index[l]=(t<<fors_height)+pos[l].fors[t]; adr[l]=address(0,pos[l].tree,3,pos[l].leaf,0,index[l]);
            memcpy(current[l].data(),sig[l]+offset,16);
        }
        current=engine.hash(adr,current); offset+=16;
        for(unsigned h=1;h<=fors_height;++h) {
            for(unsigned l=0;l<8;++l) {
                siblings(pairs[l].data(),current[l],sig[l]+offset,index[l]); index[l]>>=1;
                adr[l]=address(0,pos[l].tree,3,pos[l].leaf,h,index[l]);
            }
            current=engine.hash(adr,pairs); offset+=16;
        }
        for(unsigned l=0;l<8;++l) memcpy(fors_roots[l].data()+16*t,current[l].data(),16);
    }
    for(unsigned l=0;l<8;++l) adr[l]=address(0,pos[l].tree,4,pos[l].leaf,0,0);
    current=engine.hash(adr,fors_roots);
    for(unsigned layer=0;layer<layers;++layer) {
        std::array<std::array<Byte,16*chains>,8> endpoints;
        std::array<unsigned,chains> start[8]; unsigned chain[8]{}, step[8]{};
        for(unsigned l=0;l<8;++l) {
            memcpy(endpoints[l].data(),sig[l]+offset,16*chains); start[l]=digits(current[l]); step[l]=start[l][0];
        }
        for(;;) {
            bool active=false; Nodes work{};
            for(unsigned l=0;l<8;++l) {
                while(chain[l]<chains && step[l]==15) { ++chain[l]; if(chain[l]<chains) step[l]=start[l][chain[l]]; }
                if(chain[l]==chains) { adr[l]=Address{}; continue; }
                active=true; memcpy(work[l].data(),endpoints[l].data()+16*chain[l],16);
                adr[l]=address(layer,pos[l].tree,0,pos[l].leaf,chain[l],step[l]);
            }
            if(!active) break;
            Nodes result=engine.hash(adr,work);
            for(unsigned l=0;l<8;++l) if(chain[l]<chains) { memcpy(endpoints[l].data()+16*chain[l],result[l].data(),16); ++step[l]; }
        }
        offset+=16*chains;
        for(unsigned l=0;l<8;++l) adr[l]=address(layer,pos[l].tree,1,pos[l].leaf,0,0);
        current=engine.hash(adr,endpoints);
        for(unsigned h=1;h<=layer_height;++h) {
            for(unsigned l=0;l<8;++l) {
                unsigned index=pos[l].leaf>>(h-1); siblings(pairs[l].data(),current[l],sig[l]+offset,index);
                adr[l]=address(layer,pos[l].tree,2,0,h,index>>1);
            }
            current=engine.hash(adr,pairs); offset+=16;
        }
        for(auto& location:pos) { location.leaf=location.tree&511; location.tree>>=9; }
    }
    require(offset==sig_bytes,"signature offset"); unsigned mask=0;
    for(unsigned l=0;l<8;++l) if(p[l]->signature.size()==sig_bytes && !memcmp(current[l].data(),p[l]->key.data()+16,16)) mask|=1U<<l;
    return mask;
}
unsigned stock8(const Panel& p,const OQS_SIG& alg) {
    unsigned mask=0; for(unsigned l=0;l<8;++l) {
        const Payment& x=*p[l]; if(OQS_SIG_verify(&alg,x.message.data(),32,x.signature.data(),x.signature.size(),x.key.data())==OQS_SUCCESS) mask|=1U<<l;
    } return mask;
}
std::string choose(bool& pure) {
    std::string legacy;
    for(size_t i=0;i<OQS_SIG_alg_count();++i) {
        const char* name=OQS_SIG_alg_identifier(i); if(!name||!OQS_SIG_alg_is_enabled(name)) continue;
        std::string flat; for(unsigned char c:std::string(name)) if(std::isalnum(c)) flat+=char(std::tolower(c));
        if(flat=="slhdsasha2128s" || flat=="slhdsapuresha2128s" || flat=="slhdsasha2128spure") { pure=true; return name; }
        if(flat=="sphincssha2128ssimple") legacy=name;
    }
    require(!legacy.empty(),"no enabled pure SLH-DSA-SHA2-128s or SPHINCS+-SHA2-128s-simple"); pure=false; return legacy;
}
bool generate(const OQS_SIG& alg, Payment& x, unsigned i) {
    std::vector<Byte> secret(alg.length_secret_key); x.signature.resize(sig_bytes);
    std::string label="Sitoshi/SLH/cross-key/payment/"+std::to_string(i); SHA256(reinterpret_cast<const Byte*>(label.data()),label.size(),x.message.data());
    size_t n=0; bool ok=OQS_SIG_keypair(&alg,x.key.data(),secret.data())==OQS_SUCCESS &&
        OQS_SIG_sign(&alg,x.signature.data(),&n,x.message.data(),32,secret.data())==OQS_SUCCESS && n==sig_bytes;
    OQS_MEM_cleanse(secret.data(),secret.size()); return ok;
}
Panel group(const std::vector<Payment>& payments,unsigned first) {
    Panel p; for(unsigned l=0;l<8;++l) p[l]=&payments.at(first+l); return p;
}
void controls(const std::vector<Payment>& payments,const OQS_SIG& alg,bool pure) {
    for(unsigned kind=0;kind<8;++kind) for(unsigned l=0;l<8;++l) {
        Panel p=group(payments,0); Payment changed=*p[l];
        switch(kind) {
            case 0: changed.message[0]^=1; break;
            case 1: changed.key=p[(l+1)%8]->key; break;
            case 2: changed.signature[0]^=1; break;
            case 3: changed.signature[16]^=1; break;
            case 4: changed.signature[2928]^=1; break;
            case 5: changed.signature.back()^=1; break;
            case 6: changed.signature.pop_back(); break;
            case 7: changed.signature.push_back(0); break;
        }
        p[l]=&changed; unsigned expected=255^(1U<<l);
        require(stock8(p,alg)==expected && verify8(p,pure)==expected,"mixed panel differential");
    }
}
double cpu_ms() { timespec ts; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"thread clock"); return ts.tv_sec*1000.+ts.tv_nsec*1e-6; }
double median(std::array<double,7> a) { std::sort(a.begin(),a.end()); return a[3]; }
int run() {
    OQS_init(); bool pure; std::string name=choose(pure); Algorithm alg(OQS_SIG_new(name.c_str()),OQS_SIG_free);
    require(alg && alg->length_public_key==32 && alg->length_signature==sig_bytes,"algorithm metadata");
    cpu_set_t allowed; require(sched_getaffinity(0,sizeof allowed,&allowed)==0,"get affinity");
    int cpu=0; while(cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&allowed)) ++cpu; require(cpu<CPU_SETSIZE,"empty CPU mask");
    std::vector<Payment> payments(1024); int errors=0; int workers=std::min(24,CPU_COUNT(&allowed));
    // Fail early on an incompatible variant, before generating the large panel.
    for(unsigned i=0;i<8;++i) require(generate(*alg,payments[i],i),"initial key generation/signing");
    Panel first=group(payments,0); require(stock8(first,*alg)==255 && verify8(first,pure)==255,"initial public-root differential");
    controls(payments,*alg,pure);
    #pragma omp parallel num_threads(workers) reduction(+:errors)
    {
        Algorithm local(OQS_SIG_new(name.c_str()),OQS_SIG_free);
        #pragma omp for schedule(dynamic,4)
        for(int i=8;i<1024;++i) if(!local || !generate(*local,payments[i],i)) ++errors;
    }
    require(errors==0,"fixture generation"); std::vector<std::array<Byte,32>> keys; SHA256_CTX fixture; SHA256_Init(&fixture);
    for(const auto& x:payments) { keys.push_back(x.key); SHA256_Update(&fixture,x.key.data(),32); SHA256_Update(&fixture,x.message.data(),32); SHA256_Update(&fixture,x.signature.data(),sig_bytes); }
    std::sort(keys.begin(),keys.end()); require(std::adjacent_find(keys.begin(),keys.end())==keys.end(),"duplicate fixture key");
    Byte digest[32]; SHA256_Final(digest,&fixture); cpu_set_t one; CPU_ZERO(&one); CPU_SET(cpu,&one);
    require(sched_setaffinity(0,sizeof one,&one)==0,"pin verifier");
    for(unsigned i=0;i<1024;i+=8) { Panel p=group(payments,i); require(stock8(p,*alg)==255 && verify8(p,pure)==255,"fixture verdict mismatch"); }
    printf("{\"algorithm\":\"%s\",\"variant\":\"%s\",\"liboqs\":\"%s\",\"cpu\":%d,\"mixed_panels_passed\":64,\"distinct_keys\":1024,\"fixture_sha256\":\"",name.c_str(),pure?"FIPS205-pure-empty-context":"legacy-SPHINCS+-simple",OQS_version(),cpu);
    for(Byte b:digest) printf("%02x",unsigned(b)); puts("\"}");
    for(unsigned n:{16U,64U,256U,1024U}) {
        std::array<double,7> stock{},cross{},speed{};
        for(unsigned r=0;r<7;++r) {
            for(unsigned order=0;order<2;++order) {
                bool use_cross=((r+order)%2)==1; double begin=cpu_ms(); unsigned accepted=0;
                for(unsigned i=0;i<n;i+=8) { Panel p=group(payments,i); unsigned m=use_cross?verify8(p,pure):stock8(p,*alg); accepted+=__builtin_popcount(m); }
                double elapsed=cpu_ms()-begin; require(accepted==n && elapsed>0,"timed verdict or clock"); (use_cross?cross:stock)[r]=elapsed;
            }
            speed[r]=stock[r]/cross[r];
        }
        printf("{\"inputs\":%u,\"signature_bytes\":%zu,\"stock_thread_ms\":%.4f,\"cross_key_thread_ms\":%.4f,\"paired_stock_over_cross\":%.5f,\"paired_ratios\":[",n,n*sig_bytes,median(stock),median(cross),median(speed));
        for(unsigned r=0;r<7;++r) printf("%s%.5f",r?",":"",speed[r]); puts("]}"); fflush(stdout);
    }
    return 0;
}
int main() { try { return run(); } catch(const std::exception& e) { fprintf(stderr,"FAIL: %s\n",e.what()); return 1; } }
