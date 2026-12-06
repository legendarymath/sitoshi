// Run on the Core pod. stdout is one JSON document after all checks pass.
// FIPS 205, pure SLH-DSA-SHA2-128s, empty context. Each fixture signs a
// distinct 32-byte payment digest. This measures signature verification only.
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <openssl/crypto.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <cctype>
#include <cstdint>
#include <cstring>
#include <future>
#include <iomanip>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = unsigned char;
using Node = std::array<Byte,16>;
using Key = std::array<Byte,32>;
using Digest = std::array<Byte,32>;
constexpr size_t K = 14, A = 12, H = 9, W = 35, D = 7;
constexpr size_t layer_bytes = (W + H) * 16;
constexpr size_t sig_bytes = 16 + K * (A + 1) * 16 + D * layer_bytes;
static_assert(sig_bytes == 7856);
using Signature = std::array<Byte,sig_bytes>;
struct Payment { Key pk{}; Digest message{}; Signature sig{}; };
void check(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
using Scheme = std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)>;
Scheme open_scheme(const std::string& name) {
    Scheme s(OQS_SIG_new(name.c_str()), OQS_SIG_free);
    check(s && s->length_public_key == 32 && s->length_signature == sig_bytes, "unexpected scheme dimensions");
    return s;
}
std::string pure_method() {
    for (size_t i=0; i<OQS_SIG_alg_count(); ++i) {
        const char* id = OQS_SIG_alg_identifier(i);
        if (!id || !OQS_SIG_alg_is_enabled(id)) continue;
        std::string name;
        for (const unsigned char c : std::string(id)) if (std::isalnum(c)) name += char(std::toupper(c));
        if (name == "SLHDSASHA2128S" || name == "SLHDSAPURESHA2128S" || name == "SLHDSASHA2128SPURE") return id;
    }
    throw std::runtime_error("enabled pure FIPS 205 SHA2-128s mechanism required");
}
void be32(Byte* p, uint32_t v) { for (int j=3; j>=0; --j) { p[j]=Byte(v); v >>= 8; } }
uint64_t read_be(const Byte* p, size_t n) { uint64_t v=0; while(n--) v=(v<<8)|*p++; return v; }
Node node_at(const Byte* p) { Node x; std::copy_n(p,x.size(),x.begin()); return x; }
struct Address {
    std::array<Byte,22> b{};
    Address(unsigned layer, uint64_t tree, unsigned type, unsigned keypair) {
        b[0]=Byte(layer);
        for (int i=8; i>=1; --i) { b[i]=Byte(tree); tree >>= 8; }
        b[9]=Byte(type); be32(b.data()+10,keypair);
    }
    void indices(unsigned a, unsigned i) { be32(b.data()+14,a); be32(b.data()+18,i); }
};
struct Hashes {
    SHA256_CTX prefix;
    explicit Hashes(const Key& pk) {
        std::array<Byte,64> padded{}; std::copy_n(pk.begin(),16,padded.begin());
        SHA256_Init(&prefix); SHA256_Update(&prefix,padded.data(),padded.size());
    }
    Node operator()(const Address& ad, const Byte* bytes, size_t n) const {
        SHA256_CTX ctx=prefix; Digest out;
        SHA256_Update(&ctx,ad.b.data(),ad.b.size()); SHA256_Update(&ctx,bytes,n);
        SHA256_Final(out.data(),&ctx); return node_at(out.data());
    }
};
Digest message_hash(const Payment& p) {
    // Only the first MGF1 block is needed for this parameter set.
    SHA256_CTX ctx; Digest inner,out; const Byte pure_empty_context[2]={0,0};
    SHA256_Init(&ctx); SHA256_Update(&ctx,p.sig.data(),16);
    SHA256_Update(&ctx,p.pk.data(),32); SHA256_Update(&ctx,pure_empty_context,2);
    SHA256_Update(&ctx,p.message.data(),32); SHA256_Final(inner.data(),&ctx);
    std::array<Byte,68> mgf{}; std::copy_n(p.sig.begin(),16,mgf.begin());
    std::copy_n(p.pk.begin(),16,mgf.begin()+16); std::copy(inner.begin(),inner.end(),mgf.begin()+32);
    SHA256(mgf.data(),mgf.size(),out.data()); return out;
}
Node ascend(const Hashes& hash, Address ad, Node node, unsigned idx, const Byte* path, unsigned height) {
    for (unsigned j=0; j<height; ++j, path+=16) {
        std::array<Byte,32> pair; unsigned side=(idx & 1)*16;
        std::copy(node.begin(),node.end(),pair.begin()+side); std::copy_n(path,16,pair.begin()+16-side);
        idx >>= 1; ad.indices(j+1,idx); node=hash(ad,pair.data(),pair.size());
    }
    return node;
}
Node fors_root(const Hashes& hash, const Digest& digest, uint64_t tree, unsigned leaf, const Byte* sig) {
    std::array<Byte,K*16> roots;
    for (unsigned i=0; i<K; ++i, sig+=(A+1)*16) {
        unsigned idx=0;
        for (unsigned j=0; j<A; ++j) { unsigned bit=i*A+j; idx=(idx<<1)|((digest[bit/8]>>(7-bit%8))&1); }
        idx += i<<A;
        Address ad(0,tree,3,leaf); ad.indices(0,idx);
        Node root=ascend(hash,ad,hash(ad,sig,16),idx,sig+16,A);
        std::copy(root.begin(),root.end(),roots.begin()+16*i);
    }
    return hash(Address(0,tree,4,leaf),roots.data(),roots.size());
}
Node xmss_root(const Hashes& hash, unsigned layer, uint64_t tree, unsigned leaf, const Node& message, const Byte* sig) {
    std::array<unsigned,W> digits{}; unsigned checksum=0;
    for (unsigned i=0; i<32; ++i) { digits[i]=(message[i/2]>>(i%2 ? 0 : 4))&15; checksum+=15-digits[i]; }
    digits[32]=checksum>>8; digits[33]=(checksum>>4)&15; digits[34]=checksum&15;
    Address chain(layer,tree,0,leaf); std::array<Byte,W*16> ends;
    for (unsigned i=0; i<W; ++i) {
        Node value=node_at(sig+16*i);
        for (unsigned j=digits[i]; j<15; ++j) { chain.indices(i,j); value=hash(chain,value.data(),value.size()); }
        std::copy(value.begin(),value.end(),ends.begin()+16*i);
    }
    Node wots=hash(Address(layer,tree,1,leaf),ends.data(),ends.size());
    return ascend(hash,Address(layer,tree,2,0),wots,leaf,sig+16*W,H);
}
struct Entry {
    bool accepted=false; Key pk{}; Node incoming{}; std::array<Byte,layer_bytes> proof{};
    bool matches(const Key& k, const Node& root, const Byte* tail) const {
        return accepted && pk==k && incoming==root && std::equal(proof.begin(),proof.end(),tail);
    }
};
struct Cache { std::array<Entry,1u<<H> slots{}; size_t hits=0; };
bool verify_native(const Payment& p, Cache* cache) {
    Hashes hash(p.pk); Digest digest=message_hash(p);
    uint64_t tree=read_be(digest.data()+21,7)&((uint64_t(1)<<54)-1);
    unsigned leaf=read_be(digest.data()+28,2)&511;
    const Byte* part=p.sig.data()+16; Node root=fors_root(hash,digest,tree,leaf,part);
    part+=K*(A+1)*16;
    for (unsigned layer=0; layer<D-1; ++layer, part+=layer_bytes) {
        root=xmss_root(hash,layer,tree,leaf,root,part); leaf=tree&511; tree >>= H;
    }
    // At layer 6 the tree address is always zero. The leaf selects the slot.
    // A hit certifies precisely the deterministic computation below it.
    Entry* slot=cache ? &cache->slots[leaf] : nullptr;
    if (slot && slot->matches(p.pk,root,part)) { ++cache->hits; return true; }
    Node top=xmss_root(hash,D-1,tree,leaf,root,part);
    if (!std::equal(top.begin(),top.end(),p.pk.begin()+16)) return false;
    if (slot) { slot->pk=p.pk; slot->incoming=root; std::copy_n(part,layer_bytes,slot->proof.begin()); slot->accepted=true; }
    return true;
}
bool stock(const OQS_SIG* s, const Payment& p) {
    return OQS_SIG_verify(s,p.message.data(),p.message.size(),p.sig.data(),p.sig.size(),p.pk.data())==OQS_SUCCESS;
}
std::vector<Payment> fixtures(const std::string& method, bool shared, unsigned workers) {
    auto s=open_scheme(method); Key common{}; std::vector<Byte> secret(s->length_secret_key);
    if (shared) check(OQS_SIG_keypair(s.get(),common.data(),secret.data())==OQS_SUCCESS,"shared keygen");
    std::vector<Payment> out(1024); std::atomic<unsigned> next{0}; std::vector<std::future<void>> jobs;
    for (unsigned w=0; w<workers; ++w) jobs.emplace_back(std::async(std::launch::async,[&] {
        auto local=open_scheme(method); std::vector<Byte> sk(local->length_secret_key);
        for (;;) {
            unsigned i=next.fetch_add(1); if (i>=out.size()) break;
            auto& p=out[i]; std::string label=std::string("Sitoshi/SLH128s/top-layer/")+(shared?"shared/":"independent/")+std::to_string(i);
            SHA256(reinterpret_cast<const Byte*>(label.data()),label.size(),p.message.data());
            if (shared) p.pk=common;
            else check(OQS_SIG_keypair(local.get(),p.pk.data(),sk.data())==OQS_SUCCESS,"independent keygen");
            size_t n=0; check(OQS_SIG_sign(local.get(),p.sig.data(),&n,p.message.data(),p.message.size(),shared?secret.data():sk.data())==OQS_SUCCESS && n==sig_bytes,"sign");
        }
        OQS_MEM_cleanse(sk.data(),sk.size());
    }));
    for (auto& job:jobs) job.get(); OQS_MEM_cleanse(secret.data(),secret.size()); return out;
}
void regression(const OQS_SIG* s, const Payment& original) {
    auto cache=std::make_unique<Cache>();
    check(stock(s,original) && verify_native(original,nullptr) && verify_native(original,cache.get()),"stock/native agreement on initial signature");
    check(cache->hits==0 && verify_native(original,cache.get()) && cache->hits==1,"exact repeat did not hit");
    for (unsigned i=0;i<5;++i) {
        Payment p=original;
        if(i==0) p.message[0]^=1;
        if(i==1) p.pk.back()^=1;
        if(i==2) p.sig[16]^=1;
        if(i==3) p.sig[sig_bytes-layer_bytes]^=1;
        if(i==4) p.sig.back()^=1;
        check(!stock(s,p) && !verify_native(p,nullptr) && !verify_native(p,cache.get()),"invalid signature accepted");
    }
    check(cache->hits==1 && verify_native(original,cache.get()) && cache->hits==2,"failed check disturbed verified entry");
    Entry e; e.accepted=true; Key pk{}; Node root{}; std::array<Byte,layer_bytes> tail{};
    check(e.matches(pk,root,tail.data()),"entry equality"); root[0]=1;
    check(!e.matches(pk,root,tail.data()),"missing incoming root binding"); root[0]=0; pk[0]=1;
    check(!e.matches(pk,root,tail.data()),"missing public key binding");
}
uint64_t cpu_ns() { timespec t; check(!clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t),"thread CPU clock"); return uint64_t(t.tv_sec)*1000000000+t.tv_nsec; }
void panel(std::ostream& out,const OQS_SIG* s,const std::vector<Payment>& pays,unsigned n,bool shared) {
    std::array<std::array<uint64_t,3>,3> times{}; size_t hits=0;
    for(unsigned trial=0; trial<3; ++trial) for(unsigned step=0; step<3; ++step) {
        unsigned mode=(trial+step)%3; uint64_t start=cpu_ns();
        std::unique_ptr<Cache> cache; if(mode==2) cache=std::make_unique<Cache>();
        for(unsigned i=0; i<n; ++i) check(mode==0 ? stock(s,pays[i]) : verify_native(pays[i],cache.get()),"panel verification failed");
        size_t h=cache ? cache->hits : 0; cache.reset(); times[mode][trial]=cpu_ns()-start;
        if(mode==2) { if(trial) check(h==hits,"cache history drift"); hits=h; }
    }
    if(!shared) check(hits==0,"unexpected independent-key hit");
    out << "{\"keys\":\"" << (shared ? "shared" : "independent") << "\",\"payments\":" << n << ",\"stock_signature_B\":" << n*sig_bytes << ",\"verified_top_hits\":" << hits << ",\"top_recomputations\":" << n-hits << ",\"thread_cpu_ns\":{";
    const char* ids[]={"stock_liboqs","native_uncached","native_cached"};
    for(unsigned m=0;m<3;++m) { if(m) out<<','; out<<std::quoted(ids[m])<<":["<<times[m][0]<<','<<times[m][1]<<','<<times[m][2]<<']'; }
    std::array<double,3> against_native{}, against_stock{};
    for(unsigned t=0;t<3;++t) { against_native[t]=double(times[2][t])/times[1][t]; against_stock[t]=double(times[2][t])/times[0][t]; }
    std::sort(against_native.begin(),against_native.end()); std::sort(against_stock.begin(),against_stock.end());
    out<<"},\"median_paired_cached_over_native\":"<<against_native[1]<<",\"median_paired_cached_over_stock\":"<<against_stock[1]<<'}';
}
int main() { try {
    OQS_init(); auto method=pure_method(); auto s=open_scheme(method);
    cpu_set_t allowed; CPU_ZERO(&allowed); check(!sched_getaffinity(0,sizeof(allowed),&allowed),"read CPU affinity");
    unsigned workers=std::min(24,CPU_COUNT(&allowed)); check(workers>0,"empty CPU set");
    auto shared=fixtures(method,true,workers); auto independent=fixtures(method,false,workers);
    int cpu=0; while(!CPU_ISSET(cpu,&allowed)) ++cpu;
    cpu_set_t one; CPU_ZERO(&one); CPU_SET(cpu,&one); check(!sched_setaffinity(0,sizeof(one),&one),"pin verifier");
    regression(s.get(),shared.front()); regression(s.get(),independent.front());
    std::ostringstream out; out<<std::setprecision(9)<<"{\"status\":\"PASS\",\"method\":"<<std::quoted(method)<<",\"liboqs\":"<<std::quoted(OQS_version())<<",\"openssl\":"<<std::quoted(OpenSSL_version(OPENSSL_VERSION))<<",\"compiler\":"<<std::quoted(__VERSION__)<<",\"cpu\":"<<cpu<<",\"signing_workers\":"<<workers<<",\"cache_struct_B\":"<<sizeof(Cache)<<",\"scope\":\"Resident payment digests and stock signatures. Timings include allocation, initialization and disposal of each block-local cache. Size panels are prefixes of the same cohort.\",\"panels\":[";
    bool first=true; for(unsigned n:{16u,64u,256u,1024u}) for(bool same:{true,false}) { if(!first) out<<','; first=false; panel(out,s.get(),same?shared:independent,n,same); }
    std::cout<<out.str()<<"]}\n"; return 0;
} catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; } }
