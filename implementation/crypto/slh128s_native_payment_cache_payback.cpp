// Research signer for paired CPU measurements. Use ephemeral benchmark keys only.
// Pure SLH-DSA-SHA2-128s, empty context. All comparisons cover the full signature.
#include <oqs/oqs.h>
#include <openssl/hmac.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cctype>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <initializer_list>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Byte = uint8_t;
using Node = std::array<Byte,16>;
using Digest = std::array<Byte,32>;
using Bytes = std::vector<Byte>;
using Roots = std::array<Node,32>;
constexpr unsigned cut = 4, xmss_height = 9, fors_height = 12;
constexpr size_t sig_size = 7856;
constexpr std::array<Byte,5> cache_tag{'S','H','C',1,cut};

void require(bool ok, const char *why) { if (!ok) throw std::runtime_error(why); }

class View {
    const Byte *bytes_ = nullptr;
    size_t size_ = 0;
    View(const Byte *bytes, size_t size) : bytes_(bytes), size_(size) {}
public:
    View() = default;
    template<size_t N> View(const std::array<Byte,N> &a) : View(a.data(),N) {}
    View(const Bytes &v) : View(v.data(),v.size()) {}
    const Byte *data() const { return bytes_; }
    size_t size() const { return size_; }
    bool empty() const { return size_==0; }
    const Byte *begin() const { return bytes_; }
    const Byte *end() const { return empty() ? bytes_ : bytes_+size_; }
    Byte operator[](size_t i) const { return bytes_[i]; }
    View subspan(size_t offset, size_t count) const {
        require(offset<=size_ && count<=size_-offset,"byte view bounds");
        return View(offset ? bytes_+offset : bytes_,count);
    }
    View first(size_t count) const { return subspan(0,count); }
};

void append(Bytes &out, View data) {
    if (!data.empty()) out.insert(out.end(), data.begin(), data.end());
}
void put32(Byte *p, uint32_t x) {
    for (int i=3; i>=0; --i) { p[i]=Byte(x); x >>= 8; }
}
uint64_t number(View v) {
    uint64_t x=0;
    for (Byte b : v) x=(x<<8)|b;
    return x;
}
Digest hash(std::initializer_list<View> parts) {
    SHA256_CTX c;
    SHA256_Init(&c);
    for (View p : parts) if (!p.empty()) SHA256_Update(&c,p.data(),p.size());
    Digest d;
    SHA256_Final(d.data(),&c);
    return d;
}
uint64_t cpu_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return uint64_t(t.tv_sec)*1000000000ULL+t.tv_nsec;
}
template<class F> auto timed(F work) {
    const auto start=cpu_ns();
    auto value=work();
    const auto elapsed=cpu_ns()-start;
    return std::make_pair(std::move(value),elapsed);
}
double median(std::vector<double> v) {
    require(!v.empty(),"empty panel");
    std::sort(v.begin(),v.end());
    return (v[(v.size()-1)/2]+v[v.size()/2])/2;
}

// The index is absolute within the addressed tree. Each recorded node is the
// sibling of the selected branch at its own height. The subtree root itself
// never qualifies when the selected leaf belongs to that subtree.
template<class Leaf, class Parent>
Node subtree(unsigned height, uint32_t index, uint32_t selected, Node *path,
             const Leaf &leaf, const Parent &parent) {
    Node value;
    if (height==0) value=leaf(index);
    else {
        Node left=subtree(height-1,2*index,selected,path,leaf,parent);
        Node right=subtree(height-1,2*index+1,selected,path,leaf,parent);
        value=parent(height,index,left,right);
    }
    if (path && index==((selected>>height)^1U)) path[height]=value;
    return value;
}

struct Key {
    Node seed,prf,pub,root;
    SHA256_CTX seeded;
    explicit Key(View sk) {
        require(sk.size()==64,"secret key size");
        std::copy_n(sk.data(),16,seed.begin()); std::copy_n(sk.data()+16,16,prf.begin());
        std::copy_n(sk.data()+32,16,pub.begin()); std::copy_n(sk.data()+48,16,root.begin());
        std::array<Byte,64> padded{};
        std::copy(pub.begin(),pub.end(),padded.begin());
        SHA256_Init(&seeded); SHA256_Update(&seeded,padded.data(),padded.size());
    }
    Node addressed(unsigned layer, uint64_t tree, Byte type, uint32_t keypair,
                   uint32_t word1, uint32_t word2, View data, View tail={}) const {
        std::array<Byte,22> a{};
        a[0]=Byte(layer);
        for (int i=8;i>=1;--i) { a[i]=Byte(tree); tree>>=8; }
        a[9]=type;
        put32(a.data()+10,keypair); put32(a.data()+14,word1); put32(a.data()+18,word2);
        SHA256_CTX c=seeded;
        SHA256_Update(&c,a.data(),a.size()); SHA256_Update(&c,data.data(),data.size());
        if (!tail.empty()) SHA256_Update(&c,tail.data(),tail.size());
        Digest d;
        SHA256_Final(d.data(),&c);
        Node out; std::copy_n(d.begin(),16,out.begin()); return out;
    }
    Node wots(unsigned layer, uint64_t tree, uint32_t index, const Node *message,
              std::array<Node,35> *signature) const {
        std::array<unsigned,35> digits{};
        if (message) {
            unsigned checksum=0;
            for (unsigned i=0;i<16;++i) {
                digits[2*i]=(*message)[i]>>4; digits[2*i+1]=(*message)[i]&15;
                checksum+=30-digits[2*i]-digits[2*i+1];
            }
            digits[32]=checksum>>8; digits[33]=(checksum>>4)&15; digits[34]=checksum&15;
        }
        std::array<Byte,35*16> ends;
        for (unsigned chain=0;chain<35;++chain) {
            Node v=addressed(layer,tree,5,index,chain,0,seed);
            for (unsigned step=0;step<=15;++step) {
                if (message && step==digits[chain]) (*signature)[chain]=v;
                if (step<15) v=addressed(layer,tree,0,index,chain,step,v);
            }
            std::copy(v.begin(),v.end(),ends.begin()+16*chain);
        }
        return addressed(layer,tree,1,index,0,0,ends);
    }
    Node top_parent(unsigned height,uint32_t index,const Node &l,const Node &r) const {
        return addressed(6,0,2,0,height,index,l,r);
    }
    Node join_roots(const Roots &roots,uint32_t selected,Node *upper_path) const {
        auto leaf=[&](uint32_t i){return roots[i];};
        auto parent=[&](unsigned h,uint32_t i,const Node &l,const Node &r){return top_parent(h+cut,i,l,r);};
        return subtree(xmss_height-cut,0,selected,upper_path,leaf,parent);
    }
    Bytes enroll() const {
        Roots roots;
        auto leaf=[&](uint32_t i){return wots(6,0,i,nullptr,nullptr);};
        auto parent=[&](unsigned h,uint32_t i,const Node &l,const Node &r){return top_parent(h,i,l,r);};
        Bytes record(cache_tag.begin(),cache_tag.end());
        for (unsigned i=0;i<roots.size();++i) {
            roots[i]=subtree(cut,i,0,nullptr,leaf,parent); append(record,roots[i]);
        }
        require(join_roots(roots,0,nullptr)==root,"enrollment root differs from liboqs");
        return record;
    }
    bool open_cache(View record,Roots &roots,uint32_t index,Node *upper_path) const {
        if (record.size()!=cache_tag.size()+roots.size()*16 ||
            !std::equal(cache_tag.begin(),cache_tag.end(),record.begin())) return false;
        for (unsigned i=0;i<roots.size();++i)
            std::copy_n(record.data()+cache_tag.size()+16*i,16,roots[i].begin());
        return join_roots(roots,index>>cut,upper_path)==root;
    }
    Node fors(View md,uint64_t tree,uint32_t keypair,Bytes &sig) const {
        std::array<Byte,14*16> forest;
        for (unsigned t=0;t<14;++t) {
            unsigned chosen=0;
            for (unsigned bit=fors_height*t;bit<fors_height*(t+1);++bit)
                chosen=2*chosen+((md[bit/8]>>(7-bit%8))&1);
            chosen+=(t<<fors_height);
            Node opening{};
            std::array<Node,fors_height> path{};
            auto leaf=[&](uint32_t i){
                Node s=addressed(0,tree,6,keypair,0,i,seed);
                if (i==chosen) opening=s;
                return addressed(0,tree,3,keypair,0,i,s);
            };
            auto parent=[&](unsigned h,uint32_t i,const Node &l,const Node &r){return addressed(0,tree,3,keypair,h,i,l,r);};
            Node r=subtree(fors_height,t,chosen,path.data(),leaf,parent);
            append(sig,opening); for (const auto &p:path) append(sig,p);
            std::copy(r.begin(),r.end(),forest.begin()+16*t);
        }
        return addressed(0,tree,4,keypair,0,0,forest);
    }
    std::pair<Bytes,bool> sign(const Digest &payment,const Node &randomness,View cache) const {
        Bytes msg{0,0}; append(msg,payment);
        Bytes input(randomness.begin(),randomness.end()); append(input,msg);
        Digest mac; unsigned len=0;
        require(HMAC(EVP_sha256(),prf.data(),16,input.data(),input.size(),mac.data(),&len) && len==32,"PRF_msg");
        Node r; std::copy_n(mac.begin(),16,r.begin());
        Digest inner=hash({r,pub,root,msg}); std::array<Byte,4> counter{};
        Digest hmsg=hash({r,pub,inner,counter});
        uint64_t tree=number(View(hmsg).subspan(21,7))&((uint64_t(1)<<54)-1);
        uint32_t index=number(View(hmsg).subspan(28,2))&511;
        Bytes sig; sig.reserve(sig_size); append(sig,r);
        Node message=fors(View(hmsg).first(21),tree,index,sig);
        bool used=false;
        for (unsigned layer=0;layer<7;++layer) {
            std::array<Node,35> chains{}; std::array<Node,xmss_height> path{};
            auto leaf=[&](uint32_t i){return wots(layer,tree,i,i==index?&message:nullptr,&chains);};
            auto parent=[&](unsigned h,uint32_t i,const Node &l,const Node &rr){return addressed(layer,tree,2,0,h,i,l,rr);};
            Roots roots;
            if (layer==6 && open_cache(cache,roots,index,path.data()+cut)) {
                Node local=subtree(cut,index>>cut,index,path.data(),leaf,parent);
                require(local==roots[index>>cut],"selected subtree mismatch");
                message=root; used=true;
            } else message=subtree(xmss_height,0,index,path.data(),leaf,parent);
            for (const auto &c:chains) append(sig,c);
            for (const auto &p:path) append(sig,p);
            index=tree&511; tree>>=9;
        }
        require(sig.size()==sig_size && message==root,"signature assembly");
        return {std::move(sig),used};
    }
};

using Alg=std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)>;
Alg algorithm() {
    for (size_t i=0;i<OQS_SIG_alg_count();++i) {
        const char *name=OQS_SIG_alg_identifier(i); std::string s;
        for (unsigned char c:std::string(name)) if (std::isalnum(c)) s+=char(std::tolower(c));
        if ((s=="slhdsapuresha2128s" || s=="slhdsasha2128s") && OQS_SIG_alg_is_enabled(name))
            return Alg(OQS_SIG_new(name),OQS_SIG_free);
    }
    throw std::runtime_error("pure FIPS 205 SHA2-128s backend unavailable");
}
int main() try {
    int core=sched_getcpu(); require(core>=0 && core<CPU_SETSIZE,"CPU id");
    cpu_set_t mask; CPU_ZERO(&mask); CPU_SET(core,&mask);
    require(sched_setaffinity(0,sizeof(mask),&mask)==0,"pinning");
    OQS_init(); auto alg=algorithm();
    require(alg && alg->length_public_key==32 && alg->length_secret_key==64 && alg->length_signature==sig_size,"backend dimensions");
    Bytes foreign; std::vector<double> plain_times,cached_times,stock_times,savings;
    std::cout<<std::fixed<<std::setprecision(3);
    for (unsigned k=0;k<2;++k) {
        Bytes pk(32),sk(64); require(OQS_SIG_keypair(alg.get(),pk.data(),sk.data())==OQS_SUCCESS,"keypair");
        require(std::equal(pk.begin(),pk.end(),sk.begin()+32),"enrolled public key"); Key key(sk);
        const auto enrollment=timed([&]{return key.enroll();});
        const Bytes &cache=enrollment.first;
        const auto enroll_ns=enrollment.second;
        require(cache.size()==517,"cache framing");
        std::vector<double> key_savings;
        for (unsigned i=0;i<4;++i) {
            Digest payment; Node coins; OQS_randombytes(payment.data(),payment.size()); OQS_randombytes(coins.data(),coins.size());
            bool cached_first=(i+k)%2!=0;
            auto run=[&](bool use){return timed([&]{return key.sign(payment,coins,use?View(cache):View{});});};
            auto first=run(cached_first); auto second=run(!cached_first);
            const auto &plain=cached_first?second:first; const auto &fast=cached_first?first:second;
            const Bytes &sig=fast.first.first;
            require(!plain.first.second && fast.first.second && plain.first.first==sig,"paired signatures or cache selection");
            auto verifies=[&](const Digest &m,const Bytes &s){return OQS_SIG_verify(alg.get(),m.data(),m.size(),s.data(),s.size(),pk.data())==OQS_SUCCESS;};
            Digest changed=payment; changed[0]^=1;
            require(verifies(payment,sig) && !verifies(changed,sig),"liboqs verification or payment binding");
            Bytes stock(sig_size); size_t written=0;
            auto [rc,stock_ns]=timed([&]{return OQS_SIG_sign(alg.get(),stock.data(),&written,payment.data(),payment.size(),sk.data());});
            require(rc==OQS_SUCCESS && written==sig_size && verifies(payment,stock),"stock control");
            if (i==0) {
                auto fallback=[&](View bad){auto [s,used]=key.sign(payment,coins,bad); require(!used && s==sig,"cache fallback");};
                Bytes edit=cache; edit[cache_tag.size()+16]^=1; fallback(edit);
                fallback(View(cache).first(cache.size()-1)); if (k) fallback(foreign);
            }
            double saved=double(plain.second)-double(fast.second);
            key_savings.push_back(saved); savings.push_back(saved); plain_times.push_back(plain.second);
            cached_times.push_back(fast.second); stock_times.push_back(stock_ns);
            std::cout<<"{\"key\":"<<k<<",\"sample\":"<<i<<",\"cached_first\":"<<int(cached_first)<<",\"plain_ns\":"<<plain.second<<",\"cached_ns\":"<<fast.second<<",\"stock_ns\":"<<stock_ns<<"}\n";
        }
        double saved=median(key_savings);
        std::cout<<"{\"key\":"<<k<<",\"enrollment_ns\":"<<enroll_ns<<",\"estimated_payments_to_recover_enrollment_cpu\":";
        if (saved>0) std::cout<<uint64_t(std::ceil(enroll_ns/saved)); else std::cout<<"null";
        std::cout<<"}\n"; foreign=cache; OQS_MEM_cleanse(sk.data(),sk.size());
    }
    std::cout<<"{\"status\":\"passed\",\"clock\":\"thread CPU\",\"core\":"<<core<<",\"liboqs\":\""<<OQS_version()<<"\",\"algorithm\":\""<<alg->method_name<<"\",\"cache_bytes\":517,\"paired_payments\":8,\"fallback_cases\":5,\"median_plain_ms\":"<<median(plain_times)/1e6<<",\"median_cached_ms\":"<<median(cached_times)/1e6<<",\"median_paired_ms_saved\":"<<median(savings)/1e6<<",\"median_stock_ms\":"<<median(stock_times)/1e6<<"}\n";
    return 0;
} catch (const std::exception &e) { std::cerr<<e.what()<<'\n'; return 1; }
