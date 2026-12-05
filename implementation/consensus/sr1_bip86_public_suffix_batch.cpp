// Compare public BIP-86 suffix verification for SIT-BIP-0501.
// Build: g++ -O2 -std=c++17 sr1_bip86_public_suffix_batch.cpp -lcrypto -o bench
// Run on one CPU. stdout is JSON. Only the public verification path is timed.
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = unsigned char;
using Bytes32 = std::array<Byte,32>;
using Bytes33 = std::array<Byte,33>;
using Bytes64 = std::array<Byte,64>;
using Script = std::array<Byte,34>;
using BN = std::unique_ptr<BIGNUM, decltype(&BN_free)>;
using Point = std::unique_ptr<EC_POINT, decltype(&EC_POINT_free)>;
using Group = std::unique_ptr<EC_GROUP, decltype(&EC_GROUP_free)>;
using Context = std::unique_ptr<BN_CTX, decltype(&BN_CTX_free)>;

void check(bool ok, const char* what) { if (!ok) throw std::runtime_error(what); }
BN number() { BN b(BN_new(), BN_free); check(bool(b), "BN_new"); return b; }
BN read32(const Byte* data) { BN b(BN_bin2bn(data,32,nullptr), BN_free); check(bool(b), "BN_bin2bn"); return b; }
Bytes32 tail(const Bytes64& h) { Bytes32 c{}; std::copy(h.begin()+32,h.end(),c.begin()); return c; }
std::string hex(const Byte* p, size_t n) {
    const char* digits = "0123456789abcdef";
    std::string out; out.reserve(2*n);
    for (size_t i=0;i<n;++i) { out += digits[p[i]>>4]; out += digits[p[i]&15]; }
    return out;
}
Bytes64 hmac512(const Byte* key, size_t key_size, const Byte* data, size_t size) {
    Bytes64 out{}; unsigned len=0;
    check(HMAC(EVP_sha512(),key,int(key_size),data,size,out.data(),&len) && len==64,"HMAC-SHA512");
    return out;
}
Bytes64 child_hash(const Bytes32& chain, const Bytes33& prefix, uint32_t index) {
    std::array<Byte,37> msg{}; std::copy(prefix.begin(),prefix.end(),msg.begin());
    for (int i=0;i<4;++i) msg[33+i]=Byte(index>>(24-8*i));
    return hmac512(chain.data(),chain.size(),msg.data(),msg.size());
}

struct Curve {
    Group group{EC_GROUP_new_by_curve_name(NID_secp256k1),EC_GROUP_free};
    Context ctx{BN_CTX_new(),BN_CTX_free};
    BN order=number();
    std::array<Byte,64> tweak_prefix{};
    Curve() {
        check(group && ctx && EC_GROUP_get_order(group.get(),order.get(),ctx.get()),"secp256k1 init");
        const Byte tag[]="TapTweak";
        check(SHA256(tag,sizeof(tag)-1,tweak_prefix.data())!=nullptr,"TapTweak tag");
        std::copy_n(tweak_prefix.begin(),32,tweak_prefix.begin()+32);
    }
    Point point() { Point p(EC_POINT_new(group.get()),EC_POINT_free); check(bool(p),"EC_POINT_new"); return p; }
    Point generator_mul(const BIGNUM* k) {
        auto p=point(); check(EC_POINT_mul(group.get(),p.get(),k,nullptr,nullptr,ctx.get())==1,"generator multiplication"); return p;
    }
    Bytes33 compressed(const EC_POINT* p) {
        Bytes33 out{};
        check(EC_POINT_point2oct(group.get(),p,POINT_CONVERSION_COMPRESSED,out.data(),out.size(),ctx.get())==out.size(),"compressed point");
        return out;
    }
    BN scalar(const Byte* bytes) {
        auto k=read32(bytes); check(BN_cmp(k.get(),order.get())<0,"scalar exceeds order"); return k;
    }
    BN tweak(const Bytes33& internal) {
        std::array<Byte,96> input{}; std::copy(tweak_prefix.begin(),tweak_prefix.end(),input.begin());
        std::copy(internal.begin()+1,internal.end(),input.begin()+64);
        Bytes32 h{}; check(SHA256(input.data(),input.size(),h.data())!=nullptr,"TapTweak hash"); return scalar(h.data());
    }
    void add(EC_POINT* dest, const EC_POINT* other) {
        check(EC_POINT_add(group.get(),dest,dest,other,ctx.get())==1,"point addition");
        check(EC_POINT_is_at_infinity(group.get(),dest)==0,"infinite child or tweaked point");
    }
    void normalize(std::vector<Point>& points) {
        std::vector<EC_POINT*> raw; raw.reserve(points.size());
        for (const auto& p:points) raw.push_back(p.get());
        check(EC_POINTs_make_affine(group.get(),raw.size(),raw.data(),ctx.get())==1,"batch affine conversion");
    }
};

struct Private { BN key; Bytes32 chain; };
struct Public { Point point; Bytes32 chain; Bytes33 encoded; };
struct Path { unsigned branch; uint32_t index; };
Script script(const Bytes33& output) {
    Script s{}; s[0]=0x51; s[1]=0x20; std::copy(output.begin()+1,output.end(),s.begin()+2); return s;
}
Private private_child(Curve& ec, const Private& parent, uint32_t i) {
    Bytes33 prefix{};
    if (i & 0x80000000U) {
        check(BN_bn2binpad(parent.key.get(),prefix.data()+1,32)==32,"private serialization");
    } else { prefix=ec.compressed(ec.generator_mul(parent.key.get()).get()); }
    auto h=child_hash(parent.chain,prefix,i); auto k=ec.scalar(h.data());
    check(BN_mod_add(k.get(),k.get(),parent.key.get(),ec.order.get(),ec.ctx.get())==1 && !BN_is_zero(k.get()),"invalid private child");
    return {std::move(k),tail(h)};
}
Private account_fixture(Curve& ec) {
    std::string mnemonic;
    for (int i=0;i<11;++i) mnemonic+="abandon ";
    mnemonic+="about";
    Bytes64 seed{}; const Byte salt[]="mnemonic"; const Byte master_key[]="Bitcoin seed";
    check(PKCS5_PBKDF2_HMAC(mnemonic.data(),int(mnemonic.size()),salt,sizeof(salt)-1,2048,EVP_sha512(),64,seed.data())==1,"BIP-39 fixture");
    auto h=hmac512(master_key,sizeof(master_key)-1,seed.data(),seed.size());
    Private parent{ec.scalar(h.data()),tail(h)}; check(!BN_is_zero(parent.key.get()),"invalid master");
    for (uint32_t i: {86U,0U,0U}) parent=private_child(ec,parent,0x80000000U+i);
    return parent;
}
Public as_public(Curve& ec, const Private& key) {
    auto p=ec.generator_mul(key.key.get()); auto enc=ec.compressed(p.get()); return {std::move(p),key.chain,enc};
}
Point public_child(Curve& ec, const Public& parent, uint32_t i, Bytes32* next_chain) {
    check(i<0x80000000U,"hardened public index");
    auto h=child_hash(parent.chain,parent.encoded,i); auto k=ec.scalar(h.data());
    auto p=ec.generator_mul(k.get()); ec.add(p.get(),parent.point.get());
    if (next_chain) *next_chain=tail(h);
    return p;
}
Public branch_key(Curve& ec, const Public& account, unsigned branch) {
    Bytes32 c{}; auto p=public_child(ec,account,branch,&c); auto enc=ec.compressed(p.get()); return {std::move(p),c,enc};
}
Script private_script(Curve& ec, const Private& parent, uint32_t i, bool first, unsigned& odd_keys) {
    auto leaf=private_child(ec,parent,i); auto enc=ec.compressed(ec.generator_mul(leaf.key.get()).get());
    if (first) check(hex(enc.data()+1,32)=="cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115","BIP-86 first internal key");
    if (enc[0]==3) { ++odd_keys; check(BN_sub(leaf.key.get(),ec.order.get(),leaf.key.get())==1,"even-y secret"); }
    auto t=ec.tweak(enc);
    check(BN_mod_add(t.get(),t.get(),leaf.key.get(),ec.order.get(),ec.ctx.get())==1 && !BN_is_zero(t.get()),"private Taproot tweak");
    auto out=script(ec.compressed(ec.generator_mul(t.get()).get()));
    if (first) check(hex(out.data(),out.size())=="5120a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c","BIP-86 first output script");
    return out;
}

enum Profile { independent, shared_branches, shared_and_affine };
const char* names[]={"independent","shared_branches","shared_branches_batch_affine"};
bool verify(Curve& ec, const Public& account, const std::vector<Path>& paths, const std::vector<Script>& expected, Profile mode) {
    if (paths.empty() || paths.size()!=expected.size()) return false;
    std::array<std::optional<Public>,2> cache;
    std::vector<Point> leaves; leaves.reserve(paths.size());
    for (auto path:paths) {
        if (path.branch>1 || path.index>=0x80000000U) return false;
        auto& b=cache[path.branch];
        if (mode==independent || !b) b.emplace(branch_key(ec,account,path.branch));
        leaves.push_back(public_child(ec,*b,path.index,nullptr));
    }
    if (mode==shared_and_affine) ec.normalize(leaves);
    for (auto& p:leaves) {
        auto enc=ec.compressed(p.get()); auto t=ec.tweak(enc);
        if (enc[0]==3) check(EC_POINT_invert(ec.group.get(),p.get(),ec.ctx.get())==1,"even-y lift");
        auto q=ec.generator_mul(t.get()); ec.add(q.get(),p.get()); p=std::move(q);
    }
    if (mode==shared_and_affine) ec.normalize(leaves);
    for (size_t i=0;i<paths.size();++i) if (script(ec.compressed(leaves[i].get()))!=expected[i]) return false;
    return true;
}
uint64_t cpu_ns() {
    timespec ts{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"thread CPU clock");
    return uint64_t(ts.tv_sec)*1000000000ULL+uint64_t(ts.tv_nsec);
}
std::string scripts_digest(const std::vector<Script>& scripts) {
    std::vector<Byte> data; data.reserve(34*scripts.size());
    for (const auto& s:scripts) data.insert(data.end(),s.begin(),s.end());
    Bytes32 h{}; check(SHA256(data.data(),data.size(),h.data())!=nullptr,"fixture digest"); return hex(h.data(),h.size());
}
void controls(Curve& ec, Public& account, const std::vector<Path>& all, const std::vector<Script>& outputs) {
    std::vector<Path> paths(all.begin(),all.begin()+4); std::vector<Script> scripts(outputs.begin(),outputs.begin()+4);
    for (auto mode:{independent,shared_branches,shared_and_affine}) {
        check(verify(ec,account,paths,scripts,mode),"control baseline");
        auto altered=paths; altered[0].branch^=1; check(!verify(ec,account,altered,scripts,mode),"wrong branch accepted");
        altered=paths; altered.back().index^=1; check(!verify(ec,account,altered,scripts,mode),"wrong child accepted");
        altered=paths; altered[0].index=0x80000000U; check(!verify(ec,account,altered,scripts,mode),"hardened index accepted");
        auto changed=scripts; changed.back()[33]^=1; check(!verify(ec,account,paths,changed,mode),"wrong program accepted");
        changed=scripts; changed[0][0]=0; check(!verify(ec,account,paths,changed,mode),"wrong witness version accepted");
        account.chain[0]^=1; bool accepted=verify(ec,account,paths,scripts,mode); account.chain[0]^=1;
        check(!accepted,"wrong account chain code accepted");
    }
}
int main() try {
    Curve ec; auto priv=account_fixture(ec); auto account=as_public(ec,priv);
    std::array<Private,2> branches{private_child(ec,priv,0),private_child(ec,priv,1)};
    std::vector<Path> all; std::vector<Script> outputs; unsigned odd=0;
    for (unsigned j=0;j<1024;++j) {
        Path p{j%2,j==2 ? 0x7fffffffU : (j/2)*65537U}; all.push_back(p);
        outputs.push_back(private_script(ec,branches[p.branch],p.index,j==0,odd));
    }
    check(odd>0 && odd<outputs.size(),"both internal parities required"); controls(ec,account,all,outputs);
    std::cout<<"{\"status\":\"PASS\",\"openssl\":\""<<OpenSSL_version(OPENSSL_VERSION)<<"\",\"odd_internal_keys_of_1024\":"<<odd<<",\"rows\":[";
    bool first=true;
    for (size_t n:{1,16,64,256,1024}) {
        std::vector<Path> paths(all.begin(),all.begin()+n); std::vector<Script> expected(outputs.begin(),outputs.begin()+n);
        std::array<std::vector<uint64_t>,3> samples;
        for (int m=0;m<3;++m) check(verify(ec,account,paths,expected,Profile(m)),"profile warmup disagrees with private derivation");
        for (int rep=0;rep<9;++rep) for (int pos=0;pos<3;++pos) {
            int m=(rep+pos)%3; auto begin=cpu_ns(); bool ok=verify(ec,account,paths,expected,Profile(m)); auto end=cpu_ns();
            check(ok && end>begin,"timed verification failed"); samples[m].push_back(end-begin);
        }
        if (!first) std::cout<<',';
        first=false; std::cout<<"{\"outputs\":"<<n<<",\"scripts_sha256\":\""<<scripts_digest(expected)<<"\",\"thread_cpu_ns\":{";
        for (int m=0;m<3;++m) {
            if (m) std::cout<<',';
            std::cout<<'\"'<<names[m]<<"\":[";
            for (size_t j=0;j<samples[m].size();++j) { if(j) std::cout<<','; std::cout<<samples[m][j]; }
            std::cout<<']';
        }
        std::cout<<"}}";
    }
    std::cout<<"]}\n"; return 0;
} catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
