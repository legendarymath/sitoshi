// Clear-witness Boolean circuit benchmark for SIT-BIP-0501. All seeds are public fixtures.
// Compile with g++ -O2 -std=c++17 sr1_bip86_hardened_path_circuit.cpp -lcrypto.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>
#include <sched.h>
#include <time.h>
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/hmac.h>
#include <openssl/sha.h>

using std::array;
using std::vector;
using Byte = array<int,8>;
using Word = array<int,64>;
using Scalar = array<int,256>;
using Bytes = vector<Byte>;
using Raw = vector<unsigned char>;
constexpr char ORDER[] = "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141";
constexpr array<uint32_t,3> PATH = {0x80000056u,0x80000000u,0x80000000u};
void check(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }
uint64_t cpu_ns() { timespec t{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"clock"); return uint64_t(t.tv_sec)*1000000000+t.tv_nsec; }

struct Gate { int a,b; bool nonlinear; };
struct Circuit {
    int input_bits;
    bool csa;
    vector<Gate> gates;
    vector<unsigned> depth;
    size_t and_count=0;
    Circuit(int inputs,bool mode): input_bits(inputs),csa(mode),depth(inputs+2,0) {}
    int gate(int a,int b,bool nonlinear) {
        int id=int(depth.size());
        unsigned d=std::max(depth[a],depth[b])+unsigned(nonlinear);
        gates.push_back({a,b,nonlinear}); depth.push_back(d); and_count+=nonlinear;
        return id;
    }
    int X(int a,int b) { if (!a || a==b) return a==b?0:b; if (!b) return a; return gate(a,b,false); }
    int A(int a,int b) { if (!a || !b) return 0; if (a==1 || a==b) return b; if (b==1) return a; return gate(a,b,true); }
    int O(int a,int b) { return X(X(a,b),A(a,b)); }
    int select(int s,int a,int b) { return X(a,A(s,X(a,b))); }
    int majority(int a,int b,int c,int ab) { return X(a,A(ab,X(a,c))); }
    template<size_t N> array<int,N> add(const array<int,N>& a,const array<int,N>& b,int* out=nullptr) {
        array<int,N> r{}; int carry=0;
        for(size_t i=0;i<N;i++) { int ab=X(a[i],b[i]); r[i]=X(ab,carry); if(i+1<N || out) carry=majority(a[i],b[i],carry,ab); }
        if(out) *out=carry;
        return r;
    }
    Word sum(std::initializer_list<Word> terms) {
        vector<Word> q(terms);
        if(csa) while(q.size()>2) {
            Word s{},c{};
            for(int i=0;i<64;i++) { int ab=X(q[0][i],q[1][i]); s[i]=X(ab,q[2][i]); if(i<63) c[i+1]=majority(q[0][i],q[1][i],q[2][i],ab); }
            q.erase(q.begin(),q.begin()+3); q.push_back(s); q.push_back(c);
        }
        Word r=q.front(); for(size_t i=1;i<q.size();i++) r=add(r,q[i]); return r;
    }
    Raw replay(const Raw& in) const {
        check(int(in.size()*8)==input_bits,"input length"); Raw v(depth.size()); v[1]=1;
        size_t k=2; for(auto b:in) for(int j=0;j<8;j++) v[k++]=(b>>j)&1;
        for(const auto& g:gates) { v[k++]=g.nonlinear?(v[g.a]&v[g.b]):(v[g.a]^v[g.b]); }
        return v;
    }
};
Byte byte(unsigned b) { Byte w{}; for(int i=0;i<8;i++) w[i]=(b>>i)&1; return w; }
Word word(uint64_t x) { Word w{}; for(int i=0;i<64;i++) w[i]=(x>>i)&1; return w; }
Bytes inputs(int n) { Bytes b(n); int id=2; for(auto& y:b) for(int& x:y) x=id++; return b; }
Raw read_bytes(const Raw& values,const Bytes& wires) { Raw out; for(const auto& b:wires) { unsigned x=0; for(int i=0;i<8;i++) x|=unsigned(values[b[i]])<<i; out.push_back(x); } return out; }
Word sigma(Circuit& c,const Word& x,int a,int b,int d,bool shift=false) {
    Word r{}; for(int i=0;i<64;i++) r[i]=c.X(c.X(x[(i+a)%64],x[(i+b)%64]),shift && i+d>=64?0:x[(i+d)%64]); return r;
}
constexpr uint64_t K[]={
0x428a2f98d728ae22,0x7137449123ef65cd,0xb5c0fbcfec4d3b2f,0xe9b5dba58189dbbc,0x3956c25bf348b538,0x59f111f1b605d019,0x923f82a4af194f9b,0xab1c5ed5da6d8118,
0xd807aa98a3030242,0x12835b0145706fbe,0x243185be4ee4b28c,0x550c7dc3d5ffb4e2,0x72be5d74f27b896f,0x80deb1fe3b1696b1,0x9bdc06a725c71235,0xc19bf174cf692694,
0xe49b69c19ef14ad2,0xefbe4786384f25e3,0x0fc19dc68b8cd5b5,0x240ca1cc77ac9c65,0x2de92c6f592b0275,0x4a7484aa6ea6e483,0x5cb0a9dcbd41fbd4,0x76f988da831153b5,
0x983e5152ee66dfab,0xa831c66d2db43210,0xb00327c898fb213f,0xbf597fc7beef0ee4,0xc6e00bf33da88fc2,0xd5a79147930aa725,0x06ca6351e003826f,0x142929670a0e6e70,
0x27b70a8546d22ffc,0x2e1b21385c26c926,0x4d2c6dfc5ac42aed,0x53380d139d95b3df,0x650a73548baf63de,0x766a0abb3c77b2a8,0x81c2c92e47edaee6,0x92722c851482353b,
0xa2bfe8a14cf10364,0xa81a664bbc423001,0xc24b8b70d0f89791,0xc76c51a30654be30,0xd192e819d6ef5218,0xd69906245565a910,0xf40e35855771202a,0x106aa07032bbd1b8,
0x19a4c116b8d2d0c8,0x1e376c085141ab53,0x2748774cdf8eeb99,0x34b0bcb5e19b48a8,0x391c0cb3c5c95a63,0x4ed8aa4ae3418acb,0x5b9cca4f7763e373,0x682e6ff3d6b2b8a3,
0x748f82ee5defb2fc,0x78a5636f43172f60,0x84c87814a1f0ab72,0x8cc702081a6439ec,0x90befffa23631e28,0xa4506cebde82bde9,0xbef9a3f7b2c67915,0xc67178f2e372532b,
0xca273eceea26619c,0xd186b8c721c0c207,0xeada7dd6cde0eb1e,0xf57d4f7fee6ed178,0x06f067aa72176fba,0x0a637dc5a2c898a6,0x113f9804bef90dae,0x1b710b35131c471b,
0x28db77f523047d84,0x32caab7b40c72493,0x3c9ebe0a15c9bebc,0x431d67c49c100d4c,0x4cc5d4becb3e42b6,0x597f299cfc657e2a,0x5fcb6fab3ad6faec,0x6c44198c4a475817};
using State=array<Word,8>;
State compress(Circuit& c,State h,const Bytes& block) {
    check(block.size()==128,"block length"); array<Word,80> w{};
    for(int j=0;j<16;j++) for(int i=0;i<64;i++) w[j][i]=block[8*j+7-i/8][i%8];
    for(int j=16;j<80;j++) w[j]=c.sum({w[j-16],sigma(c,w[j-15],1,8,7,true),w[j-7],sigma(c,w[j-2],19,61,6,true)});
    State s=h;
    for(int j=0;j<80;j++) {
        Word ch{},maj{}; for(int i=0;i<64;i++) { ch[i]=c.select(s[4][i],s[6][i],s[5][i]); maj[i]=c.majority(s[0][i],s[1][i],s[2][i],c.X(s[0][i],s[1][i])); }
        Word t=c.sum({s[7],sigma(c,s[4],14,18,41),ch,word(K[j]),w[j]});
        Word a=c.sum({t,sigma(c,s[0],28,34,39),maj}),e=c.add(s[3],t);
        s={a,s[0],s[1],s[2],e,s[4],s[5],s[6]};
    }
    for(int j=0;j<8;j++) h[j]=c.add(h[j],s[j]); return h;
}
Bytes padded_hash(Circuit& c,const Bytes& key,const Bytes& msg,unsigned pad) {
    check(key.size()<=128 && msg.size()<=111,"fixture SHA geometry");
    constexpr uint64_t iv[]={0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179};
    State h{}; for(int j=0;j<8;j++) h[j]=word(iv[j]); Bytes first(128,byte(pad));
    for(size_t j=0;j<key.size();j++) for(int i=0;i<8;i++) first[j][i]=c.X(first[j][i],key[j][i]);
    Bytes last=msg; last.push_back(byte(128)); last.resize(128,byte(0)); uint64_t bits=(128+msg.size())*8;
    for(int j=0;j<8;j++) last[127-j]=byte(bits>>(8*j));
    h=compress(c,compress(c,h,first),last); Bytes result(64);
    for(int j=0;j<8;j++) for(int i=0;i<64;i++) result[8*j+7-i/8][i%8]=h[j][i]; return result;
}
Bytes mac(Circuit& c,const Bytes& k,const Bytes& m) { return padded_hash(c,k,padded_hash(c,k,m,0x36),0x5c); }
Scalar scalar(const Bytes& b) { check(b.size()==32,"scalar width"); Scalar s{}; for(int i=0;i<256;i++) s[i]=b[31-i/8][i%8]; return s; }
Bytes encode(const Scalar& s) { Bytes b(32); for(int i=0;i<256;i++) b[31-i/8][i%8]=s[i]; return b; }
Raw order_bytes() { Raw n; for(int j=0;j<64;j+=2) n.push_back(std::stoul(std::string(ORDER+j,2),nullptr,16)); return n; }
Scalar negative_order() { Raw b=order_bytes(); unsigned carry=1; for(int j=31;j>=0;j--) { unsigned x=(255-b[j])+carry; b[j]=x&255; carry=x>>8; } Bytes w; for(auto x:b) w.push_back(byte(x)); return scalar(w); }
int nonzero(Circuit& c,const Scalar& s) { vector<int> q(s.begin(),s.end()); while(q.size()>1) { vector<int> p; for(size_t j=0;j<q.size();j+=2) p.push_back(c.O(q[j],q[j+1])); q.swap(p); } return q[0]; }
int in_range(Circuit& c,const Scalar& s,const Scalar& neg) { int ge; c.add(s,neg,&ge); return c.X(ge,1); }
struct Key { Bytes sk,cc; int valid; };
Key transition(Circuit& c,const Key* parent,const Bytes& digest,const Scalar& neg) {
    Bytes left(digest.begin(),digest.begin()+32),right(digest.begin()+32,digest.end()); Scalar t=scalar(left);
    int ok=in_range(c,t,neg);
    if(parent) { int overflow,ge; Scalar lo=c.add(scalar(parent->sk),t,&overflow); Scalar reduced=c.add(lo,neg,&ge); int wrap=c.O(overflow,ge);
        for(int i=0;i<256;i++) t[i]=c.select(wrap,lo[i],reduced[i]); ok=c.A(ok,parent->valid); }
    return {encode(t),right,c.A(ok,nonzero(c,t))};
}
vector<Key> path(Circuit& c) { Bytes label; for(char a:std::string("Bitcoin seed")) label.push_back(byte(a)); Scalar neg=negative_order();
    vector<Key> keys{transition(c,nullptr,mac(c,label,inputs(64)),neg)};
    for(uint32_t i:PATH) { const Key& p=keys.back(); Bytes msg{byte(0)}; msg.insert(msg.end(),p.sk.begin(),p.sk.end());
        for(int shift:{24,16,8,0}) msg.push_back(byte(i>>shift)); auto d=mac(c,p.cc,msg); keys.push_back(transition(c,&p,d,neg)); } return keys;
}
using BN=std::unique_ptr<BIGNUM,decltype(&BN_free)>;
BN bn(const Raw& r) { BN a(BN_bin2bn(r.data(),int(r.size()),nullptr),BN_free); check(bool(a),"BIGNUM"); return a; }
vector<Raw> oracle(const Raw& seed) {
    auto order=bn(order_bytes()); std::unique_ptr<BN_CTX,decltype(&BN_CTX_free)> ctx(BN_CTX_new(),BN_CTX_free); check(bool(ctx),"BN context");
    std::string label="Bitcoin seed"; Raw k(label.begin(),label.end()),m=seed,sk; vector<Raw> result;
    for(int j=0;j<4;j++) { Raw d(64); unsigned len=0; check(HMAC(EVP_sha512(),k.data(),int(k.size()),m.data(),m.size(),d.data(),&len) && len==64,"HMAC");
        auto t=bn(Raw(d.begin(),d.begin()+32)); check(BN_cmp(t.get(),order.get())<0,"fixture IL");
        if(j) { auto parent=bn(sk); check(BN_mod_add(t.get(),parent.get(),t.get(),order.get(),ctx.get())==1,"BN_mod_add"); }
        check(!BN_is_zero(t.get()),"fixture child zero"); sk.resize(32); check(BN_bn2binpad(t.get(),sk.data(),32)==32,"BN encoding");
        k.assign(d.begin()+32,d.end()); Raw pair=sk; pair.insert(pair.end(),k.begin(),k.end()); result.push_back(pair);
        if(j<3) { m={0}; m.insert(m.end(),sk.begin(),sk.end()); for(int s:{24,16,8,0}) m.push_back((PATH[j]>>s)&255); }
    } return result;
}
void edge_tests() {
    Circuit c(512,false); Bytes w=inputs(64),left(w.begin(),w.begin()+32),right(w.begin()+32,w.end()); Scalar neg=negative_order(); Bytes pad(32,byte(0));
    auto digest=[&](Bytes b){ b.insert(b.end(),pad.begin(),pad.end()); return b; };
    auto master=transition(c,nullptr,digest(left),neg); auto child=transition(c,&master,digest(right),neg);
    Raw zero(32),one(32),two(32),n=order_bytes(),nm=n,ff(32,255); one.back()=1; two.back()=2; --nm.back();
    auto run=[&](Raw p,Raw t,bool master_ok,bool child_ok,Raw expected) { p.insert(p.end(),t.begin(),t.end()); auto v=c.replay(p);
        check(bool(v[master.valid])==master_ok && bool(v[child.valid])==child_ok,"BIP32 validity boundary"); if(child_ok) check(read_bytes(v,child.sk)==expected,"modular sum boundary"); };
    run(zero,one,false,false,{}); run(n,one,false,false,{}); run(one,n,true,false,{}); run(one,ff,true,false,{}); run(nm,one,true,false,{}); run(one,zero,true,true,one); run(nm,two,true,true,one);
    Raw nminus2=nm; --nminus2.back(); run(nm,nm,true,true,nminus2);
}
int main() { try {
    cpu_set_t allowed,one; CPU_ZERO(&allowed); check(sched_getaffinity(0,sizeof allowed,&allowed)==0,"affinity read"); int cpu=0; while(cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&allowed)) ++cpu; check(cpu<CPU_SETSIZE,"empty cpuset");
    CPU_ZERO(&one); CPU_SET(cpu,&one); check(sched_setaffinity(0,sizeof one,&one)==0,"affinity set"); edge_tests();
    Circuit ripple(512,false),carry_save(512,true); array<Circuit*,2> cs={&ripple,&carry_save}; array<vector<Key>,2> keys={path(ripple),path(carry_save)};
    array<vector<uint64_t>,2> samples;
    for(int fixture=-1;fixture<8;fixture++) { std::string label="Sitoshi SR1 hardened path v1/"+std::to_string(fixture); Raw seed(64); check(SHA512(reinterpret_cast<const unsigned char*>(label.data()),label.size(),seed.data())!=nullptr,"fixture hash"); auto expected=oracle(seed);
        for(int turn=0;turn<2;turn++) { int mode=(turn+(fixture>=0?fixture%2:0))%2; auto start=cpu_ns(); auto v=cs[mode]->replay(seed); auto elapsed=cpu_ns()-start;
            for(int j=0;j<4;j++) { auto& k=keys[mode][j]; Raw pair=read_bytes(v,k.sk),cc=read_bytes(v,k.cc); pair.insert(pair.end(),cc.begin(),cc.end()); check(v[k.valid] && pair==expected[j],"OpenSSL level mismatch"); }
            if(fixture>=0) samples[mode].push_back(elapsed);
        }
    }
    std::cout<<"{\"schema\":1,\"status\":\"PASS\",\"proposal\":\"sit-bip-0501-scalar-public-seed-recovery\",\"path\":\"m/86'/0'/0'\",\"cpu\":"<<cpu<<",\"openssl\":\""<<OpenSSL_version(OPENSSL_VERSION)<<"\",\"paired_seeds\":8,\"levels_checked_per_seed\":4,\"scalar_boundary_cases\":8,\"profiles\":[";
    for(int m=0;m<2;m++) { const auto& c=*cs[m]; const auto& k=keys[m].back(); unsigned d=c.depth[k.valid]; for(const Bytes* b:{&k.sk,&k.cc}) for(const Byte& x:*b) for(int id:x) d=std::max(d,c.depth[id]);
        if(m) std::cout<<','; std::cout<<"{\"sha512_multiadd\":\""<<(m?"carry_save":"ripple")<<"\",\"emitted_and_gates\":"<<c.and_count<<",\"emitted_xor_gates\":"<<c.gates.size()-c.and_count<<",\"output_and_depth\":"<<d<<",\"replay_thread_ns\":[";
        for(size_t j=0;j<samples[m].size();j++){ if(j) std::cout<<','; std::cout<<samples[m][j]; } std::cout<<"]}";
    }
    std::cout<<"],\"scope\":\"Fixed-index clear-witness Boolean DAG. Counts include all emitted gates after local constant simplification. Depth is the maximum AND count on a dependency path to the final scalar, chain code or validity bit, with XOR at zero depth. Replay includes value-buffer allocation and initialization. Proof generation, account point multiplication and payment binding are outside the measured circuit.\"}\n";
    return 0;
} catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; } }
