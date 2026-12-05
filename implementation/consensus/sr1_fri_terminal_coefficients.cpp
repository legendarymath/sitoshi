// Compare three transports for the last two radix-four FRI layers.
// The caller supplies commitments, challenges, terminal coefficients and outputs
// of the preceding authenticated fold. All are common to the three transports.
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <openssl/sha.h>

using U = uint32_t;
using Bytes = std::vector<unsigned char>;
using E = std::array<U,10>;
using Hash = std::array<unsigned char,32>;
using Poly = std::vector<E>;
using Known = std::map<size_t,E>;
constexpr U P = 2013265921;
void require(bool ok, const char* reason) { if (!ok) throw std::runtime_error(reason); }
U prod(U a,U b) { return uint64_t(a)*b%P; }
U power(U a,uint64_t n) { U v=1; for (;n;n>>=1,a=prod(a,a)) if(n&1) v=prod(v,a); return v; }
E one() { E e{}; e[0]=1; return e; }
E add(E a,const E& b) { for(size_t i=0;i<10;++i) { U s=a[i]+b[i]; a[i]=s>=P?s-P:s; } return a; }
E sub(E a,const E& b) { for(size_t i=0;i<10;++i) a[i]=a[i]>=b[i]?a[i]-b[i]:a[i]+P-b[i]; return a; }
E scale(E a,U s) { for(auto& x:a) x=prod(x,s); return a; }
E mul(const E& a,const E& b) {
    using Wide=unsigned __int128;
    std::array<Wide,19> c{};
    for(size_t i=0;i<10;++i) for(size_t j=0;j<10;++j) c[i+j]+=Wide(a[i])*b[j];
    for(int i=18;i>=10;--i) c[i-10]+=11*c[i];
    E out{}; for(size_t i=0;i<10;++i) out[i]=U(c[i]%P); return out;
}
U omega(size_t n) { return power(31,(P-1)/n); }
E evaluate(const Poly& p,U x) { E v{}; for(auto i=p.rbegin();i!=p.rend();++i) v=add(scale(v,x),*i); return v; }
Poly domain_values(Poly a,size_t n) {
    require(a.size()<=n && n && !(n&(n-1)),"FFT shape"); a.resize(n);
    for(size_t i=1,j=0;i<n;++i) { size_t bit=n/2; for(;j&bit;bit>>=1) j^=bit; j^=bit; if(i<j) std::swap(a[i],a[j]); }
    for(size_t len=2;len<=n;len*=2) {
        U step=omega(len);
        for(size_t base=0;base<n;base+=len) { U w=1;
            for(size_t j=0;j<len/2;++j,w=prod(w,step)) {
                E u=a[base+j],v=scale(a[base+j+len/2],w);
                a[base+j]=add(u,v); a[base+j+len/2]=sub(u,v);
            }
        }
    } return a;
}
Poly fold_coeff(const Poly& a,const E& beta) {
    require(a.size()%4==0,"coefficient shape"); Poly next(a.size()/4);
    for(size_t k=0;k<next.size();++k) { E v=a[4*k+3]; for(int r=2;r>=0;--r) v=add(mul(v,beta),a[4*k+r]); next[k]=v; } return next;
}
using Quartet=std::array<E,4>;
E fold_values(const Quartet& a,size_t k,size_t n,const E& beta) {
    U xi=power(omega(n),(n-k)%n), ii=power(omega(4),3);
    E step=scale(beta,xi), v{};
    for(int r=3;r>=0;--r) { E part{}; U w=1, jump=power(ii,r);
        for(int j=0;j<4;++j,w=prod(w,jump)) part=add(part,scale(a[j],w));
        v=add(mul(v,step),part);
    } return scale(v,power(4,P-2));
}
void word(Bytes& b,U v) { for(int i=0;i<4;++i) b.push_back(static_cast<unsigned char>(v>>(8*i))); }
void put(Bytes& b,const E& v) { for(auto c:v) word(b,c); }
void put(Bytes& b,const Hash& h) { b.insert(b.end(),h.begin(),h.end()); }
Hash digest(const Bytes& b) { Hash h{}; SHA256(b.data(),b.size(),h.data()); return h; }
U little(const unsigned char* b) { return U(b[0])|(U(b[1])<<8)|(U(b[2])<<16)|(U(b[3])<<24); }
struct Reader {
    const Bytes& b; size_t pos=1;
    const unsigned char* take(size_t n) { require(pos<=b.size() && n<=b.size()-pos,"short wire"); auto p=b.data()+pos; pos+=n; return p; }
    E elem() { E a{}; for(auto& x:a) { x=little(take(4)); require(x<P,"noncanonical field word"); } return a; }
    Hash hash() { Hash h{}; auto p=take(32); std::copy_n(p,32,h.begin()); return h; }
};
Hash leaf(const Quartet& q) { Bytes b{0}; b.reserve(161); for(auto& v:q) put(b,v); return digest(b); }
Hash parent(const Hash& l,const Hash& r) { Bytes b{1}; b.reserve(65); put(b,l); put(b,r); return digest(b); }
Quartet orbit(const Poly& v,size_t k) { Quartet q; for(size_t j=0;j<4;++j) q[j]=v[k+j*v.size()/4]; return q; }
using Tree=std::vector<Hash>;
Tree tree(const Poly& v) { size_t m=v.size()/4; Tree t(2*m); for(size_t i=0;i<m;++i) t[m+i]=leaf(orbit(v,i)); for(size_t i=m-1;i>0;--i) t[i]=parent(t[2*i],t[2*i+1]); return t; }
std::set<size_t> groups(const Known& known,size_t n) { std::set<size_t> s; for(auto& entry:known) { require(entry.first<n,"input index"); s.insert(entry.first%(n/4)); } return s; }
struct Layer { Poly coeff,values; Tree nodes; E beta; };
struct Public { size_t n,d; std::array<Hash,2> roots; std::array<E,2> betas; Poly tail; Known incoming; };
struct Fixture { Public pub; std::array<Layer,2> layers; size_t draws; };
// Fixture-only transcript. Independent from the production transcript and prior wire.
E challenge(const Bytes& prefix) {
    E out{}; size_t i=0; U counter=0;
    while(true) { Bytes b=prefix; word(b,counter++); Hash h=digest(b);
        for(size_t j=0;j<32 && i<10;j+=4) { U x=little(h.data()+j); if(uint64_t(x)<2*uint64_t(P)) out[i++]=x%P; }
        if(i==10) { if(out[1]||out[3]||out[7]||out[9]||(out[5]&&(out[2]||out[4]||out[6]||out[8]))) return out; i=0; }
    }
}
Fixture fixture(size_t blowup,U seed) {
    Fixture f{}; auto& p=f.pub; p.n=32768*blowup/256; p.d=(blowup==8?49152:45056)/256; f.draws=blowup==8?171:121;
    std::mt19937 gen(seed); Poly a(p.d); for(auto& e:a) for(auto& c:e) c=gen()%P;
    Bytes transcript{'S','R','1','S'}; word(transcript,U(blowup)); word(transcript,seed);
    for(size_t i=0;i<2;++i) {
        size_t n=p.n>>(2*i); auto& l=f.layers[i]; l.coeff=a; l.values=domain_values(a,n); l.nodes=tree(l.values);
        p.roots[i]=l.nodes[1]; put(transcript,p.roots[i]); p.betas[i]=l.beta=challenge(transcript); put(transcript,l.beta);
        for(size_t k:{size_t(0),size_t(7),n-1}) require(l.values[k]==evaluate(a,power(omega(n),k)),"FFT versus Horner");
        a=fold_coeff(a,l.beta);
        for(size_t k=0;k<n/4;++k) require(fold_values(orbit(l.values,k),k,n,l.beta)==evaluate(a,power(omega(n/4),k)),"independent radix-four fold");
    }
    p.tail=a; for(auto& e:a) put(transcript,e);
    for(size_t j=0;j<f.draws;++j) { Bytes b=transcript; word(b,U(j)); auto h=digest(b); size_t k=little(h.data())%p.n; p.incoming[k]=f.layers[0].values[k]; }
    return f;
}
// Heap order fixes multiproof sibling order. A node is serialized once when its
// sibling is absent from the active frontier. Known orbit values are omitted.
Known encode_open(Bytes& b,const Layer& layer,const Known& known) {
    size_t n=layer.values.size(), m=n/4; Known next; std::set<size_t> active;
    for(auto k:groups(known,n)) { auto q=orbit(layer.values,k);
        for(size_t j=0;j<4;++j) if(!known.count(k+j*m)) put(b,q[j]);
        next[k]=fold_values(q,k,n,layer.beta); active.insert(m+k);
    }
    while(*active.begin()>1) { std::set<size_t> up;
        for(auto i:active) { if(!active.count(i^1)) put(b,layer.nodes[i^1]); up.insert(i/2); } active.swap(up);
    } return next;
}
Known decode_open(Reader& r,size_t n,const E& beta,const Hash& expected,const Known& known) {
    size_t m=n/4; Known next; std::map<size_t,Hash> active;
    for(auto k:groups(known,n)) { Quartet q;
        for(size_t j=0;j<4;++j) { auto it=known.find(k+j*m); q[j]=it==known.end()?r.elem():it->second; }
        active[m+k]=leaf(q); next[k]=fold_values(q,k,n,beta);
    }
    while(active.begin()->first>1) { std::map<size_t,Hash> up;
        for(auto& ent:active) { size_t i=ent.first; if(up.count(i/2)) continue;
            auto it=active.find(i^1); Hash other=it==active.end()?r.hash():it->second;
            up[i/2]=(i&1)?parent(other,ent.second):parent(ent.second,other);
        } active.swap(up);
    } require(active.at(1)==expected,"opening root"); return next;
}
// mode 0 opens both layers, mode 1 replaces the final opening, and mode 2
// replaces both openings with one coefficient vector at the earlier boundary.
Bytes encode(const Fixture& f,int mode) {
    Bytes b{static_cast<unsigned char>(mode)}; Known known=f.pub.incoming;
    for(int i=0;i<2;++i) { if(i==2-mode) { for(auto& e:f.layers[i].coeff) put(b,e); break; } known=encode_open(b,f.layers[i],known); }
    return b;
}
void verify(const Bytes& b,const Public& p) {
    require(!b.empty() && b[0]<=2 && !p.incoming.empty(),"header"); Reader r{b}; Known known=p.incoming;
    for(int i=0;i<2;++i) { size_t n=p.n>>(2*i);
        if(i!=2-b[0]) { known=decode_open(r,n,p.betas[i],p.roots[i],known); continue; }
        Poly coeff(p.d>>(2*i)); for(auto& e:coeff) e=r.elem();
        for(int j=i;j<2;++j,n/=4) { Poly vals=domain_values(coeff,n); require(tree(vals)[1]==p.roots[j],"rebuilt root");
            if(j==i) for(auto& input:known) require(vals.at(input.first)==input.second,"incoming fold");
            coeff=fold_coeff(coeff,p.betas[j]);
        }
        require(coeff==p.tail,"coefficient remainder"); require(r.pos==b.size(),"extra coefficient bytes"); return;
    }
    for(auto& input:known) require(evaluate(p.tail,power(omega(p.n/16),input.first))==input.second,"opened remainder");
    require(r.pos==b.size(),"extra opening bytes");
}
void reject(const Bytes& b,const Public& p) { try { verify(b,p); } catch(const std::runtime_error&) { return; } throw std::logic_error("accepted negative control"); }
uint64_t now() { timespec t{}; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock"); return uint64_t(t.tv_sec)*1000000000+t.tv_nsec; }
void run(size_t blowup,U seed) {
    Fixture f=fixture(blowup,seed); std::array<Bytes,3> wires; std::array<std::vector<uint64_t>,3> times;
    for(int m=0;m<3;++m) {
        auto& b=wires[m]; b=encode(f,m); verify(b,f.pub);
        auto bad=b; bad.pop_back(); reject(bad,f.pub); bad=b; bad.push_back(0); reject(bad,f.pub);
        bad=b; bad[1]^=1; reject(bad,f.pub); bad=b; bad[0]=3; reject(bad,f.pub);
        auto p=f.pub; p.incoming.begin()->second=add(p.incoming.begin()->second,one()); reject(b,p);
        for(int j=0;j<2;++j) { p=f.pub; p.roots[j][0]^=1; reject(b,p); }
        p=f.pub; p.tail[0]=add(p.tail[0],one()); reject(b,p);
    }
    auto bad=wires[2]; std::fill(bad.begin()+1,bad.begin()+5,255); reject(bad,f.pub);
    require(wires[2].size()==1+40*f.pub.d,"coefficient framing");
    for(int r=0;r<9;++r) for(int j=0;j<3;++j) { int m=(r+j)%3; auto t=now(); verify(wires[m],f.pub); times[m].push_back(now()-t); }
    const char* names[]={"open_both","rebuild_last","rebuild_both"};
    std::cout<<"{\"blowup\":"<<blowup<<",\"fixture_seed\":"<<seed<<",\"queries\":"<<f.draws<<",\"distinct_incoming\":"<<f.pub.incoming.size()<<",\"suffix_domain\":"<<f.pub.n<<",\"suffix_dimension\":"<<f.pub.d<<",\"modes\":{";
    for(int m=0;m<3;++m) { if(m) std::cout<<','; auto sorted=times[m]; std::sort(sorted.begin(),sorted.end());
        std::cout<<'\"'<<names[m]<<"\":{\"wire_bytes\":"<<wires[m].size()<<",\"bytes_saved_vs_open\":"<<int64_t(wires[0].size())-int64_t(wires[m].size())<<",\"median_verify_thread_ns\":"<<sorted[4]<<",\"verify_thread_ns\":[";
        for(size_t i=0;i<times[m].size();++i) { if(i) std::cout<<','; std::cout<<times[m][i]; } std::cout<<"]}";
    } std::cout<<"}}";
}
int main() {
    try { std::cout<<"{\"schema\":1,\"status\":\"PASS\",\"proposal\":\"sit-bip-0501-scalar-public-seed-recovery\",\"fixtures\":["; bool first=true;
        for(size_t b:{8,16}) for(U seed:{1401,1402,1403,1404}) { if(!first) std::cout<<','; first=false; run(b,seed); }
        std::cout<<"]}\n"; return 0;
    } catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
