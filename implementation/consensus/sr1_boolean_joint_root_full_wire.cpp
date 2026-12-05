// SR-1 Boolean wire experiment. Build with g++ -O3 -std=c++17 and link -lcrypto.
// Public reproducible fixtures. No wallet secrets, seed relation or privacy claim.
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using F = uint32_t;
using Bytes = std::vector<uint8_t>;
using Hash = std::array<uint8_t,32>;
using E = std::array<F,10>;
constexpr F P=2013265921, generator=31;
constexpr unsigned rows=32768, masks=8192, domain=524288, degree_bound=49152;
constexpr unsigned folds=7, draws=121, terminal_count=3;
static_assert((degree_bound+16383)/16384==terminal_count, "terminal dimension");
void check(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
F plusf(F a,F b) { F c=a+b; return c>=P ? c-P : c; }
F minusf(F a,F b) { return a>=b ? a-b : a+P-b; }
F mulf(F a,F b) { return uint64_t(a)*b%P; }
F power(F x,uint64_t n) { F y=1; while(n) { if(n&1) y=mulf(y,x); x=mulf(x,x); n>>=1; } return y; }
F inv(F x) { check(x!=0,"zero inverse"); return power(x,P-2); }
F omega(unsigned n) { return power(generator,(P-1)/n); }
E add(E a,const E& b) { for(unsigned k=0;k<10;k++) a[k]=plusf(a[k],b[k]); return a; }
E sub(E a,const E& b) { for(unsigned k=0;k<10;k++) a[k]=minusf(a[k],b[k]); return a; }
E scale(E a,F s) { for(auto& v:a) v=mulf(v,s); return a; }
E product(const E& a,const E& b) {
    std::array<__uint128_t,19> c{};
    for(unsigned i=0;i<10;i++) for(unsigned j=0;j<10;j++) c[i+j]+=(uint64_t)a[i]*b[j];
    E out{};
    for(unsigned i=0;i<10;i++) out[i]=(c[i]+(i<9 ? 11*c[i+10] : 0))%P;
    return out;
}
void fft(std::vector<F>& a,bool inverse) {
    const unsigned n=a.size();
    for(unsigned i=1,j=0;i<n;i++) {
        unsigned bit=n>>1;
        while(j&bit) { j^=bit; bit>>=1; } j^=bit;
        if(i<j) std::swap(a[i],a[j]);
    }
    for(unsigned len=2;len<=n;len*=2) {
        F step=omega(len); if(inverse) step=inv(step);
        for(unsigned i=0;i<n;i+=len) {
            F w=1;
            for(unsigned j=0;j<len/2;j++) {
                F u=a[i+j],v=mulf(w,a[i+j+len/2]);
                a[i+j]=plusf(u,v); a[i+j+len/2]=minusf(u,v); w=mulf(w,step);
            }
        }
    }
    if(inverse) { F s=inv(n); for(auto& x:a) x=mulf(x,s); }
}
void coset_eval(std::vector<F>& coeff) {
    F x=1; for(auto& c:coeff) { c=mulf(c,x); x=mulf(x,generator); }
    coeff.resize(domain); fft(coeff,false);
}
struct Fixture {
    std::vector<F> trace;
    std::vector<E> mask;
    explicit Fixture(unsigned seed):trace(rows),mask(domain) {
        std::mt19937 rng(seed);
        for(auto& t:trace) t=rng()&1;
        fft(trace,true); trace.resize(rows+masks);
        for(unsigned j=0;j<masks;j++) {
            F r=rng()%P; trace[j]=minusf(trace[j],r); trace[j+rows]=r;
        }
        coset_eval(trace);
        for(unsigned j=0;j<10;j++) {
            std::vector<F> col(degree_bound); for(auto& c:col) c=rng()%P;
            coset_eval(col); for(unsigned i=0;i<domain;i++) mask[i][j]=col[i];
        }
    }
};
void put32(Bytes& b,uint32_t x) { for(int i=0;i<4;i++) b.push_back(uint8_t(x>>(8*i))); }
void put64(Bytes& b,uint64_t x) { for(int i=0;i<8;i++) b.push_back(uint8_t(x>>(8*i))); }
void putE(Bytes& b,const E& x) { for(F a:x) put32(b,a); }
void putHash(Bytes& b,const Hash& h) { b.insert(b.end(),h.begin(),h.end()); }
Hash digest(const uint8_t* ptr,size_t n) { Hash h{}; SHA256(ptr,n,h.data()); return h; }
Hash digest(const Bytes& b) { return digest(b.data(),b.size()); }
Hash leaf(unsigned kind,const Bytes& value) {
    Bytes b{0,uint8_t(kind)}; b.insert(b.end(),value.begin(),value.end()); return digest(b);
}
Hash parent(const Hash& a,const Hash& b) {
    std::array<uint8_t,65> buf{}; buf[0]=1;
    std::copy(a.begin(),a.end(),buf.begin()+1); std::copy(b.begin(),b.end(),buf.begin()+33);
    return digest(buf.data(),buf.size());
}
struct Reader {
    const Bytes& wire; size_t pos=0;
    Bytes take(size_t n) {
        check(n<=wire.size()-pos,"truncated");
        Bytes b(wire.begin()+pos,wire.begin()+pos+n); pos+=n; return b;
    }
    Hash hash() { Hash h{}; auto b=take(32); std::copy(b.begin(),b.end(),h.begin()); return h; }
    F field() {
        check(4<=wire.size()-pos,"truncated field"); F v=0;
        for(int i=0;i<4;i++) v|=F(wire[pos++])<<(8*i);
        check(v<P,"noncanonical field"); return v;
    }
    E ext() { E a{}; for(auto& v:a) v=field(); return a; }
};
// Every stage consumes only its public prefix. Root counts and field widths are fixed by the header.
struct Stream {
    Bytes prefix; uint32_t counter=0; Hash block{}; unsigned pos=32;
    Stream(const Bytes& public_prefix,uint8_t tag) { putHash(prefix,digest(public_prefix)); prefix.push_back(tag); }
    uint32_t word() {
        if(pos==32) { Bytes b=prefix; put32(b,counter++); block=digest(b); pos=0; }
        uint32_t w=0; for(int i=0;i<4;i++) w|=uint32_t(block[pos++])<<(8*i); return w;
    }
    E challenge() {
        E e{}; for(auto& v:e) { uint32_t w; do { w=word(); } while(w>=2u*P); v=w%P; } return e;
    }
};
Bytes header(bool joint) { return Bytes{'S','R','B','1',uint8_t(joint)}; }
bool work_ok(const Hash& seed,const Bytes& nonce) {
    std::array<uint8_t,41> buf{}; buf[0]=0x70; std::copy(seed.begin(),seed.end(),buf.begin()+1);
    std::copy(nonce.begin(),nonce.end(),buf.begin()+33); auto h=digest(buf.data(),buf.size());
    return h[0]==0 && h[1]==0 && (h[2]&0xf0)==0;
}
using Indices=std::vector<unsigned>;
Indices queries(const Bytes& prefix) {
    Stream s(prefix,0x71); Indices ids(draws); for(auto& id:ids) id=s.word()%(domain/4); return ids;
}
Indices groups(const Indices& q,unsigned count) {
    Indices g=q; for(auto& id:g) id%=count;
    std::sort(g.begin(),g.end()); g.erase(std::unique(g.begin(),g.end()),g.end()); return g;
}
// Pack the four values at x, i*x, -x, -i*x in that order. Kinds 1/2/3 are T/M/(T,M).
Bytes initial_leaf(const Fixture& f,unsigned kind,unsigned group) {
    Bytes b;
    for(unsigned k=0;k<4;k++) {
        unsigned i=group+k*(domain/4);
        if(kind!=2) put32(b,f.trace[i]);
        if(kind!=1) putE(b,f.mask[i]);
    } return b;
}
Bytes layer_leaf(const std::vector<E>& v,unsigned group) {
    Bytes b; for(unsigned k=0;k<4;k++) putE(b,v[group+k*(v.size()/4)]); return b;
}
struct Sizes { size_t values=0,auth=0; };
struct Tree {
    unsigned count; std::vector<Hash> nodes;
    template<class Encode> Tree(unsigned n,unsigned kind,Encode encode):count(n),nodes(n*2) {
        for(unsigned i=0;i<n;i++) nodes[n+i]=leaf(kind,encode(i));
        for(unsigned i=n-1;i>0;i--) nodes[i]=parent(nodes[i*2],nodes[i*2+1]);
    }
    template<class Encode> void open(Bytes& wire,const Indices& ids,Encode encode,Sizes& sizes) const {
        Indices level;
        for(auto id:ids) {
            auto b=encode(id); wire.insert(wire.end(),b.begin(),b.end()); sizes.values+=b.size(); level.push_back(count+id);
        }
        while(level.front()>1) {
            Indices next;
            for(size_t j=0;j<level.size();j++) {
                unsigned i=level[j];
                if(!(i&1) && j+1<level.size() && level[j+1]==i+1) ++j;
                else { putHash(wire,nodes[i^1]); sizes.auth+=32; }
                next.push_back(i/2);
            } level.swap(next);
        }
    }
};
using Opened=std::map<unsigned,Bytes>;
Opened authenticate(Reader& r,unsigned count,unsigned kind,unsigned width,const Indices& ids,const Hash& root) {
    Opened values; std::map<unsigned,Hash> level;
    for(unsigned id:ids) { auto b=r.take(width); level[count+id]=leaf(kind,b); values.emplace(id,std::move(b)); }
    while(level.begin()->first>1) {
        std::map<unsigned,Hash> next;
        for(const auto& entry:level) {
            unsigned i=entry.first; if(next.count(i/2)) continue;
            auto it=level.find(i^1); Hash sibling=it==level.end() ? r.hash() : it->second;
            next[i/2]=(i&1) ? parent(sibling,entry.second) : parent(entry.second,sibling);
        } level.swap(next);
    }
    check(level.at(1)==root,"Merkle root"); return values;
}
F quotient(F t,F inverse_z) { return mulf(mulf(t,minusf(t,1)),inverse_z); }
E compose(F t,const E& m,F inverse_z,const E& a,const E& b) {
    return add(m,add(scale(a,t),scale(b,quotient(t,inverse_z))));
}
using Orbit=std::array<E,4>;
E fold_at(const Orbit& v,const E& challenge,F inverse_x) {
    static const F inv_i=inv(omega(4)), quarter=inv(4);
    E even=add(v[0],v[2]),odd=add(v[1],v[3]);
    E d=sub(v[0],v[2]),e=scale(sub(v[1],v[3]),inv_i);
    E u=scale(challenge,inverse_x);
    E acc=sub(d,e);
    acc=add(product(acc,u),sub(even,odd));
    acc=add(product(acc,u),add(d,e));
    return scale(add(product(acc,u),add(even,odd)),quarter);
}
std::vector<E> fold_layer(const std::vector<E>& v,F shift,const E& challenge) {
    unsigned n=v.size(); std::vector<E> next(n/4); F ix=inv(shift),step=inv(omega(n));
    for(unsigned i=0;i<next.size();i++) {
        Orbit values; for(unsigned k=0;k<4;k++) values[k]=v[i+k*(n/4)];
        next[i]=fold_at(values,challenge,ix); ix=mulf(ix,step);
    } return next;
}
using Terminal=std::array<E,terminal_count>;
Terminal terminal(const std::vector<E>& v,F shift) {
    check(v.size()==32,"terminal domain"); Terminal tail{};
    for(unsigned k=0;k<10;k++) {
        std::vector<F> c(v.size()); for(unsigned i=0;i<v.size();i++) c[i]=v[i][k]; fft(c,true);
        F s=1,step=inv(shift);
        for(unsigned i=0;i<c.size();i++) {
            if(i<tail.size()) tail[i][k]=mulf(c[i],s); else check(c[i]==0,"terminal degree");
            s=mulf(s,step);
        }
    } return tail;
}
struct Proof { Bytes wire; Indices q; Sizes initial,later; size_t prefix=0; };
Proof prove(const Fixture& f,bool joint) {
    Proof result; Bytes& wire=result.wire; wire=header(joint);
    std::vector<unsigned> kinds=joint ? std::vector<unsigned>{3} : std::vector<unsigned>{1,2};
    std::vector<Tree> first;
    for(unsigned kind:kinds) {
        first.emplace_back(domain/4,kind,[&](unsigned g){return initial_leaf(f,kind,g);}); putHash(wire,first.back().nodes[1]);
    }
    Stream batch(wire,0x40); E a=batch.challenge(),b=batch.challenge();
    std::array<F,domain/rows> iz{};
    for(unsigned i=0;i<iz.size();i++) iz[i]=inv(minusf(power(mulf(generator,power(omega(domain),i)),rows),1));
    std::vector<E> v(domain); for(unsigned i=0;i<domain;i++) v[i]=compose(f.trace[i],f.mask[i],iz[i%iz.size()],a,b);
    std::vector<std::vector<E>> layers; std::vector<Tree> trees; F shift=generator;
    for(unsigned l=0;l<folds;l++) {
        Stream s(wire,uint8_t(0x50+l)); auto next=fold_layer(v,shift,s.challenge());
        if(l>0) layers.push_back(std::move(v));
        v=std::move(next); shift=power(shift,4);
        if(l+1<folds) {
            trees.emplace_back(v.size()/4,4+l,[&](unsigned g){return layer_leaf(v,g);}); putHash(wire,trees.back().nodes[1]);
        }
    }
    for(const auto& c:terminal(v,shift)) putE(wire,c);
    Hash seed=digest(wire); Bytes nonce;
    for(uint64_t n=0;;n++) { nonce.clear(); put64(nonce,n); if(work_ok(seed,nonce)) break; }
    wire.insert(wire.end(),nonce.begin(),nonce.end()); result.prefix=wire.size(); result.q=queries(wire);
    auto ids=groups(result.q,domain/4);
    for(unsigned j=0;j<kinds.size();j++) first[j].open(wire,ids,[&](unsigned g){return initial_leaf(f,kinds[j],g);},result.initial);
    for(unsigned l=0;l<layers.size();l++) trees[l].open(wire,groups(result.q,trees[l].count),[&](unsigned g){return layer_leaf(layers[l],g);},result.later);
    check(result.prefix+result.initial.values+result.initial.auth+result.later.values+result.later.auth==wire.size(),"section accounting");
    return result;
}
void verify(const Bytes& wire,bool joint) {
    Reader r{wire}; check(r.take(5)==header(joint),"layout");
    auto prefix=[&](){return Bytes(wire.begin(),wire.begin()+r.pos);};
    Hash root=r.hash(),mask_root{}; if(!joint) mask_root=r.hash();
    Stream batch(prefix(),0x40); E a=batch.challenge(),b=batch.challenge();
    std::array<E,folds> challenges; std::array<Hash,folds-1> roots;
    for(unsigned l=0;l<folds;l++) {
        Stream s(prefix(),uint8_t(0x50+l)); challenges[l]=s.challenge();
        if(l+1<folds) roots[l]=r.hash();
    }
    Terminal tail; for(auto& c:tail) c=r.ext(); Hash seed=digest(prefix()); check(work_ok(seed,r.take(8)),"nonce");
    Indices q=queries(prefix()),ids=groups(q,domain/4);
    auto t=authenticate(r,domain/4,joint?3:1,joint?176:16,ids,root); Opened m;
    if(!joint) m=authenticate(r,domain/4,2,160,ids,mask_root);
    // carried maps a position in the next domain to the value derived from its children.
    std::map<unsigned,E> carried;
    F w=omega(domain);
    for(unsigned g:ids) {
        Reader tr{t.at(g)},mr{joint?t.at(g):m.at(g)}; Orbit orbit;
        F x=mulf(generator,power(w,g)); F iz=inv(minusf(power(x,rows),1));
        for(auto& e:orbit) { F value=tr.field(); E mask=joint?tr.ext():mr.ext(); e=compose(value,mask,iz,a,b); }
        carried[g]=fold_at(orbit,challenges[0],inv(x));
    }
    unsigned n=domain/4; F shift=power(generator,4);
    for(unsigned l=1;l<folds;l++) {
        ids=groups(q,n/4); auto opened=authenticate(r,n/4,3+l,160,ids,roots[l-1]);
        std::map<unsigned,E> next; unsigned compared=0;
        for(unsigned g:ids) {
            Reader leaf_reader{opened.at(g)}; Orbit orbit;
            for(unsigned k=0;k<4;k++) {
                orbit[k]=leaf_reader.ext(); auto found=carried.find(g+k*(n/4));
                if(found!=carried.end()) { check(orbit[k]==found->second,"fold link"); ++compared; }
            }
            F x=mulf(shift,power(omega(n),g)); next[g]=fold_at(orbit,challenges[l],inv(x));
        }
        check(compared==carried.size(),"unconsumed fold"); carried.swap(next); n/=4; shift=power(shift,4);
    }
    for(const auto& item:carried) {
        F x=mulf(shift,power(omega(n),item.first)); E val{};
        for(auto it=tail.rbegin();it!=tail.rend();++it) val=add(scale(val,x),*it);
        check(val==item.second,"terminal evaluation");
    }
    check(r.pos==wire.size(),"trailing bytes");
}
uint64_t cpu_ns() {
    timespec ts{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"thread clock");
    return uint64_t(ts.tv_sec)*1000000000+ts.tv_nsec;
}
void must_reject(const Bytes& w,bool layout) {
    try { verify(w,layout); } catch(const std::runtime_error&) { return; }
    throw std::runtime_error("accepted altered proof");
}
void controls(const Proof& p,bool joint) {
    verify(p.wire,joint); must_reject(p.wire,!joint);
    for(size_t offset:std::array<size_t,4>{5,p.prefix-1,p.prefix,p.wire.size()-1}) {
        auto changed=p.wire; changed[offset]^=1; must_reject(changed,joint);
    }
    auto changed=p.wire; changed.pop_back(); must_reject(changed,joint);
    changed=p.wire; changed.push_back(0); must_reject(changed,joint);
}
void arithmetic_control() {
    // The implementation of the direct evaluation below is independent of the radix-4 formula.
    E r{}; r[9]=21; r[2]=9; std::array<E,4> c{}; Orbit values{}; F x=17;
    for(unsigned j=0;j<4;j++) c[j][(3*j+1)%10]=j+19;
    for(unsigned k=0;k<4;k++) {
        F point=mulf(x,power(omega(4),k)); for(int j=3;j>=0;j--) values[k]=add(scale(values[k],point),c[j]);
    }
    E expected{}; for(int j=3;j>=0;j--) expected=add(product(expected,r),c[j]);
    check(fold_at(values,r,inv(x))==expected,"direct orbit interpolation");
    E hi{},lo{}; hi[9]=1; lo[1]=1; E eleven{}; eleven[0]=11; check(product(hi,lo)==eleven,"extension reduction");
    std::vector<E> over(32); for(unsigned i=0;i<32;i++) over[i][0]=power(mulf(x,power(omega(32),i)),3);
    try { terminal(over,x); } catch(const std::runtime_error&) { return; }
    throw std::runtime_error("degree-three terminal accepted");
}
std::string hex(const Hash& h) {
    const char* digits="0123456789abcdef"; std::string out;
    for(auto v:h) { out+=digits[v>>4]; out+=digits[v&15]; } return out;
}
int main() {
    try {
        cpu_set_t allowed; CPU_ZERO(&allowed); check(sched_getaffinity(0,sizeof(allowed),&allowed)==0,"affinity read");
        int cpu=0; while(cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&allowed)) ++cpu; check(cpu<CPU_SETSIZE,"allowed CPU");
        CPU_ZERO(&allowed); CPU_SET(cpu,&allowed); check(sched_setaffinity(0,sizeof(allowed),&allowed)==0,"pin CPU");
        arithmetic_control();
        std::cout<<"{\"status\":\"PASS\",\"relation\":\"single-column Booleanity\",\"trace_rows\":32768,\"trace_mask_coefficients\":8192,\"composition_dimension\":49152,\"domain\":524288,\"folds\":7,\"query_draws\":121,\"grinding_bits\":20,\"cpu\":"<<cpu<<",\"panels\":[";
        for(unsigned panel=0;panel<2;panel++) {
            unsigned seed=3901+panel; Fixture fixture(seed);
            std::array<Proof,2> proofs;
            for(unsigned j=0;j<2;j++) { unsigned mode=j^panel; proofs[mode]=prove(fixture,mode); controls(proofs[mode],mode); }
            std::array<std::vector<uint64_t>,2> samples;
            for(unsigned k=0;k<7;k++) for(unsigned j=0;j<2;j++) {
                unsigned mode=j^((k+panel)&1); auto start=cpu_ns(); verify(proofs[mode].wire,mode);
                samples[mode].push_back(cpu_ns()-start);
            }
            auto left=groups(proofs[0].q,domain/4),right=groups(proofs[1].q,domain/4); unsigned common=0;
            for(auto id:left) common+=std::binary_search(right.begin(),right.end(),id);
            if(panel) std::cout<<',';
            std::cout<<"{\"seed\":"<<seed<<",\"common_query_groups\":"<<common<<",\"layouts\":[";
            for(unsigned mode=0;mode<2;mode++) {
                const auto& p=proofs[mode]; if(mode) std::cout<<',';
                std::cout<<"{\"layout\":\""<<(mode?"joint":"separate")<<"\",\"wire_bytes\":"<<p.wire.size()<<",\"wire_sha256\":\""<<hex(digest(p.wire))<<"\",\"distinct_query_groups\":"<<(mode?right:left).size()<<",\"prefix_bytes\":"<<p.prefix<<",\"initial_value_bytes\":"<<p.initial.values<<",\"initial_auth_bytes\":"<<p.initial.auth<<",\"later_value_bytes\":"<<p.later.values<<",\"later_auth_bytes\":"<<p.later.auth<<",\"verify_thread_cpu_ns\":[";
                for(unsigned k=0;k<7;k++) { if(k) std::cout<<','; std::cout<<samples[mode][k]; } std::cout<<"]}";
            } std::cout<<"]}";
        } std::cout<<"]}\n"; return 0;
    } catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
