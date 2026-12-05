// Standalone SR-1 Booleanity/FRI wire benchmark. Build with C++17 and libcrypto.
// All fixtures are public and reproducible. The verifier consumes no prover tables.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <sys/utsname.h>

using U = uint32_t;
using Bytes = std::vector<unsigned char>;
using Hash = std::array<unsigned char, 32>;
using E = std::array<U, 10>;
using Orbit = std::array<E, 4>;
constexpr U P = 2013265921, G = 31, N = 32768, ROUNDS = 6;
struct Profile { U blowup, queries, masks, dimension; };
constexpr Profile profiles[] = {{8,171,7866,49152},{16,121,5566,45056}};
void check(bool ok, const char* message) { if (!ok) throw std::runtime_error(message); }
U add(U a,U b) { U s=a+b; return s>=P?s-P:s; }
U sub(U a,U b) { return a>=b?a-b:a+P-b; }
U mul(U a,U b) { return uint64_t(a)*b%P; }
U power(U a,uint64_t n) {
    U r=1;
    while(n) { if(n&1) r=mul(r,a); a=mul(a,a); n>>=1; }
    return r;
}
U inv(U a) { check(a!=0,"zero inverse"); return power(a,P-2); }
U unity(U length) { return power(G,(P-1)/length); }
E base(U a) { E e{}; e[0]=a; return e; }
E plus(E a,const E& b) { for(int i=0;i<10;++i) a[i]=add(a[i],b[i]); return a; }
E scale(E a,U b) { for(auto& v:a) v=mul(v,b); return a; }
E product(const E& a,const E& b) {
    std::array<__uint128_t,20> t{};
    for(int i=0;i<10;++i) for(int j=0;j<10;++j) t[i+j]+=uint64_t(a[i])*b[j];
    E c{};
    for(int i=0;i<10;++i) c[i]=(t[i]+11*t[i+10])%P;
    return c;
}
void word(Bytes& out,U x) { for(int i=0;i<4;++i) out.push_back((x>>(8*i))&255); }
void field(Bytes& out,const E& e) { for(U x:e) word(out,x); }
template<class T> void append(Bytes& out,const T& data) { out.insert(out.end(),data.begin(),data.end()); }
U read32(const unsigned char* p) { return U(p[0]) | U(p[1])<<8 | U(p[2])<<16 | U(p[3])<<24; }
Hash digest(unsigned char tag,const unsigned char* a,size_t n,const unsigned char* b=nullptr,size_t m=0) {
    SHA256_CTX c; Hash h;
    SHA256_Init(&c); SHA256_Update(&c,&tag,1);
    if(n) SHA256_Update(&c,a,n);
    if(m) SHA256_Update(&c,b,m);
    SHA256_Final(h.data(),&c); return h;
}
Hash hash_bytes(unsigned char tag,const Bytes& b) { return digest(tag,b.data(),b.size()); }
Hash parent(const Hash& a,const Hash& b) { return digest(2,a.data(),32,b.data(),32); }
std::string hex(const Hash& h) {
    std::string s; const char* digits="0123456789abcdef";
    for(auto b:h) { s+=digits[b>>4]; s+=digits[b&15]; } return s;
}
struct Reader {
    const Bytes& bytes; size_t at=0;
    const unsigned char* take(size_t n) { check(n<=bytes.size()-at,"short wire"); at+=n; return bytes.data()+at-n; }
    U integer() { return read32(take(4)); }
    U scalar() { U x=integer(); check(x<P,"noncanonical coordinate"); return x; }
    E extension() { E e; for(U& x:e) x=scalar(); return e; }
    Hash hash() { Hash h; std::memcpy(h.data(),take(32),32); return h; }
};
Bytes header(Profile p) {
    Bytes b={'S','R','B',1};
    for(U v:{N,p.blowup,p.queries,p.masks,p.dimension,ROUNDS,20u}) word(b,v);
    return b;
}
struct Transcript {
    Hash state;
    explicit Transcript(Profile p):state(hash_bytes(10,header(p))) {}
    template<class T> void absorb(unsigned char tag,const T& v) { state=digest(tag,state.data(),32,v.data(),v.size()); }
    Hash draw(unsigned char tag,U counter,U index=0) const {
        unsigned char v[8];
        for(int j=0;j<4;++j) { v[j]=counter>>(8*j); v[j+4]=index>>(8*j); }
        return digest(tag,state.data(),32,v,8);
    }
    E challenge(unsigned char tag) {
        for(U trial=0;;++trial) {
            E e{};
            for(U i=0;i<10;++i) {
                Hash h=draw(tag,trial,i); uint64_t x=uint64_t(read32(h.data()+4))<<32 | read32(h.data()); e[i]=x%P;
            }
            if(e[1]||e[3]||e[7]||e[9]||(e[5]&&(e[2]||e[4]||e[6]||e[8]))) {
                Bytes b; field(b,e); absorb(tag,b); return e;
            }
        }
    }
    bool work(U nonce) const { Hash h=draw(21,nonce); return h[0]==0&&h[1]==0&&(h[2]>>4)==0; }
    std::set<U> queries(U nonce,Profile p) {
        check(work(nonce),"nonce"); Bytes b; word(b,nonce); absorb(22,b);
        std::set<U> sites;
        for(U i=0;i<p.queries;++i) sites.insert(read32(draw(23,i).data())%(N*p.blowup/4));
        return sites;
    }
};
void fft(std::vector<U>& v,bool inverse) {
    U n=v.size();
    for(U i=1,j=0;i<n;++i) {
        U bit=n>>1; while(j&bit) { j^=bit; bit>>=1; } j^=bit;
        if(i<j) std::swap(v[i],v[j]);
    }
    for(U length=2;length<=n;length*=2) {
        U w=unity(length); if(inverse) w=inv(w);
        for(U start=0;start<n;start+=length) {
            U x=1;
            for(U j=0;j<length/2;++j) {
                U a=v[start+j], b=mul(x,v[start+j+length/2]);
                v[start+j]=add(a,b); v[start+j+length/2]=sub(a,b); x=mul(x,w);
            }
        }
    }
    if(inverse) { U k=inv(n); for(U& a:v) a=mul(a,k); }
}
U fixture(unsigned char domain,U i) { Bytes b; word(b,i); return read32(hash_bytes(domain,b).data()); }
std::vector<U> masked_trace(Profile p) {
    std::vector<U> bits(N);
    for(U i=0;i<N;++i) bits[i]=fixture(30,i)&1;
    auto coefficients=bits; fft(coefficients,true); coefficients.resize(N+p.masks);
    for(U i=0;i<p.masks;++i) {
        U mask=fixture(31,i)%P; coefficients[i]=sub(coefficients[i],mask); coefficients[N+i]=mask;
    }
    auto eval=[&](U x) { U y=0; for(auto i=coefficients.rbegin();i!=coefficients.rend();++i) y=add(mul(x,y),*i); return y; };
    for(U i:{0u,17u,N-1}) check(eval(power(unity(N),i))==bits[i],"mask changed trace");
    auto values=coefficients; values.resize(N*p.blowup); U shift_power=1;
    for(U& a:values) { a=mul(a,shift_power); shift_power=mul(shift_power,G); }
    fft(values,false);
    for(U i:{0u,19u,U(values.size()-1)}) check(values[i]==eval(mul(G,power(unity(values.size()),i))),"coset FFT");
    return values;
}
// For x in this coset the quotient denominator is constant across each four-point orbit.
E compose(U t,const E& alpha,U inverse_denominator) {
    return plus(base(t),scale(alpha,mul(mul(t,sub(t,1)),inverse_denominator)));
}
using Kernel = std::array<std::array<U,4>,4>;
Kernel interpolation_kernel() {
    Kernel k{}; U z=inv(unity(4));
    for(U r=0;r<4;++r) for(U j=0;j<4;++j) k[r][j]=mul(inv(4),power(z,r*j));
    return k;
}
E fold(const Orbit& y,const E& beta,U inverse_x) {
    static const Kernel k=interpolation_kernel(); E t=scale(beta,inverse_x), v{};
    for(int r=3;r>=0;--r) {
        if(r!=3) v=product(v,t);
        for(int j=0;j<4;++j) v=plus(v,scale(y[j],k[r][j]));
    }
    return v;
}
E eval_base(const std::vector<E>& c,U x) {
    E v{}; for(auto i=c.rbegin();i!=c.rend();++i) v=plus(scale(v,x),*i); return v;
}
void fold_control() {
    std::vector<E> c(4); for(U i=0;i<4;++i) for(U j=0;j<10;++j) c[i][j]=1+10*i+j;
    E beta={1,2,3,4,5,6,7,8,9,10}; Orbit points; U x=17;
    for(auto& y:points) { y=eval_base(c,x); x=mul(x,unity(4)); }
    E expected{}; for(auto i=c.rbegin();i!=c.rend();++i) expected=plus(product(expected,beta),*i);
    check(fold(points,beta,inv(17))==expected,"independent cubic interpolation");
    E w{}; w[1]=1; E v=base(1); for(int i=0;i<10;++i) v=product(v,w); check(v==base(11),"extension modulus");
}
std::set<U> reduced(const std::set<U>& sites,U modulus) {
    std::set<U> out; for(U i:sites) out.insert(i%modulus); return out;
}
std::set<U> parents(const std::set<U>& sites) {
    std::set<U> out; for(U i:sites) out.insert(i/2); return out;
}
struct Tree {
    std::vector<Bytes> leaves;
    std::vector<std::vector<Hash>> levels;
    void build() {
        levels.emplace_back(); for(const auto& leaf:leaves) levels.back().push_back(hash_bytes(1,leaf));
        while(levels.back().size()>1) {
            const auto& prev=levels.back(); std::vector<Hash> next; next.reserve(prev.size()/2);
            for(size_t i=0;i<prev.size();i+=2) next.push_back(parent(prev[i],prev[i+1]));
            levels.push_back(std::move(next));
        }
    }
    Hash root() const { return levels.back()[0]; }
    void open(Bytes& wire,std::set<U> sites,size_t& values,size_t& digests) const {
        for(U s:sites) { append(wire,leaves[s]); values+=leaves[s].size(); }
        for(size_t level=0;level+1<levels.size();++level) {
            for(U s:sites) if(!sites.count(s^1)) { append(wire,levels[level][s^1]); digests+=32; }
            sites=parents(sites);
        }
    }
};
std::map<U,Orbit> authenticate(Reader& r,const std::set<U>& sites,U width,bool first,const Hash& expected) {
    std::map<U,Orbit> data; std::map<U,Hash> current;
    for(U s:sites) {
        size_t start=r.at; Orbit& row=data[s];
        for(E& y:row) y=first?base(r.scalar()):r.extension();
        current[s]=digest(1,r.bytes.data()+start,r.at-start);
    }
    while(width>1) {
        std::map<U,Hash> next;
        for(const auto& entry:current) {
            U s=entry.first; if((s&1)&&current.count(s^1)) continue;
            auto it=current.find(s^1); Hash sibling=it==current.end()?r.hash():it->second;
            next[s/2]=(s&1)?parent(sibling,entry.second):parent(entry.second,sibling);
        }
        current.swap(next); width/=2;
    }
    check(current.at(0)==expected,"Merkle root"); return data;
}
struct Artifact {
    Bytes wire; Hash anchor{}; size_t values=0, siblings=0, prefix=0;
    std::vector<U> groups; std::vector<uint64_t> samples;
};
Artifact prove(Profile p) {
    auto trace=masked_trace(p); U length=trace.size(), shift=G; Transcript fs(p);
    std::vector<E> layer; std::vector<Tree> trees(ROUNDS); Artifact a; a.wire=header(p); E alpha{};
    std::vector<U> denom(p.blowup);
    for(U j=0;j<p.blowup;++j) denom[j]=inv(sub(power(mul(G,power(unity(length),j)),N),1));
    for(U round=0;round<ROUNDS;++round) {
        U stride=length/4; auto& tree=trees[round]; tree.leaves.resize(stride);
        for(U j=0;j<stride;++j) {
            auto& leaf=tree.leaves[j]; leaf.reserve(round?160:16);
            for(U k=0;k<4;++k) { U pos=j+k*stride; if(round) field(leaf,layer[pos]); else word(leaf,trace[pos]); }
        }
        tree.build(); Hash root=tree.root(); append(a.wire,root); fs.absorb(11,root);
        if(!round) { a.anchor=root; alpha=fs.challenge(12); }
        E beta=fs.challenge(13); std::vector<E> next(stride); U ix=inv(shift), step=inv(unity(length));
        for(U j=0;j<stride;++j) {
            Orbit row; for(U k=0;k<4;++k) {
                U pos=j+k*stride; row[k]=round?layer[pos]:compose(trace[pos],alpha,denom[j%p.blowup]);
            }
            next[j]=fold(row,beta,ix); ix=mul(ix,step);
        }
        layer.swap(next); shift=power(shift,4); length=stride;
    }
    U bound=p.dimension/4096; std::vector<E> tail(bound);
    for(U coord=0;coord<10;++coord) {
        std::vector<U> v(length); for(U i=0;i<length;++i) v[i]=layer[i][coord]; fft(v,true);
        U unshift=1,step=inv(shift);
        for(U i=0;i<length;++i) {
            if(i<bound) tail[i][coord]=mul(v[i],unshift); else check(v[i]==0,"final polynomial exceeds profile");
            unshift=mul(unshift,step);
        }
    }
    for(U i=0;i<length;++i) check(eval_base(tail,mul(shift,power(unity(length),i)))==layer[i],"tail interpolation");
    Bytes tail_bytes; for(auto& e:tail) field(tail_bytes,e); append(a.wire,tail_bytes); fs.absorb(20,tail_bytes);
    U nonce=0; while(!fs.work(nonce)) { check(nonce!=UINT32_MAX,"grinding exhausted"); ++nonce; }
    word(a.wire,nonce); auto sites=fs.queries(nonce,p); a.prefix=a.wire.size();
    for(const auto& tree:trees) {
        sites=reduced(sites,tree.leaves.size()); a.groups.push_back(sites.size()); tree.open(a.wire,sites,a.values,a.siblings);
    }
    check(a.wire.size()==a.prefix+a.values+a.siblings,"wire accounting"); return a;
}
void verify(Profile p,const Bytes& wire,const Hash& anchor) {
    Reader r{wire}; Bytes hdr=header(p); check(std::memcmp(r.take(hdr.size()),hdr.data(),hdr.size())==0,"profile");
    Transcript fs(p); std::array<Hash,ROUNDS> roots; std::array<E,ROUNDS> betas; E alpha{};
    for(U i=0;i<ROUNDS;++i) {
        roots[i]=r.hash(); fs.absorb(11,roots[i]);
        if(i==0) { check(roots[i]==anchor,"public trace root"); alpha=fs.challenge(12); }
        betas[i]=fs.challenge(13);
    }
    std::vector<E> tail(p.dimension/4096); Bytes encoded;
    for(auto& e:tail) { e=r.extension(); field(encoded,e); } fs.absorb(20,encoded);
    auto sites=fs.queries(r.integer(),p); U length=N*p.blowup, shift=G; std::map<U,E> prior;
    for(U round=0;round<ROUNDS;++round) {
        U stride=length/4; sites=reduced(sites,stride); auto rows=authenticate(r,sites,stride,round==0,roots[round]);
        for(const auto& v:prior) check(rows.at(v.first%stride)[v.first/stride]==v.second,"fold link");
        prior.clear(); U root=unity(length);
        for(auto& v:rows) {
            U x=mul(shift,power(root,v.first));
            if(round==0) {
                U denominator=inv(sub(power(x,N),1)); for(E& y:v.second) y=compose(y[0],alpha,denominator);
            }
            prior.emplace(v.first,fold(v.second,betas[round],inv(x)));
        }
        length=stride; shift=power(shift,4);
    }
    for(const auto& v:prior) check(v.second==eval_base(tail,mul(shift,power(unity(length),v.first))),"remainder");
    check(r.at==wire.size(),"trailing wire");
}
void must_reject(Profile p,const Bytes& wire,const Hash& anchor) {
    try { verify(p,wire,anchor); } catch(const std::exception&) { return; }
    throw std::runtime_error("negative control accepted");
}
void controls(Profile p,const Artifact& a) {
    verify(p,a.wire,a.anchor); Hash wrong=a.anchor; wrong[0]^=1; must_reject(p,a.wire,wrong);
    for(size_t pos:{a.prefix,a.wire.size()-1,header(p).size()+32*ROUNDS}) {
        Bytes b=a.wire; b[pos]^=1; must_reject(p,b,a.anchor);
    }
    Bytes b=a.wire; std::fill_n(b.begin()+a.prefix,4,255); must_reject(p,b,a.anchor);
    b=a.wire; b.pop_back(); must_reject(p,b,a.anchor); b=a.wire; b.push_back(0); must_reject(p,b,a.anchor);
    Profile other=profiles[p.blowup==8?1:0]; must_reject(other,a.wire,a.anchor);
}
uint64_t cpu_ns() { timespec t{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock"); return uint64_t(t.tv_sec)*1000000000+t.tv_nsec; }
int pin() {
    cpu_set_t set; CPU_ZERO(&set); check(sched_getaffinity(0,sizeof(set),&set)==0,"affinity");
    for(int i=0;i<CPU_SETSIZE;++i) if(CPU_ISSET(i,&set)) {
        CPU_ZERO(&set); CPU_SET(i,&set); check(sched_setaffinity(0,sizeof(set),&set)==0,"pin"); return i;
    }
    throw std::runtime_error("empty affinity");
}
template<class T> void array_json(const std::vector<T>& values) {
    std::cout<<'['; for(size_t i=0;i<values.size();++i) { if(i) std::cout<<','; std::cout<<values[i]; } std::cout<<']';
}
int main() {
    try {
        int cpu=pin(); fold_control(); Artifact a[2];
        for(int k=0;k<2;++k) { a[k]=prove(profiles[k]); controls(profiles[k],a[k]); }
        for(int trial=0;trial<9;++trial) for(int slot=0;slot<2;++slot) {
            int k=(slot+trial)%2; auto start=cpu_ns(); verify(profiles[k],a[k].wire,a[k].anchor);
            a[k].samples.push_back(cpu_ns()-start);
        }
        utsname host{}; check(uname(&host)==0,"uname");
        std::cout<<"{\"status\":\"PASS\",\"schema\":1,\"proposal\":\"sit-bip-0501-scalar-public-seed-recovery\",\"machine\":\""<<host.machine<<"\",\"pinned_cpu\":"<<cpu<<",\"rounds\":6,\"grinding_bits\":20,\"trace_length\":32768,\"challenge_field\":\"BabyBear[w]/(w^10-11)\",\"profiles\":[";
        for(int k=0;k<2;++k) {
            if(k) std::cout<<',';
            const auto& b=a[k]; Profile p=profiles[k]; Hash h{}; SHA256(b.wire.data(),b.wire.size(),h.data());
            auto sorted=b.samples; std::sort(sorted.begin(),sorted.end());
            std::cout<<"{\"blowup\":"<<p.blowup<<",\"queries\":"<<p.queries<<",\"mask_coefficients\":"<<p.masks<<",\"dimension\":"<<p.dimension<<",\"wire_bytes\":"<<b.wire.size()<<",\"header_roots_tail_nonce_bytes\":"<<b.prefix<<",\"opened_value_bytes\":"<<b.values<<",\"merkle_sibling_bytes\":"<<b.siblings<<",\"wire_sha256\":\""<<hex(h)<<"\",\"trace_root\":\""<<hex(b.anchor)<<"\",\"distinct_orbits_by_round\":";
            array_json(b.groups); std::cout<<",\"verify_thread_ns\":"; array_json(b.samples); std::cout<<",\"median_verify_thread_ns\":"<<sorted[4]<<'}';
        }
        std::cout<<"],\"controls_per_profile\":[\"wrong_anchor\",\"changed_opening\",\"changed_sibling\",\"changed_remainder\",\"noncanonical_scalar\",\"truncated\",\"trailing\",\"wrong_profile\"],\"scope\":\"Single public deterministic Boolean trace with reproducible masks. Each coset leaf holds four values. Each layer uses one binary SHA-256 multiproof. Queries are sampled with replacement and shared paths are transmitted once per layer. Full opened values are transmitted across layers. The verifier checks the external root, nonce, transcript, openings, fold links and remainder. Timings include parsing and exclude proving and grinding. This experimental wire has no HMAC or Bitcoin transaction relation. It establishes neither full-transcript privacy nor a security level.\"}\n";
    } catch(const std::exception& ex) { std::cerr<<ex.what()<<'\n'; return 1; }
}
