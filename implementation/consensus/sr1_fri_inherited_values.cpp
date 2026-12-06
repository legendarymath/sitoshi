// Compare full FRI cosets with a transport that omits previously computed values.
// OpenSSL and C++17. Public deterministic fixtures, no wallet witness or ZK claim.
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <ctime>
#include <iomanip>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint32_t;
using Wide = uint64_t;
using Bytes = std::vector<unsigned char>;
using Hash = std::array<unsigned char,32>;
using E = std::array<U,10>;
constexpr U P=2013265921, G=31, N=1u<<19, LAYERS=7, QUERIES=121;
constexpr U COEFFS=3u*(1u<<14);
void check(bool ok,const char* why){if(!ok) throw std::runtime_error(why);}
U add(U a,U b){U c=a+b; return c>=P?c-P:c;}
U sub(U a,U b){return a>=b?a-b:a+P-b;}
U mul(U a,U b){return Wide(a)*b%P;}
U power(U a,U n){U v=1;while(n){if(n&1)v=mul(v,a);a=mul(a,a);n>>=1;}return v;}
U root(U n){return power(G,(P-1)/n);}
E plus(E a,const E& b){for(size_t i=0;i<a.size();++i)a[i]=add(a[i],b[i]);return a;}
E scale(E a,U s){for(U& v:a)v=mul(v,s);return a;}
// X^10 = G. G is primitive, 2 and 5 divide P-1, and P = 1 mod 4.
E times(const E& a,const E& b){
    std::array<unsigned __int128,19> c{};
    for(size_t i=0;i<10;++i) for(size_t j=0;j<10;++j)c[i+j]+=Wide(a[i])*b[j];
    E out{};for(size_t i=0;i<10;++i)out[i]=(c[i]+(i+10<19?G*c[i+10]:0))%P;
    return out;
}
void put(Bytes& b,U v){for(int j=0;j<4;++j)b.push_back(static_cast<unsigned char>(v>>(8*j)));}
void append(Bytes& b,const Hash& h){b.insert(b.end(),h.begin(),h.end());}
void field(Bytes& b,const E& v,bool base){for(size_t i=0;i<(base?1u:10u);++i)put(b,v[i]);}
U word(const unsigned char* p){return U(p[0])|(U(p[1])<<8)|(U(p[2])<<16)|(U(p[3])<<24);}
Hash hash(const Bytes& b){Hash h;SHA256(b.data(),b.size(),h.data());return h;}
Hash parent(const Hash& a,const Hash& b){std::array<unsigned char,65> v{};v[0]=1;std::copy(a.begin(),a.end(),v.begin()+1);std::copy(b.begin(),b.end(),v.begin()+33);Hash h;SHA256(v.data(),v.size(),h.data());return h;}
std::string hex(const Hash& h){std::ostringstream s;for(auto x:h)s<<std::hex<<std::setw(2)<<std::setfill('0')<<unsigned(x);return s.str();}
struct Reader{
    const Bytes& b;size_t pos=0;
    const unsigned char* take(size_t n){check(n<=b.size()-pos,"short wire");const auto* p=b.data()+pos;pos+=n;return p;}
    Hash digest(){Hash h;std::memcpy(h.data(),take(32),32);return h;}
    E element(bool base){E v{};for(size_t i=0;i<(base?1u:10u);++i){v[i]=word(take(4));check(v[i]<P,"field encoding");}return v;}
};
using Row=std::array<E,4>;
Hash leaf(U level,const Row& vals){Bytes b{0};put(b,level);for(const E& x:vals)field(b,x,level==0);return hash(b);}
// Inverse DFT on {1,i,-1,-i}, then evaluate the residue-class polynomial at beta/x.
E fold(const Row& r,const E& beta,U inv_x){
    static const U i=root(4), inv4=power(4,P-2);
    E a{},b{},c{},d{};
    for(size_t k=0;k<10;++k){
        U even=add(r[0][k],r[2][k]),odd=add(r[1][k],r[3][k]);
        U dif=sub(r[0][k],r[2][k]),rot=mul(i,sub(r[3][k],r[1][k]));
        a[k]=add(even,odd);b[k]=add(dif,rot);c[k]=sub(even,odd);d[k]=sub(dif,rot);
    }
    E t=scale(beta,inv_x);return scale(plus(a,times(t,plus(b,times(t,plus(c,times(t,d)))))),inv4);
}
void fft(std::vector<U>& v){
    const U n=v.size();for(U i=1,j=0;i<n;++i){U bit=n>>1;while(j&bit){j^=bit;bit>>=1;}j^=bit;if(i<j)std::swap(v[i],v[j]);}
    for(U len=2;len<=n;len*=2){U step=root(len);for(U i=0;i<n;i+=len){U w=1;for(U j=0;j<len/2;++j){U a=v[i+j],b=mul(w,v[i+j+len/2]);v[i+j]=add(a,b);v[i+j+len/2]=sub(a,b);w=mul(w,step);}}}
}
struct Transcript{
    Bytes data={'S','R','1','-','I','N','H','-','1'};
    E absorb(const Hash& h){append(data,h);E beta{};U accepted=0,counter=0;
        while(accepted<10){Bytes s=data;s.push_back(2);put(s,counter++);Hash d=hash(s);for(int j=0;j<32&&accepted<10;j+=4){U w=word(d.data()+j);if(Wide(w)<Wide(2)*P)beta[accepted++]=w%P;}}return beta;
    }
    std::set<U> positions(const std::array<E,3>& tail)const{Bytes s=data;s.push_back(3);for(const E& x:tail)field(s,x,false);std::set<U> q;for(U c=0;q.size()<QUERIES;++c){Bytes b=s;put(b,c);Hash d=hash(b);for(int j=0;j<32&&q.size()<QUERIES;j+=4)q.insert(word(d.data()+j)&(N-1));}return q;}
};
struct Layer{
    std::vector<E> values;std::vector<Hash> tree;
    U groups()const{return values.size()/4;}
    Row row(U g)const{Row r;for(U j=0;j<4;++j)r[j]=values[g+j*groups()];return r;}
    void commit(U level){U m=groups();tree.resize(2*m);for(U g=0;g<m;++g)tree[m+g]=leaf(level,row(g));for(U g=m-1;g>0;--g)tree[g]=parent(tree[2*g],tree[2*g+1]);}
};
struct Fixture{std::array<Layer,LAYERS> layers;std::array<E,3> tail{};std::set<U> q;};
E terminal(const std::array<E,3>& t,U x){return plus(t[0],scale(plus(t[1],scale(t[2],x)),x));}
Fixture make_fixture(U seed){
    Fixture f;std::mt19937 rng(seed);std::vector<U> coeff(N);for(U j=0;j<COEFFS-1;++j)coeff[j]=rng()%P;coeff[COEFFS-1]=1;fft(coeff);
    std::vector<E> v(N);for(U j=0;j<N;++j)v[j][0]=coeff[j];Transcript tr;
    for(U l=0;l<LAYERS;++l){Layer& a=f.layers[l];a.values=std::move(v);a.commit(l);E beta=tr.absorb(a.tree[1]);U m=a.groups(),step=power(root(m*4),P-2),inv_x=1;v.resize(m);
        for(U g=0;g<m;++g){v[g]=fold(a.row(g),beta,inv_x);inv_x=mul(inv_x,step);}}
    const U n=v.size();for(U k=0;k<3;++k){E sum{};U step=power(root(n),(n-k)%n),w=1;for(const E& y:v){sum=plus(sum,scale(y,w));w=mul(w,step);}f.tail[k]=scale(sum,power(n,P-2));}
    for(U j=0;j<n;++j)check(v[j]==terminal(f.tail,power(root(n),j)),"terminal interpolation");f.q=tr.positions(f.tail);return f;
}
std::set<U> groups(const std::set<U>& positions,U count){std::set<U> s;for(U idx:positions)s.insert(idx%count);return s;}
// Heap indices let the sender and receiver derive the same sibling order.
struct Layout{std::set<U> nodes;explicit Layout(const std::set<U>& ids,U width){for(U id:ids)nodes.insert(width+id);}
    template<class Fn> void visit(Fn sibling){while(*nodes.begin()>1){std::set<U> up;for(U node:nodes){if(!nodes.count(node^1))sibling(node^1);up.insert(node/2);}nodes.swap(up);}}
};
struct Encoded{Bytes wire;std::array<U,LAYERS> omitted{},auth{};};
Encoded encode(const Fixture& f,bool compact){
    Encoded e;e.wire.push_back(compact?1:0);for(const auto& a:f.layers)append(e.wire,a.tree[1]);for(const E& v:f.tail)field(e.wire,v,false);
    auto positions=f.q;for(U l=0;l<LAYERS;++l){const Layer& a=f.layers[l];U m=a.groups();auto ids=groups(positions,m);
        for(U g:ids)for(U j=0;j<4;++j){U idx=g+j*m;if(compact&&l>0&&positions.count(idx)){++e.omitted[l];continue;}field(e.wire,a.values[idx],l==0);}
        Layout(ids,m).visit([&](U sib){append(e.wire,a.tree[sib]);++e.auth[l];});positions=std::move(ids);
    }return e;
}
void verify(const Bytes& wire,bool compact,const Hash& expected){
    Reader r{wire};check(*r.take(1)==unsigned(compact),"wire mode");Transcript tr;std::array<Hash,LAYERS> roots;std::array<E,LAYERS> betas;
    for(U l=0;l<LAYERS;++l){roots[l]=r.digest();betas[l]=tr.absorb(roots[l]);}check(roots[0]==expected,"public commitment");
    std::array<E,3> tail;for(E& v:tail)v=r.element(false);auto positions=tr.positions(tail);std::map<U,E> known;U width=N;
    for(U l=0;l<LAYERS;++l){const U m=width/4,inv_step=power(root(width),P-2);auto ids=groups(positions,m);std::map<U,Hash> active;std::map<U,E> next;
        for(U g:ids){Row vals;for(U j=0;j<4;++j){auto it=known.find(g+j*m);if(compact&&it!=known.end())vals[j]=it->second;else{vals[j]=r.element(l==0);if(it!=known.end())check(vals[j]==it->second,"fold link");}}
            active[m+g]=leaf(l,vals);next[g]=fold(vals,betas[l],power(inv_step,g));}
        while(active.begin()->first>1){std::map<U,Hash> up;for(const auto& item:active){U node=item.first;if(up.count(node/2))continue;auto sib=active.find(node^1);Hash other=sib==active.end()?r.digest():sib->second;up[node/2]=(node&1)?parent(other,item.second):parent(item.second,other);}active.swap(up);}
        check(active.at(1)==roots[l],"Merkle root");known.swap(next);positions.swap(ids);width=m;
    }
    for(const auto& kv:known)check(kv.second==terminal(tail,power(root(width),kv.first)),"terminal opening");check(r.pos==wire.size(),"trailing data");
}
void must_reject(const Bytes& b,bool mode,const Hash& root_hash){try{verify(b,mode,root_hash);}catch(const std::exception&){return;}throw std::runtime_error("invalid wire accepted");}
uint64_t cpu_ns(){timespec t{};check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");return uint64_t(t.tv_sec)*1000000000+t.tv_nsec;}
template<class Seq> void array_json(const Seq& a){std::cout<<'[';bool first=true;for(auto v:a){if(!first)std::cout<<',';first=false;std::cout<<v;}std::cout<<']';}
void panel(U seed){
    auto f=make_fixture(seed);const Hash first=f.layers[0].tree[1];Encoded full=encode(f,false),compact=encode(f,true);check(full.auth==compact.auth,"authentication changed");size_t saved=0;for(U k:compact.omitted)saved+=40*k;check(saved>0&&full.wire.size()==compact.wire.size()+saved,"wire accounting");
    std::array<std::vector<uint64_t>,2> samples;for(int mode=0;mode<2;++mode){const Bytes& wire=mode?compact.wire:full.wire;verify(wire,mode,first);Bytes bad=wire;bad.back()^=1;must_reject(bad,mode,first);bad=wire;bad.push_back(0);must_reject(bad,mode,first);bad=wire;bad.pop_back();must_reject(bad,mode,first);bad=wire;bad[1+32*LAYERS]^=1;must_reject(bad,mode,first);Hash wrong=first;wrong[0]^=1;must_reject(wire,mode,wrong);bad=wire;bad[0]^=1;must_reject(bad,!mode,first);}
    for(int round=0;round<8;++round)for(int side=0;side<2;++side){int mode=(round+side)%2;const Bytes& wire=mode?compact.wire:full.wire;uint64_t start=cpu_ns();verify(wire,mode,first);samples[mode].push_back(cpu_ns()-start);}
    std::cout<<"{\"seed\":"<<seed<<",\"initial_root\":\""<<hex(first)<<"\",\"full_sha256\":\""<<hex(hash(full.wire))<<"\",\"compact_sha256\":\""<<hex(hash(compact.wire))<<"\",\"full_bytes\":"<<full.wire.size()<<",\"compact_bytes\":"<<compact.wire.size()<<",\"saved_bytes\":"<<saved<<",\"omitted_elements_per_layer\":";array_json(compact.omitted);std::cout<<",\"auth_hashes_per_layer\":";array_json(full.auth);std::cout<<",\"full_verify_thread_ns\":";array_json(samples[0]);std::cout<<",\"compact_verify_thread_ns\":";array_json(samples[1]);std::cout<<"}\n";
}
int main(){try{for(U d:{2u,3u,5u})check(power(G,(P-1)/d)!=1,"generator order");for(U seed:{13101u,13102u,13103u})panel(seed);return 0;}catch(const std::exception& ex){std::cerr<<ex.what()<<'\n';return 1;}}
