// Measure two encodings of the same binary FRI argument on public fixture data.
// Linux, C++11, libcrypto. Run from the repository root with the supplied verify_cmd.
#include <openssl/sha.h>
#include <openssl/opensslv.h>
#include <sched.h>
#include <time.h>
#include <unistd.h>
#include <sys/utsname.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint64_t;
using Bytes = std::vector<unsigned char>;
using Hash = std::array<unsigned char,32>;
using Values = std::vector<U>;
using Indices = std::set<size_t>;
using Tree = std::vector<std::vector<Hash> >;
const U P = 0xffffffff00000001ULL;
const size_t N = size_t(1)<<21, K = size_t(1)<<15, Q = 81, R = 11;
struct Invalid : std::runtime_error { using std::runtime_error::runtime_error; };
void require(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
void valid(bool ok, const char* why) { if (!ok) throw Invalid(why); }
U mul(U a,U b) { return U((__uint128_t(a)*b)%P); }
U add(U a,U b) { return a >= P-b ? a-(P-b) : a+b; }
U sub(U a,U b) { return a>=b ? a-b : P-(b-a); }
U power(U a,U k) { U v=1; while(k) { if(k&1) v=mul(v,a); a=mul(a,a); k>>=1; } return v; }
U root(size_t n) { return power(7,(P-1)/n); }
U eval(const Values& c,U x) { U v=0; for(auto i=c.rbegin();i!=c.rend();++i) v=add(mul(v,x),*i); return v; }
void le(unsigned char* p,U x) { for(unsigned i=0;i<8;++i) p[i]=static_cast<unsigned char>(x>>(8*i)); }
U read_le(const unsigned char* p) { U x=0; for(unsigned i=0;i<8;++i) x|=U(p[i])<<(8*i); return x; }
void word(Bytes& b,U x) { unsigned char t[8]; le(t,x); b.insert(b.end(),t,t+8); }
void append(Bytes& b,const Hash& h) { b.insert(b.end(),h.begin(),h.end()); }
Hash hash(unsigned char tag,const unsigned char* p,size_t n) {
    SHA256_CTX ctx; Hash h; SHA256_Init(&ctx); SHA256_Update(&ctx,&tag,1); SHA256_Update(&ctx,p,n); SHA256_Final(h.data(),&ctx); return h;
}
Hash pair_leaf(U a,U b) { unsigned char t[16]; le(t,a); le(t+8,b); return hash(1,t,16); }
Hash parent(const Hash& a,const Hash& b) { unsigned char t[64]; std::copy(a.begin(),a.end(),t); std::copy(b.begin(),b.end(),t+32); return hash(2,t,64); }
Hash digest(unsigned char tag,const Bytes& b) { return hash(tag,b.data(),b.size()); }
std::string hex(const Hash& h) { const char* s="0123456789abcdef"; std::string out; for(auto v:h) { out+=s[v>>4]; out+=s[v&15]; } return out; }

// Natural-order evaluations on successive powers of the subgroup generator.
Values evaluations(const Values& c) {
    Values v(N); std::copy(c.begin(),c.end(),v.begin());
    for(size_t i=1,j=0;i<N;++i) { size_t bit=N>>1; while(j&bit) { j^=bit; bit>>=1; } j^=bit; if(i<j) std::swap(v[i],v[j]); }
    for(size_t len=2;len<=N;len*=2) {
        U step=root(len);
        for(size_t start=0;start<N;start+=len) {
            U x=1; for(size_t k=0;k<len/2;++k) { U a=v[start+k], b=mul(v[start+k+len/2],x); v[start+k]=add(a,b); v[start+k+len/2]=sub(a,b); x=mul(x,step); }
        }
    }
    for(size_t j:std::array<size_t,3>{{0,N/4,N-1}}) require(v[j]==eval(c,power(root(N),j)),"FFT/Horner disagreement");
    return v;
}
Tree tree(const Values& v) {
    Tree t(1); size_t half=v.size()/2; t[0].reserve(half);
    for(size_t j=0;j<half;++j) t[0].push_back(pair_leaf(v[j],v[j+half]));
    while(t.back().size()>1) { const auto& prev=t.back(); std::vector<Hash> next(prev.size()/2); for(size_t i=0;i<next.size();++i) next[i]=parent(prev[2*i],prev[2*i+1]); t.push_back(std::move(next)); }
    return t;
}
Bytes prefix(unsigned owner) {
    std::string domain="Sitoshi/SR1/public-independent-binary-FRI/v1"; Bytes b(domain.begin(),domain.end());
    for(U x:Values{P,N,K,Q,R,owner}) word(b,x);
    return b;
}
U challenge(const Bytes& transcript) {
    Bytes b=transcript; for(U attempt=0;;++attempt) { b.resize(transcript.size()); word(b,attempt); U a=read_le(digest(3,b).data()); if(a<P) return a; }
}
Indices queries(Bytes transcript,const Values& terminal) {
    for(U x:terminal) word(transcript,x);
    Hash seed=digest(4,transcript); Indices out;
    for(U counter=0;out.size()<Q;++counter) { Bytes b(seed.begin(),seed.end()); word(b,counter); out.insert(read_le(digest(5,b).data()) & (N/2-1)); }
    return out;
}
struct Layer { Values data; Tree nodes; };
struct Fixture { unsigned owner; Bytes transcript; std::vector<Layer> layers; Values terminal; };
Fixture build(unsigned owner) {
    Fixture f; f.owner=owner; f.transcript=prefix(owner); std::mt19937_64 rng(0x5352310000ULL+owner); Values c(K);
    for(U& x:c) { do { x=rng(); } while(x>=P); }
    Values data=evaluations(c); const U inv2=P/2+1;
    for(size_t r=0;r<R;++r) {
        Layer layer; layer.data.swap(data); layer.nodes=tree(layer.data); append(f.transcript,layer.nodes.back()[0]);
        U alpha=challenge(f.transcript); size_t half=layer.data.size()/2; data.resize(half);
        U inv_x=1, step=power(root(2*half),P-2);
        for(size_t i=0;i<half;++i) {
            U a=layer.data[i], b=layer.data[half+i]; data[i]=mul(inv2,add(add(a,b),mul(mul(alpha,inv_x),sub(a,b)))); inv_x=mul(inv_x,step);
        }
        for(size_t i=0;i<c.size()/2;++i) c[i]=add(c[2*i],mul(alpha,c[2*i+1]));
        c.resize(c.size()/2); f.layers.push_back(std::move(layer));
    }
    U x=1, step=root(data.size()); for(U y:data) { require(eval(c,x)==y,"terminal coefficient cross-check"); x=mul(x,step); }
    f.terminal=c; return f;
}
Indices pair_ids(const Indices& positions,size_t half) { Indices out; for(size_t i:positions) out.insert(i%half); return out; }
void emit_path(Bytes& b,const Tree& t,Indices ids) {
    for(size_t level=0;level+1<t.size();++level) { Indices next; for(size_t i:ids) { if(!ids.count(i^1)) append(b,t[level][i^1]); next.insert(i/2); } ids.swap(next); }
}
struct Wire { Bytes bytes; U implied=0, path_bytes=0, field_bytes=0; };
Wire encode(const Fixture& f,const Values& terminal,bool compact) {
    Wire w; Bytes& b=w.bytes; b={'S','F',1,static_cast<unsigned char>(compact),static_cast<unsigned char>(f.owner)};
    for(const auto& l:f.layers) append(b,l.nodes.back()[0]);
    for(U x:terminal) word(b,x);
    Indices positions=queries(f.transcript,terminal);
    for(size_t r=0;r<R;++r) {
        const auto& l=f.layers[r]; size_t half=l.data.size()/2; Indices ids=pair_ids(positions,half);
        for(size_t i:ids) for(size_t pos:{i,i+half}) {
            bool known=r>0 && positions.count(pos); w.implied+=known;
            if(!compact || !known) { word(b,l.data[pos]); w.field_bytes+=8; }
        }
        size_t start=b.size(); emit_path(b,l.nodes,ids); w.path_bytes+=b.size()-start; positions.swap(ids);
    }
    return w;
}
struct Reader {
    const Bytes& b; size_t at=0; explicit Reader(const Bytes& bytes):b(bytes) {}
    const unsigned char* take(size_t n) { valid(n<=b.size()-at,"truncated"); const unsigned char* p=b.data()+at; at+=n; return p; }
    U field() { U x=read_le(take(8)); valid(x<P,"field encoding"); return x; }
    Hash node() { Hash h; const unsigned char* p=take(32); std::copy(p,p+32,h.begin()); return h; }
};
Hash recover_root(Reader& in,std::map<size_t,Hash> nodes,size_t width) {
    while(width>1) {
        std::map<size_t,Hash> next;
        for(auto it=nodes.begin();it!=nodes.end();) {
            size_t pos=it->first; Hash own=it->second; ++it; Hash h;
            if(pos&1) h=parent(in.node(),own);
            else if(it!=nodes.end() && it->first==pos+1) { h=parent(own,it->second); ++it; }
            else h=parent(own,in.node());
            next.emplace(pos/2,h);
        }
        nodes.swap(next); width/=2;
    }
    valid(nodes.size()==1 && nodes.begin()->first==0,"path shape"); return nodes.begin()->second;
}
// The reader receives only the wire, its expected owner, and the externally pinned first root.
void verify(const Bytes& b,unsigned owner,const Hash& expected) {
    Reader in(b); auto h=in.take(5); valid(h[0]=='S' && h[1]=='F' && h[2]==1 && h[3]<=1 && h[4]==owner,"header"); bool compact=h[3]==1;
    Bytes transcript=prefix(owner); std::array<Hash,R> roots; Values alphas;
    for(Hash& d:roots) { d=in.node(); append(transcript,d); alphas.push_back(challenge(transcript)); }
    valid(roots[0]==expected,"external commitment"); Values terminal(K>>R); for(U& x:terminal) x=in.field();
    Indices positions=queries(transcript,terminal); std::map<size_t,U> known;
    for(size_t r=0;r<R;++r) {
        size_t width=N>>(r+1); Indices ids=pair_ids(positions,width); std::map<size_t,Hash> leaves; std::map<size_t,U> folded;
        U inv_gen=power(root(2*width),P-2);
        for(size_t i:ids) {
            U vals[2]; for(size_t k=0;k<2;++k) { auto it=known.find(i+k*width); bool inferred=it!=known.end(); vals[k]=(inferred && compact)?it->second:in.field(); if(inferred) valid(vals[k]==it->second,"fold continuity"); }
            leaves.emplace(i,pair_leaf(vals[0],vals[1]));
            U even=mul(add(vals[0],vals[1]),P/2+1); U odd=mul(mul(sub(vals[0],vals[1]),P/2+1),power(inv_gen,i)); folded.emplace(i,add(even,mul(alphas[r],odd)));
        }
        valid(recover_root(in,std::move(leaves),width)==roots[r],"Merkle root"); known.swap(folded); positions.swap(ids);
    }
    for(const auto& point:known) valid(eval(terminal,power(root(N>>R),point.first))==point.second,"terminal polynomial");
    valid(in.at==b.size(),"suffix");
}
void reject(const Bytes& b,unsigned owner,const Hash& root_hash,const std::string& reason="") {
    try { verify(b,owner,root_hash); } catch(const Invalid& e) { require(reason.empty() || reason==e.what(),"wrong rejection reason"); return; } throw std::runtime_error("negative control accepted");
}
U now_ns() { timespec t; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock"); return U(t.tv_sec)*1000000000+t.tv_nsec; }
int pin() { cpu_set_t allowed,one; CPU_ZERO(&allowed); require(sched_getaffinity(0,sizeof(allowed),&allowed)==0,"read affinity"); int i=0; while(i<CPU_SETSIZE && !CPU_ISSET(i,&allowed)) ++i; require(i<CPU_SETSIZE,"empty affinity"); CPU_ZERO(&one); CPU_SET(i,&one); require(sched_setaffinity(0,sizeof(one),&one)==0,"pin"); return i; }
std::string array_json(const Values& a) { std::ostringstream s; s<<'['; for(size_t i=0;i<a.size();++i) { if(i) s<<','; s<<a[i]; } s<<']'; return s.str(); }
int main() { try {
    int cpu=pin(); struct utsname host; require(uname(&host)==0,"uname"); require(power(root(N),N)==1 && power(root(N),N/2)==P-1,"domain order");
    std::ostringstream report; report<<"{\"status\":\"PASS\",\"scope\":\"Public low-degree fixtures, independent owner transcripts, binary FRI only. Each wire includes its first root. No AIR, masking, seed relation or security-level claim.\",\"cpu\":"<<cpu<<",\"arch\":\""<<host.machine<<"\",\"openssl_headers\":\""<<OPENSSL_VERSION_TEXT<<"\",\"domain\":"<<N<<",\"coefficient_bound\":"<<K<<",\"rounds\":"<<R<<",\"initial_query_pairs\":"<<Q<<",\"owners\":[";
    U total_direct=0,total_compact=0; Values panel_direct(7),panel_compact(7);
    for(unsigned owner=0;owner<12;++owner) {
        auto f=build(owner); Hash first=f.layers[0].nodes.back()[0]; Wire direct=encode(f,f.terminal,false), compact=encode(f,f.terminal,true);
        size_t header=5+32*R+8*(K>>R);
        for(auto w:{&direct,&compact}) require(w->bytes.size()==header+w->field_bytes+w->path_bytes,"byte ledger");
        require(direct.path_bytes==compact.path_bytes && direct.implied==compact.implied && compact.implied>0 && direct.bytes.size()==compact.bytes.size()+8*compact.implied,"differential size");
        Values td,tc; for(auto w:{&direct,&compact}) verify(w->bytes,owner,first);
        for(unsigned rep=0;rep<7;++rep) for(unsigned j=0;j<2;++j) { bool use_compact=(rep+owner+j)%2; const Bytes& bytes=use_compact?compact.bytes:direct.bytes; U start=now_ns(); verify(bytes,owner,first); U elapsed=now_ns()-start; (use_compact?tc:td).push_back(elapsed); (use_compact?panel_compact:panel_direct)[rep]+=elapsed; }
        Values false_terminal=f.terminal; false_terminal[0]=add(false_terminal[0],1);
        for(auto w:{&direct,&compact}) {
            reject(encode(f,false_terminal,w==&compact).bytes,owner,first,"terminal polynomial");
            Bytes bad=w->bytes; bad[header]^=1; reject(bad,owner,first); bad=w->bytes; bad.back()^=1; reject(bad,owner,first);
            bad=w->bytes; bad.pop_back(); reject(bad,owner,first,"truncated"); bad=w->bytes; bad.push_back(0); reject(bad,owner,first,"suffix");
            bad=w->bytes; std::fill(bad.begin()+header,bad.begin()+header+8,255); reject(bad,owner,first,"field encoding"); Hash other=first; other[0]^=1; reject(w->bytes,owner,other,"external commitment");
        }
        total_direct+=direct.bytes.size(); total_compact+=compact.bytes.size(); if(owner) report<<',';
        report<<"{\"owner\":"<<owner<<",\"initial_root\":\""<<hex(first)<<"\",\"direct_B\":"<<direct.bytes.size()<<",\"compact_B\":"<<compact.bytes.size()<<",\"common_header_and_commitments_B\":"<<header<<",\"common_path_B\":"<<direct.path_bytes<<",\"direct_field_B\":"<<direct.field_bytes<<",\"compact_field_B\":"<<compact.field_bytes<<",\"omitted_fields\":"<<compact.implied<<",\"direct_sha256_tag6\":\""<<hex(digest(6,direct.bytes))<<"\",\"compact_sha256_tag6\":\""<<hex(digest(6,compact.bytes))<<"\",\"direct_verify_cpu_ns\":"<<array_json(td)<<",\"compact_verify_cpu_ns\":"<<array_json(tc)<<'}';
    }
    report<<"],\"total_direct_B\":"<<total_direct<<",\"total_compact_B\":"<<total_compact<<",\"saved_B\":"<<total_direct-total_compact<<",\"panel_direct_verify_cpu_ns\":"<<array_json(panel_direct)<<",\"panel_compact_verify_cpu_ns\":"<<array_json(panel_compact)<<"}\n";
    std::string path="benchmarks/sr1_independent_fri_fold_wire.json", tmp=path+"."+std::to_string(getpid())+".tmp"; { std::ofstream out(tmp); out<<report.str(); out.close(); require(bool(out),"write dataset"); } require(std::rename(tmp.c_str(),path.c_str())==0,"publish dataset");
    std::sort(panel_direct.begin(),panel_direct.end()); std::sort(panel_compact.begin(),panel_compact.end());
    std::cout<<"{\"status\":\"PASS\",\"dataset\":\""<<path<<"\",\"total_direct_B\":"<<total_direct<<",\"total_compact_B\":"<<total_compact<<",\"saved_B\":"<<total_direct-total_compact<<",\"median_12_owner_direct_verify_cpu_ns\":"<<panel_direct[3]<<",\"median_12_owner_compact_verify_cpu_ns\":"<<panel_compact[3]<<"}\n";
    return 0;
} catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; } }
