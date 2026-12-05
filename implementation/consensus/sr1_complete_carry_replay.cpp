// Compare two carry kernels inside the same complete MPC-in-the-head verifier.
// Research encoding independent of Turn 1200. The public relation is the right
// half of HMAC-SHA512("Bitcoin seed", seed64), bound to a payment digest.
// The experiment makes no funded-wallet, zero-knowledge or QROM security claim.
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/rand.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = unsigned char;
using Bytes = std::vector<Byte>;
using U = uint64_t;
using Word = std::array<U,3>;
using Digest = std::array<Byte,32>;
constexpr unsigned REPS = 383;
constexpr unsigned GATE_LIMIT = 4096; // Bound the fixed tape allocation per party.
using Seed = std::array<Byte,64>;
void check(bool ok, const char* message) { if (!ok) throw std::runtime_error(message); }
template<class C> void append(Bytes& b, const C& x) { b.insert(b.end(),x.begin(),x.end()); }
void put64(Bytes& b,U x) { for(int i=7;i>=0;--i) b.push_back(Byte(x>>(8*i))); }
U read64(const Byte* p) { U x=0; for(int i=0;i<8;i++) x=(x<<8)|p[i]; return x; }
Digest hash(const Bytes& b) { Digest d; SHA256(b.data(),b.size(),d.data()); return d; }
Bytes label(const char* s) { return Bytes(s,s+std::strlen(s)+1); }
template<class C> void randomize(C& x) { check(RAND_bytes(x.data(),int(x.size()))==1,"RAND_bytes"); }
Bytes shake(const Bytes& input,size_t n) {
    Bytes out(n); EVP_MD_CTX* ctx=EVP_MD_CTX_new(); check(ctx!=nullptr,"EVP allocation");
    bool ok=EVP_DigestInit_ex(ctx,EVP_shake256(),nullptr)==1 && EVP_DigestUpdate(ctx,input.data(),input.size())==1 && EVP_DigestFinalXOF(ctx,out.data(),n)==1;
    EVP_MD_CTX_free(ctx); check(ok,"SHAKE256"); return out;
}
struct Reader {
    const Bytes& wire; size_t pos=0;
    const Byte* take(size_t n) { check(n<=wire.size()-pos,"truncated proof"); const Byte* p=wire.data()+pos; pos+=n; return p; }
    template<class C> void into(C& x) { const Byte* p=take(x.size()); std::copy_n(p,x.size(),x.begin()); }
};
struct View { Digest tape{}; Seed share{}; Bytes gates; Digest output{}; };
using Round = std::array<View,3>;
Word constant(U v) { return {v,v,v}; } // XOR of three copies is v.
Word operator^(Word a,const Word& b) { for(int i=0;i<3;i++) a[i]^=b[i]; return a; }
Word rotate(Word a,int n) { for(U& v:a) v=(v>>n)|(v<<(64-n)); return a; }
Word shift(Word a,int n) { for(U& v:a) v>>=n; return a; }

// For c_i = carry word of party i and c_j of its neighbor, the next
// carry is a_i XOR ((a_i XOR b_i) AND (a_i XOR c_i)), evaluated as
// a shared majority gate. After collecting terms, c_i solves
// c_i = (g << 1) XOR ((d << 1) AND (c_i << 1)). Bit zero is public zero.
U opened_carry(U g,U d,bool prefix) {
    if(prefix) {
        U v=g<<1, p=d<<1;
        for(unsigned s=1;s<64;s*=2) { v^=p&(v<<s); p&=p<<s; }
        return v;
    }
    U result=0, incoming=0;
    for(unsigned b=0;b<63;b++) { incoming=((g>>b)&1)^(((d>>b)&1)&incoming); result|=incoming<<(b+1); }
    return result;
}
struct Circuit {
    Round& views; int count; bool prefix; Reader* neighbor; unsigned gate=0;
    std::array<Bytes,3> tapes;
    Circuit(Round& v,int n,bool p,Reader* r):views(v),count(n),prefix(p),neighbor(r) {
        for(int i=0;i<count;i++) { Bytes seed=label("SR1/carry-bench/v1/tape"); append(seed,views[i].tape); tapes[i]=shake(seed,8*GATE_LIMIT); }
    }
    Word evaluate(const Word& a,const Word& b,bool add) {
        check(gate<GATE_LIMIT,"tape exhausted"); Word r{},d{},prop{},base{},out{};
        for(int i=0;i<count;i++) r[i]=read64(tapes[i].data()+8*gate);
        ++gate;
        int active=(count==3)?3:1;
        for(int i=0;i<active;i++) {
            int j=(i+1)%3;
            if(add) {
                prop[i]=a[i]^b[i]; d[i]=prop[i]^(a[j]^b[j]);
                base[i]=a[i]^(d[i]&a[i])^(prop[i]&a[j])^r[i]^r[j];
            } else out[i]=(a[i]&b[i])^(a[i]&b[j])^(a[j]&b[i])^r[i]^r[j];
        }
        if(count==2) {
            out[1]=read64(neighbor->take(8));
            if(add) { check(!(out[1]&1),"invalid carry origin"); out[0]=opened_carry(base[0]^(prop[0]&out[1]),d[0],prefix); }
        } else if(add) {
            for(unsigned bit=0;bit<63;bit++) {
                U mask=U(1)<<bit;
                for(int i=0;i<3;i++) out[i]|=((base[i]^(d[i]&out[i])^(prop[i]&out[(i+1)%3]))&mask)<<1;
            }
        }
        for(int i=0;i<count;i++) put64(views[i].gates,out[i]);
        return add ? a^b^out : out;
    }
    Word plus(const Word& a,const Word& b) { return evaluate(a,b,true); }
    Word both(const Word& a,const Word& b) { return evaluate(a,b,false); }
};
constexpr U K[80]={
0x428a2f98d728ae22ULL,0x7137449123ef65cdULL,0xb5c0fbcfec4d3b2fULL,0xe9b5dba58189dbbcULL,0x3956c25bf348b538ULL,0x59f111f1b605d019ULL,0x923f82a4af194f9bULL,0xab1c5ed5da6d8118ULL,
0xd807aa98a3030242ULL,0x12835b0145706fbeULL,0x243185be4ee4b28cULL,0x550c7dc3d5ffb4e2ULL,0x72be5d74f27b896fULL,0x80deb1fe3b1696b1ULL,0x9bdc06a725c71235ULL,0xc19bf174cf692694ULL,
0xe49b69c19ef14ad2ULL,0xefbe4786384f25e3ULL,0x0fc19dc68b8cd5b5ULL,0x240ca1cc77ac9c65ULL,0x2de92c6f592b0275ULL,0x4a7484aa6ea6e483ULL,0x5cb0a9dcbd41fbd4ULL,0x76f988da831153b5ULL,
0x983e5152ee66dfabULL,0xa831c66d2db43210ULL,0xb00327c898fb213fULL,0xbf597fc7beef0ee4ULL,0xc6e00bf33da88fc2ULL,0xd5a79147930aa725ULL,0x06ca6351e003826fULL,0x142929670a0e6e70ULL,
0x27b70a8546d22ffcULL,0x2e1b21385c26c926ULL,0x4d2c6dfc5ac42aedULL,0x53380d139d95b3dfULL,0x650a73548baf63deULL,0x766a0abb3c77b2a8ULL,0x81c2c92e47edaee6ULL,0x92722c851482353bULL,
0xa2bfe8a14cf10364ULL,0xa81a664bbc423001ULL,0xc24b8b70d0f89791ULL,0xc76c51a30654be30ULL,0xd192e819d6ef5218ULL,0xd69906245565a910ULL,0xf40e35855771202aULL,0x106aa07032bbd1b8ULL,
0x19a4c116b8d2d0c8ULL,0x1e376c085141ab53ULL,0x2748774cdf8eeb99ULL,0x34b0bcb5e19b48a8ULL,0x391c0cb3c5c95a63ULL,0x4ed8aa4ae3418acbULL,0x5b9cca4f7763e373ULL,0x682e6ff3d6b2b8a3ULL,
0x748f82ee5defb2fcULL,0x78a5636f43172f60ULL,0x84c87814a1f0ab72ULL,0x8cc702081a6439ecULL,0x90befffa23631e28ULL,0xa4506cebde82bde9ULL,0xbef9a3f7b2c67915ULL,0xc67178f2e372532bULL,
0xca273eceea26619cULL,0xd186b8c721c0c207ULL,0xeada7dd6cde0eb1eULL,0xf57d4f7fee6ed178ULL,0x06f067aa72176fbaULL,0x0a637dc5a2c898a6ULL,0x113f9804bef90daeULL,0x1b710b35131c471bULL,
0x28db77f523047d84ULL,0x32caab7b40c72493ULL,0x3c9ebe0a15c9bebcULL,0x431d67c49c100d4cULL,0x4cc5d4becb3e42b6ULL,0x597f299cfc657e2aULL,0x5fcb6fab3ad6faecULL,0x6c44198c4a475817ULL};
using Block=std::array<Word,8>;
Block finish_hash(Circuit& c, const Block& msg, Byte pad) {
    std::array<Byte,128> keyblock; keyblock.fill(pad); const char key[]="Bitcoin seed";
    for(size_t j=0;j<sizeof(key)-1;j++) keyblock[j]^=Byte(key[j]);
    SHA512_CTX ctx; check(SHA512_Init(&ctx)==1,"SHA512 IV"); SHA512_Transform(&ctx,keyblock.data());
    Block s; for(int i=0;i<8;i++) s[i]=constant(ctx.h[i]);
    std::array<Word,80> w{}; std::copy(msg.begin(),msg.end(),w.begin()); w[8]=constant(U(1)<<63); w[15]=constant(1536);
    for(int i=16;i<80;i++) {
        Word x=w[i-15], y=w[i-2]; Word lo=rotate(x,1)^rotate(x,8)^shift(x,7), hi=rotate(y,19)^rotate(y,61)^shift(y,6);
        Word t=c.plus(w[i-16],lo); t=c.plus(t,w[i-7]); w[i]=c.plus(t,hi);
    }
    for(int i=0;i<80;i++) {
        Word big_e=rotate(s[4],14)^rotate(s[4],18)^rotate(s[4],41);
        Word choose=s[6]^c.both(s[4],s[5]^s[6]);
        Word t=c.plus(s[7],big_e); t=c.plus(t,choose); t=c.plus(t,constant(K[i])); t=c.plus(t,w[i]);
        Word maj=s[0]^c.both(s[0]^s[1],s[0]^s[2]);
        Word u=c.plus(rotate(s[0],28)^rotate(s[0],34)^rotate(s[0],39),maj);
        Word e=c.plus(s[3],t); Word a=c.plus(t,u); s={a,s[0],s[1],s[2],e,s[4],s[5],s[6]};
    }
    for(int i=0;i<8;i++) s[i]=c.plus(s[i],constant(ctx.h[i]));
    return s;
}
void simulate(Round& v,int n,bool fast,Reader* reader) {
    Circuit c(v,n,fast,reader); Block seed{};
    for(int i=0;i<n;i++) for(int j=0;j<8;j++) seed[j][i]=read64(v[i].share.data()+8*j);
    auto inner=finish_hash(c,seed,0x36); auto outer=finish_hash(c,inner,0x5c);
    for(int i=0;i<n;i++) { Bytes raw; for(int j=4;j<8;j++) put64(raw,outer[j][i]); std::copy(raw.begin(),raw.end(),v[i].output.begin()); }
}
Digest commit(unsigned t,int id,const View& v) {
    Bytes b=label("SR1/carry-bench/v1/view"); put64(b,t); b.push_back(Byte(id)); append(b,v.tape); append(b,v.share); append(b,v.gates); append(b,v.output); return hash(b);
}
Bytes statement(const Digest& cc,const Digest& payment) {
    Bytes b=label("SR1/carry-bench/v1/fs"); put64(b,REPS); append(b,cc); append(b,payment); return b;
}
Bytes trits(const Digest& digest) {
    Bytes b=label("SR1/carry-bench/v1/open"); append(b,digest); Bytes out;
    for(Byte x:shake(b,2*REPS+64)) if(x<255) { out.push_back(x%3); if(out.size()==REPS) return out; }
    throw std::runtime_error("challenge expansion exhausted");
}
Bytes prove(const Seed& secret,const Digest& cc,const Digest& payment) {
    std::vector<Round> rounds(REPS); Bytes transcript=statement(cc,payment);
    for(unsigned t=0;t<REPS;t++) {
        auto& v=rounds[t]; for(auto& p:v) randomize(p.tape); randomize(v[0].share); randomize(v[1].share);
        for(size_t j=0;j<secret.size();j++) v[2].share[j]=secret[j]^v[0].share[j]^v[1].share[j];
        simulate(v,3,false,nullptr);
        for(size_t j=0;j<cc.size();j++) check((v[0].output[j]^v[1].output[j]^v[2].output[j])==cc[j],"OpenSSL HMAC oracle mismatch");
        for(int i=0;i<3;i++) { append(transcript,commit(t,i,v[i])); append(transcript,v[i].output); }
    }
    Digest fs=hash(transcript); Bytes opened=trits(fs), wire; append(wire,fs);
    for(unsigned t=0;t<REPS;t++) {
        auto& v=rounds[t]; int i=opened[t],j=(i+1)%3,k=(i+2)%3;
        append(wire,commit(t,k,v[k])); append(wire,v[i].tape); append(wire,v[i].share); append(wire,v[j].tape); append(wire,v[j].share); append(wire,v[j].gates);
    }
    return wire;
}
bool verify(const Bytes& wire,const Digest& cc,const Digest& payment,bool prefix) {
    try {
        Reader reader{wire}; Digest fs; reader.into(fs); Bytes opened=trits(fs), transcript=statement(cc,payment);
        for(unsigned t=0;t<REPS;t++) {
            Round v{}; std::array<Digest,3> commits{},outputs{}; int i=opened[t],j=(i+1)%3,k=(i+2)%3;
            reader.into(commits[k]); for(int p=0;p<2;p++) { reader.into(v[p].tape); reader.into(v[p].share); }
            simulate(v,2,prefix,&reader); commits[i]=commit(t,i,v[0]); commits[j]=commit(t,j,v[1]); outputs[i]=v[0].output; outputs[j]=v[1].output;
            for(size_t b=0;b<cc.size();b++) outputs[k][b]=cc[b]^outputs[i][b]^outputs[j][b];
            for(int id=0;id<3;id++) { append(transcript,commits[id]); append(transcript,outputs[id]); }
        }
        return reader.pos==wire.size() && hash(transcript)==fs;
    } catch(const std::runtime_error&) { return false; }
}
Digest hmac_cc(const Seed& seed) {
    Byte full[64]; unsigned len=0; const char key[]="Bitcoin seed";
    check(HMAC(EVP_sha512(),key,sizeof(key)-1,seed.data(),seed.size(),full,&len)!=nullptr && len==64,"HMAC"); Digest cc; std::copy_n(full+32,32,cc.begin()); return cc;
}
U cpu_ns() { timespec t{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock"); return U(t.tv_sec)*1000000000+t.tv_nsec; }
int pin() {
    cpu_set_t allowed; CPU_ZERO(&allowed); check(sched_getaffinity(0,sizeof(allowed),&allowed)==0,"get affinity");
    for(int i=0;i<CPU_SETSIZE;i++) if(CPU_ISSET(i,&allowed)) { CPU_ZERO(&allowed); CPU_SET(i,&allowed); check(sched_setaffinity(0,sizeof(allowed),&allowed)==0,"pin"); return i; }
    throw std::runtime_error("no available CPU");
}
int main() { try {
    int cpu=pin(); Seed seed; randomize(seed); Digest cc=hmac_cc(seed), payment; randomize(payment); // Opaque public 32-byte digest fixture.
    std::vector<Bytes> proofs; for(int i=0;i<2;i++) proofs.push_back(prove(seed,cc,payment));
    check(proofs[0]!=proofs[1] && proofs[0].size()==proofs[1].size(),"fresh proof control");
    for(bool fast:{false,true}) {
        const Bytes& wire=proofs[0]; Digest changed=payment; changed[0]^=1; check(!verify(wire,cc,changed,fast),"accepted changed payment");
        changed=cc; changed.back()^=1; check(!verify(wire,changed,payment,fast),"accepted changed chain code");
        // FS digest, hidden commitment, first tape seed, first input share and neighbor gate data.
        for(size_t pos:std::array<size_t,5>{0,32,64,96,wire.size()-1}) { Bytes bad=wire; bad[pos]^=2; check(!verify(bad,cc,payment,fast),"accepted changed wire"); }
        Bytes bad=wire; bad.pop_back(); check(!verify(bad,cc,payment,fast),"accepted truncation"); bad=wire; bad.push_back(0); check(!verify(bad,cc,payment,fast),"accepted trailing byte");
        for(auto& proof:proofs) check(verify(proof,cc,payment,fast),"honest proof rejected");
    }
    std::cout<<"{\"status\":\"PASS\",\"cpu\":"<<cpu<<",\"repetitions\":"<<REPS<<",\"tape_bytes_expanded_per_open_party\":"<<8*GATE_LIMIT<<",\"proof_bytes\":"<<proofs[0].size()<<",\"rows\":[";
    for(int pair=0;pair<8;pair++) {
        int which=pair%2; bool fast_first=((pair/2+which)%2)!=0; U ns[2]{};
        for(bool fast:{fast_first,!fast_first}) { U start=cpu_ns(); bool ok=verify(proofs[which],cc,payment,fast); ns[fast]=cpu_ns()-start; check(ok,"timed verification failed"); }
        if(pair) std::cout<<',';
        std::cout<<"{\"proof\":"<<which<<",\"pair\":"<<pair<<",\"prefix_first\":"<<(fast_first?"true":"false")<<",\"serial_thread_ns\":"<<ns[0]<<",\"prefix_thread_ns\":"<<ns[1]<<'}';
    }
    std::cout<<"]}\n"; return 0;
} catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; } }
