// Research benchmark for a narrow SR-1 relation. All wallet data are synthetic.
// Prove knowledge of s such that right256(HMAC-SHA512("Bitcoin seed",s)) = anchor.
// This fixture supplies the anchor externally. It does not authenticate an HD path.
// Each Fiat-Shamir repetition closes one of three cyclic MPC views. The verifier
// reconstructs the first opened view using the second view's nonlinear gate log.
// No seed, master scalar, proof, or signing material is written to the dataset.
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
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint64_t;
using B = std::vector<unsigned char>;
using W = std::array<U,3>;
using Block = std::array<W,8>;
constexpr int reps = 383;
void check(bool ok,const char* msg){if(!ok) throw std::runtime_error(msg);}
void append(B& a,const B& b){a.insert(a.end(),b.begin(),b.end());}
B ascii(const std::string& s){return B(s.begin(),s.end());}
B random_bytes(size_t n){B x(n);check(RAND_bytes(x.data(),int(n))==1,"RAND_bytes");return x;}
B digest(const EVP_MD* md,const B& b){B h(EVP_MAX_MD_SIZE);unsigned n=0;check(EVP_Digest(b.data(),b.size(),h.data(),&n,md,nullptr)==1,"digest");h.resize(n);return h;}
B shake(const B& b,size_t n){B result(n);EVP_MD_CTX* c=EVP_MD_CTX_new();check(c!=nullptr,"XOF allocation");bool ok=EVP_DigestInit_ex(c,EVP_shake256(),nullptr)==1 && EVP_DigestUpdate(c,b.data(),b.size())==1 && EVP_DigestFinalXOF(c,result.data(),n)==1;EVP_MD_CTX_free(c);check(ok,"SHAKE256");return result;}
void le(B& v,U x,int n){for(int i=0;i<n;++i){v.push_back(x&255);x>>=8;}}
void word(B& b,U x){for(int j=7;j>=0;--j)b.push_back(static_cast<unsigned char>(x>>(8*j)));}
U readword(const unsigned char* p){U x=0;for(int i=0;i<8;++i)x=(x<<8)|p[i];return x;}
struct Reader{const B& data;size_t pos=0;B take(size_t n){check(pos<=data.size() && n<=data.size()-pos,"short proof");B b(data.begin()+pos,data.begin()+pos+n);pos+=n;return b;}};
B sha256(const B& b){return digest(EVP_sha256(),b);}
B tagged(const std::string& tag,const B& msg){B h=sha256(ascii(tag)),b=h;append(b,h);append(b,msg);return sha256(b);}
// One synthetic native Taproot input/output pair. SIGHASH_SINGLE|ANYONECANPAY,
// key path, no annex. All amount arguments are fixture values in satoshis.
B spend_digest(U payment){const unsigned char gx[]={0x79,0xbe,0x66,0x7e,0xf9,0xdc,0xbb,0xac,0x55,0xa0,0x62,0x95,0xce,0x87,0x0b,0x07,0x02,0x9b,0xfc,0xdb,0x2d,0xce,0x28,0xd9,0x59,0xf2,0x81,0x5b,0x16,0xf8,0x17,0x98};B script{34,0x51,32};script.insert(script.end(),gx,gx+32);B out;le(out,payment,8);append(out,script);B msg{0,0x83};le(msg,2,4);le(msg,0,4);msg.push_back(0);append(msg,sha256(ascii("SR1 synthetic outpoint")));le(msg,0,4);le(msg,100000,8);append(msg,script);le(msg,0xfffffffd,4);append(msg,sha256(out));return tagged("TapSighash",msg);}
W linear(W a,W b){return {a[0]^b[0],a[1]^b[1],a[2]^b[2]};}
W left(W a,int n){for(auto& x:a)x<<=n;return a;}
W right(W a,int n){for(auto& x:a)x>>=n;return a;}
W rot(W a,int n){for(auto& x:a)x=(x>>n)|(x<<(64-n));return a;}
W bits(W a,U mask){for(auto& x:a)x&=mask;return a;}
W pub(U x){return {x,x,x};} // XOR of three identical shares is the public word.
W sig(W x,int a,int b,int c,bool shift=false){return linear(linear(rot(x,a),rot(x,b)),shift?right(x,c):rot(x,c));}

struct Circuit{
    bool carry, counting, replay;size_t pos=0;std::array<B,3> tapes,logs;B supplied;
    Circuit(bool mode,bool count,bool verify):carry(mode),counting(count),replay(verify){}
    void start(const std::array<B,3>& seeds,size_t count){for(int i=0;i<(replay?2:3);++i){B label=ascii("Sitoshi/SR1/carry-view/tape/v1");append(label,seeds[i]);tapes[i]=shake(label,count*8);logs[i].reserve(count*8);}}
    W masks(){W r{};for(int i=0;i<(replay?2:3);++i){check(pos<tapes[i].size()/8,"tape exhausted");r[i]=readword(tapes[i].data()+8*pos);}return r;}
    W product(W a,W b,W r,U neighbor)const{W y{};for(int i=0;i<(replay?1:3);++i){int j=(i+1)%3;y[i]=(a[i]&b[i])^(a[i]&b[j])^(a[j]&b[i])^r[i]^r[j];}if(replay)y[1]=neighbor;return y;}
    U neighbor()const{if(!replay)return 0;check(pos<supplied.size()/8,"missing neighbor word");return readword(supplied.data()+8*pos);}
    void record(W y){for(int i=0;i<(replay?2:3);++i)word(logs[i],y[i]);++pos;}
    W land(W a,W b){if(counting){++pos;return {};}W y=product(a,b,masks(),neighbor());record(y);return y;}
    W add(W a,W b){W p=linear(a,b);if(!carry){W prop=p,g=land(a,b);for(int d=1;d<64;d*=2){g=linear(g,land(prop,left(g,d)));if(d<32)prop=land(prop,left(prop,d));}return linear(p,left(g,1));}
        if(counting){++pos;return {};}W coins=masks(),log{},incoming{},sum=p;U next=neighbor();check(!replay || (next>>63)==0,"carry padding");
        // Majority(a,b,c) = a XOR ((a XOR b) AND (a XOR c)). At bit k,
        // only bit k of the random tape and neighbor log belongs to this gate.
        for(int k=0;k<63;++k){U mask=U(1)<<k;W gate=bits(product(p,linear(a,incoming),coins,next),mask);log=linear(log,gate);incoming=left(bits(linear(a,gate),mask),1);sum=linear(sum,incoming);}record(log);return sum;
    }
};
const U K[]={
0x428a2f98d728ae22ULL,0x7137449123ef65cdULL,0xb5c0fbcfec4d3b2fULL,0xe9b5dba58189dbbcULL,0x3956c25bf348b538ULL,0x59f111f1b605d019ULL,0x923f82a4af194f9bULL,0xab1c5ed5da6d8118ULL,0xd807aa98a3030242ULL,0x12835b0145706fbeULL,0x243185be4ee4b28cULL,0x550c7dc3d5ffb4e2ULL,0x72be5d74f27b896fULL,0x80deb1fe3b1696b1ULL,0x9bdc06a725c71235ULL,0xc19bf174cf692694ULL,
0xe49b69c19ef14ad2ULL,0xefbe4786384f25e3ULL,0x0fc19dc68b8cd5b5ULL,0x240ca1cc77ac9c65ULL,0x2de92c6f592b0275ULL,0x4a7484aa6ea6e483ULL,0x5cb0a9dcbd41fbd4ULL,0x76f988da831153b5ULL,0x983e5152ee66dfabULL,0xa831c66d2db43210ULL,0xb00327c898fb213fULL,0xbf597fc7beef0ee4ULL,0xc6e00bf33da88fc2ULL,0xd5a79147930aa725ULL,0x06ca6351e003826fULL,0x142929670a0e6e70ULL,
0x27b70a8546d22ffcULL,0x2e1b21385c26c926ULL,0x4d2c6dfc5ac42aedULL,0x53380d139d95b3dfULL,0x650a73548baf63deULL,0x766a0abb3c77b2a8ULL,0x81c2c92e47edaee6ULL,0x92722c851482353bULL,0xa2bfe8a14cf10364ULL,0xa81a664bbc423001ULL,0xc24b8b70d0f89791ULL,0xc76c51a30654be30ULL,0xd192e819d6ef5218ULL,0xd69906245565a910ULL,0xf40e35855771202aULL,0x106aa07032bbd1b8ULL,
0x19a4c116b8d2d0c8ULL,0x1e376c085141ab53ULL,0x2748774cdf8eeb99ULL,0x34b0bcb5e19b48a8ULL,0x391c0cb3c5c95a63ULL,0x4ed8aa4ae3418acbULL,0x5b9cca4f7763e373ULL,0x682e6ff3d6b2b8a3ULL,0x748f82ee5defb2fcULL,0x78a5636f43172f60ULL,0x84c87814a1f0ab72ULL,0x8cc702081a6439ecULL,0x90befffa23631e28ULL,0xa4506cebde82bde9ULL,0xbef9a3f7b2c67915ULL,0xc67178f2e372532bULL,
0xca273eceea26619cULL,0xd186b8c721c0c207ULL,0xeada7dd6cde0eb1eULL,0xf57d4f7fee6ed178ULL,0x06f067aa72176fbaULL,0x0a637dc5a2c898a6ULL,0x113f9804bef90daeULL,0x1b710b35131c471bULL,0x28db77f523047d84ULL,0x32caab7b40c72493ULL,0x3c9ebe0a15c9bebcULL,0x431d67c49c100d4cULL,0x4cc5d4becb3e42b6ULL,0x597f299cfc657e2aULL,0x5fcb6fab3ad6faecULL,0x6c44198c4a475817ULL};
Block midstate(unsigned pad){unsigned char block[128];std::memset(block,pad,sizeof(block));for(size_t i=0;i<12;++i)block[i]^=static_cast<unsigned char>("Bitcoin seed"[i]);SHA512_CTX c;check(SHA512_Init(&c)==1 && SHA512_Update(&c,block,sizeof(block))==1,"HMAC prefix");Block s;for(int i=0;i<8;++i)s[i]=pub(c.h[i]);return s;}
Block compress(Circuit& c,Block in,Block base){std::array<W,80> w{};std::copy(in.begin(),in.end(),w.begin());w[8]=pub(U(1)<<63);w[15]=pub(1536);for(int i=16;i<80;++i){W x=c.add(w[i-16],sig(w[i-15],1,8,7,true));W y=c.add(w[i-7],sig(w[i-2],19,61,6,true));w[i]=c.add(x,y);}Block s=base;for(int i=0;i<80;++i){auto [a,b,d,e,f,g,h,j]=s;W ch=linear(h,c.land(f,linear(g,h)));W maj=linear(a,c.land(linear(a,b),linear(a,d)));W t=c.add(j,sig(f,14,18,41));t=c.add(t,ch);t=c.add(t,pub(K[i]));t=c.add(t,w[i]);W u=c.add(sig(a,28,34,39),maj);W newa=c.add(t,u);W newe=c.add(e,t);s={newa,a,b,d,newe,f,g,h};}for(int i=0;i<8;++i)s[i]=c.add(s[i],base[i]);return s;}
using Trio=std::array<B,3>;
Trio run(Circuit& c,const Trio& inputs){static const Block inner=midstate(0x36),outer=midstate(0x5c);Block s{};for(int i=0;i<(c.replay?2:3);++i)for(int j=0;j<8;++j)s[j][i]=readword(inputs[i].data()+8*j);s=compress(c,compress(c,s,inner),outer);Trio out;for(int i=0;i<(c.replay?2:3);++i)for(int j=4;j<8;++j)word(out[i],s[j][i]);return out;}
B bx(B a,const B& b){check(a.size()==b.size(),"XOR length");for(size_t i=0;i<a.size();++i)a[i]^=b[i];return a;}
B anchor_for(const B& seed){unsigned char out[64];unsigned n=0;check(HMAC(EVP_sha512(),"Bitcoin seed",12,seed.data(),seed.size(),out,&n)!=nullptr && n==64,"HMAC oracle");return B(out+32,out+64);}
size_t logwords(bool carry){Circuit c(carry,true,false);Trio inputs{B(64),B(64),B(64)};run(c,inputs);return c.pos;}
B commitment(int round,int party,const B& seed,const B& input,const B& log){B b=ascii("Sitoshi/SR1/carry-view/commit/v1");le(b,round,4);b.push_back(party);append(b,seed);append(b,input);append(b,log);return digest(EVP_sha384(),b);}
B initial(bool mode,const B& anchor,U payment){B b=ascii("Sitoshi/SR1/chain-code-MPC/v1");b.push_back(mode);le(b,reps,4);append(b,anchor);append(b,spend_digest(payment));return b;}
std::vector<int> trits(const B& root){std::vector<int> out;for(unsigned counter=0;out.size()<reps;++counter){B b=ascii("Sitoshi/SR1/trits/v1");append(b,root);le(b,counter,4);for(auto x:shake(b,128)){if(x<255)out.push_back(x%3);if(out.size()==reps)break;}}return out;}
struct Round{Trio seed,input,com,log;};
B prove(bool mode,size_t words,const B& secret,const B& anchor,U payment){std::vector<Round> rounds(reps);B transcript=initial(mode,anchor,payment);for(int k=0;k<reps;++k){auto& r=rounds[k];for(auto& s:r.seed)s=random_bytes(32);r.input[0]=random_bytes(64);r.input[1]=random_bytes(64);r.input[2]=bx(bx(secret,r.input[0]),r.input[1]);Circuit c(mode,false,false);c.start(r.seed,words);auto out=run(c,r.input);check(c.pos==words && bx(bx(out[0],out[1]),out[2])==anchor,"MPC / OpenSSL divergence");r.log=std::move(c.logs);for(int i=0;i<3;++i){r.com[i]=commitment(k,i,r.seed[i],r.input[i],r.log[i]);append(transcript,r.com[i]);append(transcript,out[i]);}}
    B root=digest(EVP_sha384(),transcript),wire=root;auto challenges=trits(root);for(int k=0;k<reps;++k){auto& r=rounds[k];int a=challenges[k],b=(a+1)%3,h=(a+2)%3;append(wire,r.com[h]);for(int p:{a,b}){append(wire,r.seed[p]);append(wire,r.input[p]);}append(wire,r.log[b]);}return wire;
}
bool verify(bool mode,size_t words,const B& wire,const B& anchor,U payment){if(anchor.size()!=32 || wire.size()!=48+reps*(48+2*(32+64)+8*words))return false;Reader rd{wire};B root=rd.take(48),transcript=initial(mode,anchor,payment);auto challenges=trits(root);for(int k=0;k<reps;++k){int a=challenges[k],b=(a+1)%3,h=(a+2)%3;Trio com,out,seed,input;com[h]=rd.take(48);for(int i=0;i<2;++i){seed[i]=rd.take(32);input[i]=rd.take(64);}Circuit c(mode,false,true);c.supplied=rd.take(8*words);c.start(seed,words);auto opened=run(c,input);check(c.pos==words,"verifier word count");out[a]=opened[0];out[b]=opened[1];out[h]=bx(bx(anchor,out[a]),out[b]);for(int i=0;i<2;++i)com[(a+i)%3]=commitment(k,(a+i)%3,seed[i],input[i],c.logs[i]);for(int i=0;i<3;++i){append(transcript,com[i]);append(transcript,out[i]);}}return rd.pos==wire.size() && digest(EVP_sha384(),transcript)==root;}
U thread_ns(){timespec t{};check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");return U(t.tv_sec)*1000000000+t.tv_nsec;}
int main(){try{cpu_set_t set;CPU_ZERO(&set);check(sched_getaffinity(0,sizeof(set),&set)==0,"get affinity");int cpu=0;while(cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&set))++cpu;check(cpu<CPU_SETSIZE,"empty affinity");CPU_ZERO(&set);CPU_SET(cpu,&set);check(sched_setaffinity(0,sizeof(set),&set)==0,"pin CPU");const std::array<size_t,2> counts{logwords(false),logwords(true)};check(counts[1]<counts[0],"carry log did not shrink");
    B seed(64);for(unsigned i=0;i<64;++i)seed[i]=i;B anchor=anchor_for(seed);constexpr U payment=99000;std::array<B,2> previous_root;
    for(int trial=0;trial<4;++trial){for(int step=0;step<2;++step){bool mode=(trial+step)%2;size_t n=counts[mode];U start=thread_ns();B wire=prove(mode,n,seed,anchor,payment);U built=thread_ns();check(verify(mode,n,wire,anchor,payment),"valid proof rejected");U verified=thread_ns();B root(wire.begin(),wire.begin()+48);check(root!=previous_root[mode],"repeated randomized transcript");previous_root[mode]=root;
        if(trial==0){check(!verify(mode,n,wire,anchor,payment-1),"wrong spend accepted");B wrong=anchor;wrong.back()^=1;check(!verify(mode,n,wire,wrong,payment),"wrong chain code accepted");wire.back()^=1;check(!verify(mode,n,wire,anchor,payment),"changed gate accepted");wire.back()^=1;wire.push_back(0);check(!verify(mode,n,wire,anchor,payment),"trailing byte accepted");wire.resize(wire.size()-2);check(!verify(mode,n,wire,anchor,payment),"truncation accepted");wire.push_back(0);}
        std::cout<<"{\"trial\":"<<trial<<",\"order\":"<<step<<",\"adder\":\""<<(mode?"packed_ripple":"parallel_prefix")<<"\",\"cpu\":"<<cpu<<",\"repetitions\":"<<reps<<",\"view_words\":"<<n<<",\"proof_bytes\":"<<wire.size()<<",\"prove_thread_ns\":"<<built-start<<",\"verify_thread_ns\":"<<verified-built<<",\"negative_controls_passed\":"<<(trial==0?5:0)<<"}\n";
    }}return 0;}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}}
