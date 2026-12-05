// Measure the private HMAC step of BIP-32 CKDpriv for hardened sibling accounts.
// Bit 0 of a wire is its value. Bit 1 marks a private wire, independently of value.
// Count binary AND gates after public-constant folding. XOR and NOT are free in
// this cost model. CPU timings measure this evaluator, including gate counting.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <vector>
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>

using Byte = uint8_t;
using Word = std::array<Byte,64>;
using State = std::array<Word,8>;
using Block = std::array<Word,16>;
using Digest = std::array<Byte,64>;
using Key = std::array<Byte,32>;
struct Parent { Key scalar, chain; };

void check(bool ok, const char* message) { if (!ok) throw std::runtime_error(message); }

constexpr uint64_t IV[8] = {
  0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,
  0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179};
constexpr uint64_t K[80] = {
  0x428a2f98d728ae22,0x7137449123ef65cd,0xb5c0fbcfec4d3b2f,0xe9b5dba58189dbbc,
  0x3956c25bf348b538,0x59f111f1b605d019,0x923f82a4af194f9b,0xab1c5ed5da6d8118,
  0xd807aa98a3030242,0x12835b0145706fbe,0x243185be4ee4b28c,0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f,0x80deb1fe3b1696b1,0x9bdc06a725c71235,0xc19bf174cf692694,
  0xe49b69c19ef14ad2,0xefbe4786384f25e3,0x0fc19dc68b8cd5b5,0x240ca1cc77ac9c65,
  0x2de92c6f592b0275,0x4a7484aa6ea6e483,0x5cb0a9dcbd41fbd4,0x76f988da831153b5,
  0x983e5152ee66dfab,0xa831c66d2db43210,0xb00327c898fb213f,0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2,0xd5a79147930aa725,0x06ca6351e003826f,0x142929670a0e6e70,
  0x27b70a8546d22ffc,0x2e1b21385c26c926,0x4d2c6dfc5ac42aed,0x53380d139d95b3df,
  0x650a73548baf63de,0x766a0abb3c77b2a8,0x81c2c92e47edaee6,0x92722c851482353b,
  0xa2bfe8a14cf10364,0xa81a664bbc423001,0xc24b8b70d0f89791,0xc76c51a30654be30,
  0xd192e819d6ef5218,0xd69906245565a910,0xf40e35855771202a,0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8,0x1e376c085141ab53,0x2748774cdf8eeb99,0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63,0x4ed8aa4ae3418acb,0x5b9cca4f7763e373,0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc,0x78a5636f43172f60,0x84c87814a1f0ab72,0x8cc702081a6439ec,
  0x90befffa23631e28,0xa4506cebde82bde9,0xbef9a3f7b2c67915,0xc67178f2e372532b,
  0xca273eceea26619c,0xd186b8c721c0c207,0xeada7dd6cde0eb1e,0xf57d4f7fee6ed178,
  0x06f067aa72176fba,0x0a637dc5a2c898a6,0x113f9804bef90dae,0x1b710b35131c471b,
  0x28db77f523047d84,0x32caab7b40c72493,0x3c9ebe0a15c9bebc,0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6,0x597f299cfc657e2a,0x5fcb6fab3ad6faec,0x6c44198c4a475817};

Word constant(uint64_t v) {
  Word w{};
  for (unsigned i=0;i<64;++i) w[i]=(v>>i)&1;
  return w;
}
State initial() {
  State s{};
  for (int i=0;i<8;++i) s[i]=constant(IV[i]);
  return s;
}
Byte bx(Byte a, Byte b) { return ((a^b)&1) | ((a|b)&2); }
Word sigma(const Word& w, unsigned a, unsigned b, unsigned c, bool shift=false) {
  Word out{};
  for (unsigned i=0;i<64;++i) {
    Byte last=(shift && i+c>=64) ? 0 : w[(i+c)%64];
    out[i]=bx(bx(w[(i+a)%64],w[(i+b)%64]),last);
  }
  return out;
}
struct Circuit {
  uint64_t gates=0;
  Byte band(Byte a, Byte b) {
    if (a<2) return a ? b : 0;
    if (b<2) return b ? a : 0;
    ++gates;
    return 2 | (a&b&1);
  }
  Word add(const Word& a, const Word& b) {
    Word out{};
    Byte carry=0;
    for (unsigned i=0;i<64;++i) {
      Byte ab=bx(a[i],b[i]);
      out[i]=bx(ab,carry);
      if (i<63) carry=bx(a[i],band(ab,bx(a[i],carry)));
    }
    return out;
  }
  // A split before round 16 only needs the original sixteen message words.
  State rounds(State s, const Block& block, unsigned first, unsigned end) {
    check(first<16 && first<=end && end<=80,"invalid round slice");
    std::array<Word,80> w;
    std::copy(block.begin(),block.end(),w.begin());
    for (unsigned t=first;t<end;++t) {
      if (t>=16) {
        auto lo=sigma(w[t-15],1,8,7,true), hi=sigma(w[t-2],19,61,6,true);
        w[t]=add(add(w[t-16],lo),add(w[t-7],hi));
      }
      Word ch{},maj{};
      for (unsigned i=0;i<64;++i) {
        ch[i]=bx(s[6][i],band(s[4][i],bx(s[5][i],s[6][i])));
        maj[i]=bx(s[0][i],band(bx(s[0][i],s[1][i]),bx(s[0][i],s[2][i])));
      }
      Word t1=add(add(s[7],sigma(s[4],14,18,41)),add(ch,add(constant(K[t]),w[t])));
      Word t2=add(sigma(s[0],28,34,39),maj);
      s={add(t1,t2),s[0],s[1],s[2],add(s[3],t1),s[4],s[5],s[6]};
    }
    return s;
  }
  State finish(const State& start, State work) {
    for (int i=0;i<8;++i) work[i]=add(start[i],work[i]);
    return work;
  }
  State compress(const State& start, const Block& b) {
    return finish(start,rounds(start,b,0,80));
  }
};

void put(Block& b, unsigned pos, Byte value, bool secret=false) {
  unsigned offset=8*(7-pos%8);
  for (unsigned bit=0;bit<8;++bit) b[pos/8][offset+bit]=((value>>bit)&1) | (secret?2:0);
}
Block pad(const Key& chain, Byte x) {
  Block b{};
  for (unsigned i=0;i<128;++i) put(b,i,i<32 ? chain[i]^x : x,i<32);
  return b;
}
Block final_block(unsigned payload_bytes) {
  check(payload_bytes<112,"fixture needs one final block");
  Block b{};
  put(b,payload_bytes,0x80);
  b[15]=constant(8*(128+payload_bytes));
  return b;
}
Block inner_tail(const Key& scalar, uint32_t index) {
  Block b=final_block(37);
  for (unsigned i=0;i<32;++i) put(b,1+i,scalar[i],true);
  for (unsigned i=0;i<4;++i) put(b,33+i,Byte(index>>(24-8*i)));
  return b;
}
Digest unpack(const State& s) {
  Digest d{};
  for (unsigned i=0;i<64;++i) for (unsigned j=0;j<8;++j)
    d[i]|=(s[i/8][8*(7-i%8)+j]&1)<<j;
  return d;
}

enum Profile { Independent, SharedPads, SharedPrefix };
const char* names[]={"independent","shared_pads","shared_pads_and_rounds_0_to_3"};
struct Result {
  std::vector<Digest> digests;
  uint64_t gates=0, pad_cost=0, prefix_cost=0;
};
Result evaluate(const Parent& p, const std::vector<uint32_t>& indices, Profile profile) {
  Circuit c;
  Result result;
  result.digests.reserve(indices.size());
  State iv=initial(),inner{},outer{},prefix{};
  Block ipad=pad(p.chain,0x36),opad=pad(p.chain,0x5c);
  for (size_t i=0;i<indices.size();++i) {
    if (i==0 || profile==Independent) {
      uint64_t before=c.gates;
      inner=c.compress(iv,ipad);
      outer=c.compress(iv,opad);
      if (i==0) result.pad_cost=c.gates-before;
    }
    Block tail=inner_tail(p.scalar,indices[i]);
    if (i==0 || profile!=SharedPrefix) {
      uint64_t before=c.gates;
      prefix=c.rounds(inner,tail,0,4);
      if (i==0) result.prefix_cost=c.gates-before;
    }
    State digest=c.finish(inner,c.rounds(prefix,tail,4,80));
    Block last=final_block(64);
    std::copy(digest.begin(),digest.end(),last.begin());
    result.digests.push_back(unpack(c.compress(outer,last)));
  }
  result.gates=c.gates;
  return result;
}

Digest reference_mac(const Byte* key, size_t klen, const Byte* msg, size_t mlen) {
  Digest result{};
  unsigned len=0;
  check(HMAC(EVP_sha512(),key,int(klen),msg,mlen,result.data(),&len)!=nullptr && len==64,"OpenSSL HMAC failed");
  return result;
}
Digest reference_child(const Parent& p, uint32_t index) {
  check(index>=0x80000000U,"expected hardened index");
  std::array<Byte,37> msg{};
  std::copy(p.scalar.begin(),p.scalar.end(),msg.begin()+1);
  for (unsigned i=0;i<4;++i) msg[36-i]=Byte(index>>(8*i));
  return reference_mac(p.chain.data(),32,msg.data(),msg.size());
}
using Big=std::unique_ptr<BIGNUM,decltype(&BN_free)>;
Parent fixture(unsigned id) {
  Digest seed{};
  for (unsigned i=0;i<64;++i) seed[i]=Byte(id ? 63-i : i);
  constexpr Byte label[]={'B','i','t','c','o','i','n',' ','s','e','e','d'};
  Digest d=reference_mac(label,sizeof(label),seed.data(),seed.size());
  Parent p{};
  std::copy_n(d.begin(),32,p.scalar.begin());
  std::copy_n(d.begin()+32,32,p.chain.begin());
  BIGNUM* raw_order=nullptr;
  check(BN_hex2bn(&raw_order,"FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141")==64,"curve order");
  Big order(raw_order,BN_free);
  std::unique_ptr<BN_CTX,decltype(&BN_CTX_free)> ctx(BN_CTX_new(),BN_CTX_free);
  check(bool(ctx),"BN context");
  for (uint32_t index : {0x80000056U,0x80000000U}) {
    d=reference_child(p,index);
    Big k(BN_bin2bn(p.scalar.data(),32,nullptr),BN_free), tweak(BN_bin2bn(d.data(),32,nullptr),BN_free);
    check(k && tweak && !BN_is_zero(k.get()) && BN_cmp(k.get(),order.get())<0 && BN_cmp(tweak.get(),order.get())<0,"invalid fixture scalar");
    check(BN_mod_add(k.get(),k.get(),tweak.get(),order.get(),ctx.get())==1 && !BN_is_zero(k.get()),"CKDpriv add");
    check(BN_bn2binpad(k.get(),p.scalar.data(),32)==32,"scalar encoding");
    std::copy_n(d.begin()+32,32,p.chain.begin());
  }
  return p;
}
uint64_t thread_ns() {
  timespec t{};
  check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
  return uint64_t(t.tv_sec)*1000000000+t.tv_nsec;
}
int pin_cpu() {
  cpu_set_t allowed,one;
  check(sched_getaffinity(0,sizeof(allowed),&allowed)==0,"read CPU affinity");
  for (int i=0;i<CPU_SETSIZE;++i) if (CPU_ISSET(i,&allowed)) {
    CPU_ZERO(&one); CPU_SET(i,&one);
    check(sched_setaffinity(0,sizeof(one),&one)==0,"pin CPU");
    return i;
  }
  throw std::runtime_error("empty CPU affinity");
}
std::string digest_id(const std::vector<Digest>& outputs) {
  std::vector<Byte> bytes;
  for (const auto& d:outputs) bytes.insert(bytes.end(),d.begin(),d.end());
  std::array<Byte,32> h{};
  check(SHA256(bytes.data(),bytes.size(),h.data())!=nullptr,"SHA256");
  std::ostringstream out;
  for (Byte x:h) out<<std::hex<<std::setfill('0')<<std::setw(2)<<unsigned(x);
  return out.str();
}
void benchmark(unsigned id, const Parent& p, const std::vector<uint32_t>& indices) {
  std::vector<Digest> expected;
  for (auto i:indices) expected.push_back(reference_child(p,i));
  std::array<Result,3> base;
  for (int mode=0;mode<3;++mode) {
    base[mode]=evaluate(p,indices,Profile(mode));
    check(base[mode].digests==expected,"digest differs from OpenSSL");
  }
  auto extra=indices.size()-1;
  check(base[0].pad_cost>0 && base[0].prefix_cost>0,"missing private work");
  check(base[0].gates==base[1].gates+extra*base[0].pad_cost,"pad gate accounting");
  check(base[1].gates==base[2].gates+extra*base[0].prefix_cost,"prefix gate accounting");
  std::array<std::vector<uint64_t>,3> times;
  std::array<int,3> order={0,1,2};
  do {
    for (int mode:order) {
      auto start=thread_ns();
      Result actual=evaluate(p,indices,Profile(mode));
      auto elapsed=thread_ns()-start;
      check(actual.digests==expected && actual.gates==base[mode].gates,"timed replay mismatch");
      times[mode].push_back(elapsed);
    }
  } while (std::next_permutation(order.begin(),order.end()));
  std::cout<<"{\"fixture\":"<<id<<",\"account_indices_hardened_u32\":[";
  for (size_t i=0;i<indices.size();++i) std::cout<<(i?",":"")<<indices[i];
  std::cout<<"],\"digest_vector_sha256\":\""<<digest_id(expected)<<"\",\"shared_pad_pair_gates\":"<<base[0].pad_cost
           <<",\"shared_four_round_gates\":"<<base[0].prefix_cost<<",\"profiles\":[";
  for (int mode=0;mode<3;++mode) {
    auto sorted=times[mode]; std::sort(sorted.begin(),sorted.end());
    std::cout<<(mode?",":"")<<"{\"name\":\""<<names[mode]<<"\",\"private_and_gates\":"<<base[mode].gates
             <<",\"saved_vs_independent\":"<<base[0].gates-base[mode].gates
             <<",\"median_replay_thread_ns\":"<<std::fixed<<std::setprecision(1)<<(sorted[2]+sorted[3])/2.0<<",\"replay_thread_ns\":[";
    for (size_t i=0;i<sorted.size();++i) std::cout<<(i?",":"")<<times[mode][i];
    std::cout<<"]}";
  }
  std::cout<<"]}";
}
int main() try {
  const int cpu=pin_cpu();
  const char* source=std::getenv("BENCH_SOURCE_SHA256");
  const std::vector<uint32_t> ids={0x80000000U,0x80000001U,0x80000100U,0x81000000U,0x800000ffU,0x8000ffffU,0x80010000U,0xffffffffU,0x80000002U,0x80000003U,0x80000004U,0x80000005U,0x80000006U,0x80000007U,0x80000008U,0x80000009U};
  std::cout<<"{\"schema\":1,\"proposal\":\"sit-bip-0501-scalar-public-seed-recovery\",\"cpu\":"<<cpu
           <<",\"compiler\":\""<<__VERSION__<<"\",\"openssl\":\""<<OpenSSL_version(OPENSSL_VERSION)<<"\",\"source_sha256\":\""<<(source?source:"")
           <<"\",\"scope\":\"Private CKDpriv HMAC at m/86h/0h for multiple hardened accounts. Public account indices. Each row recomputes all shared wires within that parent. Timings cover native Boolean witness replay. Account scalar addition, funded output linkage, proof generation, proof size, and verifier time are outside this measurement.\",\"rows\":[";
  for (unsigned id=0;id<2;++id) {
    Parent p=fixture(id);
    Circuit c;
    State iv=initial();
    State inner=c.compress(iv,pad(p.chain,0x36));
    Block a=inner_tail(p.scalar,ids[0]), b=inner_tail(p.scalar,ids[1]);
    check(c.rounds(inner,a,0,4)==c.rounds(inner,b,0,4),"prefix differs before index");
    check(c.rounds(inner,a,0,5)!=c.rounds(inner,b,0,5),"fifth round must depend on index");
    for (int n:{1,4,16}) {
      if (id || n!=1) std::cout<<',';
      benchmark(id,p,std::vector<uint32_t>(ids.begin(),ids.begin()+n));
    }
  }
  std::cout<<"],\"status\":\"PASS\"}\n";
  return 0;
} catch (const std::exception& e) {
  std::cerr<<e.what()<<'\n';
  return 1;
}
