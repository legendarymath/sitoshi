"""Measure within-signature FORS parallelism for FIPS 205 SHA2-128s.

Run from any directory with python3. The native executable accepts one payment
at a time. Its two custom verifiers use the same message, WOTS+ and hypertree
code. Only the compression of the FORS secret values and paths changes.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'slh128s_single_spend_fors.json'
NATIVE = r'''
#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <set>
#include <stdexcept>
#include <string>
#include <time.h>
#include <vector>
#include <openssl/sha.h>
#include <oqs/oqs.h>

using Byte = unsigned char;
using Word = uint32_t;
using Node = std::array<Byte,16>;
using Address = std::array<Byte,22>;
using Block = std::array<Byte,64>;
using Lanes = Word __attribute__((vector_size(32)));
constexpr int trees=14, depth=12, chains=35, subtree=9, layers=7;
constexpr size_t ht_offset=16+trees*(1+depth)*16;
constexpr size_t signature_size=ht_offset+layers*(chains+subtree)*16;
static_assert(signature_size==7856, "SHA2-128s signature layout");

void require(bool ok,const char* why){ if(!ok) throw std::runtime_error(why); }
void put32(Byte* p,Word x){ for(int i=3;i>=0;--i){p[i]=Byte(x); x>>=8;} }
Word get32(const Byte* p){return (Word(p[0])<<24)|(Word(p[1])<<16)|(Word(p[2])<<8)|p[3];}
Address address(int layer,uint64_t tree,int type,Word keypair,Word height,Word index){
    Address a{}; a[0]=Byte(layer); a[9]=Byte(type);
    for(int i=8;i>=1;--i){a[i]=Byte(tree);tree>>=8;}
    put32(a.data()+10,keypair); put32(a.data()+14,height); put32(a.data()+18,index); return a;
}
Node digest(const SHA256_CTX& prefix,const Address& a,const Byte* data,size_t size){
    SHA256_CTX c=prefix; Byte out[32]; Node result;
    SHA256_Update(&c,a.data(),a.size()); SHA256_Update(&c,data,size); SHA256_Final(out,&c);
    std::copy_n(out,16,result.begin()); return result;
}
// The cached public seed contributes exactly one SHA-256 block. Both short
// FORS messages fit in one final block, including SHA-256 length padding.
Block tail(const Address& a,const Byte* data,size_t size){
    Block b{}; std::copy(a.begin(),a.end(),b.begin()); std::copy_n(data,size,b.begin()+22);
    b[22+size]=128; put32(b.data()+60,Word((64+22+size)*8)); return b;
}
const Word K[64]={
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
Lanes broadcast(Word x){return Lanes{x,x,x,x,x,x,x,x};}
template<int n> Lanes rot(Lanes x){return (x>>n)|(x<<(32-n));}
void compress8(const SHA256_CTX& prefix,const Block* blocks,int live,Node* result){
    Lanes w[64],state[8];
    for(int t=0;t<16;t++){
        Lanes v{};
        for(int j=0;j<live;j++) v[j]=get32(blocks[j].data()+4*t);
        w[t]=v;
    }
    for(int t=16;t<64;t++){
        Lanes x=w[t-15],y=w[t-2];
        w[t]=w[t-16]+(rot<7>(x)^rot<18>(x)^(x>>3))+w[t-7]+(rot<17>(y)^rot<19>(y)^(y>>10));
    }
    for(int i=0;i<8;i++) state[i]=broadcast(prefix.h[i]);
    Lanes a=state[0],b=state[1],c=state[2],d=state[3],e=state[4],f=state[5],g=state[6],h=state[7];
    for(int t=0;t<64;t++){
        Lanes t1=h+(rot<6>(e)^rot<11>(e)^rot<25>(e))+((e&f)^(~e&g))+broadcast(K[t])+w[t];
        Lanes t2=(rot<2>(a)^rot<13>(a)^rot<22>(a))+((a&b)^(a&c)^(b&c));
        h=g;g=f;f=e;e=d+t1;d=c;c=b;b=a;a=t1+t2;
    }
    const Lanes out[]={a+state[0],b+state[1],c+state[2],d+state[3]};
    for(int j=0;j<live;j++) for(int i=0;i<4;i++) put32(result[j].data()+4*i,out[i][j]);
}
struct Payment {std::array<Byte,32> pk{},msg{}; std::array<Byte,signature_size> sig{};};
struct Prepared {SHA256_CTX prefix; std::array<Word,trees> idx{}; uint64_t tree=0; Word leaf=0;};
Prepared prepare(const Payment& p){
    Prepared s{}; Block seed{}; std::copy_n(p.pk.begin(),16,seed.begin());
    SHA256_Init(&s.prefix); SHA256_Update(&s.prefix,seed.data(),64);
    SHA256_CTX c; Byte inner[32],md[32],frame[2]={0,0},counter[4]={};
    SHA256_Init(&c); SHA256_Update(&c,p.sig.data(),16); SHA256_Update(&c,p.pk.data(),32);
    SHA256_Update(&c,frame,2); SHA256_Update(&c,p.msg.data(),32); SHA256_Final(inner,&c);
    SHA256_Init(&c); SHA256_Update(&c,p.sig.data(),16); SHA256_Update(&c,p.pk.data(),16);
    SHA256_Update(&c,inner,32); SHA256_Update(&c,counter,4); SHA256_Final(md,&c);
    for(int t=0;t<trees;t++) for(int k=0;k<depth;k++){
        int bit=t*depth+k; s.idx[t]=(s.idx[t]<<1)|((md[bit/8]>>(7-bit%8))&1);
    }
    for(int i=21;i<28;i++) s.tree=(s.tree<<8)|md[i];
    s.tree&=(uint64_t(1)<<54)-1; s.leaf=((Word(md[28])<<8)|md[29])&511; return s;
}
std::array<Byte,32> siblings(const Node& n,const Byte* auth,Word idx){
    std::array<Byte,32> pair; int pos=(idx&1)*16;
    std::copy(n.begin(),n.end(),pair.begin()+pos); std::copy_n(auth,16,pair.begin()+16-pos); return pair;
}
Node fors(const Prepared& s,const Payment& p,bool vectorized){
    std::array<Node,trees> roots{};
    for(int base=0;base<trees;base+=8){
        int live=std::min(8,trees-base); Word index[8];
        for(int j=0;j<live;j++) index[j]=(Word(base+j)<<depth)|s.idx[base+j];
        for(int level=0;level<=depth;level++){
            Block blocks[8];
            for(int j=0;j<live;j++){
                const int t=base+j;
                const Byte* input=p.sig.data()+16+(t*(depth+1)+level)*16;
                std::array<Byte,32> pair;
                if(level){pair=siblings(roots[t],input,index[j]); input=pair.data(); index[j]>>=1;}
                auto a=address(0,s.tree,3,s.leaf,level,index[j]);
                blocks[j]=tail(a,input,level?32:16);
            }
            if(vectorized) compress8(s.prefix,blocks,live,roots.data()+base);
            else for(int j=0;j<live;j++){
                SHA256_CTX c=s.prefix; SHA256_Transform(&c,blocks[j].data());
                for(int i=0;i<4;i++) put32(roots[base+j].data()+4*i,c.h[i]);
            }
        }
    }
    static_assert(sizeof(roots)==trees*16,"packed FORS roots");
    return digest(s.prefix,address(0,s.tree,4,s.leaf,0,0),reinterpret_cast<const Byte*>(&roots),sizeof(roots));
}
bool verify(const Payment& p,bool vectorized){
    Prepared s=prepare(p); Node root=fors(s,p,vectorized); const Byte* ptr=p.sig.data()+ht_offset;
    for(int layer=0;layer<layers;layer++){
        int digit[chains],sum=0;
        for(int i=0;i<32;i++){digit[i]=(root[i/2]>>(i%2?0:4))&15; sum+=15-digit[i];}
        digit[32]=sum>>8; digit[33]=(sum>>4)&15; digit[34]=sum&15;
        std::array<Byte,chains*16> endpoints;
        for(int i=0;i<chains;i++){
            Node n; std::copy_n(ptr,16,n.begin()); ptr+=16;
            for(int h=digit[i];h<15;h++) n=digest(s.prefix,address(layer,s.tree,0,s.leaf,i,h),n.data(),16);
            std::copy(n.begin(),n.end(),endpoints.begin()+16*i);
        }
        root=digest(s.prefix,address(layer,s.tree,1,s.leaf,0,0),endpoints.data(),endpoints.size());
        Word index=s.leaf;
        for(int h=1;h<=subtree;h++){
            auto pair=siblings(root,ptr,index); ptr+=16; index>>=1;
            root=digest(s.prefix,address(layer,s.tree,2,0,h,index),pair.data(),pair.size());
        }
        s.leaf=Word(s.tree)&511; s.tree>>=9;
    }
    return ptr==p.sig.data()+p.sig.size() && std::equal(root.begin(),root.end(),p.pk.begin()+16);
}
OQS_SIG* suite(){
    for(size_t i=0;i<OQS_SIG_alg_count();i++){
        const char* id=OQS_SIG_alg_identifier(i); std::string norm;
        for(const unsigned char ch:std::string(id)) if(std::isalnum(ch)) norm+=char(std::tolower(ch));
        if(norm=="slhdsapuresha2128s" || norm=="slhdsasha2128s"){
            OQS_SIG* alg=OQS_SIG_new(id); if(alg) return alg;
        }
    }
    throw std::runtime_error("FIPS 205 pure SHA2-128s unavailable in linked liboqs");
}
bool stock(OQS_SIG* alg,const Payment& p){return OQS_SIG_verify(alg,p.msg.data(),32,p.sig.data(),p.sig.size(),p.pk.data())==OQS_SUCCESS;}
uint64_t cpu_ns(){timespec ts; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"thread clock");return uint64_t(ts.tv_sec)*1000000000+ts.tv_nsec;}
int main(){try{
    OQS_SIG* alg=suite();
    require(alg->length_public_key==32 && alg->length_signature==signature_size,"suite dimensions");
    constexpr int count=24; std::array<Payment,count> panel; std::set<std::array<Byte,32>> keys;
    std::vector<Prepared> prep; std::vector<Node> expected; SHA256_CTX fixture; SHA256_Init(&fixture);
    for(int i=0;i<count;i++){
        auto& p=panel[i]; Byte counter[4]; put32(counter,i); SHA256(counter,4,p.msg.data());
        std::vector<Byte> sk(alg->length_secret_key); size_t used=0;
        require(OQS_SIG_keypair(alg,p.pk.data(),sk.data())==OQS_SUCCESS,"keygen");
        require(OQS_SIG_sign(alg,p.sig.data(),&used,p.msg.data(),32,sk.data())==OQS_SUCCESS && used==signature_size,"sign");
        OQS_MEM_cleanse(sk.data(),sk.size()); require(keys.insert(p.pk).second,"duplicate key");
        require(stock(alg,p),"stock valid"); require(verify(p,false),"scalar funded root mismatch");
        require(verify(p,true),"AVX2 funded root mismatch"); prep.push_back(prepare(p));
        expected.push_back(fors(prep.back(),p,false)); require(fors(prep.back(),p,true)==expected.back(),"FORS root mismatch");
        SHA256_Update(&fixture,p.pk.data(),32); SHA256_Update(&fixture,p.msg.data(),32); SHA256_Update(&fixture,p.sig.data(),p.sig.size());
    }
    for(int i=0;i<count;i++) for(int k=0;k<8;k++){
        Payment q=panel[i];
        switch(k){case 0:q.msg[0]^=1;break; case 1:q.pk=panel[(i+1)%count].pk;break;
          case 2:q.sig[0]^=1;break; case 3:q.sig[16]^=1;break;
          case 4:q.sig[ht_offset-1]^=1;break; case 5:q.sig[ht_offset]^=1;break;
          case 6:q.sig.back()^=1;break; case 7:q.pk[31]^=1;break;}
        require(!stock(alg,q),"stock accepted altered payment"); require(!verify(q,false),"scalar accepted altered payment");
        require(!verify(q,true),"AVX2 accepted altered payment");
    }
    Byte hash[32]; SHA256_Final(hash,&fixture); std::printf("suite %s\nliboqs %s\nfixture ",alg->method_name,OQS_version());
    for(Byte b:hash) std::printf("%02x",unsigned(b)); std::puts("");
    // Two balanced rotations reverse the within-round order in the second half.
    for(int round=0;round<10;round++) for(int pos=0;pos<5;pos++){
        int mode=(round%5+(round<5?pos:4-pos))%5; int successes=0;
        uint64_t start=cpu_ns();
        for(int k=0;k<count;k++){
            int i=(k+round)%count; const Payment& p=panel[i];
            if(mode==0) successes+=stock(alg,p);
            else if(mode<=2) successes+=verify(p,mode==2);
            else successes+=(fors(prep[i],p,mode==4)==expected[i]);
        }
        uint64_t ns=cpu_ns()-start; require(successes==count && ns>0,"timed results");
        std::printf("sample %d %d %llu\n",round,mode,(unsigned long long)ns);
    }
    OQS_SIG_free(alg); return 0;
}catch(const std::exception& e){std::fprintf(stderr,"FAIL: %s\n",e.what());return 1;}}
'''


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    info = Path('/proc/cpuinfo').read_text().split('\n\n')
    fields = next(dict(line.split(':', 1) for line in row.splitlines() if ':' in line)
                  for row in info if any(line.split(':', 1)[0].strip() == 'processor'
                  and line.split(':', 1)[1].strip() == str(cpu) for line in row.splitlines() if ':' in line))
    fields = {k.strip(): v.strip() for k, v in fields.items()}
    if 'avx2' not in fields.get('flags', '').split():
        raise RuntimeError('selected CPU lacks AVX2')
    cxx = shutil.which('g++')
    if not cxx:
        raise RuntimeError('g++ unavailable')
    flags = ['-std=c++14', '-O3', '-mavx2', '-Wno-deprecated-declarations', '-I/usr/local/include']
    libs = ['-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-Wl,--no-as-needed', '-loqs', '-lcrypto', '-pthread']
    with tempfile.TemporaryDirectory(prefix='slh-single-fors-') as tmp:
        src, exe = Path(tmp) / 'measure.cpp', Path(tmp) / 'measure'
        src.write_text(NATIVE)
        subprocess.run([cxx, *flags, str(src), '-o', str(exe), *libs], check=True)
        linked = subprocess.check_output(['ldd', str(exe)], text=True)
        output = subprocess.check_output([str(exe)], text=True)
    modes = ['stock_full', 'scalar_full', 'avx2_full', 'scalar_fors', 'avx2_fors']
    rounds = [{} for _ in range(10)]
    metadata = {}
    for line in output.splitlines():
        key, value = line.split(' ', 1)
        if key != 'sample':
            metadata[key] = value
            continue
        r, m, ns = map(int, value.split())
        if not (0 <= r < 10 and 0 <= m < len(modes) and ns > 0) or modes[m] in rounds[r]:
            raise RuntimeError('invalid or duplicate timing sample')
        rounds[r][modes[m]] = ns
    if any(set(row) != set(modes) for row in rounds) or len(metadata['fixture']) != 64:
        raise RuntimeError('incomplete experiment')
    us = {name: statistics.median(row[name] for row in rounds) / 24000 for name in modes}
    ratios = {a + '_over_' + b: statistics.median(row[a] / row[b] for row in rounds)
              for a, b in [('scalar_fors', 'avx2_fors'), ('scalar_full', 'avx2_full'), ('stock_full', 'avx2_full')]}
    result = {'status': 'PASS', 'algorithm': metadata['suite'], 'liboqs': metadata['liboqs'],
              'fixture_sha256_pk_msg_sig_order': metadata['fixture'], 'independent_keys': 24,
              'signatures_per_call': 1, 'signature_B': 7856, 'invalid_controls_per_key': 8,
              'control_classes': ['message', 'other key', 'randomizer', 'FORS secret', 'last FORS path byte',
                                  'first WOTS+ chain', 'last hypertree path byte', 'funded root'],
              'scope': 'Warm in-memory primitive verification. FORS-only samples start after H_msg and end with the compressed FORS public key. Full samples start at the 32-byte message and include public-root comparison.',
              'cpu': cpu, 'cpu_model': fields.get('model name'), 'cpu_flags': fields.get('flags'),
              'kernel': platform.release(), 'compiler': subprocess.check_output([cxx, '--version'], text=True).splitlines()[0],
              'compiler_flags': flags + libs, 'dynamic_libraries': linked.splitlines(),
              'native_source_sha256': hashlib.sha256(NATIVE.encode()).hexdigest(),
              'paired_rounds_thread_ns_per_24_sequential_spends': rounds,
              'median_thread_us_per_spend': us, 'median_paired_speedup': ratios}
    with tempfile.NamedTemporaryFile('w', dir=DEST.parent, prefix=DEST.stem + '.', delete=False) as f:
        temp = Path(f.name)
        try:
            json.dump(result, f, indent=2, allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, DEST)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST.relative_to(ROOT)), 'algorithm': metadata['suite'],
                      'median_thread_us_per_spend': us, 'median_paired_speedup': ratios}, allow_nan=False))


if __name__ == '__main__':
    main()
