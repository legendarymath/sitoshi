// Native timing counterpart to release_slh128s_minimum_wots_batches_z3.py.
// stdin records: stock acceptance byte, 32-byte pk, 32-byte payment digest,
// 7856-byte pure FIPS 205 SHA2-128s signature. The verifier takes no fixture hints.
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Byte = uint8_t;
using Word = uint32_t;
using Vec = Word __attribute__((vector_size(32)));
using Node = std::array<Byte,16>;
using Addr = std::array<Byte,22>;
using Lengths = std::array<int,35>;
enum class Mode { grouped, minimum };
constexpr int lanes = 8;
constexpr int signature_bytes = 7856;

static void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}
static void put32(Byte* p, Word x) {
    for (int i=3; i>=0; --i) { p[i]=Byte(x); x >>= 8; }
}
static Word get32(const Byte* p) {
    return (Word(p[0])<<24) | (Word(p[1])<<16) | (Word(p[2])<<8) | p[3];
}
static Addr address(int layer, uint64_t tree, int type, Word keypair=0) {
    Addr a{};
    a[0]=Byte(layer);
    for (int i=8; i>=1; --i) { a[i]=Byte(tree); tree >>= 8; }
    a[9]=Byte(type);
    put32(a.data()+10,keypair);
    return a;
}
static Node tweak(const SHA256_CTX& seeded, const Addr& a, const Byte* data, size_t size) {
    SHA256_CTX ctx=seeded;
    Byte digest[32];
    SHA256_Update(&ctx,a.data(),a.size());
    SHA256_Update(&ctx,data,size);
    SHA256_Final(digest,&ctx);
    Node out;
    std::memcpy(out.data(),digest,out.size());
    return out;
}
static Node ascend(const SHA256_CTX& seeded, Addr a, Node node, Word index,
                   const Byte* siblings, int height) {
    for (int h=1; h<=height; ++h, siblings+=16) {
        std::array<Node,2> children;
        children[index&1]=node;
        std::memcpy(children[1-(index&1)].data(),siblings,16);
        index >>= 1;
        put32(a.data()+14,h);
        put32(a.data()+18,index);
        node=tweak(seeded,a,children[0].data(),0); // overwritten below with the complete pair
        node=tweak(seeded,a,reinterpret_cast<const Byte*>(&children),sizeof(children));
    }
    return node;
}

// Each row is one eight-lane SHA-256 compression. A chain may occur only once
// in a row because its next hash consumes the previous hash's output.
struct Plan {
    std::array<std::array<int8_t,lanes>,75> rows;
    int count=0;
    Plan() { for (auto& row:rows) row.fill(-1); }
};
static int lower_bound_rows(const Lengths& left) {
    int work=std::accumulate(left.begin(),left.end(),0);
    return std::max(*std::max_element(left.begin(),left.end()),(work+lanes-1)/lanes);
}
static Plan schedule(const Lengths& left, Mode mode) {
    Plan plan;
    if (mode==Mode::minimum) {
        // McNaughton's wrap-around schedule. A chain of length <= count can
        // cross one lane boundary. Its two pieces occupy disjoint time slots.
        plan.count=lower_bound_rows(left);
        int cursor=0;
        for (int chain=0; chain<35; ++chain) {
            for (int j=0; j<left[chain]; ++j,++cursor)
                plan.rows[cursor%plan.count][cursor/plan.count]=int8_t(chain);
        }
        return plan;
    }
    std::array<int,35> order;
    std::iota(order.begin(),order.end(),0);
    std::sort(order.begin(),order.end(),[&](int a,int b) {
        return left[a]!=left[b] ? left[a]>left[b] : a<b;
    });
    for (int base=0; base<35; base+=lanes) {
        int span=left[order[base]];
        for (int lane=0; lane<lanes && base+lane<35; ++lane) {
            int chain=order[base+lane];
            for (int j=0; j<left[chain]; ++j) plan.rows[plan.count+j][lane]=int8_t(chain);
        }
        plan.count+=span;
    }
    return plan;
}
static void check_plan(const Plan& plan,const Lengths& left,Mode mode) {
    Lengths seen{};
    require(plan.count>=lower_bound_rows(left) && plan.count<=75,"invalid batch count");
    if (mode==Mode::minimum) require(plan.count==lower_bound_rows(left),"nonminimal schedule");
    for (int t=0; t<plan.count; ++t) {
        uint64_t busy=0;
        for (int chain:plan.rows[t]) {
            if (chain<0) continue;
            require(chain<35 && !(busy&(uint64_t(1)<<chain)),"chain scheduled twice in one batch");
            busy |= uint64_t(1)<<chain;
            ++seen[chain];
        }
    }
    require(seen==left,"lost or duplicated WOTS+ steps");
}
static Vec splat(Word x) { return Vec{x,x,x,x,x,x,x,x}; }
static Vec rotate(Vec x,int n) { return (x>>n)|(x<<(32-n)); }
static constexpr Word k[64]={
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};

// Both schedules call this identical SHA2-128s F function. The preabsorbed
// public-seed block is followed by ADRSc (22 B), a chain value (16 B) and pad.
static void compress8(const SHA256_CTX& seeded,const Addr& base,
                      const std::array<int8_t,lanes>& row,
                      std::array<Node,35>& values,Lengths& step) {
    Vec w[64]{};
    for (int lane=0; lane<lanes; ++lane) {
        int chain=std::max(0,int(row[lane]));
        Byte bytes[40];
        std::memcpy(bytes,base.data(),22);
        put32(bytes+14,chain);
        put32(bytes+18,step[chain]);
        std::memcpy(bytes+22,values[chain].data(),16);
        bytes[38]=0x80; bytes[39]=0;
        for (int j=0; j<10; ++j) w[j][lane]=get32(bytes+4*j);
    }
    w[15]=splat((64+22+16)*8);
    for (int i=16; i<64; ++i) {
        Vec x=w[i-15],y=w[i-2];
        w[i]=w[i-16]+(rotate(x,7)^rotate(x,18)^(x>>3))+w[i-7]+(rotate(y,17)^rotate(y,19)^(y>>10));
    }
    Vec a=splat(seeded.h[0]),b=splat(seeded.h[1]),c=splat(seeded.h[2]),d=splat(seeded.h[3]);
    Vec e=splat(seeded.h[4]),f=splat(seeded.h[5]),g=splat(seeded.h[6]),h=splat(seeded.h[7]);
    for (int i=0; i<64; ++i) {
        Vec t1=h+(rotate(e,6)^rotate(e,11)^rotate(e,25))+(g^(e&(f^g)))+splat(k[i])+w[i];
        Vec t2=(rotate(a,2)^rotate(a,13)^rotate(a,22))+((a&b)|(c&(a|b)));
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    Vec result[4]={a+splat(seeded.h[0]),b+splat(seeded.h[1]),c+splat(seeded.h[2]),d+splat(seeded.h[3])};
    for (int lane=0; lane<lanes; ++lane) {
        int chain=row[lane];
        if (chain<0) continue;
        for (int j=0; j<4; ++j) put32(values[chain].data()+4*j,result[j][lane]);
        ++step[chain];
    }
}
struct Counts { int layers=0,batches=0,hashes=0; };
static Node wots(const SHA256_CTX& seeded,Addr a,const Node& message,
                 const Byte* sig,Mode mode,Counts* audit) {
    Lengths step{},left;
    int checksum=0;
    for (int i=0; i<32; ++i) {
        step[i]=(message[i/2]>>(i%2 ? 0:4))&15;
        checksum+=15-step[i];
    }
    step[32]=checksum>>8; step[33]=(checksum>>4)&15; step[34]=checksum&15;
    for (int i=0; i<35; ++i) left[i]=15-step[i];
    Plan plan=schedule(left,mode);
    if (audit) {
        check_plan(plan,left,mode);
        ++audit->layers;
        audit->batches+=plan.count;
        audit->hashes+=std::accumulate(left.begin(),left.end(),0);
    }
    std::array<Node,35> values;
    static_assert(sizeof(values)==560);
    std::memcpy(&values,sig,sizeof(values));
    for (int t=0; t<plan.count; ++t) compress8(seeded,a,plan.rows[t],values,step);
    a[9]=1;
    return tweak(seeded,a,reinterpret_cast<const Byte*>(&values),sizeof(values));
}
struct Record {
    std::array<Byte,32> pk,msg;
    std::array<Byte,signature_bytes> sig;
};
static std::array<Byte,32> message_indices(const Record& r) {
    // H_msg uses the pure empty-context domain and the first MGF1 block.
    SHA256_CTX ctx;
    Byte mgf_input[68]{};
    Byte domain[2]{};
    SHA256_Init(&ctx);
    SHA256_Update(&ctx,r.sig.data(),16);
    SHA256_Update(&ctx,r.pk.data(),32);
    SHA256_Update(&ctx,domain,2);
    SHA256_Update(&ctx,r.msg.data(),32);
    SHA256_Final(mgf_input+32,&ctx);
    std::memcpy(mgf_input,r.sig.data(),16);
    std::memcpy(mgf_input+16,r.pk.data(),16);
    std::array<Byte,32> digest;
    SHA256(mgf_input,sizeof(mgf_input),digest.data());
    return digest;
}
static bool verify(const Record& r,Mode mode,Counts* audit=nullptr) {
    auto digest=message_indices(r);
    uint64_t tree=0;
    for (int i=21; i<28; ++i) tree=(tree<<8)|digest[i];
    tree&=(uint64_t(1)<<54)-1;
    Word leaf=((Word(digest[28])<<8)|digest[29])&511;
    Byte seed_block[64]{};
    std::memcpy(seed_block,r.pk.data(),16);
    SHA256_CTX seeded;
    SHA256_Init(&seeded);
    SHA256_Update(&seeded,seed_block,sizeof(seed_block));
    const Byte* p=r.sig.data()+16;
    std::array<Node,14> roots;
    static_assert(sizeof(roots)==224);
    for (int i=0; i<14; ++i) {
        Word index=0;
        for (int j=0; j<12; ++j) {
            int b=i*12+j;
            index=(index<<1)|((digest[b/8]>>(7-b%8))&1);
        }
        index+=Word(i)<<12;
        Addr a=address(0,tree,3,leaf);
        put32(a.data()+18,index);
        Node n=tweak(seeded,a,p,16);
        roots[i]=ascend(seeded,a,n,index,p+16,12);
        p+=13*16;
    }
    Node node=tweak(seeded,address(0,tree,4,leaf),reinterpret_cast<const Byte*>(&roots),sizeof(roots));
    for (int layer=0; layer<7; ++layer) {
        node=wots(seeded,address(layer,tree,0,leaf),node,p,mode,audit);
        p+=35*16;
        node=ascend(seeded,address(layer,tree,2),node,leaf,p,9);
        p+=9*16;
        leaf=Word(tree)&511;
        tree>>=9;
    }
    require(p==r.sig.data()+r.sig.size(),"signature framing mismatch");
    return std::memcmp(node.data(),r.pk.data()+16,16)==0;
}
static uint64_t thread_ns() {
    timespec ts;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"thread clock failed");
    return uint64_t(ts.tv_sec)*1000000000+ts.tv_nsec;
}
static int pin() {
    cpu_set_t mask;
    require(sched_getaffinity(0,sizeof(mask),&mask)==0,"affinity read failed");
    int cpu=0;
    while (cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&mask)) ++cpu;
    require(cpu<CPU_SETSIZE,"empty CPU mask");
    CPU_ZERO(&mask); CPU_SET(cpu,&mask);
    require(sched_setaffinity(0,sizeof(mask),&mask)==0,"pin failed");
    return cpu;
}
static void read_bytes(Byte* data,size_t n) {
    require(bool(std::cin.read(reinterpret_cast<char*>(data),n)),"short fixture");
}
int main() try {
    int cpu=pin();
    for (int pattern=0; pattern<4; ++pattern) {
        Lengths left{};
        for (int i=0; i<35; ++i) {
            if (pattern==1) left[i]=15;
            if (pattern==2 && i==34) left[i]=15;
            if (pattern==3) left[i]=(i*7)%16;
        }
        for (Mode mode:{Mode::grouped,Mode::minimum}) check_plan(schedule(left,mode),left,mode);
    }
    std::vector<Record> panel;
    Counts counts[2];
    int negatives=0;
    int flag;
    while ((flag=std::cin.get())!=EOF) {
        require(flag==0 || flag==1,"invalid oracle flag");
        Record r;
        read_bytes(r.pk.data(),r.pk.size()); read_bytes(r.msg.data(),r.msg.size()); read_bytes(r.sig.data(),r.sig.size());
        for (int m=0; m<2; ++m)
            require(verify(r,static_cast<Mode>(m),flag ? &counts[m]:nullptr)==bool(flag),"native and stock verdicts differ");
        if (flag) panel.push_back(r); else ++negatives;
    }
    require(panel.size()==32 && negatives==128,"fixture coverage mismatch");
    require(counts[0].layers==224 && counts[1].layers==224 && counts[0].hashes==counts[1].hashes,"layer or chain work mismatch");
    require(counts[1].batches<=counts[0].batches,"minimum count exceeds grouped count");
    std::array<std::array<uint64_t,12>,2> ns{};
    for (int trial=0; trial<12; ++trial) {
        for (int order=0; order<2; ++order) {
            int m=(order+trial)%2;
            uint64_t start=thread_ns();
            int accepted=0;
            for (const Record& r:panel) accepted+=verify(r,static_cast<Mode>(m));
            ns[m][trial]=thread_ns()-start;
            require(accepted==32,"timed verification failed");
        }
    }
    std::cout<<"{\"cpu_index\":"<<cpu<<",\"independent_payments\":32,\"stock_negative_controls\":"<<negatives
             <<",\"wots_layers\":"<<counts[0].layers<<",\"active_chain_hashes\":"<<counts[0].hashes
             <<",\"grouped_batches\":"<<counts[0].batches<<",\"minimum_batches\":"<<counts[1].batches;
    for (int m=0; m<2; ++m) {
        std::cout<<(m==0 ? ",\"grouped_panel_thread_ns\":[" : ",\"minimum_panel_thread_ns\":[");
        for (int j=0; j<12; ++j) { if (j) std::cout<<','; std::cout<<ns[m][j]; }
        std::cout<<']';
    }
    std::cout<<"}\n";
    return 0;
} catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
