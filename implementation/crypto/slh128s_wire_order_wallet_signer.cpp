// Linux research benchmark for FIPS 205 SLH-DSA-SHA2-128s, pure mode, empty context.
// All keys are ephemeral test keys. No production wallet integration.
#include <openssl/sha.h>
#include <oqs/oqs.h>
#include <pthread.h>
#include <sched.h>
#include <sys/mman.h>
#include <unistd.h>
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = unsigned char;
using Node = std::array<Byte,16>;
using Digest = std::array<Byte,32>;
using Address = std::array<Byte,22>;
using Bytes = std::vector<Byte>;
static void require(bool ok, const char *why) { if (!ok) throw std::runtime_error(why); }
static void be(Byte *out, size_t n, uint64_t v) {
    while (n) { out[--n] = static_cast<Byte>(v); v >>= 8; }
}
static uint64_t read_be(const Byte *p, size_t n) {
    uint64_t v = 0;
    while (n--) v = (v << 8) | *p++;
    return v;
}
static Address addr(unsigned layer, uint64_t tree, unsigned type, unsigned keypair, unsigned first = 0, unsigned second = 0) {
    Address a{};
    a[0] = static_cast<Byte>(layer); be(a.data()+1,8,tree); a[9] = static_cast<Byte>(type);
    be(a.data()+10,4,keypair); be(a.data()+14,4,first); be(a.data()+18,4,second);
    return a;
}
struct Hash {
    SHA256_CTX ctx;
    Hash() { SHA256_Init(&ctx); }
    void add(const Byte *p, size_t n) { SHA256_Update(&ctx,p,n); }
    template<size_t N> void add(const std::array<Byte,N>& a) { add(a.data(),N); }
    Digest full() { Digest d{}; SHA256_Final(d.data(),&ctx); return d; }
    Node short_hash() { auto d = full(); Node n{}; std::copy_n(d.begin(),n.size(),n.begin()); return n; }
};
struct Sink {
    int fd;
    size_t limit;
    std::array<Byte,64> buffer{};
    size_t used = 0, written = 0;
    bool failed = false;
    void flush() {
        if (failed) return;
        size_t count = std::min(used,limit-written), pos = 0;
        while (pos < count) {
            ssize_t n = write(fd,buffer.data()+pos,count-pos);
            if (n < 0 && errno == EINTR) continue;
            require(n > 0,"output write"); pos += static_cast<size_t>(n);
        }
        written += count; failed = count != used; used = 0;
    }
    void add(const Byte *p, size_t n) {
        while (n && !failed) {
            size_t take = std::min(n,buffer.size()-used);
            std::memcpy(buffer.data()+used,p,take); p += take; n -= take; used += take;
            if (used == buffer.size()) flush();
        }
    }
    void add(const Node& n) { add(n.data(),n.size()); }
};
struct Signer {
    Node secret{}, prf{}, seed{}, root{};
    Hash prefix;
    explicit Signer(const Byte *sk) {
        std::copy_n(sk,16,secret.begin()); std::copy_n(sk+16,16,prf.begin());
        std::copy_n(sk+32,16,seed.begin()); std::copy_n(sk+48,16,root.begin());
        std::array<Byte,48> pad{}; prefix.add(seed); prefix.add(pad);
    }
    Hash at(const Address& a) const { Hash h = prefix; h.add(a); return h; }
    Node one(const Address& a, const Node& n) const { Hash h = at(a); h.add(n); return h.short_hash(); }
    Node pair(const Address& a, const Node& l, const Node& r) const {
        Hash h = at(a); h.add(l); h.add(r); return h.short_hash();
    }
    Node randomizer(const std::array<Byte,34>& msg) const {
        std::array<Byte,64> pad{}; pad.fill(0x36);
        for (size_t i=0;i<prf.size();++i) pad[i] ^= prf[i];
        Hash inner; inner.add(pad); inner.add(seed); inner.add(msg);
        for (auto& x : pad) x ^= 0x36 ^ 0x5c;
        Hash outer; outer.add(pad); outer.add(inner.full()); return outer.short_hash();
    }
    Digest message_hash(const Node& r, const std::array<Byte,34>& msg) const {
        Hash inner; inner.add(r); inner.add(seed); inner.add(root); inner.add(msg);
        Hash mgf; mgf.add(r); mgf.add(seed); mgf.add(inner.full()); mgf.add(std::array<Byte,4>{});
        return mgf.full(); // 30 required bytes fit in MGF1 block zero.
    }
    using Digits = std::array<unsigned,35>;
    static Digits digits(const Node& message) {
        Digits d{}; unsigned checksum = 0;
        for (unsigned i=0;i<16;++i) {
            d[2*i] = message[i] >> 4; d[2*i+1] = message[i] & 15;
            checksum += 30-d[2*i]-d[2*i+1];
        }
        d[32] = checksum >> 8; d[33] = (checksum >> 4) & 15; d[34] = checksum & 15; return d;
    }
    Node wots(unsigned layer, uint64_t tree, unsigned index, const Digits *d, Sink *out) const {
        Hash pk = at(addr(layer,tree,1,index));
        for (unsigned i=0;i<35;++i) {
            Node x = one(addr(layer,tree,5,index,i),secret);
            for (unsigned j=0;j<=15;++j) {
                if (d && j == (*d)[i]) out->add(x);
                if (j < 15) x = one(addr(layer,tree,0,index,i,j),x);
            }
            pk.add(x);
        }
        return pk.short_hash();
    }
    // Enumerate only the sibling subtree. Each retained slot holds one complete subtree.
    template<class Leaf,class Parent> static Node subtree(unsigned start, unsigned height, Leaf leaf, Parent parent) {
        std::array<Node,13> slots{}; Node x{};
        for (unsigned offset=0;offset<(1u<<height);++offset) {
            unsigned index = start+offset, level = 0; x = leaf(index);
            while ((offset>>level)&1u) {
                ++level; x = parent(level,index>>level,slots[level-1],x);
            }
            slots[level] = x;
        }
        return x;
    }
    template<class Leaf,class Parent> static Node path(unsigned index, unsigned height, Node x, Leaf leaf, Parent parent, Sink& out) {
        for (unsigned j=0;j<height && !out.failed;++j) {
            unsigned at_level = index>>j;
            Node other = subtree((at_level^1u)<<j,j,leaf,parent); out.add(other);
            x = (at_level&1) ? parent(j+1,at_level>>1,other,x) : parent(j+1,at_level>>1,x,other);
        }
        return x;
    }
    bool sign(const Digest& payment, Sink& out) const {
        std::array<Byte,34> msg{}; std::copy(payment.begin(),payment.end(),msg.begin()+2);
        Node r = randomizer(msg); out.add(r); Digest md = message_hash(r,msg);
        uint64_t tree = read_be(md.data()+21,7) & ((uint64_t(1)<<54)-1);
        unsigned index = static_cast<unsigned>(read_be(md.data()+28,2)) & 511;
        Hash fors_pk = at(addr(0,tree,4,index));
        auto fors_secret = [&](unsigned i) { return one(addr(0,tree,6,index,0,i),secret); };
        auto fors_leaf = [&](unsigned i) { return one(addr(0,tree,3,index,0,i),fors_secret(i)); };
        auto fors_parent = [&](unsigned h,unsigned i,const Node& l,const Node& right) { return pair(addr(0,tree,3,index,h,i),l,right); };
        for (unsigned t=0;t<14 && !out.failed;++t) {
            unsigned local = 0;
            for (unsigned b=12*t;b<12*(t+1);++b) local = (local<<1)|((md[b/8]>>(7-b%8))&1);
            unsigned global = (t<<12)+local;
            Node sk = fors_secret(global); out.add(sk);
            Node leaf = one(addr(0,tree,3,index,0,global),sk);
            fors_pk.add(path(global,12,leaf,fors_leaf,fors_parent,out));
        }
        Node value = fors_pk.short_hash();
        for (unsigned layer=0;layer<7 && !out.failed;++layer) {
            Digits d = digits(value); Node leaf = wots(layer,tree,index,&d,&out);
            auto xmss_leaf = [&](unsigned i) { return wots(layer,tree,i,nullptr,nullptr); };
            auto xmss_parent = [&](unsigned h,unsigned i,const Node& l,const Node& right) { return pair(addr(layer,tree,2,0,h,i),l,right); };
            value = path(index,9,leaf,xmss_leaf,xmss_parent,out);
            index = tree & 511; tree >>= 9;
        }
        out.flush();
        return !out.failed && value == root && out.written == 7856;
    }
};
using Algorithm = std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)>;
static Algorithm algorithm(const std::vector<std::string>& identifiers) {
    for (int i=0;i<OQS_SIG_alg_count();++i) {
        const char *name = OQS_SIG_alg_identifier(i); std::string compact;
        for (unsigned char c : std::string(name)) {
            if (c >= 'A' && c <= 'Z') c += 'a'-'A';
            if ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) compact += static_cast<char>(c);
        }
        if (std::find(identifiers.begin(),identifiers.end(),compact) != identifiers.end() && OQS_SIG_alg_is_enabled(name))
            return Algorithm(OQS_SIG_new(name),OQS_SIG_free);
    }
    throw std::runtime_error("missing required liboqs algorithm: "+identifiers.front());
}
static uint64_t cpu_ns() {
    timespec t{}; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return uint64_t(t.tv_sec)*1000000000ULL+t.tv_nsec;
}
struct Job {
    OQS_SIG *alg; const Bytes& sk; const Digest& msg; Sink& out; Bytes& staging; bool stream;
    bool ok = false; uint64_t ns = 0; bool error = false;
};
static void *worker(void *arg) {
    auto& job = *static_cast<Job*>(arg);
    try {
        uint64_t start = cpu_ns();
        if (job.stream) job.ok = Signer(job.sk.data()).sign(job.msg,job.out);
        else {
            size_t n = job.staging.size();
            require(OQS_SIG_sign(job.alg,job.staging.data(),&n,job.msg.data(),job.msg.size(),job.sk.data())==OQS_SUCCESS,"stock sign");
            require(n <= job.staging.size(),"stock signature length");
            job.out.add(job.staging.data(),n); job.out.flush(); job.ok = !job.out.failed;
        }
        job.ns = cpu_ns()-start;
    } catch (...) { job.error = true; }
    return nullptr;
}
struct Sample { Bytes signature; size_t touched; uint64_t ns; bool ok; };
static Sample sample(OQS_SIG *alg,const Bytes& sk,const Digest& msg,bool stream,size_t limit = 100000) {
    size_t page = static_cast<size_t>(sysconf(_SC_PAGESIZE));
    size_t budget = stream ? 32768 : 2*1024*1024;
    require(page && budget%page == 0,"page size incompatible with benchmark stack");
    size_t total = budget+2*page;
    auto *base = static_cast<Byte*>(mmap(nullptr,total,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0));
    require(base != MAP_FAILED,"mmap"); Byte *stack = base+page;
    require(mprotect(stack,budget,PROT_READ|PROT_WRITE)==0,"stack protection"); std::memset(stack,0xa5,budget);
    std::unique_ptr<FILE,decltype(&fclose)> file(tmpfile(),fclose); require(bool(file),"temporary signature sink");
    Sink sink{fileno(file.get()),limit}; Bytes staging(stream ? 0 : alg->length_signature);
    Job job{alg,sk,msg,sink,staging,stream}; pthread_attr_t attr; pthread_t thread;
    require(pthread_attr_init(&attr)==0,"thread attributes");
    require(pthread_attr_setstack(&attr,stack,budget)==0,"set thread stack");
    require(pthread_create(&thread,&attr,worker,&job)==0,"start worker"); pthread_attr_destroy(&attr);
    require(pthread_join(thread,nullptr)==0 && !job.error,"worker failed");
    size_t first = 0; while (first<budget && stack[first]==0xa5) ++first;
    size_t touched = budget-first; require(munmap(base,total)==0,"stack unmap");
    require(job.ns>0 && touched>0,"empty measurement");
    require(fseek(file.get(),0,SEEK_END)==0 && ftell(file.get())==static_cast<long>(sink.written),"file length");
    rewind(file.get()); Bytes result(sink.written);
    require(fread(result.data(),1,result.size(),file.get())==result.size(),"read signature");
    return {std::move(result),touched,job.ns,job.ok};
}
static bool verifies(OQS_SIG *alg,const Bytes& pk,const Digest& m,const Bytes& sig) {
    return OQS_SIG_verify(alg,m.data(),m.size(),sig.data(),sig.size(),pk.data())==OQS_SUCCESS;
}
static void panel(const std::vector<std::string>& ids,bool slh) {
    auto alg = algorithm(ids); require(bool(alg),"liboqs initialization");
    Bytes sk(alg->length_secret_key), pk(alg->length_public_key);
    require(OQS_SIG_keypair(alg.get(),pk.data(),sk.data())==OQS_SUCCESS,"key generation");
    if (slh) require(sk.size()==64 && pk.size()==32 && alg->length_signature==7856 && std::equal(pk.begin(),pk.end(),sk.begin()+32),"FIPS 205 key layout");
    Digest first_message{}; Bytes first_signature;
    for (unsigned i=0;i<5;++i) {
        Digest msg{}; for (unsigned j=0;j<msg.size();++j) msg[j]=static_cast<Byte>(37*i+11*j);
        for (unsigned order=0;order<(slh?2u:1u);++order) {
            bool stream = slh && ((order+i)%2==0);
            auto s = sample(alg.get(),sk,msg,stream);
            require(s.ok && verifies(alg.get(),pk,msg,s.signature),"independent verification failed");
            Digest other = msg; other[31] ^= 1;
            require(!verifies(alg.get(),pk,other,s.signature),"changed payment accepted");
            if (stream && i==0) { first_message=msg; first_signature=s.signature; }
            if (stream) {
                Bytes bad = s.signature; bad.back() ^= 1; require(!verifies(alg.get(),pk,msg,bad),"changed signature accepted");
            }
            std::cout << "{\"algorithm\":\"" << alg->method_name << "\",\"implementation\":\"" << (stream?"wire_order":"stock")
                      << "\",\"sample\":" << i << ",\"signature_B\":" << s.signature.size() << ",\"sign_and_write_thread_ns\":" << s.ns
                      << ",\"thread_stack_paint_span_B\":" << s.touched << ",\"sink_buffer_B\":64,\"caller_signature_staging_capacity_B\":"
                      << (stream?0:alg->length_signature) << "}\n";
        }
    }
    if (slh) {
        auto cut = sample(alg.get(),sk,first_message,true,317);
        require(!cut.ok && cut.signature.size()==317 && std::equal(cut.signature.begin(),cut.signature.end(),first_signature.begin()),"interrupted output");
        require(!verifies(alg.get(),pk,first_message,cut.signature),"partial signature accepted");
        auto retry = sample(alg.get(),sk,first_message,true);
        require(retry.ok && retry.signature==first_signature && verifies(alg.get(),pk,first_message,retry.signature),"stateless retry");
    }
    OQS_MEM_cleanse(sk.data(),sk.size());
}
int main() {
    try {
        cpu_set_t allowed; CPU_ZERO(&allowed); require(sched_getaffinity(0,sizeof(allowed),&allowed)==0,"get affinity");
        int core=0; while (core<CPU_SETSIZE && !CPU_ISSET(core,&allowed)) ++core;
        require(core<CPU_SETSIZE,"empty affinity"); CPU_ZERO(&allowed); CPU_SET(core,&allowed);
        require(sched_setaffinity(0,sizeof(allowed),&allowed)==0,"pin CPU"); OQS_init();
        std::cout << "{\"cpu\":" << core << ",\"liboqs\":\"" << OQS_version() << "\"}\n";
        panel({"slhdsapuresha2128s","slhdsasha2128s","slhdsasha2128spure"},true);
        panel({"mldsa44"},false); panel({"falconpadded512"},false);
        std::cout << "{\"status\":\"verified\",\"scope\":\"Linux signing plus buffered file output. Stack paint spans include pthread startup. Caller staging and sink capacity are separate from stack spans. Library heap, physical MCU RAM, leakage and Bitcoin transaction validation are unmeasured.\"}\n";
        OQS_destroy(); return 0;
    } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
