// ML-DSA-44 seed restore. The output-backed entry point takes only seed, pk and sk.
// Linux research benchmark. All keys are public test fixtures. The liboqs RNG hook
// belongs to this single-threaded test executable and is removed before signing.
#include <oqs/oqs.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <sched.h>
#include <time.h>

using B = uint8_t;
using U = uint32_t;
using W = uint64_t;
constexpr U Q = 8380417;
constexpr size_t PK = 1312, SK = 2560, N = 256, CASES = 24;
using Seed = std::array<B,32>;
static void check(bool ok, const char *reason) {
    if (!ok) { std::fprintf(stderr, "FAIL %s\n", reason); std::exit(1); }
}

// Incremental SHAKE keeps a single sponge state. No expanded matrix or XOF tape.
static W rol(W x, unsigned n) { return (x << n) | (x >> (64-n)); }
static void permute(W *a) {
    static constexpr unsigned pi[] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
    static constexpr unsigned rot[] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
    static constexpr W rc[] = {0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
    for (W constant : rc) {
        W c[5];
        for (unsigned x=0;x<5;++x) c[x]=a[x]^a[5+x]^a[10+x]^a[15+x]^a[20+x];
        for (unsigned x=0;x<5;++x) {
            W d=c[(x+4)%5]^rol(c[(x+1)%5],1);
            for (unsigned y=0;y<25;y+=5) a[y+x]^=d;
        }
        W carry=a[1];
        for (unsigned i=0;i<24;++i) {
            W old=a[pi[i]]; a[pi[i]]=rol(carry,rot[i]); carry=old;
        }
        for (unsigned y=0;y<25;y+=5) {
            std::copy_n(a+y,5,c);
            for (unsigned x=0;x<5;++x) a[y+x]=c[x]^((~c[(x+1)%5])&c[(x+2)%5]);
        }
        a[0]^=constant;
    }
}
struct Shake {
    W a[25]{};
    unsigned rate, pos=0;
    explicit Shake(unsigned r) : rate(r) {}
    void mix(unsigned i,B v) { a[i/8]^=W(v)<<(8*(i%8)); }
    void append(const B *p,size_t n) {
        for (size_t i=0;i<n;++i) {
            mix(pos++,p[i]);
            if (pos==rate) { permute(a); pos=0; }
        }
    }
    void finish() { mix(pos,31); mix(rate-1,128); permute(a); pos=0; }
    B next() {
        if (pos==rate) { permute(a); pos=0; }
        unsigned i=pos++; return B(a[i/8]>>(8*(i%8)));
    }
    void read(B *p,size_t n) { for (size_t i=0;i<n;++i) p[i]=next(); }
};

// Residues fit in three bytes. Accesses do not require aligned key buffers.
struct PackedWork {
    B *p;
    U get(size_t i) const { const B *s=p+3*i; return U(s[0])|(U(s[1])<<8)|(U(s[2])<<16); }
    void set(size_t i,U x) { B *s=p+3*i; s[0]=B(x); s[1]=B(x>>8); s[2]=B(x>>16); }
};
struct WordWork {
    U *p;
    U get(size_t i) const { return p[i]; }
    void set(size_t i,U x) { p[i]=x; }
};
constexpr U mul(U a,U b) { return U(W(a)*b%Q); }
constexpr U add(U a,U b) { return a+b>=Q ? a+b-Q : a+b; }
constexpr U sub(U a,U b) { return a>=b ? a-b : a+Q-b; }
constexpr U power(U x,U n) {
    U y=1;
    while (n) { if (n&1) y=mul(y,x); x=mul(x,x); n>>=1; }
    return y;
}
constexpr auto make_roots() {
    std::array<U,N> out{};
    for (unsigned i=0;i<N;++i) {
        unsigned rev=0;
        for (unsigned j=0;j<8;++j) rev=2*rev+((i>>j)&1);
        out[i]=power(1753,rev);
    }
    return out;
}
static constexpr auto roots=make_roots();
template<class Work> static void forward(Work a) {
    unsigned k=0;
    for (unsigned len=128;len;len/=2) for (unsigned base=0;base<N;base+=2*len) {
        U z=roots[++k];
        for (unsigned j=base;j<base+len;++j) {
            U x=a.get(j), y=mul(z,a.get(j+len));
            a.set(j,add(x,y)); a.set(j+len,sub(x,y));
        }
    }
}
template<class Work> static void inverse(Work a) {
    unsigned k=N;
    for (unsigned len=1;len<N;len*=2) for (unsigned base=0;base<N;base+=2*len) {
        U z=Q-roots[--k];
        for (unsigned j=base;j<base+len;++j) {
            U x=a.get(j), y=a.get(j+len);
            a.set(j,add(x,y)); a.set(j+len,mul(z,sub(x,y)));
        }
    }
    constexpr U scale=power(256,Q-2);
    for (unsigned i=0;i<N;++i) a.set(i,mul(a.get(i),scale));
}

// Each field is byte-aligned as a whole. Access only bytes belonging to that field.
static U get_bits(const B *p,unsigned bit,unsigned width) {
    U out=0;
    for (unsigned done=0;done<width;) {
        unsigned shift=bit%8, take=std::min(8-shift,width-done), mask=(1u<<take)-1;
        out|=((U(p[bit/8])>>shift)&mask)<<done;
        bit+=take; done+=take;
    }
    return out;
}
static void put_bits(B *p,unsigned bit,unsigned width,U value) {
    for (unsigned done=0;done<width;) {
        unsigned shift=bit%8, take=std::min(8-shift,width-done), mask=(1u<<take)-1;
        B &dst=p[bit/8];
        dst=B((U(dst)&~(mask<<shift))|(((value>>done)&mask)<<shift));
        bit+=take; done+=take;
    }
}
template<class Emit> static void short_poly(const B *rho_prime,unsigned nonce,Emit emit) {
    Shake s(136); B tag[2]={B(nonce),B(nonce>>8)};
    s.append(rho_prime,64); s.append(tag,2); s.finish();
    unsigned i=0;
    while (i<N) {
        B b=s.next();
        for (unsigned shift=0;shift<=4 && i<N;shift+=4) {
            unsigned v=(b>>shift)&15;
            if (v<15) emit(i++,v%5);
        }
    }
}
static U eta_residue(U digit) { return sub(2,digit); }
static U uniform(Shake &s) {
    for (;;) {
        U x=s.next(); x|=U(s.next())<<8; x|=U(s.next()&127)<<16;
        if (x<Q) return x;
    }
}

// pk and sk are disjoint caller-owned outputs. PackedWork aliases sk[128..895].
// Each product accumulator spans that row's future 10-bit and 13-bit key fields.
template<class Work> static void expand(const B *seed,B *pk,B *sk,Work work) {
    B rho_prime[64];
    {
        Shake h(136); const B dims[2]={4,4};
        h.append(seed,32); h.append(dims,2); h.finish();
        h.read(pk,32); std::copy_n(pk,32,sk); h.read(rho_prime,64); h.read(sk+32,32);
    }
    for (unsigned row=0;row<4;++row) {
        B *hi=pk+32+320*row, *lo=sk+896+416*row;
        std::fill_n(hi,320,B(0)); std::fill_n(lo,416,B(0));
        auto accumulated=[&](unsigned i) { return (get_bits(hi,10*i,10)<<13)|get_bits(lo,13*i,13); };
        for (unsigned col=0;col<4;++col) {
            short_poly(rho_prime,col,[&](unsigned i,U d){ work.set(i,eta_residue(d)); });
            forward(work);
            Shake a(168); const B tag[2]={B(col),B(row)};
            a.append(pk,32); a.append(tag,2); a.finish();
            for (unsigned i=0;i<N;++i) {
                U x=add(accumulated(i),mul(uniform(a),work.get(i)));
                put_bits(hi,10*i,10,x>>13); put_bits(lo,13*i,13,x&8191);
            }
        }
        for (unsigned i=0;i<N;++i) work.set(i,accumulated(i));
        inverse(work);
        short_poly(rho_prime,4+row,[&](unsigned i,U d){
            U t=add(work.get(i),eta_residue(d));
            U top=(t+4095)>>13;
            put_bits(hi,10*i,10,top); put_bits(lo,13*i,13,4096+8192*top-t);
        });
    }
    // The final inverse transform is dead. Replace every scratch byte with s1 or s2.
    for (unsigned poly=0;poly<8;++poly) {
        B *dst=sk+128+96*poly;
        std::fill_n(dst,96,B(0));
        short_poly(rho_prime,poly,[&](unsigned i,U d){ put_bits(dst,3*i,3,d); });
    }
    Shake tr(136); tr.append(pk,PK); tr.finish(); tr.read(sk+64,64);
}
extern "C" void restore_output_only(const B *seed,B *pk,B *sk) {
    expand(seed,pk,sk,PackedWork{sk+128});
}
extern "C" void restore_word_control(const B *seed,B *pk,B *sk,U *scratch) {
    expand(seed,pk,sk,WordWork{scratch});
}

// Everything below is host test infrastructure, outside the restore entry points.
template<size_t L> struct Guarded {
    std::array<B,L+32> bytes{};
    B *data() { return bytes.data()+16; }
    void reset(B v) { bytes.fill(v); }
    void check_edges(B v) const {
        for (size_t i=0;i<16;++i) check(bytes[i]==v && bytes[16+L+i]==v,"output canary");
    }
};
struct Keys { std::array<B,PK> pk; std::array<B,SK> sk; };
static Seed oracle_seed;
static unsigned rng_calls;
static void test_rng(B *p,size_t n) {
    check(n==oracle_seed.size() && rng_calls==0,"stock keygen RNG contract");
    ++rng_calls; std::copy(oracle_seed.begin(),oracle_seed.end(),p);
}
static W cpu_ns() {
    timespec t{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock");
    return W(t.tv_sec)*1000000000ULL+W(t.tv_nsec);
}
static int pin_core() {
    cpu_set_t allowed; CPU_ZERO(&allowed);
    check(sched_getaffinity(0,sizeof allowed,&allowed)==0,"get affinity");
    int first=0; while (first<CPU_SETSIZE && !CPU_ISSET(first,&allowed)) ++first;
    check(first<CPU_SETSIZE,"empty affinity");
    CPU_ZERO(&allowed); CPU_SET(first,&allowed);
    check(sched_setaffinity(0,sizeof allowed,&allowed)==0,"set affinity"); return first;
}
int main() {
    const int cpu=pin_core(); OQS_init();
    OQS_SIG *sig=OQS_SIG_new("ML-DSA-44");
    check(sig && sig->length_public_key==PK && sig->length_secret_key==SK && sig->length_signature==2420,"stock algorithm sizes");
    std::array<Seed,CASES> seeds{};
    std::array<Keys,CASES> reference{}, trial{};
    std::array<U,N+2> scratch{};
    unsigned matches=0, signatures=0, negatives=0;
    for (size_t i=0;i<CASES;++i) {
        Seed &seed=seeds[i];
        if (i==1) seed.fill(255);
        if (i>1) {
            const B label[]={'S','I','T','-','M','L','4','4',B(i)};
            Shake gen(136); gen.append(label,sizeof label); gen.finish(); gen.read(seed.data(),seed.size());
        }
        oracle_seed=seed; rng_calls=0;
        OQS_randombytes_custom_algorithm(test_rng);
        check(OQS_SIG_keypair(sig,reference[i].pk.data(),reference[i].sk.data())==OQS_SUCCESS,"stock keygen");
        check(OQS_randombytes_switch_algorithm("system")==OQS_SUCCESS && rng_calls==1,"restore system RNG");
        for (B fill : {B(0xa5),B(0x5a)}) for (unsigned mode=0;mode<2;++mode) {
            Guarded<PK> pk; Guarded<SK> sk; pk.reset(fill); sk.reset(fill); scratch.fill(0xadadadad);
            if (mode) restore_output_only(seed.data(),pk.data(),sk.data());
            else restore_word_control(seed.data(),pk.data(),sk.data(),scratch.data()+1);
            pk.check_edges(fill); sk.check_edges(fill);
            check(scratch.front()==0xadadadad && scratch.back()==0xadadadad,"scratch canary");
            check(seed==oracle_seed,"input seed changed");
            check(std::memcmp(pk.data(),reference[i].pk.data(),PK)==0,"public key mismatch");
            check(std::memcmp(sk.data(),reference[i].sk.data(),SK)==0,"secret key mismatch"); ++matches;
            if (fill==0xa5) {
                std::array<B,32> msg=seed; msg[0]^=0x73;
                std::array<B,2420> signed_msg{}; size_t len=0;
                check(OQS_SIG_sign(sig,signed_msg.data(),&len,msg.data(),msg.size(),sk.data())==OQS_SUCCESS && len==signed_msg.size(),"stock sign");
                check(OQS_SIG_verify(sig,msg.data(),msg.size(),signed_msg.data(),len,reference[i].pk.data())==OQS_SUCCESS,"stock verify"); ++signatures;
                msg.back()^=1;
                check(OQS_SIG_verify(sig,msg.data(),msg.size(),signed_msg.data(),len,reference[i].pk.data())!=OQS_SUCCESS,"changed message accepted"); ++negatives;
            }
        }
    }
    std::array<double,12> delta{};
    std::printf("{\"paired_thread_ns_per_restore_word_then_output\":[");
    for (unsigned r=0;r<delta.size();++r) {
        double elapsed[2]{};
        for (unsigned step=0;step<2;++step) {
            unsigned mode=(step+r)%2;
            W start=cpu_ns();
            for (size_t k=0;k<CASES;++k) {
                size_t i=(k+r)%CASES;
                if (mode) restore_output_only(seeds[i].data(),trial[i].pk.data(),trial[i].sk.data());
                else restore_word_control(seeds[i].data(),trial[i].pk.data(),trial[i].sk.data(),scratch.data()+1);
            }
            elapsed[mode]=double(cpu_ns()-start)/CASES;
            for (size_t i=0;i<CASES;++i) check(trial[i].pk==reference[i].pk && trial[i].sk==reference[i].sk,"timed key mismatch");
        }
        std::printf("%s[%.2f,%.2f]",r?",":"",elapsed[0],elapsed[1]); delta[r]=elapsed[1]-elapsed[0];
    }
    std::sort(delta.begin(),delta.end());
    std::printf("],\"status\":\"PASS\",\"cpu\":%d,\"liboqs\":\"%s\",\"seeds\":%zu,\"untimed_keypair_matches\":%u,\"stock_signature_checks\":%u,\"wrong_message_rejections\":%u,\"word_extra_poly_bytes\":%zu,\"output_extra_poly_bytes\":0,\"output_seed_plus_keys_bytes\":%zu,\"borrowed_secret_output_bytes\":%zu,\"readonly_root_table_bytes\":%zu,\"paired_median_output_minus_word_ns\":%.2f}\n",cpu,OQS_version(),CASES,matches,signatures,negatives,N*sizeof(U),sizeof(Seed)+PK+SK,3*N,sizeof roots,(delta[5]+delta[6])/2);
    OQS_SIG_free(sig); OQS_destroy(); return 0;
}
