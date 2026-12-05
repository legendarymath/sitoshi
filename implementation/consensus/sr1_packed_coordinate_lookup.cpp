// Compare two exact output encodings for fixed-base account-key lookups.
// Build: g++ -std=c++17 -O2 sr1_packed_coordinate_lookup.cpp -lcrypto -o panel
// The caller supplies Boolean digit bits and independently range-checked coordinate
// limbs. Linear combinations with fixed coefficients are free in the product model.
// Timings cover native evaluation of those combinations and products. The fixture
// uses shifted public tables and OpenSSL group addition outside the timed region.
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/obj_mac.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = uint32_t;
using Wide = uint64_t;
using Row = std::vector<Word>;
using PointBytes = std::array<unsigned char,65>;
using Scalar = std::array<unsigned char,32>;
constexpr Word field = 2013265921u;
constexpr Word radix = 32768;
constexpr unsigned limbs = 18;
static_assert(Wide(radix)*radix < field, "paired lookup must be injective");
void check(bool condition, const char* message) { if (!condition) throw std::runtime_error(message); }
using Point = std::unique_ptr<EC_POINT,decltype(&EC_POINT_free)>;
using Num = std::unique_ptr<BIGNUM,decltype(&BN_free)>;
using Group = std::unique_ptr<EC_GROUP,decltype(&EC_GROUP_free)>;
using Context = std::unique_ptr<BN_CTX,decltype(&BN_CTX_free)>;
struct Curve {
    Group group{EC_GROUP_new_by_curve_name(NID_secp256k1),EC_GROUP_free};
    Context ctx{BN_CTX_new(),BN_CTX_free};
    Num order{BN_new(),BN_free};
    Curve() { check(group && ctx && order && EC_GROUP_get_order(group.get(),order.get(),ctx.get()),"curve initialization"); }
    Point point() const { Point p(EC_POINT_new(group.get()),EC_POINT_free); check(bool(p),"point allocation"); return p; }
    void add(EC_POINT* out,const EC_POINT* a,const EC_POINT* b) const { check(EC_POINT_add(group.get(),out,a,b,ctx.get()),"point addition"); }
    PointBytes encode(const EC_POINT* p) const {
        PointBytes bytes{};
        check(EC_POINT_point2oct(group.get(),p,POINT_CONVERSION_UNCOMPRESSED,bytes.data(),bytes.size(),ctx.get())==bytes.size(),"point encoding");
        return bytes;
    }
};

std::array<unsigned char,64> mac(const unsigned char* key,int key_len,const unsigned char* data,size_t size) {
    std::array<unsigned char,64> result{}; unsigned len=0;
    check(HMAC(EVP_sha512(),key,key_len,data,size,result.data(),&len) && len==result.size(),"HMAC-SHA512");
    return result;
}
Scalar account(const Curve& c,unsigned fixture) {
    std::array<unsigned char,64> seed{};
    for (unsigned i=0;i<seed.size();++i) seed[i]=static_cast<unsigned char>(i*29+fixture*13);
    const std::string domain="Bitcoin seed";
    auto node=mac(reinterpret_cast<const unsigned char*>(domain.data()),domain.size(),seed.data(),seed.size());
    Num scalar(BN_bin2bn(node.data(),32,nullptr),BN_free);
    check(scalar && !BN_is_zero(scalar.get()) && BN_cmp(scalar.get(),c.order.get())<0,"master scalar");
    for (unsigned child : {86u,0u,0u}) {
        std::array<unsigned char,37> message{};
        check(BN_bn2binpad(scalar.get(),message.data()+1,32)==32,"parent scalar encoding");
        message[33]=0x80; message[36]=static_cast<unsigned char>(child);
        node=mac(node.data()+32,32,message.data(),message.size());
        Num tweak(BN_bin2bn(node.data(),32,nullptr),BN_free);
        check(tweak && BN_cmp(tweak.get(),c.order.get())<0 && BN_mod_add(scalar.get(),scalar.get(),tweak.get(),c.order.get(),c.ctx.get()) && !BN_is_zero(scalar.get()),"invalid fixture child");
    }
    Scalar bytes{}; check(BN_bn2binpad(scalar.get(),bytes.data(),32)==32,"account scalar encoding"); return bytes;
}
unsigned bits(const unsigned char* bytes,unsigned offset,unsigned count) {
    unsigned value=0;
    for (unsigned i=0;i<count && offset+i<256;++i) value|=((bytes[31-(offset+i)/8]>>((offset+i)%8))&1u)<<i;
    return value;
}
Row coordinates(const PointBytes& p) {
    Row row;
    for (unsigned start : {1u,33u}) for (unsigned j=0;j<limbs;++j) row.push_back(bits(p.data()+start,15*j,15));
    return row;
}
bool in_range(const Row& row) {
    if (row.size()!=2*limbs) return false;
    for (unsigned j=0;j<row.size();++j) if (row[j]>=(j%limbs==limbs-1 ? 2u : radix)) return false;
    return true;
}
Row pack(const Row& row) {
    Row out;
    for (size_t j=0;j<row.size();j+=2) out.push_back(row[j]+radix*row[j+1]);
    return out;
}
Row unpack(const Row& values) {
    Row row;
    for (Word v : values) { row.push_back(v%radix); row.push_back(v/radix); }
    return row;
}
bool accepts(const Row& witness,const Row& expected) { return in_range(witness) && pack(witness)==expected; }

unsigned basis_products(unsigned n) { return (1u<<n)-1-n; }
unsigned price(unsigned low,unsigned high,unsigned columns) {
    return basis_products(low)+basis_products(high)+((1u<<high)-1)*columns;
}
void basis(unsigned digit,unsigned width,Word* out,unsigned* counter) {
    out[0]=1;
    for (unsigned i=0;i<width;++i) {
        const unsigned bit=(digit>>i)&1u, start=1u<<i;
        out[start]=bit;
        for (unsigned j=1;j<start;++j) { out[start+j]=out[j]*bit; if (counter) ++*counter; }
    }
}
struct Lookup {
    unsigned width,columns,low;
    Row coef;
    Lookup(unsigned w,const std::vector<Row>& rows) : width(w),columns(rows.at(0).size()),low(w) {
        for (unsigned k=1;k<w;++k) if (price(k,w-k,columns)<products()) low=k;
        for (const Row& row : rows) { check(row.size()==columns,"table shape"); coef.insert(coef.end(),row.begin(),row.end()); }
        check(rows.size()==(1u<<width),"table length");
        // Boolean multilinear coefficients via the subset Moebius transform.
        for (unsigned bit=1;bit<rows.size();bit<<=1) for (unsigned m=0;m<rows.size();++m) if (m&bit) {
            for (unsigned c=0;c<columns;++c) {
                Word& v=coef[m*columns+c]; const Word u=coef[(m^bit)*columns+c];
                v=v>=u ? v-u : v+(field-u);
            }
        }
    }
    unsigned products() const { return price(low,width-low,columns); }
    void evaluate(unsigned digit,Word* out,unsigned* counter=nullptr) const {
        std::array<Word,256> lo,hi;
        basis(digit,low,lo.data(),counter); basis(digit>>low,width-low,hi.data(),counter);
        const unsigned nl=1u<<low, nh=1u<<(width-low);
        std::array<Wide,36> total{};
        for (unsigned h=0;h<nh;++h) {
            std::array<Wide,36> inner{};
            for (unsigned l=0;l<nl;++l) {
                const Word* a=coef.data()+(h*nl+l)*columns;
                for (unsigned c=0;c<columns;++c) inner[c]+=Wide(lo[l])*a[c];
            }
            for (unsigned c=0;c<columns;++c) {
                if (h==0) total[c]=inner[c];
                else { total[c]+=Wide(hi[h])*(inner[c]%field); if (counter) ++*counter; }
            }
        }
        // Digit bases are Boolean, hence the unreduced sums fit in uint64_t.
        for (unsigned c=0;c<columns;++c) out[c]=total[c]%field;
    }
};
struct Window {
    unsigned start,width;
    std::vector<PointBytes> points;
    Lookup ordinary,packed;
    Window(unsigned offset,unsigned w,std::vector<PointBytes> p,const std::vector<Row>& a,const std::vector<Row>& b)
        : start(offset),width(w),points(std::move(p)),ordinary(w,a),packed(w,b) {}
};
std::vector<Window> build(const Curve& c,unsigned width,EC_POINT* correction) {
    auto step=c.point(); check(EC_POINT_copy(step.get(),EC_GROUP_get0_generator(c.group.get())),"generator");
    check(EC_POINT_set_to_infinity(c.group.get(),correction),"initialize correction");
    std::vector<Window> windows;
    for (unsigned offset=0;offset<256;offset+=width) {
        unsigned w=std::min(width,256u-offset);
        auto next=c.point(); check(EC_POINT_copy(next.get(),step.get()),"table base");
        c.add(correction,correction,step.get());
        std::vector<PointBytes> points; std::vector<Row> a,b;
        for (unsigned d=0;d<(1u<<w);++d) {
            points.push_back(c.encode(next.get())); a.push_back(coordinates(points.back())); b.push_back(pack(a.back()));
            c.add(next.get(),next.get(),step.get());
        }
        windows.emplace_back(offset,w,std::move(points),a,b);
        for (unsigned i=0;i<w;++i) check(EC_POINT_dbl(c.group.get(),step.get(),step.get(),c.ctx.get()),"window shift");
    }
    check(EC_POINT_invert(c.group.get(),correction,c.ctx.get()),"subtract table shifts"); return windows;
}
void verify_account(const Curve& c,const Scalar& key,const std::vector<Window>& windows,const EC_POINT* correction) {
    auto sum=c.point(), term=c.point(), expected=c.point(); check(EC_POINT_copy(sum.get(),correction),"correction");
    for (const auto& window : windows) {
        unsigned d=bits(key.data(),window.start,window.width);
        Row packed(window.packed.columns); window.packed.evaluate(d,packed.data()); Row row=unpack(packed);
        check(in_range(row),"decoded account limbs");
        PointBytes sec{}; sec[0]=4;
        for (unsigned k=0;k<2;++k) for (unsigned j=0;j<256;++j)
            sec[1+32*k+31-j/8]|=((row[k*limbs+j/15]>>(j%15))&1u)<<(j%8);
        check(EC_POINT_oct2point(c.group.get(),term.get(),sec.data(),sec.size(),c.ctx.get()),"recovered affine point");
        c.add(sum.get(),sum.get(),term.get());
    }
    Num scalar(BN_bin2bn(key.data(),32,nullptr),BN_free);
    check(scalar && EC_POINT_mul(c.group.get(),expected.get(),scalar.get(),nullptr,nullptr,c.ctx.get()),"independent scalar multiplication");
    check(EC_POINT_cmp(c.group.get(),expected.get(),sum.get(),c.ctx.get())==0,"account key mismatch");
}
Wide cpu_ns() { timespec t{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread CPU clock"); return Wide(t.tv_sec)*1000000000u+t.tv_nsec; }
volatile Wide observed=0;
Wide timed(const std::vector<Window>& windows,const std::vector<Scalar>& keys,bool paired) {
    // Consume every output. Both layouts deliver the same little-endian limbs to the consumer.
    Wide sum=0; std::array<Word,36> out; const Wide begin=cpu_ns();
    for (const auto& key : keys) for (const auto& w : windows) {
        const Lookup& table=paired ? w.packed : w.ordinary;
        table.evaluate(bits(key.data(),w.start,w.width),out.data());
        for (unsigned j=0;j<table.columns;++j) {
            if (paired) { sum+=out[j]%radix; sum+=out[j]/radix; } else sum+=out[j];
        }
    }
    const Wide elapsed=cpu_ns()-begin; observed=sum; return elapsed;
}
std::string panel(const Curve& c,unsigned width,const std::vector<Scalar>& keys) {
    auto correction=c.point(); auto windows=build(c,width,correction.get());
    unsigned entries=0,ordinary_products=0,packed_products=0;
    size_t ordinary_bytes=0,packed_bytes=0;
    for (const auto& w : windows) {
        unsigned a_count=0,b_count=0; Row a(36),b(18);
        for (unsigned d=0;d<w.points.size();++d) {
            w.ordinary.evaluate(d,a.data(),d==0 ? &a_count : nullptr); w.packed.evaluate(d,b.data(),d==0 ? &b_count : nullptr);
            check(a==coordinates(w.points[d]) && accepts(a,b) && unpack(b)==a,"exhaustive lookup disagreement");
            Row wrong=a; wrong[0]^=1; check(!accepts(wrong,b),"changed limb accepted"); ++entries;
        }
        check(a_count==w.ordinary.products() && b_count==w.packed.products(),"product counter mismatch");
        ordinary_products+=a_count; packed_products+=b_count;
        ordinary_bytes+=w.ordinary.coef.size()*sizeof(Word); packed_bytes+=w.packed.coef.size()*sizeof(Word);
    }
    for (const auto& key : keys) verify_account(c,key,windows,correction.get());
    if (width==8) check(ordinary_products==4992,"Turn 1288 operation-count baseline drift");
    timed(windows,keys,false); const Wide checksum=observed; timed(windows,keys,true); check(checksum==observed,"consumer checksum");
    std::ostringstream out;
    out<<"{\"width\":"<<width<<",\"windows\":"<<windows.size()<<",\"exhaustive_entries\":"<<entries<<",\"account_keys\":"<<keys.size()<<",\"limb_products\":"<<ordinary_products<<",\"pair_products\":"<<packed_products<<",\"limb_coefficient_bytes\":"<<ordinary_bytes<<",\"pair_coefficient_bytes\":"<<packed_bytes<<",\"cpu_ns_per_account_batch\":[";
    for (unsigned round=0;round<10;++round) {
        Wide a,b;
        if (round%2) { b=timed(windows,keys,true); a=timed(windows,keys,false); }
        else { a=timed(windows,keys,false); b=timed(windows,keys,true); }
        check(observed==checksum,"timed checksum"); if (round) out<<','; out<<'['<<a<<','<<b<<']';
    }
    out<<"]}"; return out.str();
}
int main() {
    try {
        cpu_set_t allowed; CPU_ZERO(&allowed); check(sched_getaffinity(0,sizeof(allowed),&allowed)==0,"read CPU affinity");
        int cpu=0; while (cpu<CPU_SETSIZE && !CPU_ISSET(cpu,&allowed)) ++cpu; check(cpu<CPU_SETSIZE,"empty CPU affinity");
        cpu_set_t one; CPU_ZERO(&one); CPU_SET(cpu,&one); check(sched_setaffinity(0,sizeof(one),&one)==0,"pin CPU");
        Row a(36),alias(36); a[1]=1; alias[0]=radix;
        check(pack(a)==pack(alias) && accepts(a,pack(a)) && !accepts(alias,pack(a)),"range alias control");
        Row top(36); top[17]=2; check(!accepts(top,pack(top)),"top limb control");
        Curve c; std::vector<Scalar> keys; for (unsigned i=0;i<12;++i) keys.push_back(account(c,i));
        std::ostringstream out; out<<"{\"status\":\"PASS\",\"cpu\":"<<cpu<<",\"clock\":\"CLOCK_THREAD_CPUTIME_ID\",\"sample_order\":[\"limbs\",\"pairs\"],\"panels\":[";
        for (unsigned w=4;w<=8;++w) { if (w>4) out<<','; out<<panel(c,w,keys); }
        out<<"]}"; std::cout<<out.str()<<'\n'; return 0;
    } catch (const std::exception& error) { std::cerr<<error.what()<<'\n'; return 1; }
}
