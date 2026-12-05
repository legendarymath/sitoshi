// Native clear-witness generation for the balanced SR-1 account-point tree.
// Build: c++ -O3 -std=c++17 sr1_account_tree_witness_inversions.cpp -lcrypto -o bench
// Run on a single pinned Linux CPU. The program emits JSON after all checks pass.
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <iomanip>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;
static void require(bool ok, const char* reason) { if (!ok) throw runtime_error(reason); }
struct Int {
    unique_ptr<BIGNUM, decltype(&BN_free)> v{BN_new(), BN_free};
    Int() { require(v != nullptr, "BN_new"); }
    Int(const Int& a) : Int() { require(BN_copy(v.get(), a.get()) != nullptr, "BN_copy"); }
    Int(Int&&) noexcept = default;
    Int& operator=(Int&&) noexcept = default;
    Int& operator=(const Int& a) { if (this != &a) require(BN_copy(v.get(), a.get()) != nullptr, "BN_copy"); return *this; }
    BIGNUM* get() { return v.get(); }
    const BIGNUM* get() const { return v.get(); }
};
static unique_ptr<BN_CTX, decltype(&BN_CTX_free)> ctx{BN_CTX_new(), BN_CTX_free};
static Int prime, order_n;
static size_t inversion_calls = 0;
static Int word(unsigned long n) { Int r; require(BN_set_word(r.get(), n), "set word"); return r; }
static Int plus_mod(const Int& a, const Int& b, const Int& m) { Int r; require(BN_mod_add(r.get(), a.get(), b.get(), m.get(), ctx.get()), "add"); return r; }
static Int minus_mod(const Int& a, const Int& b, const Int& m) { Int r; require(BN_mod_sub(r.get(), a.get(), b.get(), m.get(), ctx.get()), "subtract"); return r; }
static Int operator+(const Int& a, const Int& b) { return plus_mod(a,b,prime); }
static Int operator-(const Int& a, const Int& b) { return minus_mod(a,b,prime); }
static Int operator*(const Int& a, const Int& b) { Int r; require(BN_mod_mul(r.get(),a.get(),b.get(),prime.get(),ctx.get()), "multiply"); return r; }
static Int square(const Int& a) { Int r; require(BN_mod_sqr(r.get(),a.get(),prime.get(),ctx.get()), "square"); return r; }
static bool operator==(const Int& a, const Int& b) { return BN_cmp(a.get(),b.get()) == 0; }
static Int inverse(const Int& a) {
    if (BN_is_zero(a.get())) throw domain_error("zero denominator");
    ++inversion_calls;
    Int r; require(BN_mod_inverse(r.get(),a.get(),prime.get(),ctx.get()) != nullptr, "inverse"); return r;
}
static vector<Int> batch_inverse(const vector<Int>& values) {
    require(!values.empty(), "empty batch");
    vector<Int> prefix; prefix.reserve(values.size()); prefix.push_back(values.front());
    for (size_t i=1; i<values.size(); ++i) prefix.push_back(prefix.back()*values[i]);
    Int reciprocal = inverse(prefix.back());
    vector<Int> out(values.size());
    for (size_t i=values.size()-1; i>0; --i) {
        out[i] = reciprocal*prefix[i-1];
        reciprocal = reciprocal*values[i];
    }
    out[0] = move(reciprocal); return out;
}
struct XY {
    Int x,y;
    bool operator==(const XY& other) const {
        return x == other.x && y == other.y;
    }
};
struct Join {
    XY point;
    Int slope;
    bool operator==(const Join& other) const {
        return point == other.point && slope == other.slope;
    }
};
using Leaves = array<XY,64>;
using Trace = array<Join,64>; // Heap indices 1..63. Children are 2i and 2i+1.
static Trace affine(const Leaves& leaves, bool grouped) {
    array<XY,128> points; copy(leaves.begin(),leaves.end(),points.begin()+64);
    Trace out;
    for (int width=32; width; width/=2) {
        vector<Int> dx; dx.reserve(width);
        for (int i=width; i<2*width; ++i) dx.push_back(points[2*i+1].x-points[2*i].x);
        vector<Int> reciprocals;
        if (grouped) reciprocals=batch_inverse(dx);
        else { reciprocals.reserve(width); for (const auto& d:dx) reciprocals.push_back(inverse(d)); }
        for (int i=width; i<2*width; ++i) {
            const auto& a=points[2*i]; const auto& b=points[2*i+1];
            Int slope=(b.y-a.y)*reciprocals[i-width];
            Int x=square(slope)-a.x-b.x;
            points[i]={x,slope*(a.x-x)-a.y}; out[i]={points[i],move(slope)};
        }
    }
    return out;
}
struct Jacobian { Int x,y,z; };
static Trace projective(const Leaves& leaves) {
    array<Jacobian,128> points;
    for (size_t j=0; j<leaves.size(); ++j) points[64+j]={leaves[j].x,leaves[j].y,word(1)};
    array<Int,64> numerators;
    for (int i=63; i>=1; --i) {
        const auto& a=points[2*i]; const auto& b=points[2*i+1];
        Int u1,u2,s1,s2;
        if (i>=32) { u1=a.x; u2=b.x; s1=a.y; s2=b.y; }
        else {
            Int aa=square(a.z), bb=square(b.z);
            u1=a.x*bb; u2=b.x*aa; s1=a.y*(bb*b.z); s2=b.y*(aa*a.z);
        }
        Int h=u2-u1, r=s2-s1, hh=square(h), hhh=h*hh, v=u1*hh;
        Int x=square(r)-hhh-v-v;
        Int z=(i>=32) ? h : (a.z*b.z)*h;
        points[i]={x,r*(v-x)-s1*hhh,move(z)};
        numerators[i]=move(r); // The affine slope is r / (h*z_left*z_right).
    }
    vector<Int> denominators; denominators.reserve(63);
    for (int i=1; i<=63; ++i) denominators.push_back(points[i].z);
    auto inv_z=batch_inverse(denominators); Trace out;
    for (int i=1; i<=63; ++i) {
        const Int& inv=inv_z[i-1]; Int inv2=square(inv);
        out[i]={{points[i].x*inv2,points[i].y*(inv2*inv)},numerators[i]*inv};
    }
    return out;
}
static Trace generate(int profile, const Leaves& leaves) {
    if (profile==2) return projective(leaves);
    return affine(leaves,profile==1);
}
static void check_trace(const Leaves& leaves, const Trace& trace, const XY& expected) {
    array<XY,128> p; copy(leaves.begin(),leaves.end(),p.begin()+64);
    for (int i=63; i>=1; --i) {
        const auto& a=p[2*i]; const auto& b=p[2*i+1]; const auto& j=trace[i];
        require(!(a.x==b.x), "fixture has exceptional join");
        require(j.slope*(b.x-a.x)==b.y-a.y, "slope equation");
        require(j.point.x==square(j.slope)-a.x-b.x, "x equation");
        require(j.point.y==j.slope*(a.x-j.point.x)-a.y, "y equation");
        p[i]=j.point;
    }
    require(p[1]==expected, "OpenSSL scalar multiplication mismatch");
}
static Int fixture_scalar(const string& label) {
    unsigned char hash[32]; require(SHA256(reinterpret_cast<const unsigned char*>(label.data()),label.size(),hash)!=nullptr,"SHA256");
    Int raw,r; require(BN_bin2bn(hash,32,raw.get())!=nullptr,"hash integer");
    require(BN_nnmod(r.get(),raw.get(),order_n.get(),ctx.get()),"scalar reduction"); return r;
}
static XY reference_point(const EC_GROUP* group, const Int& scalar) {
    unique_ptr<EC_POINT,decltype(&EC_POINT_free)> p{EC_POINT_new(group),EC_POINT_free};
    require(p && EC_POINT_mul(group,p.get(),scalar.get(),nullptr,nullptr,ctx.get()),"EC_POINT_mul");
    XY result; require(EC_POINT_get_affine_coordinates(group,p.get(),result.x.get(),result.y.get(),ctx.get()),"reference affine point"); return result;
}
using Table=array<array<XY,16>,64>;
static Table make_table(const EC_GROUP* group) {
    // Public fixture offsets sum to zero. All profiles use the same table.
    Table table; Int accumulated=word(0), step=word(1);
    for (int i=0; i<64; ++i) {
        Int offset=(i==63) ? minus_mod(word(0),accumulated,order_n) : fixture_scalar("SR1/inversion-bench/offset/"+to_string(i));
        accumulated=plus_mod(accumulated,offset,order_n); Int k=offset;
        for (int d=0; d<16; ++d) { table[i][d]=reference_point(group,k); k=plus_mod(k,step,order_n); }
        for (int bit=0; bit<4; ++bit) step=plus_mod(step,step,order_n);
    }
    require(BN_is_zero(accumulated.get()),"offset sum"); return table;
}
struct Fixture { Leaves leaves; XY expected; };
static Fixture fixture(const Table& table, const EC_GROUP* group, const Int& scalar) {
    Fixture f; f.expected=reference_point(group,scalar);
    for (int i=0; i<64; ++i) {
        int d=0; for (int b=0; b<4; ++b) d|=BN_is_bit_set(scalar.get(),4*i+b)<<b;
        f.leaves[i]=table[i][d];
    }
    return f;
}
static uint64_t cpu_ns() { timespec t{}; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"thread clock"); return uint64_t(t.tv_sec)*1000000000ULL+t.tv_nsec; }
static void append_word(vector<unsigned char>& bytes, const Int& n) {
    size_t pos=bytes.size(); bytes.resize(pos+32); require(BN_bn2binpad(n.get(),bytes.data()+pos,32)==32,"coordinate encoding");
}
static string digest(const vector<unsigned char>& bytes) {
    unsigned char h[32]; require(SHA256(bytes.data(),bytes.size(),h)!=nullptr,"corpus hash");
    ostringstream out; out<<hex<<setfill('0'); for (auto c:h) out<<setw(2)<<unsigned(c); return out.str();
}
static void run() {
    unique_ptr<EC_GROUP,decltype(&EC_GROUP_free)> group{EC_GROUP_new_by_curve_name(NID_secp256k1),EC_GROUP_free};
    require(ctx && group,"OpenSSL setup"); Int a,b;
    require(EC_GROUP_get_curve(group.get(),prime.get(),a.get(),b.get(),ctx.get()),"field");
    require(EC_GROUP_get_order(group.get(),order_n.get(),ctx.get()),"group order");
    auto table=make_table(group.get()); vector<Int> scalars{word(1),minus_mod(order_n,word(1),order_n)};
    for (int i=0; i<12; ++i) scalars.push_back(fixture_scalar("SR1/inversion-bench/account/"+to_string(i)));
    vector<Fixture> corpus; for (const auto& k:scalars) corpus.push_back(fixture(table,group.get(),k));
    array<size_t,3> observed{}; const array<size_t,3> required_calls{63,6,1}; vector<unsigned char> transcript;
    for (const auto& f:corpus) {
        Trace reference;
        for (int profile=0; profile<3; ++profile) {
            inversion_calls=0; Trace t=generate(profile,f.leaves); observed[profile]=inversion_calls;
            require(observed[profile]==required_calls[profile],"field inversion count");
            check_trace(f.leaves,t,f.expected);
            if (profile==0) reference=move(t); else require(reference==t,"full trace differs");
        }
        for (int i=1; i<=63; ++i) { append_word(transcript,reference[i].slope); append_word(transcript,reference[i].point.x); append_word(transcript,reference[i].point.y); }
    }
    // Exercise a zero denominator at a leaf join and at an internal join.
    for (int depth=0; depth<2; ++depth) {
        Leaves bad=corpus.front().leaves;
        if (depth==0) bad[1]=bad[0]; else { bad[2]=bad[0]; bad[3]=bad[1]; }
        for (int profile=0; profile<3; ++profile) {
            bool rejected=false; try { (void)generate(profile,bad); } catch (const domain_error&) { rejected=true; }
            require(rejected,"accepted exceptional join");
        }
    }
    auto altered=generate(2,corpus.front().leaves); altered[17].slope=altered[17].slope+word(1);
    bool caught=false; try { check_trace(corpus.front().leaves,altered,corpus.front().expected); } catch (const runtime_error& e) { caught=string(e.what())=="slope equation"; }
    require(caught,"changed internal slope");
    array<vector<uint64_t>,3> samples;
    for (int cycle=0; cycle<2; ++cycle) {
        array<int,3> execution_order{0,1,2};
        do {
            for (int profile:execution_order) {
                uint64_t start=cpu_ns();
                for (const auto& f:corpus) { Trace t=generate(profile,f.leaves); require(t[1].point==f.expected,"timed root"); }
                samples[profile].push_back(cpu_ns()-start);
            }
        } while (next_permutation(execution_order.begin(),execution_order.end()));
    }
    const array<string,3> names{"affine_individual","affine_level_batch","jacobian_whole_tree"};
    cout<<"{\"schema\":1,\"status\":\"PASS\",\"proposal\":\"sit-bip-0501-scalar-public-seed-recovery\",\"scalar_fixtures\":"<<corpus.size()<<",\"joins_per_scalar\":63,\"trace_sha256\":\""<<digest(transcript)<<"\",\"openssl\":\""<<OpenSSL_version(OPENSSL_VERSION)<<"\",\"controls\":[\"equal_leaf_children\",\"equal_internal_children\",\"changed_internal_slope\"],\"profiles\":{";
    for (int i=0; i<3; ++i) {
        if (i) cout<<',';
        cout<<'\"'<<names[i]<<"\":{\"explicit_field_inversions_per_scalar\":"<<observed[i]<<",\"corpus_thread_ns\":[";
        for (size_t j=0; j<samples[i].size(); ++j) { if (j) cout<<','; cout<<samples[i][j]; } cout<<"]}";
    }
    cout<<"},\"scope\":\"Native variable-time witness generation on deterministic synthetic digit tables and account scalars. Timings include intermediate allocations, trace construction, destruction and root comparison. Table building, digit selection, seed authentication, proof generation and proof verification are outside the timer. Exceptional joins are rejected. Universal exception freedom for the fixture table is unproved.\"}\n";
}
int main() { try { run(); return 0; } catch (const exception& e) { cerr<<e.what()<<'\n'; return 1; } }
