// Compare two replay kernels for identical three-party SHA-512 addition views.
// Benchmark inputs are synthetic. This is an isolated MPC view replay benchmark.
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
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <vector>

using U = uint64_t;
using W = std::array<U, 3>;
using State = std::array<W, 8>;
using Digest = std::array<unsigned char, SHA256_DIGEST_LENGTH>;
constexpr size_t gates = 2 * (64 * 3 + 80 * 9 + 8);
using Words = std::array<U, gates>;
constexpr int fixtures = 383;
static_assert(sizeof(U) == 8);

void check(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
void randomize(void* dst, int n) { check(RAND_bytes(static_cast<unsigned char*>(dst), n) == 1, "RAND_bytes"); }
Digest fingerprint(const Words& w) {
    Digest d{};
    check(SHA256(reinterpret_cast<const unsigned char*>(w.data()), sizeof(w), d.data()) != nullptr, "SHA256");
    return d;
}
W constant(U v) { return {v,v,v}; }
W operator^(W a, W b) { return {a[0]^b[0], a[1]^b[1], a[2]^b[2]}; }
W rotate(W a, unsigned n) {
    const unsigned right = n & 63u;
    const unsigned left = (64u - right) & 63u;
    for (U& v : a) v = (v >> right) | (v << left);
    return a;
}
W shift(W a, int n) { for (U& v : a) v >>= n; return a; }

// With the neighbor's carry supplied, the first share follows
// c[b+1] = g[b] XOR (p[b] AND c[b]), c[0] = 0. Composition uses XOR.
U serial(U g, U p) {
    U carry = 0;
    for (U bit = 1; bit != (U{1} << 63); bit <<= 1)
        carry |= ((g ^ (p & carry)) & bit) << 1;
    return carry;
}
U prefix(U g, U p) {
    for (int d = 1; d <= 32; d *= 2) {
        g ^= p & (g << d);
        p &= p << d;
    }
    return g << 1;
}

struct View { std::array<U,8> input{}, output{}; Words tape{}, messages{}; Digest hash{}; };
struct Sample { std::array<View,3> views; };
enum class Mode { Build, Serial, Prefix };
struct Circuit {
    Mode mode;
    std::array<View*,3> views;
    Words* rebuilt;
    size_t pos = 0;

    W nonlinear(W a, W b, bool addition) {
        check(pos < gates, "gate overflow");
        W word{}, g{}, p{}, cross{};
        const int count = mode == Mode::Build ? 3 : 1;
        for (int i = 0; i < count; ++i) {
            const int j = (i+1)%3;
            g[i] = (a[i]&b[i]) ^ (a[i]&b[j]) ^ (a[j]&b[i]) ^ views[i]->tape[pos] ^ views[j]->tape[pos];
            cross[i] = a[i]^b[i];
            p[i] = cross[i]^a[j]^b[j];
        }
        if (mode == Mode::Build) {
            if (addition) {
                // Share the majority as c XOR ((a XOR c) AND (b XOR c)).
                // The two carry-dependent terms use this limb's and its neighbor's carry.
                for (U bit = 1; bit != (U{1}<<63); bit <<= 1) {
                    W next{};
                    for (int i = 0; i < 3; ++i)
                        next[i] = ((g[i] ^ (p[i]&word[i]) ^ (cross[i]&word[(i+1)%3])) & bit) << 1;
                    for (int i = 0; i < 3; ++i) word[i] |= next[i];
                }
            } else word = g;
            for (int i = 0; i < 3; ++i) views[i]->messages[pos] = word[i];
        } else {
            word[1] = views[1]->messages[pos];
            word[0] = g[0];
            if (addition) {
                const U known = g[0] ^ (cross[0]&word[1]);
                word[0] = mode == Mode::Serial ? serial(known,p[0]) : prefix(known,p[0]);
            }
            (*rebuilt)[pos] = word[0];
        }
        ++pos;
        return addition ? a^b^word : word;
    }
    W add(W a, W b) { return nonlinear(a,b,true); }
    W land(W a, W b) { return nonlinear(a,b,false); }
};

constexpr U K[] = {
0x428a2f98d728ae22ULL,0x7137449123ef65cdULL,0xb5c0fbcfec4d3b2fULL,0xe9b5dba58189dbbcULL,
0x3956c25bf348b538ULL,0x59f111f1b605d019ULL,0x923f82a4af194f9bULL,0xab1c5ed5da6d8118ULL,
0xd807aa98a3030242ULL,0x12835b0145706fbeULL,0x243185be4ee4b28cULL,0x550c7dc3d5ffb4e2ULL,
0x72be5d74f27b896fULL,0x80deb1fe3b1696b1ULL,0x9bdc06a725c71235ULL,0xc19bf174cf692694ULL,
0xe49b69c19ef14ad2ULL,0xefbe4786384f25e3ULL,0x0fc19dc68b8cd5b5ULL,0x240ca1cc77ac9c65ULL,
0x2de92c6f592b0275ULL,0x4a7484aa6ea6e483ULL,0x5cb0a9dcbd41fbd4ULL,0x76f988da831153b5ULL,
0x983e5152ee66dfabULL,0xa831c66d2db43210ULL,0xb00327c898fb213fULL,0xbf597fc7beef0ee4ULL,
0xc6e00bf33da88fc2ULL,0xd5a79147930aa725ULL,0x06ca6351e003826fULL,0x142929670a0e6e70ULL,
0x27b70a8546d22ffcULL,0x2e1b21385c26c926ULL,0x4d2c6dfc5ac42aedULL,0x53380d139d95b3dfULL,
0x650a73548baf63deULL,0x766a0abb3c77b2a8ULL,0x81c2c92e47edaee6ULL,0x92722c851482353bULL,
0xa2bfe8a14cf10364ULL,0xa81a664bbc423001ULL,0xc24b8b70d0f89791ULL,0xc76c51a30654be30ULL,
0xd192e819d6ef5218ULL,0xd69906245565a910ULL,0xf40e35855771202aULL,0x106aa07032bbd1b8ULL,
0x19a4c116b8d2d0c8ULL,0x1e376c085141ab53ULL,0x2748774cdf8eeb99ULL,0x34b0bcb5e19b48a8ULL,
0x391c0cb3c5c95a63ULL,0x4ed8aa4ae3418acbULL,0x5b9cca4f7763e373ULL,0x682e6ff3d6b2b8a3ULL,
0x748f82ee5defb2fcULL,0x78a5636f43172f60ULL,0x84c87814a1f0ab72ULL,0x8cc702081a6439ecULL,
0x90befffa23631e28ULL,0xa4506cebde82bde9ULL,0xbef9a3f7b2c67915ULL,0xc67178f2e372532bULL,
0xca273eceea26619cULL,0xd186b8c721c0c207ULL,0xeada7dd6cde0eb1eULL,0xf57d4f7fee6ed178ULL,
0x06f067aa72176fbaULL,0x0a637dc5a2c898a6ULL,0x113f9804bef90daeULL,0x1b710b35131c471bULL,
0x28db77f523047d84ULL,0x32caab7b40c72493ULL,0x3c9ebe0a15c9bebcULL,0x431d67c49c100d4cULL,
0x4cc5d4becb3e42b6ULL,0x597f299cfc657e2aULL,0x5fcb6fab3ad6faecULL,0x6c44198c4a475817ULL};
static_assert(std::size(K) == 80);
using IV = std::array<U,8>;
IV pad_state(unsigned char pad) {
    constexpr char key[] = "Bitcoin seed";
    std::array<unsigned char,128> block;
    block.fill(pad);
    for (size_t i = 0; i < sizeof(key)-1; ++i) block[i] ^= key[i];
    SHA512_CTX ctx{};
    check(SHA512_Init(&ctx) && SHA512_Update(&ctx,block.data(),block.size()), "pad midstate");
    IV iv{};
    std::copy_n(ctx.h,8,iv.begin());
    return iv;
}
State compression(Circuit& c, const IV& iv, const State& message) {
    std::array<W,80> w{};
    std::copy(message.begin(),message.end(),w.begin());
    w[8] = constant(U{1}<<63);
    w[15] = constant(192*8);
    for (int i = 16; i < 80; ++i) {
        W x = w[i-15], y = w[i-2];
        W s0 = rotate(x,1)^rotate(x,8)^shift(x,7);
        W s1 = rotate(y,19)^rotate(y,61)^shift(y,6);
        W t = c.add(w[i-16],s0);
        t = c.add(t,w[i-7]);
        w[i] = c.add(t,s1);
    }
    State st{};
    for (int j = 0; j < 8; ++j) st[j] = constant(iv[j]);
    for (int i = 0; i < 80; ++i) {
        auto [a,b,k,d,e,f,g,h] = st;
        W ch = g ^ c.land(e,f^g);
        W maj = a ^ c.land(a^b,a^k);
        W t1 = c.add(h,rotate(e,14)^rotate(e,18)^rotate(e,41));
        t1 = c.add(t1,ch);
        t1 = c.add(t1,constant(K[i]));
        t1 = c.add(t1,w[i]);
        W t2 = c.add(rotate(a,28)^rotate(a,34)^rotate(a,39),maj);
        W new_e = c.add(d,t1);
        W new_a = c.add(t1,t2);
        st = {new_a,a,b,k,new_e,e,f,g};
    }
    for (int j = 0; j < 8; ++j) st[j] = c.add(st[j],constant(iv[j]));
    return st;
}
State hmac_views(Circuit& c) {
    static const IV inner = pad_state(0x36), outer = pad_state(0x5c);
    State data{};
    const int slots = c.mode == Mode::Build ? 3 : 2;
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < slots; ++j) data[i][j] = c.views[j]->input[i];
    State mid = compression(c,inner,data);
    State out = compression(c,outer,mid);
    check(c.pos == gates, "wrong HMAC gate count");
    return out;
}
void make_sample(Sample& s) {
    for (auto& v : s.views) {
        randomize(v.input.data(),sizeof(v.input));
        randomize(v.tape.data(),sizeof(v.tape));
    }
    std::array<unsigned char,64> seed{}, expected{};
    for (int i = 0; i < 8; ++i) {
        U u = s.views[0].input[i]^s.views[1].input[i]^s.views[2].input[i];
        for (int j = 0; j < 8; ++j) seed[8*i+j] = static_cast<unsigned char>(u>>(56-8*j));
    }
    unsigned int len = 0;
    check(HMAC(EVP_sha512(),"Bitcoin seed",12,seed.data(),seed.size(),expected.data(),&len) && len == 64,"HMAC oracle");
    Circuit c{Mode::Build,{&s.views[0],&s.views[1],&s.views[2]},nullptr};
    State out = hmac_views(c);
    for (int i = 0; i < 8; ++i) {
        U actual = out[i][0]^out[i][1]^out[i][2];
        for (int j = 0; j < 8; ++j)
            check(static_cast<unsigned char>(actual>>(56-8*j)) == expected[8*i+j],"HMAC output mismatch");
        for (int j = 0; j < 3; ++j) s.views[j].output[i] = out[i][j];
    }
    for (auto& v : s.views) v.hash = fingerprint(v.messages);
}
bool replay(Sample& s, int party, Mode mode, Words& scratch) {
    View& first = s.views[party];
    View& neighbor = s.views[(party+1)%3];
    Circuit c{mode,{&first,&neighbor,nullptr},&scratch};
    State out = hmac_views(c);
    if (fingerprint(scratch) != first.hash) return false;
    for (int i = 0; i < 8; ++i)
        if (out[i][0] != first.output[i] || out[i][1] != neighbor.output[i]) return false;
    return true;
}
int pin() {
    cpu_set_t allowed, one;
    check(sched_getaffinity(0,sizeof(allowed),&allowed) == 0,"get affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) if (CPU_ISSET(i,&allowed)) {
        CPU_ZERO(&one); CPU_SET(i,&one);
        check(sched_setaffinity(0,sizeof(one),&one) == 0,"set affinity");
        return i;
    }
    throw std::runtime_error("empty affinity");
}
U cpu_ns() {
    timespec t{};
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t) == 0,"thread clock");
    return U(t.tv_sec)*1000000000+t.tv_nsec;
}
int main() try {
    const int cpu = pin();
    for (int bit = 0; bit < 64; ++bit) {
        U g = U{1}<<bit;
        for (U p : {U{0},~U{0},g,~g,U{0xaaaaaaaaaaaaaaaaULL}})
            check(serial(g,p) == prefix(g,p),"carry boundary");
    }
    std::vector<Sample> samples(fixtures);
    for (auto& s : samples) make_sample(s);
    Words scratch{};
    for (int party = 0; party < 3; ++party) {
        for (Mode m : {Mode::Serial,Mode::Prefix}) {
            auto& sample = samples.front();
            check(replay(sample,party,m,scratch),"orientation control");
            check(scratch == sample.views[party].messages,"literal opening mismatch");
            auto& last = sample.views[(party+1)%3].messages.back();
            last ^= U{1}<<63;
            check(!replay(sample,party,m,scratch),"corrupted final carry accepted");
            last ^= U{1}<<63;
        }
    }
    auto pass = [&](Mode m) {
        const U start = cpu_ns();
        for (int i = 0; i < fixtures; ++i) check(replay(samples[i],i%3,m,scratch),"paired replay failed");
        return cpu_ns()-start;
    };
    pass(Mode::Serial); pass(Mode::Prefix);
    std::cout << "{\"cpu\":" << cpu << ",\"fixtures\":" << fixtures << ",\"words_per_neighbor_view\":" << gates << ",\"rows\":[";
    for (int i = 0; i < 8; ++i) {
        U s,p;
        if (i%2) { p = pass(Mode::Prefix); s = pass(Mode::Serial); }
        else { s = pass(Mode::Serial); p = pass(Mode::Prefix); }
        if (i) std::cout << ',';
        std::cout << "{\"pair\":" << i << ",\"prefix_first\":" << (i%2 ? "true":"false") << ",\"serial_thread_ns\":" << s << ",\"prefix_thread_ns\":" << p << '}';
    }
    std::cout << "],\"status\":\"PASS\"}\n";
    return 0;
} catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
