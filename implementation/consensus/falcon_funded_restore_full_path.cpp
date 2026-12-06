// Falcon-padded-512 funded-backup preflight benchmark. Linux, C++17.
// stdin: exactly eight disposable (897-byte published key, 1281-byte archive) pairs.
// stdout: timings only. The verify command generates and signs with each fixture.
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <time.h>
#include <vector>

namespace {
constexpr int N = 512, Q = 12289, T = 40961;
using Poly = std::array<int, N>;
using Bytes = std::vector<unsigned char>;
using Wide = std::array<int64_t, N>;
void require(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }

int residue(int64_t x, int p) {
    int r = static_cast<int>(x % p);
    return r < 0 ? r + p : r;
}

template<int P> int mul(int a, int b) { return static_cast<int>(int64_t(a) * b % P); }
template<int P> int power(int a, int e) {
    int r = 1;
    for (; e; e >>= 1, a = mul<P>(a, a)) if (e & 1) r = mul<P>(r, a);
    return r;
}

// Forward evaluation at psi^(2j+1). Inverse returns coefficients in [0,P).
template<int P> class Ring {
    Poly twist{}, untwist{}, roots{}, inverse_roots{}, reverse{};
    void transform(Poly& a, const Poly& powers) const {
        for (int i = 0; i < N; ++i) if (i < reverse[i]) std::swap(a[i], a[reverse[i]]);
        for (int width = 2; width <= N; width *= 2) {
            int half = width / 2, step = N / width;
            for (int base = 0; base < N; base += width) {
                for (int j = 0; j < half; ++j) {
                    int u = a[base+j], v = mul<P>(a[base+j+half], powers[j*step]);
                    int s = u + v, d = u - v;
                    a[base+j] = s >= P ? s-P : s;
                    a[base+j+half] = d < 0 ? d+P : d;
                }
            }
        }
    }
public:
    Ring() {
        int psi = 2;
        while (psi < P && power<P>(psi, N) != P-1) ++psi;
        require(psi < P, "missing primitive twist");
        int inv = power<P>(psi, P-2), scale = power<P>(N, P-2);
        twist[0] = roots[0] = inverse_roots[0] = 1;
        untwist[0] = scale;
        for (int i = 1; i < N; ++i) {
            twist[i] = mul<P>(twist[i-1], psi);
            untwist[i] = mul<P>(untwist[i-1], inv);
            roots[i] = mul<P>(roots[i-1], mul<P>(psi, psi));
            inverse_roots[i] = mul<P>(inverse_roots[i-1], mul<P>(inv, inv));
            reverse[i] = reverse[i/2]/2 + (i%2)*(N/2);
        }
    }
    Poly forward(const Poly& a) const {
        Poly b{};
        for (int i = 0; i < N; ++i) b[i] = mul<P>(residue(a[i], P), twist[i]);
        transform(b, roots);
        return b;
    }
    Poly inverse(Poly a) const {
        transform(a, inverse_roots);
        for (int i = 0; i < N; ++i) a[i] = mul<P>(a[i], untwist[i]);
        return a;
    }
};

Wide schoolbook(const Poly& a, const Poly& b) {
    Wide c{};
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N-i; ++j) c[i+j] += int64_t(a[i]) * b[j];
        for (int j = N-i; j < N; ++j) c[i+j-N] -= int64_t(a[i]) * b[j];
    }
    return c;
}

template<int P> void check_plan(const Ring<P>& ring) {
    Poly a{}, b{};
    for (int i = 0; i < N; ++i) { a[i] = (151*i+85)%491-245; b[i] = (i*i+31)%503-251; }
    Wide want = schoolbook(a, b);
    Poly x = ring.forward(a), y = ring.forward(b);
    for (int i = 0; i < N; ++i) x[i] = mul<P>(x[i], y[i]);
    Poly got = ring.inverse(x);
    for (int i = 0; i < N; ++i) require(got[i] == residue(want[i], P), "negacyclic product mismatch");
}

// All three Falcon fields end on byte boundaries at logn=9. Check lengths first.
struct Reader {
    const Bytes& data;
    size_t pos = 1;
    uint32_t acc = 0;
    int bits = 0;
    int get(int width) {
        while (bits < width) { acc = (acc << 8) | data.at(pos++); bits += 8; }
        bits -= width;
        return int((acc >> bits) & ((1u << width)-1));
    }
    bool small(Poly& a, int width) {
        const int sign = 1 << (width-1);
        for (int& v : a) {
            int raw = get(width);
            if (raw == sign) return false;
            v = raw < sign ? raw : raw-2*sign;
        }
        return true;
    }
};

enum class Result { ok, encoding, nonunit, funding, range, determinant };
enum class Method { direct, transform };
struct Checker {
    Ring<Q> q;
    Ring<T> t;
    Result check(const Bytes& pk, const Bytes& sk, Method method) const {
        if (pk.size()!=897 || sk.size()!=1281 || pk[0]!=0x09 || sk[0]!=0x59) return Result::encoding;
        Reader pub{pk}, sec{sk};
        Poly h{}, f{}, g{}, F{}, G{};
        for (int& v : h) { v = pub.get(14); if (v >= Q) return Result::encoding; }
        if (!sec.small(f, 6) || !sec.small(g, 6) || !sec.small(F, 8)) return Result::encoding;
        const Poly hq = q.forward(h), fq = q.forward(f);
        if (std::find(fq.begin(), fq.end(), 0) != fq.end()) return Result::nonunit;
        Poly gq = q.forward(g), Gq = q.forward(F);
        for (int i = 0; i < N; ++i) {
            if (mul<Q>(hq[i], fq[i]) != gq[i]) return Result::funding;
            Gq[i] = mul<Q>(hq[i], Gq[i]);
        }
        G = q.inverse(Gq);
        for (int& v : G) {
            if (v > Q/2) v -= Q;
            if (v < -127 || v > 127) return Result::range;
        }
        if (method == Method::direct) {
            Wide left = schoolbook(f, G), right = schoolbook(g, F);
            for (int i = 0; i < N; ++i) if (left[i]-right[i] != (i==0 ? Q : 0)) return Result::determinant;
        } else {
            // Both funded-key congruences give fG-gF=0 mod Q. Each integer
            // coefficient of fG-gF-Q has absolute value < Q*T. Thus the
            // second residue test determines exact equality coefficientwise.
            static_assert(2LL*N*31*127+Q < int64_t(Q)*T);
            Poly ft = t.forward(f), gt = t.forward(g), Ft = t.forward(F), Gt = t.forward(G);
            for (int i = 0; i < N; ++i) {
                int delta = mul<T>(ft[i], Gt[i]) - mul<T>(gt[i], Ft[i]);
                if (delta != Q && delta != Q-T) return Result::determinant;
            }
        }
        return Result::ok;
    }
};

void both(const Checker& c, const Bytes& pk, const Bytes& sk, Result expected) {
    for (Method m : {Method::direct, Method::transform}) require(c.check(pk, sk, m)==expected, "restore control failed");
}
void controls(const Checker& c, const Bytes& pk, const Bytes& sk, const Bytes& other) {
    both(c, pk, sk, Result::ok);
    both(c, other, sk, Result::funding);
    Bytes bad = sk;
    bad.pop_back(); both(c, pk, bad, Result::encoding);
    bad = sk; bad[0] ^= 1; both(c, pk, bad, Result::encoding);
    bad = sk; bad[1] = (bad[1]&3) | 0x80; both(c, pk, bad, Result::encoding);
    bad = sk; bad.back() = 128; both(c, pk, bad, Result::encoding);
    Bytes badpk = pk; badpk[1] = 255; badpk[2] |= 252; both(c, badpk, sk, Result::encoding);
    bad = sk; std::fill(bad.begin()+1, bad.begin()+385, 0); both(c, pk, bad, Result::nonunit);
    // F uses signed, byte-aligned coefficients. Negating F also negates the
    // reconstructed G. All modular funding checks pass, but the determinant is -Q.
    bad = sk;
    for (size_t i = bad.size()-N; i < bad.size(); ++i) bad[i] = static_cast<unsigned char>(0u-bad[i]);
    both(c, pk, bad, Result::determinant);
    std::fill(bad.end()-N, bad.end(), 0); both(c, pk, bad, Result::determinant);
}

int64_t cpu_ns() {
    timespec s{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &s)==0, "thread clock unavailable");
    return int64_t(s.tv_sec)*1000000000+s.tv_nsec;
}
int64_t sample(const Checker& c, const Bytes& pk, const Bytes& sk, Method m) {
    int64_t start = cpu_ns();
    asm volatile("" ::: "memory");
    Result r = c.check(pk, sk, m);
    asm volatile("" ::: "memory");
    int64_t elapsed = cpu_ns()-start;
    require(r==Result::ok && elapsed>0, "timed restore failed");
    return elapsed;
}
Bytes take(size_t n) {
    Bytes b(n);
    require(bool(std::cin.read(reinterpret_cast<char*>(b.data()), static_cast<std::streamsize>(n))), "short fixture stream");
    return b;
}
} // namespace

int main() try {
    Checker checker;
    check_plan(checker.q); check_plan(checker.t);
    std::array<Bytes,8> keys, archives;
    for (size_t k=0; k<keys.size(); ++k) { keys[k]=take(897); archives[k]=take(1281); }
    require(std::cin.peek()==std::char_traits<char>::eof(), "trailing fixture bytes");
    std::cout << "[";
    for (size_t k=0; k<keys.size(); ++k) {
        controls(checker, keys[k], archives[k], keys[(k+1)%keys.size()]);
        for (int i=0; i<4; ++i) { sample(checker,keys[k],archives[k],Method::direct); sample(checker,keys[k],archives[k],Method::transform); }
        if (k) std::cout << ',';
        std::cout << '[';
        for (int i=0; i<31; ++i) {
            bool reversed = (i+k)%2;
            int64_t ns[2]{};
            for (int j=0; j<2; ++j) {
                int index = j ^ int(reversed);
                ns[index] = sample(checker, keys[k], archives[k], index ? Method::transform : Method::direct);
            }
            if (i) std::cout << ',';
            std::cout << '[' << ns[0] << ',' << ns[1] << ']';
        }
        std::cout << ']';
    }
    std::cout << "]\n";
    return 0;
} catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
