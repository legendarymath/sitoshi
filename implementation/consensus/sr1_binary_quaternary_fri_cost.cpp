// Public Goldilocks FRI wire experiment for SIT-BIP-0501. Linux, C++17, libcrypto.
// Profile and fixture identity are public inputs. All integers on wire are LE.
// Hash leaves contain one complete fold coset. No salts, DEEP step or seed AIR.
#include <openssl/sha.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using F = uint64_t;
using Bytes = std::vector<unsigned char>;
using Hash = std::array<unsigned char, 32>;
using Values = std::vector<F>;
using Positions = std::set<size_t>;
constexpr F EPS = 0xffffffffULL, P = 0xffffffff00000001ULL;
constexpr size_t N = size_t(1) << 21, DEGREE_BOUND = size_t(1) << 15;
constexpr size_t TERMINAL = 32, QUERIES = 81;

static void require(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }
static F add(F a, F b) {
    F c = a + b;
    if (c < a) return c + EPS;
    return c >= P ? c - P : c;
}
static F sub(F a, F b) { return a >= b ? a - b : P - (b - a); }
static F mul(F a, F b) {
    __uint128_t product = __uint128_t(a) * b;
    F lo = F(product), hi = F(product >> 64);
    if (lo >= P) lo -= P;
    return add(sub(lo, hi >> 32), (hi & EPS) * EPS);
}
static F power(F a, F e) {
    F result = 1;
    while (e) {
        if (e & 1) result = mul(result, a);
        a = mul(a, a);
        e >>= 1;
    }
    return result;
}
static F root(size_t n) { return power(7, (P - 1) / n); }
static F half(F a) { return (a >> 1) + ((a & 1) ? ((P >> 1) + 1) : 0); }
static F horner(const Values& coeff, F x) {
    F v = 0;
    for (auto i = coeff.rbegin(); i != coeff.rend(); ++i) v = add(mul(v, x), *i);
    return v;
}
static void put64(unsigned char* dst, F v) {
    for (unsigned i = 0; i < 8; ++i) dst[i] = static_cast<unsigned char>(v >> (8 * i));
}
static F get64(const unsigned char* src) {
    F v = 0;
    for (unsigned i = 0; i < 8; ++i) v |= F(src[i]) << (8 * i);
    return v;
}
static void append64(Bytes& dst, F v) {
    size_t at = dst.size();
    dst.resize(at + 8);
    put64(dst.data() + at, v);
}
static Hash digest(const unsigned char* p, size_t n) {
    SHA256_CTX ctx;
    Hash h;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, p, n);
    SHA256_Final(h.data(), &ctx);
    return h;
}
static Hash parent(const Hash& left, const Hash& right) {
    unsigned char buf[65];
    buf[0] = 1;
    std::memcpy(buf + 1, left.data(), 32);
    std::memcpy(buf + 33, right.data(), 32);
    return digest(buf, sizeof(buf));
}
using Coset = std::array<F, 4>;
static Hash leaf(const Coset& y, unsigned r) {
    unsigned char buf[33];
    buf[0] = 0;
    for (unsigned k = 0; k < r; ++k) put64(buf + 1 + 8 * k, y[k]);
    return digest(buf, 1 + 8 * r);
}
static Hash absorb(const Hash& h, unsigned char tag, const unsigned char* p, size_t n) {
    Bytes b(h.begin(), h.end());
    b.push_back(tag);
    b.insert(b.end(), p, p + n);
    return digest(b.data(), b.size());
}
static F draw(const Hash& state, unsigned char tag, F counter) {
    unsigned char b[8];
    put64(b, counter);
    return get64(absorb(state, tag, b, sizeof(b)).data());
}
struct Transcript {
    Hash state;
    Transcript(unsigned owner, unsigned r) {
        std::string label = "Sitoshi/public-fri-wire/v1";
        Bytes b(label.begin(), label.end());
        append64(b, owner);
        append64(b, r);
        append64(b, N);
        append64(b, DEGREE_BOUND);
        append64(b, TERMINAL);
        append64(b, QUERIES);
        state = digest(b.data(), b.size());
    }
    F commit(const Hash& commitment) {
        state = absorb(state, 2, commitment.data(), commitment.size());
        for (F counter = 0;; ++counter) {
            F a = draw(state, 3, counter);
            if (a < P) return a;
        }
    }
    Positions queries(const Values& terminal, unsigned r) const {
        Bytes b;
        for (F a : terminal) append64(b, a);
        Hash seed = absorb(state, 4, b.data(), b.size());
        Positions q;
        for (F counter = 0; q.size() < QUERIES; ++counter)
            q.insert(draw(seed, 5, counter) & (N / r - 1));
        return q;
    }
};

static Values evaluations(const Values& coeff) {
    Values a(N), twiddle(N / 2, 1);
    std::copy(coeff.begin(), coeff.end(), a.begin());
    F omega = root(N);
    require(power(omega, N / 2) == P - 1, "domain order");
    for (size_t i = 1; i < twiddle.size(); ++i) twiddle[i] = mul(twiddle[i-1], omega);
    for (size_t i = 1, j = 0; i < N; ++i) {
        size_t bit = N >> 1;
        while (j & bit) { j ^= bit; bit >>= 1; }
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (size_t len = 2; len <= N; len *= 2) {
        for (size_t start = 0; start < N; start += len) {
            for (size_t k = 0; k < len / 2; ++k) {
                F u = a[start+k], v = mul(a[start+k+len/2], twiddle[k*(N/len)]);
                a[start+k] = add(u, v);
                a[start+k+len/2] = sub(u, v);
            }
        }
    }
    for (size_t k : {size_t(0), size_t(1), N/3, N-1})
        require(a[k] == horner(coeff, power(omega, k)), "FFT versus Horner");
    return a;
}
static F pair_fold(F a, F b, F scale) { return half(add(add(a, b), mul(scale, sub(a, b)))); }
struct Layer {
    Values values;
    std::vector<Hash> tree;
    size_t width;
    unsigned r;
    Coset at(size_t i) const {
        Coset y{};
        for (unsigned k = 0; k < r; ++k) y[k] = values[i + k * width];
        return y;
    }
    Layer(Values v, unsigned arity) : values(std::move(v)), width(values.size()/arity), r(arity) {
        tree.resize(2 * width);
        for (size_t i = 0; i < width; ++i) tree[width+i] = leaf(at(i), r);
        for (size_t i = width-1; i; --i) tree[i] = parent(tree[2*i], tree[2*i+1]);
    }
    Values fold(F alpha) const {
        Values out(width);
        F step = power(root(values.size()), P-2), inverse_i = power(root(r), P-2);
        F u = alpha;
        for (size_t j = 0; j < width; ++j, u = mul(u, step)) {
            Coset y = at(j);
            if (r == 2) out[j] = pair_fold(y[0], y[1], u);
            else {
                F even = pair_fold(y[0], y[2], u);
                F odd = pair_fold(y[1], y[3], mul(u, inverse_i));
                out[j] = pair_fold(even, odd, mul(u, u));
            }
        }
        return out;
    }
};
struct Commitment {
    std::vector<Layer> layers;
    Transcript transcript;
    Values terminal;
    Commitment(const Values& first, Values coeff, unsigned owner, unsigned r) : transcript(owner, r) {
        Values v = first;
        while (coeff.size() > TERMINAL) {
            layers.emplace_back(std::move(v), r);
            const Layer& layer = layers.back();
            F alpha = transcript.commit(layer.tree[1]);
            v = layer.fold(alpha);
            Values next(coeff.size()/r);
            for (size_t j = 0; j < next.size(); ++j) {
                F c = 0;
                for (unsigned k = r; k-- > 0;) c = add(mul(c, alpha), coeff[r*j+k]);
                next[j] = c;
            }
            coeff = std::move(next);
        }
        F x = 1, step = root(v.size());
        for (F y : v) {
            require(y == horner(coeff, x), "coefficient fold versus coset fold");
            x = mul(x, step);
        }
        terminal = std::move(coeff);
    }
};
struct Wire {
    Bytes bytes;
    size_t roots = 0, fields = 0, siblings = 0, terminal = 0;
};
static Positions groups(const Positions& indices, size_t width) {
    Positions result;
    for (size_t j : indices) result.insert(j % width);
    return result;
}
static void append_hash(Bytes& b, const Hash& h) { b.insert(b.end(), h.begin(), h.end()); }
static Wire encode(const Commitment& c, unsigned r, const Values& terminal) {
    Wire w;
    w.bytes.push_back(static_cast<unsigned char>(r));
    for (const Layer& layer : c.layers) { append_hash(w.bytes, layer.tree[1]); w.roots += 32; }
    for (F v : terminal) { append64(w.bytes, v); w.terminal += 8; }
    Positions current = c.transcript.queries(terminal, r), known;
    for (const Layer& layer : c.layers) {
        Positions active = groups(current, layer.width), nodes;
        for (size_t j : active) {
            nodes.insert(layer.width + j);
            for (unsigned k = 0; k < r; ++k) {
                size_t pos = j + k * layer.width;
                if (!known.count(pos)) { append64(w.bytes, layer.values[pos]); w.fields += 8; }
            }
        }
        while (*nodes.begin() != 1) {
            Positions up;
            for (size_t i : nodes) {
                if (!nodes.count(i ^ 1)) { append_hash(w.bytes, layer.tree[i ^ 1]); w.siblings += 32; }
                up.insert(i/2);
            }
            nodes = std::move(up);
        }
        current = active;
        known = std::move(active);
    }
    require(w.bytes.size() == 1 + w.roots + w.terminal + w.fields + w.siblings, "wire accounting");
    return w;
}
struct Reader {
    const Bytes& b;
    size_t pos = 0;
    const unsigned char* take(size_t n) {
        if (n > b.size() - pos) throw std::invalid_argument("short wire");
        const auto* p = b.data() + pos;
        pos += n;
        return p;
    }
    F field() {
        F x = get64(take(8));
        if (x >= P) throw std::invalid_argument("field encoding");
        return x;
    }
    Hash hash() { Hash h; std::memcpy(h.data(), take(32), 32); return h; }
};
// Inverse DFT of the coset followed by evaluation at alpha/x. Independent of pair_fold.
static F verifier_fold(const Coset& y, unsigned r, F u, F inv_zeta, F inv_r) {
    F sum = 0;
    for (unsigned k = 0; k < r; ++k) {
        F weight = 1;
        for (unsigned j = 1; j < r; ++j) weight = add(1, mul(u, weight));
        sum = add(sum, mul(y[k], weight));
        u = mul(u, inv_zeta);
    }
    return mul(sum, inv_r);
}
enum class Check { pass, format, commitment, terminal };
static Check verify(const Bytes& bytes, unsigned owner, unsigned r, const Hash& anchor) {
    try {
        Reader in{bytes};
        if (*in.take(1) != r) return Check::format;
        Transcript t(owner, r);
        std::vector<Hash> roots;
        Values alphas;
        for (size_t bound = DEGREE_BOUND; bound > TERMINAL; bound /= r) {
            roots.push_back(in.hash());
            alphas.push_back(t.commit(roots.back()));
        }
        if (roots.front() != anchor) return Check::commitment;
        Values terminal(TERMINAL);
        for (F& v : terminal) v = in.field();
        Positions q = t.queries(terminal, r);
        std::map<size_t, F> incoming;
        size_t n = N;
        F inv_zeta = power(root(r), P-2), inv_r = power(r, P-2);
        for (size_t layer = 0; layer < roots.size(); ++layer) {
            size_t width = n/r;
            F inv_root = power(root(n), P-2);
            Positions active = groups(q, width);
            std::map<size_t, Hash> nodes;
            std::map<size_t, F> next;
            for (size_t j : active) {
                Coset y{};
                for (unsigned k = 0; k < r; ++k) {
                    auto it = incoming.find(j + k * width);
                    y[k] = it == incoming.end() ? in.field() : it->second;
                }
                nodes.emplace(width+j, leaf(y, r));
                F u = mul(alphas[layer], power(inv_root, j));
                next.emplace(j, verifier_fold(y, r, u, inv_zeta, inv_r));
            }
            while (nodes.begin()->first != 1) {
                std::map<size_t, Hash> up;
                for (const auto& entry : nodes) {
                    size_t i = entry.first;
                    if (up.count(i/2)) continue;
                    auto it = nodes.find(i ^ 1);
                    Hash sibling = it == nodes.end() ? in.hash() : it->second;
                    up.emplace(i/2, (i & 1) ? parent(sibling, entry.second) : parent(entry.second, sibling));
                }
                nodes = std::move(up);
            }
            if (nodes.begin()->second != roots[layer]) return Check::commitment;
            n = width;
            q = std::move(active);
            incoming = std::move(next);
        }
        if (in.pos != bytes.size()) return Check::format;
        F omega = root(n);
        for (const auto& entry : incoming)
            if (horner(terminal, power(omega, entry.first)) != entry.second) return Check::terminal;
        return Check::pass;
    } catch (const std::invalid_argument&) { return Check::format; }
}
struct Sample { Wire wire; Hash anchor; };
static Sample prepare(const Values& v, const Values& coeff, unsigned owner, unsigned r) {
    Commitment c(v, coeff, owner, r);
    Hash anchor = c.layers.front().tree[1];
    Wire honest = encode(c, r, c.terminal);
    require(verify(honest.bytes, owner, r, anchor) == Check::pass, "honest opening");
    Values bad = c.terminal;
    bad[0] = add(bad[0], 1);
    Wire rebuilt = encode(c, r, bad);
    require(verify(rebuilt.bytes, owner, r, anchor) == Check::terminal, "rebuilt false terminal");
    Bytes edit = honest.bytes;
    size_t first_field = 1 + honest.roots + honest.terminal;
    F original = get64(edit.data() + first_field);
    put64(edit.data() + first_field, add(original, 1));
    require(verify(edit, owner, r, anchor) == Check::commitment, "changed field");
    put64(edit.data() + first_field, P);
    require(verify(edit, owner, r, anchor) == Check::format, "noncanonical field");
    edit = honest.bytes;
    edit.pop_back();
    require(verify(edit, owner, r, anchor) == Check::format, "truncated wire");
    edit = honest.bytes;
    edit.push_back(0);
    require(verify(edit, owner, r, anchor) == Check::format, "trailing byte");
    return {std::move(honest), anchor};
}
static int pin_core() {
    cpu_set_t allowed, one;
    CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) if (CPU_ISSET(cpu, &allowed)) {
        CPU_ZERO(&one);
        CPU_SET(cpu, &one);
        require(sched_setaffinity(0, sizeof(one), &one) == 0, "pin affinity");
        return cpu;
    }
    throw std::runtime_error("empty affinity");
}
static uint64_t cpu_ns() {
    timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "CPU clock");
    return uint64_t(t.tv_sec) * 1000000000ULL + t.tv_nsec;
}
static void check_field() {
    std::mt19937_64 rng(41501);
    for (unsigned i = 0; i < 10000; ++i) {
        F a = rng() % P, b = rng() % P;
        require(mul(a,b) == F((__uint128_t(a)*b) % P), "field multiplication");
        require(add(a,b) == F((__uint128_t(a)+b) % P), "field addition");
    }
    require(mul(P-1, P-1) == 1 && add(P-1, P-1) == P-2, "field boundaries");
}
int main() {
    try {
        int cpu = pin_core();
        check_field();
        for (unsigned owner = 0; owner < 12; ++owner) {
            std::mt19937_64 rng(0x4652490000000000ULL + owner);
            Values coeff(DEGREE_BOUND);
            for (F& x : coeff) { do { x = rng(); } while (x >= P); }
            Values v = evaluations(coeff);
            std::array<Sample,2> samples;
            std::array<std::array<uint64_t,7>,2> times{};
            for (unsigned j = 0; j < 2; ++j) {
                unsigned i = (owner+j)%2;
                samples[i] = prepare(v, coeff, owner, 2+2*i);
            }
            for (unsigned rep = 0; rep < 7; ++rep) for (unsigned j = 0; j < 2; ++j) {
                unsigned i = (owner+rep+j)%2;
                const auto& s = samples[i];
                uint64_t start = cpu_ns();
                Check result = verify(s.wire.bytes, owner, 2+2*i, s.anchor);
                times[i][rep] = cpu_ns() - start;
                require(result == Check::pass, "timed opening");
            }
            for (unsigned i = 0; i < 2; ++i) {
                const auto& w = samples[i].wire;
                std::cout << "{\"owner\":" << owner << ",\"arity\":" << 2+2*i
                    << ",\"cpu\":" << cpu << ",\"wire_B\":" << w.bytes.size()
                    << ",\"header_B\":1,\"roots_B\":" << w.roots << ",\"terminal_B\":" << w.terminal
                    << ",\"field_opening_B\":" << w.fields << ",\"siblings_B\":" << w.siblings
                    << ",\"verify_thread_cpu_ns\":[";
                for (unsigned j = 0; j < 7; ++j) std::cout << (j ? "," : "") << times[i][j];
                std::cout << "]}" << std::endl;
            }
        }
        return 0;
    } catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 1; }
}
