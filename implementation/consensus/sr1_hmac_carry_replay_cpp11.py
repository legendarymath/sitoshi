"""Measure opened SHA-512 carry reconstruction on disposable BIP-32 master HMACs."""

import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import platform
import shlex
import statistics
import subprocess
import tempfile


CASES = 219
PAIRS = 8
MASK = (1 << 64) - 1


NATIVE = r'''
#include <array>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
#include "constants.h"

template<std::size_t N> using Word = std::array<U, N>;
template<std::size_t N> using Digest = std::array<Word<N>, 8>;
template<std::size_t N> using Block = std::array<Word<N>, 16>;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

template<std::size_t N> Word<N> literal(U value) {
    Word<N> result;
    result.fill(value);  // A public constant has three equal XOR shares.
    return result;
}
template<std::size_t N> Word<N> xorw(Word<N> a, const Word<N>& b) {
    for (std::size_t i = 0; i < N; ++i) a[i] ^= b[i];
    return a;
}
template<std::size_t N> Word<N> rot(Word<N> a, unsigned n) {
    for (auto& v : a) v = (v >> n) | (v << (64 - n));
    return a;
}
template<std::size_t N> Word<N> shr(Word<N> a, unsigned n) {
    for (auto& v : a) v >>= n;
    return a;
}
template<std::size_t N> Word<N> xor3(Word<N> a, Word<N> b, Word<N> c) {
    return xorw(xorw(a, b), c);
}

struct Plain {
    Word<1> add(Word<1> a, Word<1> b) { return {{a[0] + b[0]}}; }
    Word<1> band(Word<1> a, Word<1> b) { return {{a[0] & b[0]}}; }
};

// At an AND gate parties i and j=i+1 expose their local input shares and masks.
U and_share(U a, U b, U aj, U bj, U ri, U rj) {
    return (a & b) ^ (a & bj) ^ (aj & b) ^ ri ^ rj;
}

struct Opening {
    U mask_i, mask_j, result_j;
};
struct Fixture {
    Digest<2> input, output;
    std::vector<Opening> tape;
    std::vector<U> expected_i;  // Read only during the untimed differential check.
};

struct Builder {
    Fixture& fixture;
    std::mt19937_64& random;
    unsigned party;
    std::size_t adds = 0, bands = 0;
    Builder(Fixture& f, std::mt19937_64& r, unsigned p) : fixture(f), random(r), party(p) {}
    Word<3> masks() { return {{random(), random(), random()}}; }
    void record(const Word<3>& r, const Word<3>& result) {
        unsigned j = (party + 1) % 3;
        fixture.tape.push_back({r[party], r[j], result[j]});
        fixture.expected_i.push_back(result[party]);
    }
    Word<3> band(const Word<3>& a, const Word<3>& b) {
        ++bands;
        Word<3> r = masks(), out{};
        for (unsigned i = 0; i < 3; ++i) {
            unsigned j = (i + 1) % 3;
            out[i] = and_share(a[i], b[i], a[j], b[j], r[i], r[j]);
        }
        record(r, out);
        return out;
    }
    Word<3> add(const Word<3>& a, const Word<3>& b) {
        ++adds;
        Word<3> r = masks(), carry{};
        for (unsigned bit = 0; bit < 63; ++bit) {
            Word<3> x = xorw(a, carry), y = xorw(b, carry);
            for (unsigned i = 0; i < 3; ++i) {
                unsigned j = (i + 1) % 3;
                U product = and_share(x[i], y[i], x[j], y[j], r[i], r[j]);
                carry[i] |= ((product ^ carry[i]) & (U(1) << bit)) << 1;
            }
        }
        record(r, carry);
        return xor3(a, b, carry);
    }
};

U scalar_carry(const Word<2>& a, const Word<2>& b, const Opening& o) {
    U carry = 0;
    for (unsigned bit = 0; bit < 63; ++bit) {
        U product = and_share(a[0] ^ carry, b[0] ^ carry,
                              a[1] ^ o.result_j, b[1] ^ o.result_j, o.mask_i, o.mask_j);
        carry |= ((product ^ carry) & (U(1) << bit)) << 1;
    }
    return carry;
}

U prefix_carry(const Word<2>& a, const Word<2>& b, const Opening& o) {
    // Expanding the scalar share equation gives c[k+1] = g[k] XOR p[k]*c[k].
    // Composition of two adjacent affine maps uses XOR even if both generate.
    U p = a[0] ^ b[0] ^ a[1] ^ b[1];
    U g = and_share(a[0], b[0], a[1], b[1], o.mask_i, o.mask_j)
          ^ ((a[0] ^ b[0]) & o.result_j);
    for (unsigned distance = 1; distance <= 32; distance *= 2) {
        g ^= p & (g << distance);
        p &= p << distance;
    }
    return g << 1;
}

template<bool Prefix> struct Reader {
    const Fixture& fixture;
    bool audit;
    std::size_t pos = 0;
    Reader(const Fixture& f, bool check) : fixture(f), audit(check) {}
    void consume(U first) {
        if (audit) require(first == fixture.expected_i.at(pos), "local gate differs from three-party reference");
        ++pos;
    }
    Word<2> band(const Word<2>& a, const Word<2>& b) {
        const Opening& o = fixture.tape.at(pos);
        U first = and_share(a[0], b[0], a[1], b[1], o.mask_i, o.mask_j);
        consume(first);
        return {{first, o.result_j}};
    }
    Word<2> add(const Word<2>& a, const Word<2>& b) {
        const Opening& o = fixture.tape.at(pos);
        U first = Prefix ? prefix_carry(a, b, o) : scalar_carry(a, b, o);
        consume(first);
        return xor3(a, b, Word<2>{{first, o.result_j}});
    }
};

template<std::size_t N, class Engine>
Digest<N> compress(Engine& eng, Digest<N> initial, const Block<N>& block) {
    std::array<Word<N>, 80> w;
    for (unsigned i = 0; i < 16; ++i) w[i] = block[i];
    for (unsigned i = 16; i < 80; ++i) {
        auto x = w[i-15], y = w[i-2];
        auto s0 = xor3(rot(x, 1), rot(x, 8), shr(x, 7));
        auto s1 = xor3(rot(y, 19), rot(y, 61), shr(y, 6));
        auto sum = eng.add(w[i-16], s0);
        sum = eng.add(sum, w[i-7]);
        w[i] = eng.add(sum, s1);
    }
    auto v = initial;
    for (unsigned i = 0; i < 80; ++i) {
        auto a = v[0], b = v[1], c = v[2], e = v[4], f = v[5], g = v[6];
        auto choose = xorw(g, eng.band(e, xorw(f, g)));
        auto maj = xorw(a, eng.band(xorw(a, b), xorw(a, c)));
        auto t1 = eng.add(v[7], xor3(rot(e, 14), rot(e, 18), rot(e, 41)));
        t1 = eng.add(t1, choose);
        t1 = eng.add(t1, literal<N>(K[i]));
        t1 = eng.add(t1, w[i]);
        auto t2 = eng.add(xor3(rot(a, 28), rot(a, 34), rot(a, 39)), maj);
        auto next_e = eng.add(v[3], t1);
        auto next_a = eng.add(t1, t2);
        v = {{next_a, a, b, c, next_e, e, f, g}};
    }
    for (unsigned i = 0; i < 8; ++i) v[i] = eng.add(v[i], initial[i]);
    return v;
}

Digest<1> public_midstate(unsigned pad) {
    Digest<1> initial;
    Block<1> block{};
    const std::string key = "Bitcoin seed";
    for (unsigned i = 0; i < 8; ++i) initial[i][0] = IV[i];
    for (unsigned i = 0; i < 128; ++i) {
        U byte = pad ^ (i < key.size() ? static_cast<unsigned char>(key[i]) : 0);
        block[i/8][0] |= byte << (56 - 8 * (i % 8));
    }
    Plain plain;
    return compress(plain, initial, block);
}

template<std::size_t N, class Engine>
Digest<N> master_hmac(Engine& eng, Digest<N> data, const std::array<Digest<1>, 2>& mids) {
    for (const auto& mid : mids) {
        Digest<N> h;
        Block<N> block{};
        for (unsigned i = 0; i < 8; ++i) {
            h[i] = literal<N>(mid[i][0]);
            block[i] = data[i];
        }
        block[8] = literal<N>(U(1) << 63);
        block[15] = literal<N>((128 + 64) * 8);
        data = compress(eng, h, block);
    }
    return data;
}

template<bool Prefix>
void replay(const std::vector<Fixture>& fixtures, const std::array<Digest<1>, 2>& mids, bool audit) {
    for (const auto& f : fixtures) {
        Reader<Prefix> reader(f, audit);
        auto result = master_hmac(reader, f.input, mids);
        require(result == f.output && reader.pos == f.tape.size(), "opening replay mismatch");
    }
}

U thread_ns() {
    timespec ts;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread clock unavailable");
    return U(ts.tv_sec) * 1000000000 + ts.tv_nsec;
}
template<bool Prefix>
U timed(const std::vector<Fixture>& fixtures, const std::array<Digest<1>, 2>& mids) {
    U start = thread_ns();
    replay<Prefix>(fixtures, mids, false);
    return thread_ns() - start;
}

int main() {
    try {
        Word<2> a{{~U(0), 0}}, b{{0, 0}};
        Opening long_chain{1, 0, 0};
        require(prefix_carry(a, b, long_chain) == ~U(1), "63-bit propagation failed");
        require(scalar_carry(a, b, long_chain) == ~U(1), "scalar propagation failed");
        std::array<Digest<1>, 2> mids{{public_midstate(0x36), public_midstate(0x5c)}};
        unsigned cases, pairs;
        require(bool(std::cin >> cases >> pairs) && cases == 219 && pairs == 8, "bad panel dimensions");
        std::vector<Fixture> fixtures(cases);
        std::mt19937_64 random(0x5352314341525259ULL);  // Public benchmark masks only.
        std::cin >> std::hex;
        std::size_t adds = 0, bands = 0;
        for (unsigned k = 0; k < cases; ++k) {
            auto& f = fixtures[k];
            unsigned i = k % 3, j = (i + 1) % 3;
            Digest<3> input;
            for (unsigned w = 0; w < 8; ++w) {
                U seed_word;
                require(bool(std::cin >> seed_word), "missing fixture word");
                U x = random(), y = random();
                input[w] = {{x, y, seed_word ^ x ^ y}};
                f.input[w] = {{input[w][i], input[w][j]}};
            }
            Builder builder(f, random, i);
            auto out = master_hmac(builder, input, mids);
            for (unsigned w = 0; w < 8; ++w) {
                U oracle;
                require(bool(std::cin >> oracle), "missing HMAC oracle word");
                require((out[w][0] ^ out[w][1] ^ out[w][2]) == oracle, "Python HMAC mismatch");
                f.output[w] = {{out[w][i], out[w][j]}};
            }
            adds += builder.adds;
            bands += builder.bands;
        }
        std::string extra;
        require(!(std::cin >> extra), "trailing fixture data");
        replay<false>(fixtures, mids, true);
        replay<true>(fixtures, mids, true);
        std::cout << adds << ' ' << bands << '\n';
        for (unsigned k = 0; k < pairs; ++k) {
            U scalar, prefix;
            if (k % 2 == 0) {
                scalar = timed<false>(fixtures, mids);
                prefix = timed<true>(fixtures, mids);
            } else {
                prefix = timed<true>(fixtures, mids);
                scalar = timed<false>(fixtures, mids);
            }
            std::cout << scalar << ' ' << prefix << '\n';
        }
        return EXIT_SUCCESS;
    } catch (const std::exception& err) {
        std::cerr << err.what() << '\n';
        return EXIT_FAILURE;
    }
}
'''


def cube_root(n):
    low, high = 0, 1 << ((n.bit_length() + 2) // 3)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**3 <= n:
            low = mid
        else:
            high = mid
    return low


def constants_header():
    primes = [n for n in range(2, 500) if all(n % d for d in range(2, math.isqrt(n) + 1))][:80]
    iv = [math.isqrt(p << 128) & MASK for p in primes[:8]]
    rounds = [cube_root(p << 192) & MASK for p in primes]
    def array(name, values):
        return 'static const U ' + name + '[] = {' + ', '.join(hex(v) + 'ULL' for v in values) + '};\n'
    return array('IV', iv) + array('K', rounds)


def panel():
    lines = [f'{CASES} {PAIRS}']
    for i in range(CASES):
        seed = hashlib.sha512(b'Sitoshi SR1 carry replay v1\x00' + i.to_bytes(4, 'big')).digest()
        digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
        words = (seed + digest).hex()
        lines.append(' '.join(words[j:j + 16] for j in range(0, len(words), 16)))
    return '\n'.join(lines) + '\n'


def main():
    source = Path(__file__).resolve()
    root = source.parents[2]
    dataset = root / 'benchmarks' / 'sr1_hmac_carry_replay_cpp11.json'
    compiler = shlex.split(os.environ.get('CXX') or 'g++')
    flags = ['-std=c++11', '-O3', '-Wall', '-Wextra', '-pedantic-errors']
    compiler_version = subprocess.check_output([*compiler, '--version'], text=True).splitlines()[0]
    inputs = panel()
    header = constants_header()
    with tempfile.TemporaryDirectory(prefix='sr1-carry-') as temp:
        work = Path(temp)
        (work / 'constants.h').write_text(header, encoding='ascii')
        (work / 'replay.cpp').write_text(NATIVE, encoding='ascii')
        binary = work / 'replay'
        subprocess.run([*compiler, *flags, str(work / 'replay.cpp'), '-o', str(binary)], check=True, timeout=75)
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        run = subprocess.run([str(binary)], input=inputs, text=True, stdout=subprocess.PIPE, check=True, timeout=120)
    rows = [list(map(int, line.split())) for line in run.stdout.splitlines()]
    if len(rows) != PAIRS + 1 or any(len(row) != 2 or min(row) <= 0 for row in rows):
        raise ValueError('Incomplete native result')
    additions, boolean_ands = rows[0]
    # Each of the two secret-bearing compressions expands 64 schedule words,
    # runs 80 rounds and adds the eight feed-forward words.
    if additions != CASES * 2 * (64 * 3 + 80 * 7 + 8) or boolean_ands != CASES * 2 * 80 * 2:
        raise ValueError('Incomplete SHA-512 gate coverage')
    trials = [{'first': 'scalar' if i % 2 == 0 else 'prefix', 'scalar_thread_ns': s, 'prefix_thread_ns': p}
              for i, (s, p) in enumerate(rows[1:])]
    report = {
        'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
        'scope': 'Warm native replay of two secret-bearing SHA-512 compressions per BIP-32 master HMAC. Public midstates, deterministic benchmark masks and in-memory adjacent-party openings. Timings include checking both output shares and tape consumption. Proof parsing, commitments, Fiat-Shamir, child derivation and coin enrollment are outside the timed region.',
        'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
        'fixture_and_oracle_sha256': hashlib.sha256(inputs.encode('ascii')).hexdigest(),
        'compiler': compiler_version, 'flags': flags, 'platform': platform.platform(), 'cpu_affinity': [cpu],
        'clock': 'CLOCK_THREAD_CPUTIME_ID', 'hmac_oracle_matches': CASES,
        'openings_by_first_party': [CASES // 3] * 3,
        'checked_addition_carry_words_per_implementation': additions,
        'checked_boolean_and_words_per_implementation': boolean_ands,
        'raw_panel_trials': trials,
        'median_paired_prefix_over_scalar': statistics.median(p / s for s, p in rows[1:]),
        'prefix_faster_pairs': sum(p < s for s, p in rows[1:]),
    }
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=dataset.parent, delete=False) as out:
        temporary = Path(out.name)
        try:
            json.dump(report, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        os.replace(temporary, dataset)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps(report, allow_nan=False))


if __name__ == '__main__':
    main()
