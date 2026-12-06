"""Replay a fixed-width ML-DSA-44 hint row and its SIT-BIP-0002 first-use charge.

The candidate numbers all subsets of up to 80 of the 1,024 row-major hint
positions, ordered by weight then by colex rank. Its 51-byte rank is little
endian. Linux thread CPU time includes per-signature decode, canonical
re-encoding and stock liboqs verify. Setup and Bitcoin framing are excluded.
"""
import json
from math import comb
from pathlib import Path
import statistics
import subprocess
import tempfile

from z3 import If, Ints, Solver, unsat


NATIVE = r'''
#include <oqs/oqs.h>
#include <sched.h>
#include <time.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <memory>
#include <stdexcept>
#include <vector>

using Byte = uint8_t;
using Wide = std::array<uint64_t, 7>;
using Tail = std::array<Byte, 84>;
using Wire = std::array<Byte, 51>;
using Sig = std::array<Byte, 2420>;
constexpr int prefix = 2336;
static Wide choose_table[81][1025], offset[82];

void require(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}
bool less_wide(const Wide &a, const Wide &b) {
    for (int i = 6; i >= 0; --i) if (a[i] != b[i]) return a[i] < b[i];
    return false;
}
Wide add(const Wide &a, const Wide &b) {
    Wide out{};
    uint64_t carry = 0;
    for (int i = 0; i < 7; ++i) {
        unsigned __int128 v = static_cast<unsigned __int128>(a[i]) + b[i] + carry;
        out[i] = static_cast<uint64_t>(v);
        carry = static_cast<uint64_t>(v >> 64);
    }
    require(!carry, "rank overflow");
    return out;
}
Wide subtract(const Wide &a, const Wide &b) {
    Wide out{};
    uint64_t borrow = 0;
    for (int i = 0; i < 7; ++i) {
        out[i] = a[i] - b[i] - borrow;
        borrow = a[i] < b[i] || (a[i] == b[i] && borrow);
    }
    require(!borrow, "rank underflow");
    return out;
}
void init_tables() {
    for (int n = 0; n <= 1024; ++n) choose_table[0][n][0] = 1;
    for (int j = 1; j <= 80; ++j)
        for (int n = j; n <= 1024; ++n)
            choose_table[j][n] = add(choose_table[j][n-1], choose_table[j-1][n-1]);
    for (int j = 0; j <= 80; ++j) offset[j+1] = add(offset[j], choose_table[j][1024]);
}
Wire store(const Wide &rank) {
    require((rank[6] >> 24) == 0, "rank exceeds 51 bytes");
    Wire w{};
    for (size_t i = 0; i < w.size(); ++i) w[i] = Byte(rank[i/8] >> (8*(i%8)));
    return w;
}
bool encode(const Byte *tail, Wire &wire) {
    Wide r{};
    int start = 0;
    for (int row = 0; row < 4; ++row) {
        int end = tail[80+row];
        if (end < start || end > 80) return false;
        for (int i = start; i < end; ++i) {
            if (i > start && tail[i] <= tail[i-1]) return false;
            r = add(r, choose_table[i+1][256*row+tail[i]]);
        }
        start = end;
    }
    for (int i = start; i < 80; ++i) if (tail[i]) return false;
    wire = store(add(r, offset[start]));
    return true;
}
bool decode(const Wire &wire, Byte *tail) {
    Wide r{};
    for (size_t i = 0; i < wire.size(); ++i) r[i/8] |= uint64_t(wire[i]) << (8*(i%8));
    if (!less_wide(r, offset[81])) return false;
    int k = int(std::upper_bound(offset, offset+82, r, less_wide) - offset) - 1;
    r = subtract(r, offset[k]);
    std::memset(tail, 0, 84);
    int bound = 1024;
    for (int j = k; j > 0; --j) {
        const Wide *table = choose_table[j];
        const int x = int(std::upper_bound(table+j-1, table+bound, r, less_wide) - table) - 1;
        tail[j-1] = Byte(x % 256);
        ++tail[80+x/256];
        r = subtract(r, table[x]);
        bound = x;
    }
    for (int row = 1; row < 4; ++row) tail[80+row] += tail[79+row];
    return r == Wide{};
}
void boundaries() {
    Wide one{}; one[0] = 1;
    Tail t{}; Wire out{};
    for (int k = 0; k <= 80; ++k) {
        for (Wide v : {offset[k], subtract(offset[k+1], one)}) {
            Wire w = store(v);
            require(decode(w,t.data()) && t[83] == k && encode(t.data(),out) && out == w, "weight endpoint");
        }
    }
    Wire full{}; full.fill(255);
    require(!decode(store(offset[81]),t.data()) && !decode(full,t.data()), "unused code");
    t.fill(0); t[1] = 1;
    require(!encode(t.data(),out), "nonzero padding");
    t.fill(0); t[83] = 2;
    require(!encode(t.data(),out), "duplicate position");
    t.fill(0); t[83] = 81;
    require(!encode(t.data(),out), "weight overflow");
    t.fill(0); t[80] = 1;
    require(!encode(t.data(),out), "decreasing endpoint");
}
struct Fixture {
    std::array<Byte,1312> pk{};
    std::array<Byte,32> message{};
    Sig stock{};
    std::array<Byte,prefix> head{};
    Wire wire{};
};
bool verify(const OQS_SIG *alg, const Fixture &f, bool packed) {
    Sig tmp;
    const Byte *sig = f.stock.data();
    if (packed) {
        std::memcpy(tmp.data(), f.head.data(), prefix);
        Wire canonical{};
        if (!decode(f.wire,tmp.data()+prefix) || !encode(tmp.data()+prefix,canonical) || canonical != f.wire) return false;
        sig = tmp.data();
    }
    return OQS_SIG_verify(alg,f.message.data(),f.message.size(),sig,tmp.size(),f.pk.data()) == OQS_SUCCESS;
}
uint64_t thread_ns() {
    timespec t{};
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t) == 0, "thread clock");
    return uint64_t(t.tv_sec)*1000000000u + t.tv_nsec;
}
uint64_t panel(const OQS_SIG *alg, const std::vector<Fixture> &fixtures, bool packed) {
    auto start = thread_ns();
    for (const auto &f : fixtures) require(verify(alg,f,packed), "honest panel");
    return thread_ns()-start;
}
void hex(const Byte *p, size_t n) {
    for (size_t i = 0; i < n; ++i) std::printf("%02x", unsigned(p[i]));
}
int main() {
    cpu_set_t mask;
    CPU_ZERO(&mask);
    require(sched_getaffinity(0,sizeof(mask),&mask) == 0,"read affinity");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu,&mask)) ++cpu;
    require(cpu < CPU_SETSIZE,"empty affinity");
    CPU_ZERO(&mask); CPU_SET(cpu,&mask);
    require(sched_setaffinity(0,sizeof(mask),&mask) == 0,"pin CPU");
    init_tables(); boundaries();
    std::unique_ptr<OQS_SIG,decltype(&OQS_SIG_free)> alg(OQS_SIG_new("ML-DSA-44"),OQS_SIG_free);
    require(alg && alg->length_public_key == 1312 && alg->length_signature == 2420,"ML-DSA-44 ABI");
    std::vector<Byte> secret(alg->length_secret_key);
    std::vector<Fixture> fixtures(1024);
    for (size_t i = 0; i < fixtures.size(); ++i) {
        auto &f = fixtures[i]; f.message[0] = Byte(i); f.message[1] = Byte(i >> 8);
        size_t n = f.stock.size();
        require(OQS_SIG_keypair(alg.get(),f.pk.data(),secret.data()) == OQS_SUCCESS,"keypair");
        require(OQS_SIG_sign(alg.get(),f.stock.data(),&n,f.message.data(),f.message.size(),secret.data()) == OQS_SUCCESS && n == f.stock.size(),"sign");
        std::copy_n(f.stock.begin(),prefix,f.head.begin());
        Tail decoded{};
        require(encode(f.stock.data()+prefix,f.wire) && decode(f.wire,decoded.data()) && std::equal(decoded.begin(),decoded.end(),f.stock.begin()+prefix),"stock round trip");
        if (i < 4) {
            std::printf("vector "); hex(decoded.data(),decoded.size()); std::printf(" "); hex(f.wire.data(),f.wire.size()); std::puts("");
            f.message[31] ^= 1;
            require(!verify(alg.get(),f,false) && !verify(alg.get(),f,true),"changed payment");
            f.message[31] ^= 1;
        }
    }
    OQS_MEM_cleanse(secret.data(),secret.size());
    panel(alg.get(),fixtures,false); panel(alg.get(),fixtures,true);
    std::printf("environment %d %s %zu\n",cpu,OQS_version(),sizeof(choose_table)+sizeof(offset));
    Wire count = store(offset[81]); std::printf("count "); hex(count.data(),count.size()); std::puts("");
    for (int r = 0; r < 8; ++r) {
        uint64_t stock, packed;
        if (r%2 == 0) { stock = panel(alg.get(),fixtures,false); packed = panel(alg.get(),fixtures,true); }
        else { packed = panel(alg.get(),fixtures,true); stock = panel(alg.get(),fixtures,false); }
        std::printf("pair %llu %llu\n",(unsigned long long)stock,(unsigned long long)packed);
    }
}
'''


def check_vector(tail_hex, wire_hex):
    tail = bytes.fromhex(tail_hex)
    positions = []
    start = 0
    for row, end in enumerate(tail[80:]):
        positions.extend(256 * row + p for p in tail[start:end])
        start = end
    weight_offset = sum(comb(1024, j) for j in range(len(positions)))
    rank = weight_offset + sum(comb(p, j) for j, p in enumerate(positions, 1))
    if rank.to_bytes(51, 'little').hex() != wire_hex:
        raise ValueError('native encoding differs from independent integer rank')


def prove_charge_rule():
    stock, packed, floor = Ints('stock_ns packed_ns candidate_floor')
    solver = Solver()
    solver.add(stock > 0, packed > 0, floor > 0)
    solver.add((floor - 1) * stock < 3256 * packed, 3256 * packed <= floor * stock)
    charged = If(floor > 3940, floor, 3940)
    solver.add(((3973 - charged) == 33) != (3256 * packed <= 3940 * stock))
    solver.set(timeout=8000)
    if solver.check() != unsat:
        raise ValueError('first-use charge equivalence was not proved')


def main():
    prove_charge_rule()
    count = sum(comb(1024, k) for k in range(81))
    if not (2**400 < count <= 2**408):
        raise ValueError('51-byte grammar capacity mismatch')
    with tempfile.TemporaryDirectory(prefix='sitoshi-fixed51-') as directory:
        src = Path(directory) / 'paired.cpp'
        binary = Path(directory) / 'paired'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', str(src), '-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs', '-pthread', '-o', str(binary)], check=True)
        lines = subprocess.check_output([str(binary)], text=True).splitlines()
    records = [s.split() for s in lines if s.strip()]
    vectors = [r for r in records if r[0] == 'vector']
    pairs = [[int(v) for v in r[1:]] for r in records if r[0] == 'pair']
    counts = [int.from_bytes(bytes.fromhex(r[1]), 'little') for r in records if r[0] == 'count']
    env = [r[1:] for r in records if r[0] == 'environment']
    if len(vectors) != 4 or len(pairs) != 8 or counts != [count] or len(env) != 1:
        raise ValueError('incomplete native output or grammar cardinality mismatch')
    for _, tail, wire in vectors:
        check_vector(tail, wire)
    if any(len(p) != 2 or min(p) <= 0 for p in pairs):
        raise ValueError('invalid paired clock observation')
    floors = [(3256 * packed + stock - 1) // stock for stock, packed in pairs]
    savings = [3973 - max(3940, f) for f in floors]
    print(json.dumps({'status': 'PASS', 'cpu': int(env[0][0]), 'liboqs': env[0][1], 'lookup_table_bytes': int(env[0][2]), 'grammar_bits': (count - 1).bit_length(), 'fresh_keys': 1024, 'signature_bytes_stock_candidate': [2420, 2387], 'paired_stock_candidate_thread_ns': pairs, 'median_paired_ratio': statistics.median(p/s for s,p in pairs), 'implied_floor_WU_by_pair': floors, 'first_use_saving_WU_by_pair': savings, 'pairs_preserving_all_33_WU': savings.count(33), 'first_use_saving_WU_at_largest_observed_ratio': min(savings), 'scope': 'Warm tables, one host and build, signature verification path only. Sample-based charges are experimental. No consensus row registered.'}))


if __name__ == '__main__':
    main()
