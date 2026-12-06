"""Compare two native folds of authenticated SHA-512 constraints on one CPU.

The reproducible masks and challenges are test data. The timed region starts
with three authenticated field elements per constraint already in memory.
"""
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile


NATIVE = r'''
#include <wmmintrin.h>
#include <emmintrin.h>
#include <stdint.h>
#include <time.h>
#include <cstring>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

using F = __m128i;
struct Row { F x, y, z; };
struct Wide { F low, high; };
static F plusf(F a, F b) { return _mm_xor_si128(a,b); }
static F zero() { return _mm_setzero_si128(); }
static bool equal(F a, F b) {
    return _mm_movemask_epi8(_mm_cmpeq_epi8(a,b)) == 65535;
}
static F load(const unsigned char* p) {
    return _mm_loadu_si128(reinterpret_cast<const F*>(p));
}
static Wide product(F a, F b) {
    F lo = _mm_clmulepi64_si128(a,b,0x00);
    F hi = _mm_clmulepi64_si128(a,b,0x11);
    F ax = plusf(a,_mm_srli_si128(a,8));
    F bx = plusf(b,_mm_srli_si128(b,8));
    F mid = plusf(_mm_clmulepi64_si128(ax,bx,0x00),plusf(lo,hi));
    return {plusf(lo,_mm_slli_si128(mid,8)),plusf(hi,_mm_srli_si128(mid,8))};
}
static F reduce(Wide p) {
    const F k = _mm_set_epi64x(0,0x87);
    F bottom = _mm_clmulepi64_si128(p.high,k,0x00);
    F top = _mm_clmulepi64_si128(p.high,k,0x01);
    F tail = _mm_clmulepi64_si128(_mm_srli_si128(top,8),k,0x00);
    return plusf(plusf(p.low,bottom),plusf(_mm_slli_si128(top,8),tail));
}
static F mul(F a, F b) { return reduce(product(a,b)); }
static F step(F acc, F power, const Row& q, F delta) {
    Wide a = product(acc,power), b = product(q.x,q.y), c = product(q.z,delta);
    return reduce({plusf(a.low,plusf(b.low,c.low)),plusf(a.high,plusf(b.high,c.high))});
}
static __attribute__((noinline)) F fold(const std::vector<Row>& rows, F rho, F delta, bool four) {
    F acc = zero();
    size_t i = 0;
    if (four) {
        F sq = mul(rho,rho), fourth = mul(sq,sq);
        F lanes[4] = {zero(),zero(),zero(),zero()};
        for (; i+4 <= rows.size(); i+=4) {
            for (unsigned j=0; j<4; ++j) lanes[j] = step(lanes[j],fourth,rows[i+j],delta);
        }
        for (unsigned j=0; j<4; ++j) acc = plusf(mul(acc,rho),lanes[j]);
    }
    for (; i<rows.size(); ++i) acc = step(acc,rho,rows[i],delta);
    return acc;
}
using U128 = unsigned __int128;
static F oracle(F a, F b) {
    U128 x, y, out = 0;
    std::memcpy(&x,&a,16); std::memcpy(&y,&b,16);
    for (unsigned i=0; i<128; ++i) {
        if (y & 1) out ^= x;
        y >>= 1;
        bool carry = (x >> 127) != 0;
        x <<= 1;
        if (carry) x ^= 0x87;
    }
    F result; std::memcpy(&result,&out,16); return result;
}
static uint64_t cpu_ns() {
    timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)) throw std::runtime_error("thread clock");
    return uint64_t(ts.tv_sec)*1000000000ULL + ts.tv_nsec;
}
static void check(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }
static void array_json(const std::vector<uint64_t>& a) {
    std::cout << '[';
    for (size_t i=0; i<a.size(); ++i) { if (i) std::cout << ','; std::cout << a[i]; }
    std::cout << ']';
}
int main(int argc, char** argv) {
    check(argc==2,"expected trace path");
    std::mt19937_64 rng(1739);
    for (unsigned i=0; i<128; ++i) {
        uint64_t words[4]; for (auto& w: words) w=rng();
        F a,b; std::memcpy(&a,words,16); std::memcpy(&b,words+2,16);
        check(equal(mul(a,b),oracle(a,b)),"field-product oracle");
    }
    const F rho = _mm_set_epi64x(0x142197abcULL,0xe231a755ULL);
    const F delta = _mm_set_epi64x(0x62b8191ULL,0xf3a6a951ULL);
    std::ifstream in(argv[1],std::ios::binary);
    check(in.good(),"open trace");
    unsigned char raw[49];
    std::vector<Row> rows;
    F constant = zero(), linear = zero();
    while (in.read(reinterpret_cast<char*>(raw),sizeof(raw))) {
        F a=load(raw), b=load(raw+16), c=load(raw+32);
        unsigned bits=raw[48];
        bool x=bits&1, y=bits&2, z=bits&4;
        check(bits<8 && (x && y)==z,"unsatisfied fixture row");
        // For q_w = mask_w + w*delta the quadratic coefficient is xy+z.
        // Build the expected checksum using only masks and witness bits.
        constant=plusf(mul(constant,rho),mul(a,b));
        F coeff=plusf(c,plusf(x?b:zero(),y?a:zero()));
        linear=plusf(mul(linear,rho),coeff);
        rows.push_back({plusf(a,x?delta:zero()),plusf(b,y?delta:zero()),plusf(c,z?delta:zero())});
    }
    check(in.eof() && in.gcount()==0 && !rows.empty(),"incomplete trace");
    F expected=plusf(constant,mul(delta,linear));
    for (unsigned mode=0; mode<2; ++mode) check(equal(fold(rows,rho,delta,mode),expected),"checksum");
    // The last row binds the last public HMAC output bit. Flip its claimed bit.
    rows.back().z=plusf(rows.back().z,delta);
    for (unsigned mode=0; mode<2; ++mode) check(!equal(fold(rows,rho,delta,mode),expected),"changed output accepted");
    rows.back().z=plusf(rows.back().z,delta);
    std::vector<uint64_t> times[2];
    for (unsigned trial=0; trial<9; ++trial) for (unsigned pos=0; pos<2; ++pos) {
        unsigned mode=(trial+pos)%2;
        asm volatile("" ::: "memory");
        uint64_t start=cpu_ns();
        F result=fold(rows,rho,delta,mode);
        asm volatile("" : "+x"(result) :: "memory");
        uint64_t elapsed=cpu_ns()-start;
        check(equal(result,expected),"timed checksum");
        times[mode].push_back(elapsed);
    }
    std::cout << "{\"rows\":" << rows.size() << ",\"serial_cpu_ns\":";
    array_json(times[0]); std::cout << ",\"four_way_cpu_ns\":"; array_json(times[1]);
    std::cout << "}" << std::endl;
}
'''


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


PRIMES = [n for n in range(2, 410) if all(n % d for d in range(2, math.isqrt(n) + 1))][:80]
MASK = (1 << 64) - 1
IV = [math.isqrt(p << 128) & MASK for p in PRIMES[:8]]
ROUND = [cube_root(p << 192) & MASK for p in PRIMES]


class Circuit:
    # A wire packs a synthetic 128-bit mask above its witness bit. Constants
    # have zero mask. XOR propagates both the mask and the bit linearly.
    def __init__(self, stream):
        self.stream = stream
        self.rng = random.Random(5011739)
        self.and_rows = 0
        self.equalities = 0

    def private(self, bit):
        return ((self.rng.getrandbits(128) or 1) << 1) | bit

    def row(self, a, b, c):
        flags = (a & 1) | ((b & 1) << 1) | ((c & 1) << 2)
        self.stream.write(b''.join((v >> 1).to_bytes(16, 'little') for v in (a, b, c)) + bytes([flags]))

    def land(self, a, b):
        if a < 2:
            return b if a else 0
        if b < 2:
            return a if b else 0
        c = self.private((a & b) & 1)
        self.row(a, b, c)
        self.and_rows += 1
        return c

    def bind(self, output, claimed):
        if value(output) != claimed:
            raise ValueError('SHA-512 disagrees with hashlib')
        for byte, known in zip(output, claimed):
            for j, wire in enumerate(byte):
                self.row(1, wire, (known >> j) & 1)
                self.equalities += 1

    def add(self, *words):
        work = list(words)
        while len(work) > 2:
            a, b, c = work[:3]
            parity = [x ^ y ^ z for x, y, z in zip(a, b, c)]
            carries = [x ^ self.land(x ^ y, x ^ z) for x, y, z in zip(a[:-1], b[:-1], c[:-1])]
            work = work[3:] + [parity, [0] + carries]
        a, b = work
        out, carry = [], 0
        for i, (x, y) in enumerate(zip(a, b)):
            out.append(x ^ y ^ carry)
            if i < 63:
                carry = x ^ self.land(x ^ y, x ^ carry)
        return out

    def sha512(self, data):
        length = len(data)
        tail = b'\x80' + bytes((111 - length) % 128) + (8 * length).to_bytes(16, 'big')
        padded = data + octets(tail)
        state = [bits(v, 64) for v in IV]
        for start in range(0, len(padded), 128):
            block = padded[start:start + 128]
            schedule = [sum(block[j:j+8][::-1], []) for j in range(0, 128, 8)]
            for j in range(16, 80):
                x, y = schedule[j-15], schedule[j-2]
                s0 = xor3(rot(x, 1), rot(x, 8), x[7:] + [0]*7)
                s1 = xor3(rot(y, 19), rot(y, 61), y[6:] + [0]*6)
                schedule.append(self.add(schedule[j-16], s0, schedule[j-7], s1))
            a, b, c, d, e, f, g, h = state
            for const, w in zip(ROUND, schedule):
                choose = [z ^ self.land(x, y ^ z) for x, y, z in zip(e, f, g)]
                majority = [x ^ self.land(x ^ y, x ^ z) for x, y, z in zip(a, b, c)]
                t1 = self.add(h, xor3(rot(e, 14), rot(e, 18), rot(e, 41)), choose, bits(const, 64), w)
                t2 = self.add(xor3(rot(a, 28), rot(a, 34), rot(a, 39)), majority)
                a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
            state = [self.add(x, y) for x, y in zip(state, [a, b, c, d, e, f, g, h])]
        return [w[j:j+8] for w in state for j in range(56, -1, -8)]


def bits(n, width):
    return [(n >> j) & 1 for j in range(width)]


def octets(data):
    return [bits(v, 8) for v in data]


def value(data):
    return bytes(sum((v & 1) << j for j, v in enumerate(byte)) for byte in data)


def xor3(a, b, c):
    return [x ^ y ^ z for x, y, z in zip(a, b, c)]


def rot(w, n):
    return w[n:] + w[:n]


def key_pad(key, pad):
    return [[wire ^ ((pad >> j) & 1) for j, wire in enumerate(byte)] for byte in key]


def fixture(path, disclose):
    chain = hashlib.sha256(b'SR1H/test/parent-chain').digest()
    scalar = hashlib.sha256(b'SR1H/test/parent-scalar').digest()
    order = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    if not 0 < int.from_bytes(scalar, 'big') < order:
        raise ValueError('invalid fixture parent')
    index = (2**31 + 7).to_bytes(4, 'big')
    message = b'\x00' + scalar + index
    reference = hmac.digest(chain, message, 'sha512')
    inner_ref = hashlib.sha512(bytes(v ^ 0x36 for v in chain.ljust(128, b'\x00')) + message).digest()
    with path.open('wb') as stream:
        circuit = Circuit(stream)
        key = [[circuit.private(b) for b in byte] for byte in octets(chain)] + octets(bytes(96))
        private_scalar = [[circuit.private(b) for b in byte] for byte in octets(scalar)]
        inner = circuit.sha512(key_pad(key, 0x36) + octets(b'\x00') + private_scalar + octets(index))
        if value(inner) != inner_ref:
            raise ValueError('inner digest mismatch')
        if disclose:
            circuit.bind(inner, inner_ref)
            inner = octets(inner_ref)
        outer = circuit.sha512(key_pad(key, 0x5c) + inner)
        circuit.bind(outer, reference)
    return circuit.and_rows, circuit.equalities


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    flags = ['-O3', '-std=c++11', '-msse2', '-mpclmul']
    panels = {}
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        source, exe, trace = root/'fold.cpp', root/'fold', root/'fixture.bin'
        source.write_text(NATIVE)
        subprocess.run(['g++', *flags, str(source), '-o', str(exe)], check=True)
        for name, opened in [('private_inner', False), ('disclosed_inner', True)]:
            and_rows, equalities = fixture(trace, opened)
            result = json.loads(subprocess.check_output([str(exe), str(trace)], text=True))
            if result['rows'] != and_rows + equalities or equalities != (1024 if opened else 512):
                raise ValueError('constraint count mismatch')
            serial, four = result['serial_cpu_ns'], result['four_way_cpu_ns']
            if len(serial) != 9 or len(four) != 9 or min(serial + four) <= 0:
                raise ValueError('incomplete timing panel')
            panels[name] = dict(result, and_rows=and_rows, public_bit_equalities=equalities,
                                serial_median_ms=statistics.median(serial)/1e6,
                                four_way_median_ms=statistics.median(four)/1e6,
                                median_paired_four_over_serial=statistics.median(b/a for a, b in zip(serial, four)))
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'arch': platform.machine(), 'flags': flags,
                      'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                      'panels': panels, 'serialized_proof_bytes': None, 'complete_verify_ms': None,
                      'scope': 'Resident authenticated-row fold only. Trace generation, XOR propagation, VOLE expansion, payment binding and proof parsing are outside timing. Counts belong to this circuit and fixture. Fixed test masks and challenges supply no security estimate.'}, sort_keys=True))


if __name__ == '__main__':
    main()
