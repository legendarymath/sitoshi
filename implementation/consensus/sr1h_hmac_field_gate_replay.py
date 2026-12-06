"""Measure authenticated Boolean gate evaluation for the SR-1H hardened HMAC.

Run from any directory with Python 3 and a C++17 compiler on Linux x86-64
with PCLMULQDQ. All keys, labels and challenges are synthetic test fixtures.
"""
import array
import hashlib
import hmac
import json
import math
import os
import platform
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sr1h_hmac_field_gate_replay.json'
MASK = (1 << 64) - 1
MODULUS = (1 << 256) | 0x425


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def check_field():
    # Rabin irreducibility test. The degree 256 has a single prime divisor.
    x = 2
    for i in range(1, 257):
        square = sum(((x >> j) & 1) << (2 * j) for j in range(x.bit_length()))
        x = remainder(square, MODULUS)
        if i == 128:
            a, b = MODULUS, x ^ 2
            while b:
                a, b = b, remainder(a, b)
            require(a == 1, 'field polynomial has a proper factor')
    require(x == 2, 'field polynomial failed the Frobenius test')


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m ** 3 <= n:
            lo = m
        else:
            hi = m
    return lo


primes = []
p = 2
while len(primes) < 80:
    if all(p % d for d in primes if d * d <= p):
        primes.append(p)
    p += 1
IV = [math.isqrt(p << 128) & MASK for p in primes[:8]]
K = [cube_root(p << 192) & MASK for p in primes]


def bits(n, width):
    return [(n >> i) & 1 for i in range(width)]


class Circuit:
    def __init__(self):
        self.tape = array.array('I')
        self.values = bytearray()
        self.append(4, 0, 0, 0)
        self.append(4, 1, 0, 1)

    def append(self, op, a, b, value):
        index = len(self.values)
        self.tape.extend((op, a, b))
        self.values.append(value)
        return index

    def private(self, data):
        return [[self.append(0, 0, 0, bit) for bit in bits(v, 8)] for v in data]

    def xor(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return a or b
        return self.append(1, a, b, self.values[a] ^ self.values[b])

    def product(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.append(2, a, b, self.values[a] & self.values[b])

    def bind(self, octets, expected):
        require(len(octets) == len(expected), 'digest length mismatch')
        for wire_byte, v in zip(octets, expected):
            for a, bit in zip(wire_byte, bits(v, 8)):
                require(self.values[a] == bit, 'digest disagrees with hashlib')
                self.append(3, a, bit, 0)

    def majority(self, a, b, c, ab):
        return self.xor(a, self.product(ab, self.xor(a, c)))

    def add(self, *args):
        terms = list(args)
        while len(terms) > 2:
            a, b, c = terms[:3]
            total, carry = [], [0]
            for i in range(64):
                ab = self.xor(a[i], b[i])
                total.append(self.xor(ab, c[i]))
                if i < 63:
                    carry.append(self.majority(a[i], b[i], c[i], ab))
            terms = terms[3:] + [total, carry]
        a, b = terms
        carry, result = 0, []
        for i in range(64):
            ab = self.xor(a[i], b[i])
            result.append(self.xor(ab, carry))
            if i < 63:
                carry = self.majority(a[i], b[i], carry, ab)
        return result

    def sigma(self, w, a, b, c, shift=False):
        last = (w[c:] + [0] * c) if shift else (w[c:] + w[:c])
        return [self.xor(self.xor(w[(i+a) % 64], w[(i+b) % 64]), last[i]) for i in range(64)]

    def compress(self, state, block):
        require(len(block) == 128, 'SHA-512 block length')
        words = [sum(reversed(block[i:i+8]), []) for i in range(0, 128, 8)]
        for i in range(16, 80):
            words.append(self.add(self.sigma(words[i-2], 19, 61, 6, True), words[i-7],
                                  self.sigma(words[i-15], 1, 8, 7, True), words[i-16]))
        a, b, c, d, e, f, g, h = state
        for i in range(80):
            choose = [self.xor(z, self.product(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            maj = [self.majority(x, y, z, self.xor(x, y)) for x, y, z in zip(a, b, c)]
            t1 = self.add(h, self.sigma(e, 14, 18, 41), choose, bits(K[i], 64), words[i])
            t2 = self.add(self.sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]

    def keyed_digest(self, key, pad, payload):
        first = [[self.xor(bit, k) for bit, k in zip(octet, bits(pad, 8))] for octet in key]
        first += [bits(pad, 8)] * (128 - len(first))
        size = 128 + len(payload)
        padding = bytes([128]) + bytes((111 - len(payload)) % 128) + (8 * size).to_bytes(16, 'big')
        state = self.compress([bits(x, 64) for x in IV], first)
        state = self.compress(state, payload + [bits(x, 8) for x in padding])
        return [w[i:i+8] for w in state for i in range(56, -1, -8)]


def make_tape(directory, disclose):
    curve_order = int('fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141', 16)
    scalar = (1 + int.from_bytes(hashlib.sha256(b'SR1H gate replay parent').digest(), 'big') % (curve_order - 1)).to_bytes(32, 'big')
    key = hashlib.sha256(b'SR1H gate replay chain code').digest()
    child = (0x80000007).to_bytes(4, 'big')
    msg = bytes(1) + scalar + child
    inner = hashlib.sha512(bytes(v ^ 0x36 for v in key.ljust(128, bytes(1))) + msg).digest()
    digest = hmac.digest(key, msg, 'sha512')
    circuit = Circuit()
    private_key = circuit.private(key)
    payload = [bits(0, 8)] + circuit.private(scalar) + [bits(v, 8) for v in child]
    inner_wires = circuit.keyed_digest(private_key, 0x36, payload)
    # Check the intermediate against hashlib even when it stays private.
    intermediate = bytes(sum(circuit.values[a] << i for i, a in enumerate(octet)) for octet in inner_wires)
    require(intermediate == inner, 'inner hash mismatch')
    if disclose:
        circuit.bind(inner_wires, inner)
        inner_wires = [bits(v, 8) for v in inner]
    circuit.bind(circuit.keyed_digest(private_key, 0x5c, inner_wires), digest)
    require(circuit.tape.itemsize == 4 and sys.byteorder == 'little', 'native tape format')
    with (directory / 'tape').open('wb') as f:
        circuit.tape.tofile(f)
    (directory / 'fixture').write_bytes(circuit.values)
    return hashlib.sha256(circuit.tape).hexdigest()


NATIVE = r'''
#include <immintrin.h>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <time.h>
#include <vector>

using V = __m128i;
struct Field { V lo, hi; };
struct Wide { V a,b,c,d; };
struct Gate { uint32_t op,a,b; };
static_assert(sizeof(Gate)==12 && sizeof(Field)==32);
void check(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }
Field zero() { return {_mm_setzero_si128(),_mm_setzero_si128()}; }
Field add(Field a, Field b) { return {a.lo^b.lo,a.hi^b.hi}; }
Wide add(Wide a, Wide b) { return {a.a^b.a,a.b^b.b,a.c^b.c,a.d^b.d}; }
bool same(Field a, Field b) { return std::memcmp(&a,&b,sizeof a)==0; }
struct Pair { V lo,hi; };
Pair mul128(V a, V b) {
    V lo=_mm_clmulepi64_si128(a,b,0), hi=_mm_clmulepi64_si128(a,b,17);
    V ax=a^_mm_srli_si128(a,8), bx=b^_mm_srli_si128(b,8);
    V middle=_mm_clmulepi64_si128(ax,bx,0)^lo^hi;
    return {lo^_mm_slli_si128(middle,8),hi^_mm_srli_si128(middle,8)};
}
Wide raw(Field a, Field b) {
    Pair l=mul128(a.lo,b.lo), h=mul128(a.hi,b.hi);
    Pair m=mul128(a.lo^a.hi,b.lo^b.hi);
    return {l.lo,l.hi^m.lo^l.lo^h.lo,h.lo^m.hi^l.hi^h.hi,h.hi};
}
Field reduce(Wide w) {
    V p=_mm_set_epi64x(0,0x425);
    V u=_mm_clmulepi64_si128(w.c,p,0), v=_mm_clmulepi64_si128(w.c,p,1);
    V s=_mm_clmulepi64_si128(w.d,p,0), t=_mm_clmulepi64_si128(w.d,p,1);
    V spill=_mm_srli_si128(t,8);
    return {w.a^u^_mm_slli_si128(v,8)^_mm_clmulepi64_si128(spill,p,0),
            w.b^_mm_srli_si128(v,8)^s^_mm_slli_si128(t,8)};
}
Field mul(Field a, Field b) { return reduce(raw(a,b)); }
Field random_field(std::mt19937_64& rng) {
    std::array<uint64_t,4> v; for (auto& word:v) word=rng();
    Field x; std::memcpy(&x,v.data(),32); return x;
}
Field oracle(Field a, Field b) {
    uint64_t x[4], y[4], z[4]={}; std::memcpy(x,&a,32); std::memcpy(y,&b,32);
    for (int i=0;i<256;++i) {
        if ((y[i/64]>>(i%64)) & 1) for (int j=0;j<4;++j) z[j]^=x[j];
        uint64_t top=x[3]>>63;
        for (int j=3;j>0;--j) x[j]=(x[j]<<1)|(x[j-1]>>63);
        x[0]=(x[0]<<1)^(top ? 0x425ULL : 0ULL);
    }
    Field out; std::memcpy(&out,z,32); return out;
}

template<class T> std::vector<T> read_file(const char* path) {
    std::ifstream in(path,std::ios::binary|std::ios::ate); check(bool(in),"open fixture");
    auto size=static_cast<std::streamoff>(in.tellg());
    check(size>0 && size%sizeof(T)==0,"fixture size");
    std::vector<T> data(size/sizeof(T)); in.seekg(0);
    in.read(reinterpret_cast<char*>(data.data()),size); check(bool(in),"fixture read"); return data;
}
struct Inputs {
    Field delta,r,expected;
    std::vector<Field> source;
    size_t first_and=0, ands=0, xors=0, outputs=0, private_bits=0;
};
// Synthetic authenticated labels q=t+w*delta. For x*y=z, the prover-side
// coefficients for qx*qy+delta*qz are tx*ty and x*ty+y*tx+tz.
Inputs prepare(const std::vector<Gate>& gates,const std::vector<uint8_t>& value,std::mt19937_64& rng) {
    size_t n=gates.size(); check(n==value.size() && n>2,"wire count");
    Inputs in{}; in.delta=random_field(rng); in.r=random_field(rng);
    check(!same(in.delta,zero()) && !same(in.r,zero()),"zero fixture challenge");
    std::vector<Field> t(n); in.source.reserve(n/4);
    Field c0=zero(),c1=zero();
    for (size_t i=0;i<n;++i) {
        auto [op,a,b]=gates[i]; check(value[i]<=1,"non-bit fixture");
        if (i<2) { check(op==4 && a==i && value[i]==i,"constant"); t[i]=zero(); continue; }
        check(op<=3 && a<i && b<i,"invalid operand or opcode");
        if (op==0 || op==2) {
            t[i]=random_field(rng);
            in.source.push_back(value[i] ? add(t[i],in.delta) : t[i]);
        }
        if (op==0) { ++in.private_bits; continue; }
        if (op==1) {
            check(value[i]==(value[a]^value[b]),"XOR witness"); t[i]=add(t[a],t[b]); ++in.xors; continue;
        }
        size_t y=b,z=i;
        if (op==2) {
            check(value[i]==(value[a]&value[b]),"AND witness");
            if (!in.ands) in.first_and=in.source.size()-1;
            ++in.ands;
        } else {
            check(b<2 && value[a]==b,"output witness"); y=1; z=b; ++in.outputs;
        }
        c0=add(mul(c0,in.r),mul(t[a],t[y]));
        Field linear=t[z];
        if (value[a]) linear=add(linear,t[y]);
        if (value[y]) linear=add(linear,t[a]);
        c1=add(mul(c1,in.r),linear);
    }
    in.expected=add(c0,mul(in.delta,c1)); return in;
}
// Both kernels read the same tape and labels. The measured loop has no
// access to secret bits, prover masks or the independently prepared answer.
template<bool fused> Field replay(const std::vector<Gate>& gates,const std::vector<Field>& source,
                                   Field delta,Field r,std::vector<Field>& q) {
    q[0]=zero(); q[1]=delta; Field acc=zero(); size_t k=0;
    for (size_t i=2;i<gates.size();++i) {
        auto [op,a,b]=gates[i];
        if (op==1) { q[i]=add(q[a],q[b]); continue; }
        if (op==0) { q[i]=source[k++]; continue; }
        Field y,z;
        if (op==2) { q[i]=source[k++]; y=q[b]; z=q[i]; }
        else { y=delta; z=q[b]; }
        if constexpr (fused) acc=reduce(add(add(raw(acc,r),raw(q[a],y)),raw(delta,z)));
        else acc=add(add(mul(acc,r),mul(q[a],y)),mul(delta,z));
    }
    check(k==source.size(),"source consumption"); return acc;
}
uint64_t now() {
    timespec ts{}; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"CPU clock");
    return uint64_t(ts.tv_sec)*1000000000ULL+ts.tv_nsec;
}
int main() {
    try {
        std::mt19937_64 rng(0x534731484d4143ULL);
        for (int i=0;i<128;++i) {
            Field a=random_field(rng),b=random_field(rng);
            check(same(mul(a,b),oracle(a,b)),"carryless multiplication oracle");
        }
        auto g=read_file<Gate>("tape"); auto witness=read_file<uint8_t>("fixture");
        auto in=prepare(g,witness,rng); std::vector<Field> q(g.size());
        auto run=[&](bool fused) {
            return fused ? replay<true>(g,in.source,in.delta,in.r,q) : replay<false>(g,in.source,in.delta,in.r,q);
        };
        check(same(run(false),in.expected) && same(run(true),in.expected),"honest transcript");
        check(g.back().op==3 && in.ands>0,"control sites"); g.back().b^=1;
        check(!same(run(false),in.expected) && !same(run(true),in.expected),"changed digest accepted"); g.back().b^=1;
        Field saved=in.source[in.first_and]; in.source[in.first_and]=add(saved,in.delta);
        check(!same(run(false),in.expected) && !same(run(true),in.expected),"changed AND label accepted");
        in.source[in.first_and]=saved;
        std::cout<<"{\"private_input_bits\":"<<in.private_bits<<",\"and_gates\":"<<in.ands
                 <<",\"xor_gates\":"<<in.xors<<",\"public_bit_equalities\":"<<in.outputs
                 <<",\"source_label_bytes\":"<<in.source.size()*sizeof(Field)
                 <<",\"wire_buffer_bytes\":"<<q.size()*sizeof(Field)<<",\"samples\":[";
        for (int trial=0;trial<12;++trial) {
            uint64_t times[2]={};
            for (int j=0;j<2;++j) {
                int mode=(trial+j)%2; auto start=now(); Field actual=run(mode!=0);
                times[mode]=now()-start; check(same(actual,in.expected),"timed transcript");
            }
            if (trial) std::cout<<',';
            std::cout<<"{\"fused_first\":"<<(trial%2 ? "true" : "false")
                     <<",\"separate_ns\":"<<times[0]<<",\"fused_ns\":"<<times[1]<<'}';
        }
        std::cout<<"]}\n"; return 0;
    } catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
'''


def main():
    check_field()
    cpuinfo = Path('/proc/cpuinfo').read_text()
    require(platform.machine() == 'x86_64' and 'pclmulqdq' in cpuinfo, 'requires x86-64 PCLMULQDQ')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'CPU pinning failed')
    flags = ['-O3', '-std=c++17', '-mpclmul', '-msse2']
    panels = {}
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        (work / 'gate.cpp').write_text(NATIVE)
        subprocess.run(['g++', *flags, 'gate.cpp', '-o', 'gate'], cwd=work, check=True)
        for label, disclose in [('private_inner', False), ('disclosed_inner', True)]:
            tape_hash = make_tape(work, disclose)
            output = subprocess.check_output([str(work / 'gate')], cwd=work, text=True)
            row = json.loads(output)
            require(row['private_input_bits'] == 512, 'private key and scalar bits')
            require(row['public_bit_equalities'] == (1024 if disclose else 512), 'missing output checks')
            samples = row['samples']
            require(len(samples) == 12 and all(s['separate_ns'] > 0 and s['fused_ns'] > 0 for s in samples), 'paired samples')
            row['tape_sha256'] = tape_hash
            row['median_paired_fused_over_separate'] = statistics.median(s['fused_ns'] / s['separate_ns'] for s in samples)
            for mode in ('separate', 'fused'):
                row[mode + '_median_cpu_ms'] = statistics.median(s[mode + '_ns'] for s in samples) / 1e6
            panels[label] = row
    result = {
        'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
        'field': 'GF(2^256), modulus x^256+x^10+x^5+x^2+1',
        'fixture': 'One deterministic private parent scalar and chain code, hardened child 7. Both profiles use the same derivation.',
        'oracle_products_per_profile': 128, 'controls_per_kernel': ['changed last public output bit', 'changed first AND output label'],
        'clock': 'CLOCK_THREAD_CPUTIME_ID', 'cpu': next(x.split(':', 1)[1].strip() for x in cpuinfo.splitlines() if x.startswith('model name')),
        'pinned_cpu': core, 'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
        'flags': flags, 'python': platform.python_version(), 'panels': panels,
        'scope': 'Warm verifier gate traversal, XOR propagation, AND products, public digest equality checks and polynomial folding with precomputed synthetic labels. Timings exclude tape construction, VOLE generation, challenge derivation and proof parsing. Field choice and folding schedule are specific to this experiment. Scalar range, account ownership and payment binding are outside the tape.',
        'full_verifier_ms': None, 'serialized_recovery_proof_bytes': None,
    }
    data = (json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        out.write(data)
        temporary = Path(out.name)
    try:
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    require(DATASET.read_bytes() == data, 'dataset readback')
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(data).hexdigest(),
                      'panels': {k: {f: v[f] for f in ('and_gates', 'separate_median_cpu_ms', 'fused_median_cpu_ms', 'median_paired_fused_over_separate')} for k, v in panels.items()}}))


if __name__ == '__main__':
    main()
