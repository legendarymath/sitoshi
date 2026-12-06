"""Compare two storage plans for the same authenticated BIP-32 HMAC circuit.

Run with Python 3, a C++11 compiler and x86 PCLMUL on Linux. The fixture
contains private test bits for an offline dealer. The timed evaluator receives
only the public plan, resident verifier tags, field challenges and response.
Neither the fixture nor the response is a payment proof.
"""
import hashlib
import hmac
import json
import os
from pathlib import Path
import platform
import statistics
import struct
import subprocess
import tempfile


class Circuit:
    def __init__(self):
        self.values = bytearray()
        self.program = bytearray()
        self.record = struct.Struct('<BII')
        self.emit(0, 0, 0, 0)
        self.emit(1, 0, 0, 1)

    def emit(self, op, a, b, value):
        wire = len(self.values)
        self.values.append(value)
        self.program.extend(self.record.pack(op, a, b))
        return wire

    def xor(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return a or b
        return self.emit(3, a, b, self.values[a] ^ self.values[b])

    def product(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == b or b == 1:
            return a
        if a == 1:
            return b
        return self.emit(4, a, b, self.values[a] & self.values[b])

    def majority(self, a, b, c):
        return self.xor(a, self.product(self.xor(a, b), self.xor(a, c)))

    def add(self, *terms):
        terms = list(terms)
        while len(terms) > 2:
            a, b, c = terms[:3]
            sums = [self.xor(self.xor(x, y), z) for x, y, z in zip(a, b, c)]
            carries = [0] + [self.majority(x, y, z) for x, y, z in zip(a[:-1], b[:-1], c[:-1])]
            terms = terms[3:] + [sums, carries]
        carry = 0
        result = []
        for bit, (a, b) in enumerate(zip(*terms)):
            result.append(self.xor(self.xor(a, b), carry))
            if bit < 63:
                carry = self.majority(a, b, carry)
        return result

    def octets(self, data, private=False):
        result = []
        for value in data:
            bits = [(value >> j) & 1 for j in range(8)]
            result.append([self.emit(2, 0, 0, bit) for bit in bits] if private else bits)
        return result

    def sigma(self, word, a, b, c, shift=False):
        def rotate(n):
            return word[n:] + word[:n]
        tail = word[c:] + [0] * c if shift else rotate(c)
        return [self.xor(self.xor(x, y), z) for x, y, z in zip(rotate(a), rotate(b), tail)]

    def compress(self, state, block, constants):
        assert len(block) == 128
        words = [sum(reversed(block[i:i + 8]), []) for i in range(0, 128, 8)]
        for i in range(16, 80):
            words.append(self.add(self.sigma(words[i - 2], 19, 61, 6, True), words[i - 7], self.sigma(words[i - 15], 1, 8, 7, True), words[i - 16]))
        a, b, c, d, e, f, g, h = state
        for word, k in zip(words, constants):
            choice = [self.xor(z, self.product(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            maj = [self.majority(x, y, z) for x, y, z in zip(a, b, c)]
            t1 = self.add(h, self.sigma(e, 14, 18, 41), choice, k, word)
            t2 = self.add(self.sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]


def integer_root(n, degree):
    lo, hi = 0, 1 << ((n.bit_length() + degree - 1) // degree)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** degree <= n:
            lo = mid
        else:
            hi = mid
    return lo


def constants():
    primes = []
    candidate = 2
    while len(primes) < 80:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    def word(p, degree):
        value = integer_root(p << (64 * degree), degree)
        return [(value >> j) & 1 for j in range(64)]
    return [word(p, 2) for p in primes[:8]], [word(p, 3) for p in primes]


def fixture(path):
    graph = Circuit()
    iv, k = constants()
    chain = hashlib.sha256(b'Sitoshi last-use HMAC chain').digest()
    parent = hashlib.sha256(b'Sitoshi last-use HMAC parent').digest()
    order = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
    assert 0 < int.from_bytes(parent, 'big') < order
    index = (0x80000001).to_bytes(4, 'big')
    message = b'\0' + parent + index
    public_digest = hmac.digest(chain, message, 'sha512')
    key = graph.octets(chain, True) + graph.octets(bytes(96))
    def pad_key(byte):
        return [[graph.xor(bit, (byte >> i) & 1) for i, bit in enumerate(octet)] for octet in key]
    def finish(state, payload):
        size = len(payload)
        padding = b'\x80' + bytes(111 - size) + ((128 + size) * 8).to_bytes(16, 'big')
        return graph.compress(state, payload + graph.octets(padding), k)
    def digest_octets(words):
        return [word[j:j + 8] for word in words for j in range(56, -1, -8)]
    inner = finish(graph.compress(iv, pad_key(0x36), k), graph.octets(b'\0') + graph.octets(parent, True) + graph.octets(index))
    result = finish(graph.compress(iv, pad_key(0x5c), k), digest_octets(inner))
    octets = digest_octets(result)
    actual = bytes(sum(graph.values[w] << j for j, w in enumerate(octet)) for octet in octets)
    assert actual == public_digest
    outputs = [w for octet in octets for w in octet]
    with path.open('wb') as stream:
        stream.write(struct.pack('<I', len(graph.values)))
        stream.write(graph.program)
        stream.write(graph.values)
        stream.write(struct.pack('<512I', *outputs))
        stream.write(public_digest)
    return {'digest_hex': actual.hex(), 'public_program_sha256': hashlib.sha256(graph.program).hexdigest(), 'gate_records': len(graph.values)}


NATIVE = r'''
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
using F = __m128i;
using U = uint32_t;
struct Gate { U op, a, b; };
struct Step { U op, dst, a, b; };
struct Plan { std::vector<Step> steps; std::array<U,512> outputs; U slots = 0; };
struct Tags { std::vector<F> v; F delta, chi, response; };
static void check(bool ok) { if (!ok) throw std::runtime_error("fixture or differential check failed"); }
static F plus(F a,F b) { return _mm_xor_si128(a,b); }
static bool equal(F a,F b) { return _mm_movemask_epi8(_mm_cmpeq_epi8(a,b)) == 65535; }
static F zero() { return _mm_setzero_si128(); }
static F times(F a,F b) {
    const F r = _mm_set_epi64x(0,0x87);
    F low = _mm_clmulepi64_si128(a,b,0x00), high = _mm_clmulepi64_si128(a,b,0x11);
    F cross = plus(_mm_clmulepi64_si128(a,b,0x10),_mm_clmulepi64_si128(a,b,0x01));
    low = plus(low,_mm_slli_si128(cross,8)); high = plus(high,_mm_srli_si128(cross,8));
    F upper = _mm_clmulepi64_si128(high,r,0x01);
    return plus(plus(low,_mm_clmulepi64_si128(high,r,0)),plus(_mm_slli_si128(upper,8),_mm_clmulepi64_si128(_mm_srli_si128(upper,8),r,0)));
}
static F slow_times(F a,F b) {
    alignas(16) uint64_t x[2], y[2]; _mm_store_si128((F*)x,a); _mm_store_si128((F*)y,b);
    uint64_t lo=0,hi=0;
    for (int i=0;i<128;++i) {
        if ((y[i/64]>>(i%64))&1) { lo^=x[0]; hi^=x[1]; }
        const uint64_t top=x[1]>>63; x[1]=(x[1]<<1)|(x[0]>>63); x[0]=(x[0]<<1)^(top?0x87:0);
    }
    return _mm_set_epi64x(hi,lo);
}
static uint64_t cpu_ns() { timespec t; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0); return uint64_t(t.tv_sec)*1000000000+t.tv_nsec; }
static void read(std::ifstream& f,void* data,size_t n) { f.read((char*)data,n); check(bool(f)); }
static Plan make_plan(const std::vector<Gate>& g,const std::array<U,512>& out,bool recycle) {
    const U n=g.size(); std::vector<U> last(n),slot(n),free; Plan p; p.steps.reserve(n);
    for (U i=0;i<n;++i) last[i]=i;
    for (U i=0;i<n;++i) if(g[i].op>=3) { last[g[i].a]=i; last[g[i].b]=i; }
    for (U w:out) last[w]=n;
    for (U i=0;i<n;++i) {
        Gate s=g[i]; U a=s.op>=3?slot[s.a]:0, b=s.op>=3?slot[s.b]:0;
        if (recycle && !free.empty()) { slot[i]=free.back(); free.pop_back(); } else slot[i]=p.slots++;
        p.steps.push_back({s.op,slot[i],a,b});
        if (recycle) {
            if (s.op>=3 && last[s.a]==i) free.push_back(a);
            if (s.op>=3 && s.b!=s.a && last[s.b]==i) free.push_back(b);
            if (last[i]==i) free.push_back(slot[i]);
        }
    }
    for (U j=0;j<512;++j) p.outputs[j]=slot[out[j]];
    return p;
}
static F random_field(std::mt19937_64& rng) { uint64_t lo=rng(); uint64_t hi=rng(); return _mm_set_epi64x(hi,lo); }
static Tags dealer(const std::vector<Gate>& g,const std::vector<uint8_t>& bits,const std::array<U,512>& out,uint64_t seed) {
    std::mt19937_64 rng(seed); Tags t; t.delta=random_field(rng); t.chi=random_field(rng);
    check(!equal(t.delta,zero()) && !equal(t.chi,zero()));
    std::vector<F> mask(g.size()); F c0=zero(),c1=zero();
    for (U i=0;i<g.size();++i) {
        Gate s=g[i];
        switch(s.op) {
            case 0: case 1: mask[i]=zero(); break;
            case 3: mask[i]=plus(mask[s.a],mask[s.b]); break;
            case 2: case 4: {
                mask[i]=random_field(rng); t.v.push_back(plus(mask[i],bits[i]?t.delta:zero()));
                if (s.op==4) {
                    F linear=plus(mask[i],plus(bits[s.a]?mask[s.b]:zero(),bits[s.b]?mask[s.a]:zero()));
                    c0=plus(times(c0,t.chi),times(mask[s.a],mask[s.b])); c1=plus(times(c1,t.chi),linear);
                }
                break;
            }
            default: check(false);
        }
    }
    for (U w:out) { c0=plus(times(c0,t.chi),mask[w]); c1=times(c1,t.chi); }
    t.response=plus(c0,times(t.delta,c1)); return t;
}
static bool verify(const Plan& p,const Tags& t,const std::array<uint8_t,64>& digest,std::vector<F>& work) {
    F sum=zero(); size_t pos=0;
    for(const Step& s:p.steps) {
        F v;
        switch(s.op) {
            case 0: v=zero(); break;
            case 1: v=t.delta; break;
            case 2: v=t.v[pos++]; break;
            case 3: v=plus(work[s.a],work[s.b]); break;
            case 4: v=t.v[pos++]; sum=plus(times(sum,t.chi),plus(times(work[s.a],work[s.b]),times(t.delta,v))); break;
            default: throw std::runtime_error("unknown gate");
        }
        work[s.dst]=v;
    }
    for (U j=0;j<512;++j) {
        F expected=((digest[j/8]>>(j%8))&1)?t.delta:zero();
        sum=plus(times(sum,t.chi),plus(work[p.outputs[j]],expected));
    }
    return pos==t.v.size() && equal(sum,t.response);
}
int main(int argc,char** argv) {
    check(argc==2); std::ifstream f(argv[1],std::ios::binary); U n; read(f,&n,4); check(n>512 && n<4000000);
    std::vector<Gate> g(n); std::vector<uint8_t> bits(n); std::array<U,512> out; std::array<uint8_t,64> digest;
    for (U i=0;i<n;++i) { uint8_t op; read(f,&op,1); g[i].op=op; read(f,&g[i].a,4); read(f,&g[i].b,4); check(op<=4 && (op<3 || (g[i].a<i && g[i].b<i))); }
    read(f,bits.data(),n); read(f,out.data(),sizeof(out)); read(f,digest.data(),64); check(f.peek()==std::ifstream::traits_type::eof());
    for(U w:out) check(w<n);
    std::mt19937_64 ref(1767); for(int i=0;i<64;++i) { F a=random_field(ref),b=random_field(ref); check(equal(times(a,b),slow_times(a,b))); }
    std::array<Plan,2> p={make_plan(g,out,false),make_plan(g,out,true)};
    check(p[0].slots==n && p[1].slots<n);
    std::array<std::vector<F>,2> work; for(int j=0;j<2;++j) work[j].resize(p[j].slots);
    std::array<std::vector<uint64_t>,2> samples; size_t tag_count=0;
    for(int seed=0;seed<3;++seed) {
        Tags t=dealer(g,bits,out,176700+seed); tag_count=t.v.size();
        for(int j=0;j<2;++j) {
            check(verify(p[j],t,digest,work[j])); auto changed=digest; changed[31]^=0x40; check(!verify(p[j],t,changed,work[j]));
            F saved=t.response; t.response=plus(saved,_mm_set_epi64x(0,1)); check(!verify(p[j],t,digest,work[j])); t.response=saved;
            F saved_tag=t.v.back(); t.v.back()=plus(saved_tag,_mm_set_epi64x(0,1)); check(!verify(p[j],t,digest,work[j])); t.v.back()=saved_tag;
        }
        for(int trial=0;trial<4;++trial) for(int order=0;order<2;++order) {
            int j=(trial+order+seed)%2; uint64_t start=cpu_ns(); bool accepted=verify(p[j],t,digest,work[j]); uint64_t elapsed=cpu_ns()-start;
            check(accepted); samples[j].push_back(elapsed);
        }
    }
    std::cout<<"{\"dense_wire_bytes\":"<<size_t(p[0].slots)*sizeof(F)<<",\"last_use_wire_bytes\":"<<size_t(p[1].slots)*sizeof(F)<<",\"resident_tag_bytes\":"<<tag_count*sizeof(F)<<",\"step_array_bytes_per_plan\":"<<g.size()*sizeof(Step)<<",\"output_slot_table_bytes_per_plan\":"<<sizeof(p[0].outputs)<<",\"raw_thread_cpu_ns\":[";
    for(int j=0;j<2;++j) { if(j)std::cout<<','; std::cout<<'['; for(size_t i=0;i<samples[j].size();++i){if(i)std::cout<<',';std::cout<<samples[j][i];} std::cout<<']'; }
    std::cout<<"]}\n";
}
'''


def main():
    if platform.machine().lower() not in ('x86_64', 'amd64') or 'pclmulqdq' not in Path('/proc/cpuinfo').read_text().lower().split():
        raise RuntimeError('This timing backend requires an x86-64 RunPod worker with PCLMULQDQ')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory)
        wire = folder / 'dealer-fixture.bin'
        metadata = fixture(wire)
        source, binary = folder / 'check.cpp', folder / 'check'
        source.write_text(NATIVE)
        subprocess.run(['g++', '-O3', '-std=c++11', '-mpclmul', '-msse2', '-Wno-ignored-attributes', str(source), '-o', str(binary)], check=True)
        row = json.loads(subprocess.check_output([str(binary), str(wire)], text=True))
    dense, recycled = row['raw_thread_cpu_ns']
    assert len(dense) == len(recycled) == 12 and all(x > 0 for x in dense + recycled)
    row.update(metadata)
    row.update(status='PASS', pinned_cpu=cpu, tag_fixtures=3, hardened_index=0x80000001,
               wire_bytes_saved=row['dense_wire_bytes'] - row['last_use_wire_bytes'],
               dense_median_ms=statistics.median(dense) / 1e6,
               last_use_median_ms=statistics.median(recycled) / 1e6,
               median_paired_time_ratio=statistics.median(b / a for a, b in zip(dense, recycled)),
               last_use_faster_pairs=sum(b < a for a, b in zip(dense, recycled)),
               full_payment_proof_bytes=None, end_to_end_payment_verify_ms=None,
               scope='One independent HMAC circuit and one synthetic hardened child, with three dealer tag assignments. Wire bytes count allocated 128-bit value slots. Tags, instructions and output indices are reported separately. CPU includes the full gate walk and digest equality fold on preallocated buffers. Plan construction and dealer work are offline. Process peak RAM, transcript security, VOLE reconstruction and payment verification are unmeasured. Compare timing only between these two plans.')
    print(json.dumps(row, sort_keys=True))


if __name__ == '__main__':
    main()
