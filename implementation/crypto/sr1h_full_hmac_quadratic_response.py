"""Benchmark a complete degree-two authenticated HMAC circuit for SR-1H.

The test dealer supplies correlated tags. The only serialized prover response
measured here is the polynomial correction. This is a circuit benchmark, not
an implementation of VOLE, a seed-knowledge proof, or a Bitcoin spend verifier.
"""
import hashlib
import hmac
import json
import math
import os
import platform
import shutil
import statistics
import struct
import subprocess
import tempfile
from pathlib import Path


class Circuit:
    def __init__(self):
        self.code = bytearray()
        self.gates = 0
        self.ands = 0

    def gate(self, op, a, b):
        self.code.extend(struct.pack('<BII', op, a, b))
        index = 514 + self.gates
        self.gates += 1
        self.ands += op == 1
        return index

    def xor(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return a or b
        return self.gate(0, a, b)

    def product(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.gate(1, a, b)

    def xor_words(self, *words):
        result = words[0]
        for word in words[1:]:
            result = [self.xor(a, b) for a, b in zip(result, word)]
        return result

    def add(self, left, right):
        result = []
        carry = 0
        for bit, (a, b) in enumerate(zip(left, right)):
            difference = self.xor(a, b)
            result.append(self.xor(difference, carry))
            if bit < 63:
                carry = self.xor(a, self.product(difference, self.xor(a, carry)))
        return result

    def total(self, *words):
        result = words[0]
        for word in words[1:]:
            result = self.add(result, word)
        return result

    def compress(self, initial, block, constants):
        schedule = []
        for start in range(0, 128, 8):
            schedule.append([bit for byte in reversed(block[start:start + 8]) for bit in byte])
        for j in range(16, 80):
            x, y = schedule[j - 15], schedule[j - 2]
            small0 = self.xor_words(rotate(x, 1), rotate(x, 8), x[7:] + [0] * 7)
            small1 = self.xor_words(rotate(y, 19), rotate(y, 61), y[6:] + [0] * 6)
            schedule.append(self.total(schedule[j - 16], small0, schedule[j - 7], small1))
        a, b, c, d, e, f, g, h = initial
        for word, constant in zip(schedule, constants):
            choose = [self.xor(z, self.product(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            majority = [self.xor(x, self.product(self.xor(x, y), self.xor(x, z))) for x, y, z in zip(a, b, c)]
            big0 = self.xor_words(rotate(a, 28), rotate(a, 34), rotate(a, 39))
            big1 = self.xor_words(rotate(e, 14), rotate(e, 18), rotate(e, 41))
            t1 = self.total(h, big1, choose, constant, word)
            t2 = self.add(big0, majority)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(initial, (a, b, c, d, e, f, g, h))]


def bits(value, count):
    return [(value >> j) & 1 for j in range(count)]


def rotate(word, n):
    return word[n:] + word[:n]


def icbrt(value):
    low, high = 0, 1 << ((value.bit_length() + 2) // 3)
    while low + 1 < high:
        mid = (low + high) // 2
        if mid ** 3 <= value:
            low = mid
        else:
            high = mid
    return low


def make_circuit(index):
    primes = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p) + 1))][:80]
    assert len(primes) == 80
    iv = [bits(math.isqrt(p << 128), 64) for p in primes[:8]]
    constants = [bits(icbrt(p << 192), 64) for p in primes]
    circuit = Circuit()
    private = [list(range(2 + 8 * i, 10 + 8 * i)) for i in range(64)]
    key = private[:32] + [[0] * 8] * 96
    msg = [[0] * 8] + private[32:] + [bits(b, 8) for b in index.to_bytes(4, 'big')]

    def pad_key(octet):
        return [circuit.xor_words(byte, bits(octet, 8)) for byte in key]

    def digest(message):
        size = len(message)
        padding = b'\x80' + bytes((111 - size) % 128) + (8 * size).to_bytes(16, 'big')
        padded = message + [bits(b, 8) for b in padding]
        assert len(padded) == 256
        state = iv
        for start in (0, 128):
            state = circuit.compress(state, padded[start:start + 128], constants)
        return [word[j:j + 8] for word in state for j in range(56, -1, -8)]

    inner = digest(pad_key(0x36) + msg)
    outer = digest(pad_key(0x5c) + inner)
    outputs = [bit for byte in outer for bit in byte]
    return circuit, struct.pack('<I', circuit.gates) + circuit.code + struct.pack('<512I', *outputs)


NATIVE = r'''
#include <immintrin.h>
#include <openssl/evp.h>
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <time.h>
#include <vector>
using F = unsigned __int128;
using Bytes = std::vector<unsigned char>;
using Pair = std::array<F,2>;
struct Gate { unsigned op, a, b; };
void check(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }
F mul(F a, F b) {
    __m128i x, y;
    memcpy(&x,&a,16); memcpy(&y,&b,16);
    const auto cross = _mm_xor_si128(_mm_clmulepi64_si128(x,y,1),_mm_clmulepi64_si128(x,y,16));
    const auto lo = _mm_xor_si128(_mm_clmulepi64_si128(x,y,0),_mm_slli_si128(cross,8));
    const auto hi = _mm_xor_si128(_mm_clmulepi64_si128(x,y,17),_mm_srli_si128(cross,8));
    const auto r = _mm_set_epi64x(0,135);
    const auto upper = _mm_clmulepi64_si128(hi,r,1);
    const auto reduced = _mm_xor_si128(_mm_xor_si128(lo,_mm_clmulepi64_si128(hi,r,0)),
        _mm_xor_si128(_mm_slli_si128(upper,8),_mm_clmulepi64_si128(_mm_srli_si128(upper,8),r,0)));
    F result; memcpy(&result,&reduced,16); return result;
}
F slow_mul(F a, F b) {
    F z=0;
    for (int i=0;i<128;++i) {
        if (b&1) z^=a;
        bool carry=a>>127; a<<=1; if(carry) a^=135; b>>=1;
    }
    return z;
}
Bytes read_file(const char* path) {
    std::ifstream f(path,std::ios::binary); check(bool(f),"open");
    return Bytes(std::istreambuf_iterator<char>(f),{});
}
uint32_t u32(const unsigned char* p) { uint32_t x; memcpy(&x,p,4); return x; }
unsigned bit(const unsigned char* p,unsigned i) { return (p[i/8]>>(i%8))&1; }
F field(const unsigned char* p) { F x; memcpy(&x,p,16); return x; }
F challenge(unsigned domain,const Bytes& statement,const Bytes& extra={}) {
    Bytes input={83,82,49,72,static_cast<unsigned char>(domain)};
    input.insert(input.end(),statement.begin(),statement.end());
    input.insert(input.end(),extra.begin(),extra.end());
    unsigned char digest[32]; SHA256(input.data(),input.size(),digest);
    F x=field(digest); check(x>1,"degenerate test challenge"); return x;
}
uint64_t cpu_ns() {
    timespec t; check(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)==0,"clock");
    return uint64_t(t.tv_sec)*1000000000+t.tv_nsec;
}
struct Model {
    std::vector<Gate> gates;
    std::array<unsigned,512> output;
    std::vector<unsigned char> truth;
    std::vector<F> masks;
    size_t committed=512;
    explicit Model(const Bytes& program,const Bytes& fixture) {
        check(program.size()>=4,"short circuit"); unsigned n=u32(program.data());
        check(program.size()==4+9ull*n+2048,"circuit length");
        truth.resize(514+n); masks.resize(514+n); truth[1]=1;
        for(unsigned i=0;i<512;++i) truth[i+2]=bit(fixture.data(),i);
        gates.reserve(n);
        for(unsigned i=0;i<n;++i) {
            const auto p=program.data()+4+9ull*i;
            Gate g={p[0],u32(p+1),u32(p+5)};
            check(g.op<=1 && g.a<i+514 && g.b<i+514,"gate reference"); gates.push_back(g);
            truth[i+514]=g.op ? truth[g.a]&truth[g.b] : truth[g.a]^truth[g.b];
            committed+=g.op;
        }
        for(unsigned i=0;i<512;++i) {
            output[i]=u32(program.data()+4+9ull*n+4*i);
            check(output[i]<truth.size() && truth[output[i]]==bit(fixture.data()+64,i),"HMAC oracle");
        }
        // Deterministic test dealer. Only input and AND-output wires receive fresh masks.
        std::vector<F> random(committed);
        EVP_MD_CTX* ctx=EVP_MD_CTX_new(); check(ctx!=nullptr,"SHAKE allocation");
        check(EVP_DigestInit_ex(ctx,EVP_shake256(),nullptr)==1 && EVP_DigestUpdate(ctx,fixture.data(),64)==1 &&
            EVP_DigestFinalXOF(ctx,reinterpret_cast<unsigned char*>(random.data()),16*committed)==1,"SHAKE");
        EVP_MD_CTX_free(ctx);
        for(unsigned i=0;i<512;++i) masks[i+2]=random[i];
        size_t cursor=512, id=514;
        for(auto g:gates) { masks[id++]=g.op ? random[cursor++] : masks[g.a]^masks[g.b]; }
        check(cursor==committed,"dealer width");
        for(unsigned i=0;i<64;++i) check(mul(random[i],random[i+64])==slow_mul(random[i],random[i+64]),"field oracle");
    }
    Bytes prove(const Bytes& statement) const {
        F chi=challenge(1,statement); Pair acc={0,0}; size_t id=514;
        for(auto g:gates) {
            if(g.op) {
                acc[0]=mul(acc[0],chi)^mul(masks[g.a],masks[g.b]);
                F linear=masks[id]^(truth[g.a]?masks[g.b]:0)^(truth[g.b]?masks[g.a]:0);
                acc[1]=mul(acc[1],chi)^linear;
            }
            ++id;
        }
        for(auto wire:output) { acc[0]=mul(acc[0],chi); acc[1]=mul(acc[1],chi)^masks[wire]; }
        Bytes bytes(32); memcpy(bytes.data(),acc.data(),32); return bytes;
    }
    std::vector<F> tags(F delta) const {
        std::vector<F> q; q.reserve(committed);
        auto append=[&](size_t i){q.push_back(masks[i]^(truth[i]?delta:0));};
        for(unsigned i=2;i<514;++i) append(i);
        for(size_t i=0;i<gates.size();++i) if(gates[i].op) append(i+514);
        return q;
    }
    bool verify(const Bytes& statement,const Bytes& response,const std::vector<F>& tags,std::vector<F>& wires) const {
        if(response.size()!=32 || statement.size()!=96 || tags.size()!=committed) return false;
        F chi=challenge(1,statement), delta=challenge(2,statement,response), acc=0;
        wires[0]=0; wires[1]=delta;
        std::copy(tags.begin(),tags.begin()+512,wires.begin()+2);
        size_t id=514, next=512;
        for(auto g:gates) {
            F a=wires[g.a], b=wires[g.b];
            if(g.op) {
                F z=tags[next++]; wires[id]=z;
                acc=mul(acc,chi)^mul(a,b)^mul(delta,z);
            } else { wires[id]=a^b; }
            ++id;
        }
        for(unsigned i=0;i<512;++i) {
            F expected=bit(statement.data(),i)?delta:0;
            acc=mul(acc,chi)^mul(delta,wires[output[i]]^expected);
        }
        return acc==(field(response.data())^mul(delta,field(response.data()+16)));
    }
};
int main(int argc,char** argv) {
    try {
        check(argc==3,"usage: verifier circuit fixture"); Bytes fixture=read_file(argv[2]);
        check(fixture.size()==160,"fixture length"); Model m(read_file(argv[1]),fixture);
        Bytes statement(fixture.begin()+64,fixture.end()); Bytes response=m.prove(statement);
        auto tags=m.tags(challenge(2,statement,response)); std::vector<F> workspace(m.truth.size());
        check(m.verify(statement,response,tags,workspace),"honest response");
        std::vector<uint64_t> samples;
        for(int i=0;i<12;++i) {
            auto start=cpu_ns(); bool ok=m.verify(statement,response,tags,workspace);
            samples.push_back(cpu_ns()-start); check(ok,"timed result");
        }
        // Reissue correctly correlated verifier tags even for changed transcripts.
        auto reject=[&](const Bytes& st,const Bytes& resp) {
            auto revised=m.tags(challenge(2,st,resp)); check(!m.verify(st,resp,revised,workspace),"invalid response accepted");
        };
        Bytes changed=statement; changed[0]^=1; reject(changed,m.prove(changed));
        changed=statement; changed.back()^=1; reject(changed,response);
        Bytes bad=response; bad[0]^=1; reject(statement,bad);
        bad=response; bad[31]^=128; reject(statement,bad);
        bad.pop_back(); reject(statement,bad); bad.resize(33); reject(statement,bad);
        std::cout<<"{\"committed_bits\":"<<m.committed<<",\"resident_tag_bytes\":"<<16*m.committed
            <<",\"wire_workspace_bytes\":"<<16*m.truth.size()<<",\"response_bytes\":"<<response.size()<<",\"thread_cpu_ns\":[";
        for(size_t i=0;i<samples.size();++i) std::cout<<(i?",":"")<<samples[i];
        std::cout<<"]}\n"; return 0;
    } catch(const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
'''


def payment_context(index, variant):
    # Fixed scriptSig, one input and one output. Include the spent TxOut separately.
    outpoint = hashlib.sha256(b'SR1H test outpoint' + bytes([variant])).digest() + bytes(4)
    script = b'\x51\x20' + hashlib.sha256(b'test recipient' + bytes([variant])).digest()
    prev_script = b'\x51\x20' + hashlib.sha256(b'test source' + bytes([variant])).digest()
    prevout = struct.pack('<QB', 100000, len(prev_script)) + prev_script
    tx = struct.pack('<i', 2) + b'\x01' + outpoint + b'\x00\xff\xff\xff\xff\x01' + struct.pack('<QB', 99000, len(script)) + script + bytes(4)
    return hashlib.sha256(b'SR1H/quadratic-benchmark/v1' + index.to_bytes(4, 'big') + prevout + tx).digest()


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if platform.machine() not in ('x86_64', 'AMD64') or 'pclmulqdq' not in Path('/proc/cpuinfo').read_text():
        raise RuntimeError('This RunPod backend requires x86-64 PCLMULQDQ')
    compiler = shutil.which('g++')
    if not compiler:
        raise RuntimeError('g++ required')
    rows = []
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        src, exe = work / 'verifier.cpp', work / 'verifier'
        src.write_text(NATIVE)
        subprocess.run([compiler, '-O3', '-std=c++17', '-mpclmul', str(src), '-lcrypto', '-o', str(exe)], check=True)
        for j, index in enumerate((0x80000000, 0x80000001, 0xffffffff)):
            circuit, program = make_circuit(index)
            key = hashlib.sha256(b'chain code' + bytes([j])).digest()
            parent = hashlib.sha256(b'parent scalar' + bytes([j])).digest()
            order = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
            assert 0 < int.from_bytes(parent, 'big') < order
            expected = hmac.digest(key, b'\x00' + parent + index.to_bytes(4, 'big'), 'sha512')
            circuit_path, fixture_path = work / 'circuit.bin', work / 'fixture.bin'
            circuit_path.write_bytes(program)
            fixture_path.write_bytes(key + parent + expected + payment_context(index, j))
            row = json.loads(subprocess.check_output([str(exe), str(circuit_path), str(fixture_path)], text=True))
            assert row['committed_bits'] == 512 + circuit.ands and row['response_bytes'] == 32
            row.update(hardened_index=index, xor_gates=circuit.gates - circuit.ands, and_gates=circuit.ands,
                       digest_hex=expected.hex(), circuit_sha256=hashlib.sha256(program).hexdigest(),
                       median_thread_cpu_ms=statistics.median(row['thread_cpu_ns']) / 1e6,
                       committed_bits_minus_r98=row['committed_bits'] - 195590)
            rows.append(row)
    print(json.dumps(dict(status='PASS', cpu=cpu, machine=platform.machine(),
                          compiler=subprocess.check_output([compiler, '-dumpfullversion'], text=True).strip(),
                          profiles=rows, serialized_payment_proof_bytes=None, complete_payment_verify_ms=None,
                          scope='Warm resident tags and preallocated wire workspace. Includes both transcript challenges, every affine wire, every homogenized quadratic check, all digest equalities and response parsing. Excludes dealer, VOLE reconstruction, bit transpose, account-to-output verification and full proof parsing. Payment context is a synthetic transaction commitment. The circuit proves only the HMAC relation given authenticated bits. Its width differs from R9.8, so do not add these timings to Turn 1759.')))


if __name__ == '__main__':
    main()
