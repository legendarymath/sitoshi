"""Compare ordinary LMS and aligned shared proofs with scalar and AVX2 chains.

Run from the repository root on Linux x86-64 with AVX2, g++ and libcrypto.
Public deterministic fixture. Each LM-OTS key signs exactly one message.
"""

import ctypes
import hashlib
import json
import os
import platform
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path


NATIVE = r'''
#include <immintrin.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>

using U = std::uint32_t;
using B = unsigned char;
using V = U __attribute__((vector_size(32)));

static constexpr U iv[8] = {
    0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
    0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19
};
static constexpr U k[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};
static inline U load_be(const B *p) {
    return (U(p[0])<<24) | (U(p[1])<<16) | (U(p[2])<<8) | p[3];
}
static inline void store_be(B *p, U v) {
    p[0]=v>>24; p[1]=v>>16; p[2]=v>>8; p[3]=v;
}
static inline V broadcast(U x) { return V{x,x,x,x,x,x,x,x}; }
template<int n> static inline V rotate(V v) { return (v>>n) | (v<<(32-n)); }

// A chain hashes I[16] || q[4] || i[2] || j[1] || value[32].
// All 55 bytes plus SHA-256 padding fit in one compression block.
static inline void hash_eight(const V prefix[5], V chain_field, V value[8]) {
    V w[64];
    for (int t=0;t<5;++t) w[t]=prefix[t];
    w[5]=chain_field | (value[0]>>24);
    for (int t=1;t<8;++t) w[5+t]=(value[t-1]<<8) | (value[t]>>24);
    w[13]=(value[7]<<8) | broadcast(0x80);
    w[14]=broadcast(0); w[15]=broadcast(440);
    for (int t=16;t<64;++t) {
        V x=w[t-15], y=w[t-2];
        w[t]=w[t-16]+(rotate<7>(x)^rotate<18>(x)^(x>>3))+w[t-7]
             +(rotate<17>(y)^rotate<19>(y)^(y>>10));
    }
    V a=broadcast(iv[0]), b=broadcast(iv[1]), c=broadcast(iv[2]), d=broadcast(iv[3]);
    V e=broadcast(iv[4]), f=broadcast(iv[5]), g=broadcast(iv[6]), h=broadcast(iv[7]);
    for (int t=0;t<64;++t) {
        V t1=h+(rotate<6>(e)^rotate<11>(e)^rotate<25>(e))
             +((e&f)^((~e)&g))+broadcast(k[t])+w[t];
        V t2=(rotate<2>(a)^rotate<13>(a)^rotate<22>(a))+((a&b)^(a&c)^(b&c));
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    V state[8]={a,b,c,d,e,f,g,h};
    for (int t=0;t<8;++t) value[t]=state[t]+broadcast(iv[t]);
}
static void scalar(const B *id, U index, B start, B *value) {
    B input[55];
    std::memcpy(input,id,16); store_be(input+16,index/34);
    input[20]=0; input[21]=index%34; std::memcpy(input+23,value,32);
    for (unsigned j=start;j<255;++j) {
        input[22]=j;
        SHA256_CTX ctx;
        SHA256_Init(&ctx); SHA256_Update(&ctx,input,sizeof(input)); SHA256_Final(input+23,&ctx);
    }
    std::memcpy(value,input+23,32);
}
static void eight(const B *id, const U *indices, B start, B *words) {
    V prefix[5], chain={}, value[8]={};
    for (int t=0;t<4;++t) prefix[t]=broadcast(load_be(id+4*t));
    prefix[4]=broadcast(0);
    for (int lane=0;lane<8;++lane) {
        U index=indices[lane]; prefix[4][lane]=index/34; chain[lane]=(index%34)<<16;
        for (int t=0;t<8;++t) value[t][lane]=load_be(words+32*index+4*t);
    }
    for (unsigned j=start;j<255;++j) hash_eight(prefix,chain | broadcast(j<<8),value);
    for (int lane=0;lane<8;++lane)
        for (int t=0;t<8;++t) store_be(words+32*indices[lane]+4*t,value[t][lane]);
}
extern "C" const char *crypto_version() { return OpenSSL_version(OPENSSL_VERSION); }
extern "C" void recover(int vectorized, U count, const B *id, const B *starts, B *words) {
    if (!vectorized) {
        for (U i=0;i<count;++i) scalar(id,i,starts[i],words+32*i);
        return;
    }
    // Bucket public coefficients so every lane in a group performs the same steps.
    std::array<std::vector<U>,256> buckets;
    for (U i=0;i<count;++i) buckets[starts[i]].push_back(i);
    for (unsigned start=0;start<255;++start) {
        const auto &indices=buckets[start];
        std::size_t pos=0;
        for (;pos+8<=indices.size();pos+=8) eight(id,indices.data()+pos,start,words);
        for (;pos<indices.size();++pos) scalar(id,indices[pos],start,words+32*indices[pos]);
    }
}
'''


IDENT = b'Sitoshi-LMS-AVX2'
HEIGHT = 10
LEAVES = 1 << HEIGHT
CHAINS = 34
WORD = 32
OTS_TYPE = 4  # LMOTS_SHA256_N32_W8
LMS_TYPE = 6  # LMS_SHA256_M32_H10
SIZES = (16, 64, 256, 1024)
PACK = struct.Struct('>I').pack
ENTRY = 4 + 4 + WORD + CHAINS * WORD + 4
DATASET = Path('benchmarks/lms_avx2_shared_verify.json')


def digest(data):
    return hashlib.sha256(data).digest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def coefficients(q, nonce, message):
    hashed = digest(IDENT + PACK(q) + b'\x81\x81' + nonce + message)
    return hashed + (255 * WORD - sum(hashed)).to_bytes(2, 'big')


def leaf(q, endpoints):
    public = digest(IDENT + PACK(q) + b'\x80\x80' + endpoints)
    return digest(IDENT + PACK(LEAVES + q) + b'\x82\x82' + public)


def parent(index, left, right):
    return digest(IDENT + PACK(index) + b'\x83\x83' + left + right)


def enroll():
    tree = [b''] * (2 * LEAVES)
    messages, entries = [], []
    for q in range(LEAVES):
        message = digest(b'Sitoshi public payment fixture' + PACK(q))
        nonce = digest(b'Sitoshi public LMOTS randomizer' + PACK(q))
        starts = coefficients(q, nonce, message)
        signed, endpoints = bytearray(), bytearray()
        for i, start in enumerate(starts):
            prefix = IDENT + PACK(q) + i.to_bytes(2, 'big')
            value = digest(b'Sitoshi public chain seed' + prefix)
            for j in range(255):
                if j == start:
                    signed.extend(value)
                value = digest(prefix + bytes([j]) + value)
            if start == 255:
                signed.extend(value)
            endpoints.extend(value)
        tree[LEAVES + q] = leaf(q, endpoints)
        entries.append(PACK(q) + PACK(OTS_TYPE) + nonce + signed + PACK(LMS_TYPE))
        messages.append(message)
    for index in range(LEAVES - 1, 0, -1):
        tree[index] = parent(index, tree[index * 2], tree[index * 2 + 1])
    return messages, entries, tree


def branch(tree, index):
    nodes = bytearray()
    while index > 1:
        nodes.extend(tree[index ^ 1])
        index //= 2
    return bytes(nodes)


def frame(entries, tree, n, shared):
    if shared:
        return b'LSH1' + PACK(n) + b''.join(entries[:n]) + branch(tree, LEAVES // n)
    body = (entries[q] + branch(tree, LEAVES + q) for q in range(n))
    return b'LRA1' + PACK(n) + b''.join(body)


def ascend(node, index, path):
    for offset in range(0, len(path), WORD):
        sibling = path[offset:offset + WORD]
        if index & 1:
            node = parent(index // 2, sibling, node)
        else:
            node = parent(index // 2, node, sibling)
        index //= 2
    return node


def verify(lib, wire, messages, root, shared, simd):
    n = len(messages)
    if n not in SIZES or wire[:8] != (b'LSH1' if shared else b'LRA1') + PACK(n):
        return False
    stride = ENTRY if shared else ENTRY + WORD * HEIGHT
    tail = WORD * (HEIGHT - (n.bit_length() - 1)) if shared else 0
    if len(wire) != 8 + n * stride + tail:
        return False
    starts, words = bytearray(), bytearray()
    for q, message in enumerate(messages):
        offset = 8 + q * stride
        entry = wire[offset:offset + ENTRY]
        if entry[:8] != PACK(q) + PACK(OTS_TYPE) or entry[-4:] != PACK(LMS_TYPE):
            return False
        starts.extend(coefficients(q, entry[8:40], message))
        words.extend(entry[40:-4])
    buffer = (ctypes.c_ubyte * len(words)).from_buffer(words)
    lib.recover(int(simd), len(starts), IDENT, bytes(starts), buffer)
    nodes = [leaf(q, words[q*CHAINS*WORD:(q+1)*CHAINS*WORD]) for q in range(n)]
    if not shared:
        for q, node in enumerate(nodes):
            offset = 8 + q * stride + ENTRY
            if ascend(node, LEAVES + q, wire[offset:offset + WORD * HEIGHT]) != root:
                return False
        return True
    base = LEAVES
    while len(nodes) > 1:
        base //= 2
        nodes = [parent(base + i//2, nodes[i], nodes[i+1]) for i in range(0, len(nodes), 2)]
    return ascend(nodes[0], base, wire[8 + n * stride:]) == root


def exercise(lib, messages, entries, tree):
    rows = []
    for n in SIZES:
        raw = frame(entries, tree, n, False)
        shared = frame(entries, tree, n, True)
        selected = messages[:n]
        cases = [('ordinary_scalar', raw, False, False), ('shared_scalar', shared, True, False),
                 ('shared_avx2', shared, True, True)]
        if n == LEAVES:
            require((len(raw), len(shared)) == (1486856, 1159176), 'Turn 982 byte anchor')
        samples = {name: [] for name, *_ in cases}
        for name, wire, merged, vectorized in cases:
            require(verify(lib, wire, selected, tree[1], merged, vectorized), name + ' root')
            if n == SIZES[0]:
                wrong_word = bytearray(wire)
                wrong_word[8 + 40] ^= 1
                wrong_path = bytearray(wire)
                wrong_path[-1] ^= 1
                wrong_type = bytearray(wire)
                wrong_type[8 + 7] ^= 1
                for label, damaged in [('chain', wrong_word), ('branch', wrong_path),
                                       ('type', wrong_type), ('length', wire[:-1])]:
                    require(not verify(lib, bytes(damaged), selected, tree[1], merged, vectorized),
                            name + ' accepted altered ' + label)
                require(not verify(lib, wire, selected[::-1], tree[1], merged, vectorized),
                        name + ' accepted reordered messages')
        # Six orders put each path in each timing position twice.
        from itertools import permutations
        for order in permutations(cases):
            for name, wire, merged, vectorized in order:
                before = time.thread_time_ns()
                ok = verify(lib, wire, selected, tree[1], merged, vectorized)
                elapsed = time.thread_time_ns() - before
                require(ok, name + ' timed root')
                samples[name].append(elapsed)
        hist = [0] * 256
        for q, message in enumerate(selected):
            for start in coefficients(q, entries[q][8:40], message):
                hist[start] += 1
        total_steps = sum((255-j)*v for j, v in enumerate(hist))
        vector_steps = sum((255-j)*(v//8)*8 for j, v in enumerate(hist))
        medians = {key: statistics.median(v) / 1e6 for key, v in samples.items()}
        rows.append({'messages': n, 'ordinary_bytes': len(raw), 'shared_bytes': len(shared),
                     'ordinary_sha256': digest(raw).hex(), 'shared_sha256': digest(shared).hex(),
                     'chain_steps': total_steps, 'chain_steps_in_full_avx2_groups': vector_steps,
                     'thread_cpu_ns': samples, 'median_cpu_ms': medians,
                     'shared_scalar_over_avx2_median': medians['shared_scalar']/medians['shared_avx2']})
    return rows


def main():
    require(len(IDENT) == 16, 'LMS identifier length')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    cpuinfo = Path('/proc/cpuinfo').read_text().split('\n\n')
    fields = next(dict(line.split(':', 1) for line in block.splitlines() if ':' in line)
                  for block in cpuinfo if block.splitlines() and block.splitlines()[0].split(':')[-1].strip() == str(cpu))
    fields = {k.strip(): v.strip() for k, v in fields.items()}
    require('avx2' in fields.get('flags', '').split(), 'selected CPU requires AVX2')
    flags = ['-std=c++17', '-O3', '-mavx2', '-fPIC', '-shared']
    with tempfile.TemporaryDirectory(prefix='sitoshi-lms-avx2-') as work:
        source, library = Path(work)/'chains.cpp', Path(work)/'chains.so'
        source.write_text(NATIVE)
        subprocess.run(['g++', *flags, str(source), '-lcrypto', '-o', str(library)], check=True)
        lib = ctypes.CDLL(str(library))
        lib.recover.argtypes = [ctypes.c_int, ctypes.c_uint32, ctypes.c_char_p,
                                ctypes.c_char_p, ctypes.POINTER(ctypes.c_ubyte)]
        lib.recover.restype = None
        lib.crypto_version.restype = ctypes.c_char_p
        messages, entries, tree = enroll()
        rows = exercise(lib, messages, entries, tree)
        result = {'status': 'PASS', 'cpu': cpu, 'cpu_model': fields.get('model name'),
                  'architecture': platform.machine(), 'compiler': subprocess.check_output(
                      ['g++', '--version'], text=True).splitlines()[0], 'compiler_flags': flags,
                  'libcrypto': lib.crypto_version().decode(), 'python': platform.python_version(),
                  'source_sha256': digest(Path(__file__).read_bytes()).hex(),
                  'public_key_hex': (PACK(LMS_TYPE)+PACK(OTS_TYPE)+IDENT+tree[1]).hex(),
                  'rows': rows, 'scope': 'Aligned prefixes of one enrolled height-10 LMS tree. '
                  'Each key signs one distinct message. Ordinary signatures carry full RFC 8554 paths. '
                  'Batch envelopes are research formats. Timed work includes parsing, coefficient hashing, '
                  'native chain recovery, Python Merkle verification and comparison with the enrolled root. '
                  'Messages and the public key are supplied separately. Enrollment, signing and Bitcoin '
                  'transaction validation are outside the timed interval. Wallet rollback remains open.'}
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False) as out:
        json.dump(result, out, indent=2, allow_nan=False)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET),
                      'sha256': digest(DATASET.read_bytes()).hex(),
                      'rows': [{k: row[k] for k in ('messages', 'ordinary_bytes', 'shared_bytes',
                                'median_cpu_ms', 'chain_steps_in_full_avx2_groups', 'chain_steps')}
                               for row in rows]}))


if __name__ == '__main__':
    main()
