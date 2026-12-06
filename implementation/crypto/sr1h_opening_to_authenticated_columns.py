"""Run on a Linux OpenSSL host with Python 3 and g++. No external Python packages.

Component wire: tree count, forest commitment, witness mask, tree differences,
then a hidden leaf tag and top-down sibling seeds for each tree. The 32-byte
statement is detached. All fields have fixed lengths for the selected profile.
This fixture uses its own transcript, with no claim of R9 wire compatibility.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

BITS = 195590
WIDTH = (BITS + 7) // 8
MASK = (1 << BITS) - 1
SHA = hashlib.sha256

NATIVE = r'''
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/sha.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <vector>
using Byte = unsigned char;
using Bytes = std::vector<Byte>;
using Seed = std::array<Byte,16>;
using Digest = std::array<Byte,32>;
using Cipher = std::unique_ptr<EVP_CIPHER_CTX,decltype(&EVP_CIPHER_CTX_free)>;
constexpr size_t W = (195590 + 7) / 8;
constexpr Byte tail = (1u << (195590 % 8)) - 1;
Cipher context() {
    Cipher c(EVP_CIPHER_CTX_new(), EVP_CIPHER_CTX_free);
    if (!c) throw std::runtime_error("EVP context");
    return c;
}
// Sender oracle encrypts explicit counter blocks under ECB. Receiver uses CTR.
extern "C" int oracle_ecb(const Byte* key,const Byte* blocks,Byte* out,int len) {
    try {
        auto c = context(); int n = 0, last = 0;
        if (len % 16 || EVP_EncryptInit_ex(c.get(),EVP_aes_128_ecb(),nullptr,key,nullptr)!=1 ||
            EVP_CIPHER_CTX_set_padding(c.get(),0)!=1 ||
            EVP_EncryptUpdate(c.get(),out,&n,blocks,len)!=1 || n!=len ||
            EVP_EncryptFinal_ex(c.get(),out+n,&last)!=1 || last!=0) return 0;
        return 1;
    } catch (...) { return 0; }
}
extern "C" const char* crypto_version() { return OpenSSL_version(OPENSSL_VERSION); }
Digest tagged(Byte tag,const Byte* data,size_t size) {
    SHA256_CTX s; Digest out;
    SHA256_Init(&s); SHA256_Update(&s,&tag,1); SHA256_Update(&s,data,size);
    SHA256_Final(out.data(),&s); return out;
}
void xor_into(Byte* dst,const Byte* src) {
    for (size_t i=0;i<W;++i) dst[i]^=src[i];
}
struct Tree { unsigned depth,hidden; std::vector<Seed> nodes; };
struct Columns {
    const Tree& tree; Byte* cols;
    Cipher cipher = context();
    Bytes zeros = Bytes(W), scratch = Bytes(W);
    std::vector<Bytes> right;
    Columns(const Tree& t,Byte* out):tree(t),cols(out),right(t.depth,Bytes(W)) {}
    void vector_at(unsigned relative,Byte* dest) {
        if (relative==0) { std::memset(dest,0,W); return; }
        const Seed& key=tree.nodes[(1u<<tree.depth)+(relative^tree.hidden)];
        Seed iv{}; int written=0;
        if (EVP_EncryptInit_ex(cipher.get(),EVP_aes_128_ctr(),nullptr,key.data(),iv.data())!=1 ||
            EVP_EncryptUpdate(cipher.get(),dest,&written,zeros.data(),static_cast<int>(W))!=1 ||
            written!=static_cast<int>(W)) throw std::runtime_error("CTR expansion");
        dest[W-1]&=tail;
    }
    void direct() {
        for (unsigned k=1;k<(1u<<tree.depth);++k) {
            vector_at(k,scratch.data());
            for (unsigned j=0;j<tree.depth;++j)
                if ((k>>j)&1) xor_into(cols+j*W,scratch.data());
        }
    }
    // The right half at height j+1 contains exactly the indices whose bit j
    // is set within this subtree. Its sum contributes once to column j.
    void fold(unsigned height,unsigned start,Byte* sum) {
        if (!height) { vector_at(start,sum); return; }
        unsigned j=height-1; Byte* upper=right[j].data();
        fold(j,start,sum); fold(j,start+(1u<<j),upper);
        xor_into(cols+j*W,upper); xor_into(sum,upper);
    }
};
extern "C" int receive(const Byte* wire,size_t len,const Byte* statement,int folded,Byte* out) {
    try {
        if (!len || (wire[0]!=15 && wire[0]!=16)) return 0;
        unsigned tau=wire[0]; size_t prefix=33+tau*W;
        if (len!=prefix+tau*32+128*16) return 0;
        for (unsigned i=0;i<tau;++i) if (wire[33+(i+1)*W-1]&~tail) return 0;
        Bytes binding(statement,statement+32); binding.insert(binding.end(),wire,wire+prefix);
        Digest challenge=tagged(4,binding.data(),binding.size());
        Bytes tags; tags.reserve(6000*32); std::vector<Tree> forest;
        size_t pos=prefix; unsigned bit=0;
        for (unsigned t=0;t<tau;++t) {
            unsigned d=128/tau+(t<128%tau), n=1u<<d, h=0;
            for (unsigned j=0;j<d;++j,++bit) h|=((challenge[bit/8]>>(bit%8))&1u)<<j;
            Tree tree{d,h,std::vector<Seed>(2*n)}; const Byte* hidden_tag=wire+pos; pos+=32;
            for (unsigned level=1;level<=d;++level) {
                unsigned sibling=((n+h)>>(d-level))^1u;
                std::memcpy(tree.nodes[sibling].data(),wire+pos,16); pos+=16;
            }
            for (unsigned level=0;level<d;++level) {
                unsigned skip=(n+h)>>(d-level);
                for (unsigned i=1u<<level;i<(2u<<level);++i) if (i!=skip) {
                    auto pair=tagged(1,tree.nodes[i].data(),16);
                    std::memcpy(tree.nodes[2*i].data(),pair.data(),16);
                    std::memcpy(tree.nodes[2*i+1].data(),pair.data()+16,16);
                }
            }
            for (unsigned i=0;i<n;++i) {
                if (i==h) tags.insert(tags.end(),hidden_tag,hidden_tag+32);
                else { auto tag=tagged(2,tree.nodes[n+i].data(),16); tags.insert(tags.end(),tag.begin(),tag.end()); }
            }
            forest.push_back(std::move(tree));
        }
        if (pos!=len || bit!=128) return 0;
        auto root=tagged(3,tags.data(),tags.size());
        if (CRYPTO_memcmp(root.data(),wire+1,32)!=0) return 0;
        std::memset(out,0,128*W); Byte* cols=out;
        for (unsigned t=0;t<tau;++t) {
            const Tree& tree=forest[t]; Columns builder(tree,cols);
            if (folded) builder.fold(tree.depth,0,builder.scratch.data()); else builder.direct();
            for (unsigned j=0;j<tree.depth;++j) if ((tree.hidden>>j)&1) {
                xor_into(cols+j*W,wire+33);
                if (t) xor_into(cols+j*W,wire+33+t*W);
            }
            cols+=tree.depth*W;
        }
        return 1;
    } catch (...) { return -1; }
}
'''


def fixture(lib, tau):
    # A sender knows every leaf. Its columns use ordinary index bits and never
    # traverse the receiver's punctured tree or use the subtree-fold algorithm.
    def tagged(tag, value):
        return SHA(bytes([tag]) + value).digest()

    def pack(value):
        return value.to_bytes(WIDTH, 'little')

    blocks = b''.join(i.to_bytes(16, 'big') for i in range((WIDTH + 15) // 16))
    expanded = ct.create_string_buffer(len(blocks) + 16)
    statement = SHA(b'SR1H synthetic detached payment statement' + bytes([tau])).digest()
    witness = int.from_bytes(hashlib.shake_256(statement + b'witness').digest(WIDTH), 'little') & MASK
    tags = bytearray()
    trees, sums, sender_cols = [], [], []
    for t in range(tau):
        depth = 128 // tau + int(t < 128 % tau)
        count = 1 << depth
        nodes = [b'', SHA(b'SR1H fixture root' + bytes([tau, t])).digest()[:16]]
        for i in range(1, count):
            pair = tagged(1, nodes[i])
            nodes.extend((pair[:16], pair[16:]))
        total, cols = 0, [0] * depth
        for i, key in enumerate(nodes[count:]):
            tags.extend(tagged(2, key))
            if lib.oracle_ecb(key, blocks, expanded, len(blocks)) != 1:
                raise RuntimeError('sender AES-ECB')
            value = int.from_bytes(expanded.raw[:WIDTH], 'little') & MASK
            total ^= value
            for j in range(depth):
                if i & (1 << j):
                    cols[j] ^= value
        trees.append((nodes, depth))
        sums.append(total)
        sender_cols.extend(cols)
    root = tagged(3, tags)
    masks = [witness ^ sums[0]] + [value ^ sums[0] for value in sums[1:]]
    prefix = bytes([tau]) + root + b''.join(map(pack, masks))
    challenge = int.from_bytes(tagged(4, statement + prefix)[:16], 'little')
    wire = bytearray(prefix)
    bit = 0
    for nodes, depth in trees:
        count = 1 << depth
        hidden = count + ((challenge >> bit) & (count - 1))
        wire.extend(tagged(2, nodes[hidden]))
        for level in range(1, depth + 1):
            wire.extend(nodes[(hidden >> (depth - level)) ^ 1])
        bit += depth
    if bit != 128 or len(sender_cols) != 128:
        raise AssertionError('column layout')
    # Per column the receiver should obtain sender_column XOR challenge_bit * witness.
    expected = b''.join(pack(v ^ (witness if (challenge >> j) & 1 else 0))
                        for j, v in enumerate(sender_cols))
    return bytes(wire), statement, expected


def panel(lib, tau):
    wire, statement, expected = fixture(lib, tau)
    output = ct.create_string_buffer(128 * WIDTH)
    prefix = 33 + tau * WIDTH

    def replay(message, bound_statement, mode):
        return lib.receive(message, len(message), bound_statement, mode, output)

    def flip(data, at, mask=1):
        return data[:at] + bytes([data[at] ^ mask]) + data[at + 1:]

    invalid = [(wire[:-1], statement), (wire + b'\0', statement),
               (wire, flip(statement, 0)), (flip(wire, 1), statement),
               (flip(wire, 33), statement), (flip(wire, 33 + WIDTH), statement),
               (flip(wire, 33 + WIDTH - 1, 128), statement),
               (flip(wire, prefix), statement), (flip(wire, len(wire) - 1), statement)]
    samples = {'direct': [], 'subtree': []}
    for mode in (0, 1):
        for message, bound_statement in invalid:
            if replay(message, bound_statement, mode) != 0:
                raise AssertionError('invalid opening accepted or internal error')
        if replay(wire, statement, mode) != 1 or output.raw != expected:
            raise AssertionError('sender and receiver columns differ')
    for trial in range(12):
        for mode in (trial % 2, 1 - trial % 2):
            start = time.thread_time_ns()
            rc = replay(wire, statement, mode)
            elapsed = time.thread_time_ns() - start
            if rc != 1 or output.raw != expected:
                raise AssertionError('timed column mismatch')
            samples[('direct', 'subtree')[mode]].append(elapsed)
    return {'trees': tau, 'committed_width_bits': BITS, 'component_wire_bytes': len(wire),
            'forest_opening_bytes': len(wire) - prefix, 'forest_commitment_bytes': 32,
            'tree_count_bytes': 1, 'witness_mask_bytes': WIDTH,
            'tree_difference_bytes': (tau - 1) * WIDTH, 'detached_statement_bytes': len(statement),
            'wire_sha256': SHA(wire).hexdigest(), 'columns_sha256': SHA(expected).hexdigest(),
            'oracle_checked_output_bytes_per_trial': len(expected), 'invalid_controls_per_mode': len(invalid),
            'thread_cpu_ns': samples,
            'median_thread_cpu_ms': {k: statistics.median(v) / 1e6 for k, v in samples.items()},
            'median_paired_subtree_over_direct': statistics.median(b / a for a, b in zip(samples['direct'], samples['subtree'])),
            'subtree_faster_pairs': sum(b < a for a, b in zip(samples['direct'], samples['subtree']))}


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'receiver.cpp', Path(tmp) / 'receiver.so'
        src.write_text(NATIVE, encoding='utf-8')
        flags = ['-std=c++17', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
        subprocess.run(['g++', *flags, str(src), '-lcrypto', '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        lib.oracle_ecb.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_int]
        lib.oracle_ecb.restype = ct.c_int
        lib.receive.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_int, ct.c_void_p]
        lib.receive.restype = ct.c_int
        lib.crypto_version.restype = ct.c_char_p
        rows = [panel(lib, tau) for tau in (15, 16)]
        print(json.dumps({'status': 'PASS', 'cpu': core, 'arch': platform.machine(),
                          'openssl': lib.crypto_version().decode(), 'flags': flags,
                          'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                          'profiles': rows, 'serialized_payment_proof_bytes': None, 'complete_verify_ms': None,
                          'scope': 'Both receivers parse the same fixed-width fixture, derive its challenge, check the forest commitment, expand AES-CTR vectors and emit corrected columns. Time includes native allocations and output writes. Sender generation and oracle comparison are outside timing. One deterministic valid fixture per profile. No circuit checks, full payment transcript, or protocol security estimate. This timing includes seed opening and expansion; adding a separate opening or leaf-expansion measurement would count work twice.'}))


if __name__ == '__main__':
    main()
