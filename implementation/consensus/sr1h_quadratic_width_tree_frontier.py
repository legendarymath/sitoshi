"""Measure a synthetic SR-1H opening through its last field key. Run on Linux x86-64.

Wire order: uint24le width, uint8 tree count, forest digest, one packed correction
per tree, then each tree's root-to-leaf sibling seeds and hidden leaf commitment.
The public 32-byte statement is an external input. This fixture has its own hash
domains. It is neither an R9.11 envelope nor a serialized HMAC or payment proof.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sr1h_quadratic_width_tree_frontier.json'
LAYOUTS = ((195590, 16), (225601, 14), (225601, 15), (225601, 16))
TRIALS = 8
ZERO_IV = bytes(16)

NATIVE = r'''
#include <openssl/evp.h>
#include <openssl/sha.h>
#include <emmintrin.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <vector>
using Byte = unsigned char;
using Buffer = std::vector<Byte>;
using Digest = std::array<Byte,32>;
struct Hash {
    SHA256_CTX ctx;
    explicit Hash(Byte domain) { SHA256_Init(&ctx); add(&domain,1); }
    void add(const Byte* p,size_t n) { SHA256_Update(&ctx,p,n); }
    Digest finish() { Digest d; SHA256_Final(d.data(),&ctx); return d; }
};
Digest hash_seed(Byte domain,const Byte* seed) {
    Hash h(domain); h.add(seed,16); return h.finish();
}
struct Receiver {
    int stride;
    Buffer zeros;
    std::vector<Buffer> columns, scratch;
    std::unique_ptr<EVP_CIPHER_CTX,decltype(&EVP_CIPHER_CTX_free)> aes;
    explicit Receiver(int n): stride(n),zeros(n),columns(128,Buffer(n)),
        scratch(11,Buffer(n)),aes(EVP_CIPHER_CTX_new(),EVP_CIPHER_CTX_free) {
        if (!aes) throw std::runtime_error("AES context");
    }
    void row(const Byte* seed,Buffer& out) {
        const Byte iv[16]={}; int written=0;
        if (EVP_EncryptInit_ex(aes.get(),EVP_aes_128_ctr(),nullptr,seed,iv)!=1 ||
            EVP_EncryptUpdate(aes.get(),out.data(),&written,zeros.data(),stride)!=1 ||
            written!=stride) throw std::runtime_error("AES row");
    }
    // A null seed follows the hidden leaf. Each right subtree contributes to
    // the column for its split bit. The return buffer holds all known rows XORed.
    void walk(const Byte* seed,int rem,int depth,int hidden,int base,
              const Byte* opening,Hash& tree,Buffer& total) {
        if (rem==0) {
            if (seed) {
                Digest c=hash_seed('L',seed); tree.add(c.data(),c.size()); row(seed,total);
            } else {
                tree.add(opening+16*depth,32); std::fill(total.begin(),total.end(),0);
            }
            return;
        }
        Digest children{}; const Byte* left=nullptr; const Byte* right=nullptr;
        if (seed) {
            children=hash_seed('G',seed); left=children.data(); right=left+16;
        } else {
            const Byte* sibling=opening+16*(depth-rem);
            if ((hidden>>(rem-1))&1) left=sibling; else right=sibling;
        }
        walk(left,rem-1,depth,hidden,base,opening,tree,total);
        Buffer& other=scratch[rem];
        walk(right,rem-1,depth,hidden,base,opening,tree,other);
        Buffer& col=columns[base+rem-1];
        for (int i=0;i<stride;++i) { col[i]^=other[i]; total[i]^=other[i]; }
    }
    void transpose(int width,Byte* keys) const {
        for (int i=0;i<stride;++i) for (int group=0;group<8;++group) {
            alignas(16) Byte lanes[16];
            for (int k=0;k<16;++k) lanes[k]=columns[16*group+k][i];
            __m128i v=_mm_load_si128(reinterpret_cast<const __m128i*>(lanes));
            for (int b=7;b>=0;--b) {
                int bit=8*i+b;
                if (bit<width) {
                    int mask=_mm_movemask_epi8(v);
                    keys[16*bit+2*group]=Byte(mask);
                    keys[16*bit+2*group+1]=Byte(mask>>8);
                }
                v=_mm_add_epi8(v,v);
            }
        }
    }
};
extern "C" int receive(const Byte* p,size_t len,const Byte* statement,int width,
                       int trees,Byte* keys,size_t capacity) {
    try {
        if (!((width==195590 && trees==16) || (width==225601 && trees>=14 && trees<=16))) return 1;
        int stride=(width+7)/8; size_t prefix=36+size_t(trees)*stride;
        if (len!=prefix+128*16+size_t(trees)*32 || capacity!=size_t(width)*16) return 2;
        if ((p[0]+(int(p[1])<<8)+(int(p[2])<<16))!=width || p[3]!=trees) return 3;
        for (int t=0;t<trees;++t) {
            if (p[36+(t+1)*stride-1]>>(width%8)) return 4;
        }
        Hash challenge('Q'); challenge.add(statement,32); challenge.add(p,prefix);
        Digest q=challenge.finish(); Hash forest('F'); Receiver rx(stride);
        const Byte* opening=p+prefix; int base=0; Buffer total(stride);
        for (int t=0;t<trees;++t) {
            int depth=128/trees+(t<128%trees),hidden=0;
            for (int b=0;b<depth;++b) hidden|=((q[(base+b)/8]>>((base+b)%8))&1)<<b;
            Hash tree('T'); rx.walk(nullptr,depth,depth,hidden,base,opening,tree,total);
            Digest root=tree.finish(); forest.add(root.data(),root.size());
            const Byte* correction=p+36+t*stride;
            for (int b=0;b<depth;++b) if ((hidden>>b)&1) {
                Buffer& col=rx.columns[base+b];
                for (int i=0;i<stride;++i) col[i]^=total[i]^correction[i];
            }
            opening+=16*depth+32; base+=depth;
        }
        Digest root=forest.finish();
        if (std::memcmp(root.data(),p+4,32)!=0) return 5;
        rx.transpose(width,keys); return 0;
    } catch (...) { return 6; }
}
'''

def sha(data):
    return hashlib.sha256(data).digest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


class OracleAES:
    """Use libcrypto only for AES. All sender tree and column logic is Python."""
    def __init__(self, lib, stride):
        ptr = ct.c_void_p
        self.stride = stride
        self.lib = lib
        lib.EVP_CIPHER_CTX_new.argtypes = []
        lib.EVP_CIPHER_CTX_new.restype = ptr
        lib.EVP_CIPHER_CTX_free.argtypes = [ptr]
        lib.EVP_CIPHER_CTX_free.restype = None
        lib.EVP_aes_128_ctr.argtypes = []
        lib.EVP_aes_128_ctr.restype = ptr
        lib.EVP_EncryptInit_ex.argtypes = [ptr] * 5
        lib.EVP_EncryptUpdate.argtypes = [ptr, ptr, ct.POINTER(ct.c_int), ptr, ct.c_int]
        self.ctx = lib.EVP_CIPHER_CTX_new()
        self.cipher = lib.EVP_aes_128_ctr()
        self.zeros = bytes(stride)
        self.out = ct.create_string_buffer(stride)
        require(self.ctx and self.cipher, 'sender AES initialization')

    def row(self, key):
        n = ct.c_int()
        require(self.lib.EVP_EncryptInit_ex(self.ctx, self.cipher, None, key, ZERO_IV) == 1, 'sender AES key')
        require(self.lib.EVP_EncryptUpdate(self.ctx, self.out, ct.byref(n), self.zeros, self.stride) == 1 and n.value == self.stride, 'sender AES length')
        return self.out.raw

    def close(self):
        self.lib.EVP_CIPHER_CTX_free(self.ctx)


def build_fixture(lib, fixture, width, trees):
    stride = (width + 7) // 8
    header = width.to_bytes(3, 'little') + bytes([trees])
    statement = sha(b'quadratic-width-statement-v1' + bytes([fixture]))
    mask = (1 << width) - 1
    witness = int.from_bytes(hashlib.shake_256(b'W' + statement).digest(stride), 'little') & mask
    depths = [128 // trees + int(t < 128 % trees) for t in range(trees)]
    forest = hashlib.sha256(b'F')
    tree_levels, corrections, columns = [], [], []
    aes = OracleAES(lib, stride)
    try:
        require(aes.row(bytes(16))[:16].hex() == '66e94bd4ef8a2c3b884cfa59ca342b2e', 'AES known answer')
        for t, depth in enumerate(depths):
            root = sha(b'R' + statement + header + bytes([t]))[:16]
            levels = [[root]]
            for _ in range(depth):
                children = []
                for parent in levels[-1]:
                    pair = sha(b'G' + parent)
                    children.extend((pair[:16], pair[16:]))
                levels.append(children)
            tree_hash = hashlib.sha256(b'T')
            total = 0
            selected = [0] * depth
            for j, leaf in enumerate(levels[-1]):
                tree_hash.update(sha(b'L' + leaf))
                row = int.from_bytes(aes.row(leaf), 'little') & mask
                total ^= row
                for b in range(depth):
                    if (j >> b) & 1:
                        selected[b] ^= row
            forest.update(tree_hash.digest())
            tree_levels.append(levels)
            corrections.append((total ^ witness).to_bytes(stride, 'little'))
            columns.extend(selected)
    finally:
        aes.close()
    prefix = header + forest.digest() + b''.join(corrections)
    challenge = int.from_bytes(sha(b'Q' + statement + prefix)[:16], 'little')
    opening = bytearray()
    offset = 0
    for depth, levels in zip(depths, tree_levels):
        hidden = (challenge >> offset) & ((1 << depth) - 1)
        for level in range(1, depth + 1):
            sibling = (hidden >> (depth - level)) ^ 1
            opening.extend(levels[level][sibling])
        opening.extend(sha(b'L' + levels[-1][hidden]))
        for b in range(depth):
            if (hidden >> b) & 1:
                columns[offset + b] ^= witness
        offset += depth
    require(offset == 128, 'challenge coverage')
    packed = b''.join(c.to_bytes(stride, 'little') for c in columns)
    matrix = np.frombuffer(packed, dtype=np.uint8).reshape(128, stride)
    bits = np.unpackbits(matrix, axis=1, bitorder='little')[:, :width]
    keys = np.packbits(bits.T, axis=1, bitorder='little').tobytes()
    return statement, prefix + bytes(opening), keys


def flip(data, offset, bit=1):
    result = bytearray(data)
    result[offset] ^= bit
    return bytes(result)


def check_controls(run, statement, wire, width, trees, out):
    stride = (width + 7) // 8
    prefix = 36 + trees * stride
    cases = [('truncated', wire[:-1], statement), ('extended', wire + b'\0', statement),
             ('width', flip(wire, 0), statement), ('tree_count', flip(wire, 3), statement),
             ('padding', flip(wire, 36 + stride - 1, 128), statement),
             ('statement', wire, flip(statement, 0)), ('forest', flip(wire, 4), statement),
             ('correction', flip(wire, 36), statement), ('sibling', flip(wire, prefix), statement),
             ('hidden_commitment', flip(wire, -1), statement)]
    rejected = []
    for name, packet, context in cases:
        rc = run(packet, len(packet), context, width, trees, out, len(out))
        require(rc in (2, 3, 4, 5), 'control did not produce validation rejection: ' + name)
        rejected.append(name)
    return rejected


def run_panels(lib):
    run = lib.receive
    run.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_int, ct.c_int, ct.c_void_p, ct.c_size_t]
    run.restype = ct.c_int
    rng = random.Random(1777)
    panels = []
    for fixture in range(3):
        inputs = []
        for width, trees in LAYOUTS:
            statement, wire, oracle = build_fixture(lib, fixture, width, trees)
            stride = (width + 7) // 8
            require(len(wire) == 36 + trees * stride + 16 * 128 + 32 * trees, 'wire accounting')
            if (width, trees) == LAYOUTS[0]:
                require(len(wire) == 393780, 'T1768 control framing length')
            require(len(oracle) == width * 16, 'field-key count')
            out = ct.create_string_buffer(len(oracle))
            controls = check_controls(run, statement, wire, width, trees, out)
            require(run(wire, len(wire), statement, width, trees, out, len(out)) == 0 and out.raw == oracle, 'warm receiver / sender mismatch')
            panel = dict(fixture=fixture, width_bits=width, trees=trees, field_keys=width,
                         wire_bytes=len(wire), correction_bytes=trees * stride,
                         bytes_below_399580_reference=399580-len(wire),
                         wire_sha256=sha(wire).hex(), keys_sha256=sha(oracle).hex(),
                         statement_hex=statement.hex(), rejected_controls=controls,
                         raw_thread_cpu_ns=[], trial_position=[])
            panels.append(panel)
            inputs.append((width, trees, statement, wire, oracle, out, panel))
        for _ in range(TRIALS):
            order = list(range(len(inputs)))
            rng.shuffle(order)
            for pos, idx in enumerate(order):
                width, trees, stmt, wire, oracle, out, panel = inputs[idx]
                size, capacity = len(wire), len(out)
                start = time.thread_time_ns()
                status = run(wire, size, stmt, width, trees, out, capacity)
                elapsed = time.thread_time_ns() - start
                require(status == 0 and out.raw == oracle, 'timed receiver / sender mismatch')
                panel['raw_thread_cpu_ns'].append(elapsed)
                panel['trial_position'].append(pos)
    for panel in panels:
        samples = panel['raw_thread_cpu_ns']
        require(len(samples) == TRIALS and min(samples) > 0, 'incomplete timing panel')
        median = statistics.median(samples)
        panel.update(median_prefix_cpu_ns=median, max_observed_prefix_cpu_ns=max(samples),
                     historical_25146000ns_minus_prefix_median=25146000-median,
                     frozen_30206900ns_minus_prefix_median=30206900-median)
    return panels


def main():
    require(platform.system() == 'Linux' and platform.machine() in ('x86_64', 'amd64'), 'benchmark requires Linux x86-64 for the SSE2 layout')
    require(os.environ.get('PYTHONOPTIMIZE', '') in ('', '0'), 'use standard interpreter mode')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'thread affinity')
    flags = ['-std=c++11', '-O3', '-msse2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'receiver.cpp'
        so = Path(tmp) / 'receiver.so'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['g++', *flags, str(src), '-o', str(so), '-lcrypto'], check=True)
        lib = ct.CDLL(str(so))
        panels = run_panels(lib)
    cpu = Path('/proc/cpuinfo').read_text().split('\n\n')[0].splitlines()
    result = dict(status='PASS', benchmark='sr1h_quadratic_width_tree_frontier',
                  pinned_cpu=core, cpu_model=next((s.split(':', 1)[1].strip() for s in cpu if s.startswith('model name')), None),
                  compiler=subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                  compile_flags=flags, python=sys.version.split()[0], numpy=np.__version__,
                  openssl=subprocess.check_output(['openssl', 'version'], text=True).strip(),
                  harness_sha256=sha(Path(__file__).read_bytes()).hex(), panels=panels,
                  scope='Synthetic receiver with fresh native workspace per call. CPU includes challenge hashing, opened tree commitments, AES expansion, row folding and SSE2 conversion. Python builds the sender oracle and compares every key outside timing. The reference byte budget excludes transaction overhead. The two time allowances apply to full proofs. A prefix below either allowance establishes no full-proof CPU bound.',
                  serialized_payment_proof_bytes=None, payment_acceptance_cpu_ns=None)
    require(len(panels) == 3 * len(LAYOUTS), 'incomplete fixtures')
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as stream:
        temp = Path(stream.name)
    try:
        temp.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(json.loads(temp.read_text(encoding='utf-8')) == result, 'dataset round trip')
        os.replace(temp, DATASET)
    finally:
        if temp.exists():
            temp.unlink()
    print(json.dumps(dict(status='PASS', dataset=str(DATASET.relative_to(ROOT)), sha256=sha(DATASET.read_bytes()).hex(),
                          panels=[{k: p[k] for k in ('fixture','width_bits','trees','wire_bytes','median_prefix_cpu_ns')} for p in panels])))


if __name__ == '__main__':
    main()
