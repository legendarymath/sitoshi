"""Measure eight-chain SHA-256 verification of independent SLH-DSA-SHA2-128s payments.

Run from the repository root with the RunPod liboqs Python environment active.
The native library has a fixed-width input ABI. The Python driver owns its buffers.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import random
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <immintrin.h>
#include <numeric>
#include <openssl/sha.h>

using B = unsigned char;
using U = uint32_t;
using Node = std::array<B,16>;
using Addr = std::array<B,22>;
using Block = std::array<B,64>;
using V = __m256i;

static U load32(const B *p) {
    return (U(p[0])<<24) | (U(p[1])<<16) | (U(p[2])<<8) | U(p[3]);
}
static void put32(B *p, U x) {
    for (int i=3; i>=0; --i) { p[i]=B(x); x>>=8; }
}
static Addr address(int layer, uint64_t tree, int type, int leaf) {
    Addr a{};
    a[0]=B(layer);
    for (int i=8; i>=1; --i) { a[i]=B(tree); tree>>=8; }
    a[9]=B(type);
    put32(a.data()+10, leaf);
    return a;
}
static Node thash(const SHA256_CTX &prefix, const Addr &a, const B *data, size_t size) {
    SHA256_CTX ctx=prefix;
    B digest[32];
    SHA256_Update(&ctx,a.data(),a.size());
    SHA256_Update(&ctx,data,size);
    SHA256_Final(digest,&ctx);
    Node out;
    std::memcpy(out.data(),digest,16);
    return out;
}
static Node path(const SHA256_CTX &prefix, Addr a, Node val, U idx, const B *siblings, int height) {
    for (int level=1; level<=height; ++level, siblings+=16) {
        B pair[32];
        const int side=idx&1;
        std::memcpy(pair+16*side,val.data(),16);
        std::memcpy(pair+16*(1-side),siblings,16);
        idx>>=1;
        put32(a.data()+14,level);
        put32(a.data()+18,idx);
        val=thash(prefix,a,pair,sizeof(pair));
    }
    return val;
}

static constexpr U K[64]={
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
template<int n> static inline V rotate(V x) {
    return _mm256_srli_epi32(x,n) | _mm256_slli_epi32(x,32-n);
}
// All eight messages have the same 64-byte public-seed prefix. Each remaining
// padded block holds one compressed address and one 16-byte WOTS+ chain value.
static void compress8(const SHA256_CTX &prefix, const Block (&blocks)[8], Node (&out)[8]) {
    V w[64];
    for (int i=0; i<16; ++i) {
        alignas(32) U words[8];
        for (int j=0; j<8; ++j) words[j]=load32(blocks[j].data()+4*i);
        std::memcpy(&w[i],words,sizeof(words));
    }
    for (int i=16; i<64; ++i) {
        V x=w[i-15], y=w[i-2];
        V s0=rotate<7>(x)^rotate<18>(x)^_mm256_srli_epi32(x,3);
        V s1=rotate<17>(y)^rotate<19>(y)^_mm256_srli_epi32(y,10);
        w[i]=_mm256_add_epi32(_mm256_add_epi32(w[i-16],s0),_mm256_add_epi32(w[i-7],s1));
    }
    V h[8];
    for (int i=0; i<8; ++i) h[i]=_mm256_set1_epi32(prefix.h[i]);
    for (int i=0; i<64; ++i) {
        V a=h[0],b=h[1],c=h[2],e=h[4],f=h[5],g=h[6];
        V choice=g^(e&(f^g)), majority=(a&b)|(c&(a|b));
        V upper=rotate<6>(e)^rotate<11>(e)^rotate<25>(e);
        V lower=rotate<2>(a)^rotate<13>(a)^rotate<22>(a);
        V t1=_mm256_add_epi32(_mm256_add_epi32(h[7],upper),choice);
        t1=_mm256_add_epi32(t1,_mm256_add_epi32(w[i],_mm256_set1_epi32(K[i])));
        V t2=_mm256_add_epi32(lower,majority);
        h[7]=g; h[6]=f; h[5]=e; h[4]=_mm256_add_epi32(h[3],t1);
        h[3]=c; h[2]=b; h[1]=a; h[0]=_mm256_add_epi32(t1,t2);
    }
    for (int i=0; i<4; ++i) {
        alignas(32) U words[8];
        V sum=_mm256_add_epi32(h[i],_mm256_set1_epi32(prefix.h[i]));
        std::memcpy(words,&sum,sizeof(words));
        for (int j=0; j<8; ++j) put32(out[j].data()+4*i,words[j]);
    }
}

static Node wots(const SHA256_CTX &prefix, int layer, uint64_t tree, U leaf,
                 const Node &message, const B *sig, bool vectorized, uint64_t *counts) {
    int digit[35], checksum=0;
    std::array<int,35> order;
    std::array<Node,35> value;
    for (int i=0; i<32; ++i) {
        digit[i]=(message[i/2] >> ((i%2==0)?4:0)) & 15;
        checksum+=15-digit[i];
    }
    digit[32]=checksum>>8; digit[33]=(checksum>>4)&15; digit[34]=checksum&15;
    std::iota(order.begin(),order.end(),0);
    for (int i=0; i<35; ++i) {
        std::memcpy(value[i].data(),sig+16*i,16);
        if (counts) counts[0]+=15-digit[i];
    }
    Addr a=address(layer,tree,0,leaf);
    int tail=0;
    if (vectorized) {
        std::sort(order.begin(),order.end(),[&](int i,int j){return digit[i]<digit[j];});
        for (; tail+8<=35; tail+=8) {
            Block blocks[8]{};
            for (int lane=0; lane<8; ++lane) {
                int chain=order[tail+lane];
                Block &block=blocks[lane];
                std::memcpy(block.data(),a.data(),22);
                put32(block.data()+14,chain);
                std::memcpy(block.data()+22,value[chain].data(),16);
                block[38]=0x80;
                put32(block.data()+60,(64+38)*8);
            }
            for (int step=digit[order[tail]]; step<15; ++step) {
                Node out[8];
                for (auto &block:blocks) put32(block.data()+18,step);
                compress8(prefix,blocks,out);
                for (int lane=0; lane<8; ++lane) {
                    if (digit[order[tail+lane]]<=step) std::memcpy(blocks[lane].data()+22,out[lane].data(),16);
                    else if (counts) ++counts[1];
                }
            }
            for (int lane=0; lane<8; ++lane)
                std::memcpy(value[order[tail+lane]].data(),blocks[lane].data()+22,16);
        }
    }
    for (int k=tail; k<35; ++k) {
        int chain=order[k];
        put32(a.data()+14,chain);
        for (int step=digit[chain]; step<15; ++step) {
            put32(a.data()+18,step);
            value[chain]=thash(prefix,a,value[chain].data(),16);
        }
    }
    static_assert(sizeof(value)==560);
    return thash(prefix,address(layer,tree,1,leaf),reinterpret_cast<const B *>(&value),sizeof(value));
}

// A record is PK.seed || PK.root || payment_digest || the canonical signature.
static bool verify(const B *record, bool lanes, uint64_t *counts) {
    const B *pk=record, *payment=record+32, *sig=record+64;
    B seedblock[64]{},inner[32],mask[32],material[68]{};
    std::memcpy(seedblock,pk,16);
    SHA256_CTX prefix,ctx;
    SHA256_Init(&prefix); SHA256_Update(&prefix,seedblock,64);
    const B pure_empty_context[2]={0,0};
    SHA256_Init(&ctx); SHA256_Update(&ctx,sig,16); SHA256_Update(&ctx,pk,32);
    SHA256_Update(&ctx,pure_empty_context,2); SHA256_Update(&ctx,payment,32); SHA256_Final(inner,&ctx);
    std::memcpy(material,sig,16); std::memcpy(material+16,pk,16); std::memcpy(material+32,inner,32);
    SHA256(material,sizeof(material),mask);
    uint64_t tree=0;
    for (int i=21; i<28; ++i) tree=(tree<<8)|mask[i];
    tree&=(uint64_t(1)<<54)-1;
    U leaf=((U(mask[28])<<8)|mask[29])&511;
    sig+=16;
    std::array<Node,14> roots;
    for (int i=0; i<14; ++i) {
        U selected=0;
        for (int j=0; j<12; ++j) {
            int bit=12*i+j;
            selected=(selected<<1)|((mask[bit/8]>>(7-bit%8))&1);
        }
        U idx=(U(i)<<12)|selected;
        Addr a=address(0,tree,3,leaf);
        put32(a.data()+18,idx);
        Node start=thash(prefix,a,sig,16);
        roots[i]=path(prefix,a,start,idx,sig+16,12);
        sig+=13*16;
    }
    static_assert(sizeof(roots)==224);
    Node val=thash(prefix,address(0,tree,4,leaf),reinterpret_cast<const B *>(&roots),sizeof(roots));
    for (int layer=0; layer<7; ++layer) {
        val=wots(prefix,layer,tree,leaf,val,sig,lanes,counts);
        sig+=35*16;
        val=path(prefix,address(layer,tree,2,0),val,leaf,sig,9);
        sig+=9*16;
        leaf=tree&511; tree>>=9;
    }
    return sig==record+64+7856 && std::memcmp(val.data(),pk+16,16)==0;
}
extern "C" int panel(const B *records, size_t n, int lanes, uint64_t *counts) {
    int accepted=0;
    for (size_t i=0; i<n; ++i) accepted+=verify(records+i*(64+7856),lanes!=0,counts);
    return accepted;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def modified(data, offset):
    result = bytearray(data)
    result[offset] ^= 1
    return bytes(result)


def main():
    cpuinfo = Path('/proc/cpuinfo').read_text().split('\n\n')[0]
    require('avx2' in cpuinfo.split(), 'This benchmark requires an AVX2 RunPod CPU')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    algorithm = 'SLH_DSA_PURE_SHA2_128S'
    require(algorithm in oqs.get_enabled_sig_mechanisms(), 'Pure SHA2-128s profile unavailable')
    with tempfile.TemporaryDirectory(prefix='slh-wots-lanes-') as tmp:
        src = Path(tmp) / 'verifier.cpp'
        lib = Path(tmp) / 'verifier.so'
        src.write_text(NATIVE)
        flags = ['-std=c++17', '-O3', '-mavx2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
        subprocess.run(['g++', *flags, str(src), '-o', str(lib), '-lcrypto'], check=True)
        native = ct.CDLL(str(lib))
        panel = native.panel
        panel.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.POINTER(ct.c_uint64)]
        panel.restype = ct.c_int
        records = []
        for i in range(32):
            message = hashlib.sha256(b'Sitoshi/SLH/WOTS-lanes/payment/' + i.to_bytes(4, 'big')).digest()
            with oqs.Signature(algorithm) as signer:
                public = signer.generate_keypair()
                signature = signer.sign(message)
                require(signer.verify(message, signature, public), 'liboqs rejected its own payment')
            require((len(public), len(signature)) == (32, 7856), 'Unexpected canonical field widths')
            records.append(public + message + signature)
        require(len({r[:32] for r in records}) == len(records), 'Corpus contains a repeated public key')
        corpus = b''.join(records)
        counts = []
        for mode in (0, 1):
            counter = (ct.c_uint64 * 2)()
            require(panel(corpus, len(records), mode, counter) == len(records), 'Native valid-payment disagreement')
            counts.append(list(counter))
        require(counts[0][0] == counts[1][0] > 0 and counts[0][1] == 0, 'Chain-work accounting disagrees')

        # Move one bit in every signature component, rotating across all payments.
        # Exercise the message and both public-key halves separately as well.
        offsets = [64 + 16*i for i in range(491)] + [0, 16, 32, 63]
        with oqs.Signature(algorithm) as oracle:
            for i, offset in enumerate(offsets):
                changed = modified(records[i % len(records)], offset)
                require(not oracle.verify(changed[32:64], changed[64:], changed[:32]), f'liboqs control {i}')
                for mode in (0, 1):
                    require(panel(changed, 1, mode, None) == 0, f'Native control {i}, mode {mode}')

        # Six rounds in each order. Corpus generation, instrumentation, liboqs and I/O
        # are outside the timer. Each call verifies the entire panel on one thread.
        order = [0, 1] * 6
        random.Random(2400).shuffle(order)
        rounds = []
        for first in order:
            row = {'first': ('scalar', 'eight_lane')[first]}
            for mode in (first, 1-first):
                start = time.thread_time_ns()
                accepted = panel(corpus, len(records), mode, None)
                elapsed = time.thread_time_ns() - start
                require(accepted == len(records), 'Timed verification failed')
                row[('scalar', 'eight_lane')[mode]] = elapsed
            rounds.append(row)

    model = next((line.split(':', 1)[1].strip() for line in cpuinfo.splitlines() if line.startswith('model name')), 'unknown')
    receipt = {
        'status': 'PASS', 'algorithm': algorithm, 'payments': len(records), 'signature_B': 7856,
        'corpus_sha256': hashlib.sha256(corpus).hexdigest(), 'negative_controls': len(offsets),
        'native_source_sha256': hashlib.sha256(NATIVE.encode()).hexdigest(), 'pinned_cpu': cpu,
        'machine': platform.machine(), 'cpu_model': model, 'liboqs': oqs.oqs_version(),
        'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
        'compiler_flags': flags, 'useful_wots_chain_hashes': counts[1][0],
        'unused_simd_lane_hashes': counts[1][1], 'paired_panel_thread_ns': rounds,
        'median_ns_per_payment': {name: statistics.median(r[name] for r in rounds) / len(records)
                                  for name in ('scalar', 'eight_lane')},
        'median_paired_scalar_over_eight_lane': statistics.median(r['scalar'] / r['eight_lane'] for r in rounds),
        'eight_lane_faster_rounds': sum(r['eight_lane'] < r['scalar'] for r in rounds),
        'scope': 'Resident signatures over synthetic 32-byte payment digests. Both native paths check all seven layers and the enrolled root. The scalar control uses OpenSSL SHA-256. Times include chain ordering, packing and extraction. This measures one host and one verifier implementation.'
    }
    output = Path('benchmarks/slh128s_independent_wots_lanes.json')
    with tempfile.NamedTemporaryFile(mode='w', dir=output.parent, delete=False, suffix='.tmp') as staged:
        json.dump(receipt, staged, indent=2, allow_nan=False)
        staged.write('\n')
        staged_path = Path(staged.name)
    try:
        require(json.loads(staged_path.read_text()) == receipt, 'Dataset round-trip failed')
        os.replace(staged_path, output)
    finally:
        staged_path.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(output), **receipt}, allow_nan=False))


if __name__ == '__main__':
    main()
