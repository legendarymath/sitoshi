"""Measure FORS subtree reconstruction across independent SLH-DSA payments on one core."""
import argparse
import ctypes
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

import oqs


ALGORITHM = 'SLH_DSA_PURE_SHA2_128S'
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/slh128s_four_payment_fors_lanes.json'
MODES = ('openssl_scalar', 'avx2_one_payment', 'avx2_four_payments')
PAYMENTS = 16


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def addr(layer, tree, kind, keypair=0, height=0, index=0):
    return (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) +
            keypair.to_bytes(4, 'big') + height.to_bytes(4, 'big') + index.to_bytes(4, 'big'))


def reference(pk, msg, sig):
    check(len(pk) == 32 and len(sig) == 7856, 'unexpected public key or signature length')
    seed = pk[:16]
    seeded = hashlib.sha256(seed + bytes(48))

    def thash(address, data):
        ctx = seeded.copy()
        ctx.update(address + data)
        return ctx.digest()[:16]

    # FIPS 205 pure signing with an empty context. One MGF1 block covers H_msg.
    r = sig[:16]
    digest = sha(r + seed + sha(r + pk + bytes(2) + msg) + bytes(4))[:30]
    md = int.from_bytes(digest[:21], 'big')
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:], 'big') & 511
    prefix = addr(0, tree, 3, leaf)[:14]
    pos = 16
    roots = []
    indices = []
    for t in range(14):
        local = (md >> (12 * (13 - t))) & 4095
        indices.append(local.to_bytes(2, 'big'))
        index = (t << 12) | local
        node = thash(addr(0, tree, 3, leaf, 0, index), sig[pos:pos+16])
        pos += 16
        for height in range(1, 13):
            sibling = sig[pos:pos+16]
            pos += 16
            children = sibling + node if index & 1 else node + sibling
            index >>= 1
            node = thash(addr(0, tree, 3, leaf, height, index), children)
        roots.append(node)
    paths = sig[16:pos]
    root = thash(addr(0, tree, 4, leaf), b''.join(roots))
    # Authenticate the recovered FORS public key through all seven XMSS layers.
    for layer in range(7):
        digits = [int(ch, 16) for ch in root.hex()]
        checksum = sum(15 - digit for digit in digits)
        digits.extend([(checksum >> 8) & 15, (checksum >> 4) & 15, checksum & 15])
        tips = []
        for chain, start in enumerate(digits):
            node = sig[pos:pos+16]
            pos += 16
            for step in range(start, 15):
                node = thash(addr(layer, tree, 0, leaf, chain, step), node)
            tips.append(node)
        root = thash(addr(layer, tree, 1, leaf), b''.join(tips))
        index = leaf
        for height in range(1, 10):
            sibling = sig[pos:pos+16]
            pos += 16
            children = sibling + root if index & 1 else root + sibling
            index >>= 1
            root = thash(addr(layer, tree, 2, 0, height, index), children)
        leaf, tree = tree & 511, tree >> 9
    check(pos == len(sig) and root == pk[16:], 'independent hypertree root mismatch')
    return seed, prefix, b''.join(indices), paths, b''.join(roots)


NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <immintrin.h>
#include <openssl/sha.h>

using B = unsigned char;
using U = uint32_t;
using V = __m256i;
static constexpr U K[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static inline U read32(const B* p) {
    return (U(p[0])<<24) | (U(p[1])<<16) | (U(p[2])<<8) | U(p[3]);
}
static inline void put32(B* p, U x) {
    p[0]=B(x>>24); p[1]=B(x>>16); p[2]=B(x>>8); p[3]=B(x);
}
template<int n> static inline V rotr(V x) {
    return _mm256_or_si256(_mm256_srli_epi32(x,n),_mm256_slli_epi32(x,32-n));
}
static inline V add(V a,V b) { return _mm256_add_epi32(a,b); }
static inline V load8(const U* v) { return _mm256_loadu_si256(reinterpret_cast<const V*>(v)); }

static void compress8(const SHA256_CTX* const states[8], const B blocks[8][64], B out[8][16]) {
    V initial[8], w[64]; U column[8];
    for(int j=0;j<8;++j) {
        for(int l=0;l<8;++l) column[l]=states[l]->h[j];
        initial[j]=load8(column);
    }
    for(int j=0;j<16;++j) {
        for(int l=0;l<8;++l) column[l]=read32(blocks[l]+4*j);
        w[j]=load8(column);
    }
    for(int j=16;j<64;++j) {
        V x=w[j-15], y=w[j-2];
        V s0=rotr<7>(x)^rotr<18>(x)^_mm256_srli_epi32(x,3);
        V s1=rotr<17>(y)^rotr<19>(y)^_mm256_srli_epi32(y,10);
        w[j]=add(add(w[j-16],s0),add(w[j-7],s1));
    }
    V a=initial[0], b=initial[1], c=initial[2], d=initial[3];
    V e=initial[4], f=initial[5], g=initial[6], h=initial[7];
    for(int j=0;j<64;++j) {
        V sig1=rotr<6>(e)^rotr<11>(e)^rotr<25>(e);
        V choice=g^(e&(f^g));
        V t1=add(add(h,sig1),add(choice,add(_mm256_set1_epi32(K[j]),w[j])));
        V sig0=rotr<2>(a)^rotr<13>(a)^rotr<22>(a);
        V maj=(a&b)^(c&(a^b));
        h=g; g=f; f=e; e=add(d,t1); d=c; c=b; b=a; a=add(t1,add(sig0,maj));
    }
    V last[4]={a,b,c,d};
    for(int j=0;j<4;++j) {
        _mm256_storeu_si256(reinterpret_cast<V*>(column),add(initial[j],last[j]));
        for(int l=0;l<8;++l) put32(out[l]+4*j,column[l]);
    }
}

struct Job { const SHA256_CTX* state; const B* prefix; const B* path; U index; };
static void group(const Job* jobs,int live,bool vectorized,B* output) {
    B nodes[8][16]={}, blocks[8][64]={};
    const SHA256_CTX* states[8];
    // A partial vector repeats its final public tree in the spare lanes.
    int width=vectorized?8:1;
    for(int l=0;l<width;++l) {
        const Job& j=jobs[std::min(l,live-1)];
        states[l]=j.state;
        std::memcpy(blocks[l],j.prefix,14);
    }
    for(int height=0;height<=12;++height) {
        for(int l=0;l<width;++l) {
            const Job& j=jobs[std::min(l,live-1)];
            B* block=blocks[l];
            put32(block+14,height); put32(block+18,j.index>>height);
            int len=height?54:38;
            if(!height) std::memcpy(block+22,j.path,16);
            else {
                bool right=(j.index>>(height-1))&1;
                const B* sibling=j.path+height*16;
                std::memcpy(block+22,right?sibling:nodes[l],16);
                std::memcpy(block+38,right?nodes[l]:sibling,16);
            }
            block[len]=0x80;
            put32(block+60,(64+len)*8);
        }
        if(vectorized) compress8(states,blocks,nodes);
        else {
            SHA256_CTX state=*states[0]; SHA256_Transform(&state,blocks[0]);
            for(int j=0;j<4;++j) put32(nodes[0]+4*j,state.h[j]);
        }
    }
    std::memcpy(output,nodes,size_t(live)*16);
}

extern "C" int panel(int mode,const B* seeds,const B* prefixes,const B* indices,const B* paths,B* out) {
    constexpr int payments=16, trees=14, total=payments*trees;
    std::array<SHA256_CTX,payments> states;
    std::array<Job,total> jobs;
    if(mode<0 || mode>2) return 1;
    for(int p=0;p<payments;++p) {
        B padded[64]={}; std::memcpy(padded,seeds+p*16,16);
        SHA256_Init(&states[p]); SHA256_Transform(&states[p],padded);
        for(int t=0;t<trees;++t) {
            int i=p*trees+t;
            U local=(U(indices[2*i])<<8)|indices[2*i+1];
            if(local>=4096) return 2;
            jobs[i]={&states[p],prefixes+14*p,paths+208*i,(U(t)<<12)|local};
        }
    }
    int span=(mode==2)?4*trees:trees, width=(mode==0)?1:8;
    for(int base=0;base<total;base+=span) {
        for(int off=0;off<span;off+=width) {
            int i=base+off;
            group(jobs.data()+i,std::min(width,span-off),mode!=0,out+16*i);
        }
    }
    return 0;
}
'''


def fresh_vectors():
    vectors = []
    for i in range(PAYMENTS):
        msg = sha(b'Sitoshi/FORS/independent-payment/v1' + i.to_bytes(4, 'big') + os.urandom(32))
        with oqs.Signature(ALGORITHM) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        vectors.append(dict(pk=pk.hex(), msg=msg.hex(), sig=sig.hex()))
    return vectors


def run(replay):
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    cpuinfo = Path('/proc/cpuinfo').read_text().split('\n\n')
    fields = next(dict(line.split(':', 1) for line in record.splitlines() if ':' in line)
                  for record in cpuinfo if record.splitlines() and int(record.splitlines()[0].split(':')[1]) == cpu)
    fields = {k.strip(): v.strip() for k, v in fields.items()}
    check('avx2' in fields.get('flags', '').split(), 'AVX2 required for this comparison')
    vectors = json.loads(replay.read_text())['vectors'] if replay else fresh_vectors()
    check(len(vectors) == PAYMENTS and len({v['pk'] for v in vectors}) == PAYMENTS, 'expected distinct keys')
    check(len({v['msg'] for v in vectors}) == PAYMENTS, 'expected distinct digests')
    fixtures = []
    with oqs.Signature(ALGORITHM) as verifier:
        for i, vector in enumerate(vectors):
            pk, msg, sig = (bytes.fromhex(vector[k]) for k in ('pk', 'msg', 'sig'))
            check(len(msg) == 32 and verifier.verify(msg, sig, pk), 'liboqs positive control')
            changed = bytearray(sig)
            changed[16 + (i % 14) * 208 + 16] ^= 1
            check(not verifier.verify(msg, bytes(changed), pk), 'liboqs accepted changed sibling')
            try:
                reference(pk, msg, bytes(changed))
            except ValueError as err:
                if str(err) != 'independent hypertree root mismatch':
                    raise
            else:
                raise ValueError('reference accepted changed sibling')
            fixtures.append(reference(pk, msg, sig))
    seeds, prefixes, indices, paths, expected = [b''.join(col) for col in zip(*fixtures)]
    args = (seeds, prefixes, indices, paths)
    flags = ['-std=c++17', '-O3', '-mavx2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    with tempfile.TemporaryDirectory() as temp:
        src, lib = Path(temp)/'fors.cpp', Path(temp)/'fors.so'
        src.write_text(NATIVE)
        subprocess.run(['g++', *flags, str(src), '-lcrypto', '-o', str(lib)], check=True)
        panel = ctypes.CDLL(str(lib)).panel
        panel.argtypes = [ctypes.c_int, *([ctypes.c_char_p] * 4), ctypes.POINTER(ctypes.c_ubyte)]
        panel.restype = ctypes.c_int
        output = (ctypes.c_ubyte * len(expected))()

        def trial(mode):
            start = time.thread_time_ns()
            rc = panel(mode, *args, output)
            elapsed = time.thread_time_ns() - start
            check(rc == 0 and bytes(output) == expected, 'native root mismatch in ' + MODES[mode])
            return elapsed

        for mode in range(3):
            trial(mode)
            bad = bytearray(paths)
            bad[16] ^= 1
            check(panel(mode, seeds, prefixes, indices, bytes(bad), output) == 0, 'native mutation failed to run')
            changed = bytes(output)
            check(changed[:16] != expected[:16] and changed[16:] == expected[16:], 'mutation crossed tree boundary')
        orders = list(itertools.permutations(range(3))) * 2
        random.Random(2421).shuffle(orders)
        rounds = []
        for order in orders:
            times = {MODES[m]: trial(m) for m in order}
            rounds.append({'order': [MODES[m] for m in order], 'panel_thread_ns': times})
    local, pooled = MODES[1:]
    paired = [r['panel_thread_ns'][local] / r['panel_thread_ns'][pooled] for r in rounds]
    result = {'status': 'PASS', 'algorithm': ALGORITHM, 'payments': PAYMENTS,
              'tree_roots_checked_per_panel': len(expected)//16, 'pinned_cpu': cpu,
              'cpu_model': fields['model name'], 'architecture': platform.machine(),
              'liboqs': oqs.oqs_version(), 'openssl': subprocess.check_output(['openssl', 'version'], text=True).strip(),
              'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
              'flags': flags, 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
              'reference_roots_sha256': sha(expected).hex(), 'vectors': vectors, 'rounds': rounds,
              'median_ns_per_payment': {m: statistics.median(r['panel_thread_ns'][m] for r in rounds)/PAYMENTS for m in MODES},
              'median_paired_local_over_four': statistics.median(paired), 'four_faster_pairs': sum(x > 1 for x in paired),
              'scope': 'Resident payment digests and signatures on one host. Timer includes the native call, seed midstates, job setup, packing and all FORS subtree hashes. Message hashing, FORS root compression, hypertree verification, transaction validation and queue wait are outside the timer. Public vectors support replay with --replay DATASET.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False) as out:
        tmp = Path(out.name)
        try:
            json.dump(result, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    os.replace(tmp, DATASET)
    print(json.dumps({k: result[k] for k in ('status', 'payments', 'tree_roots_checked_per_panel', 'median_ns_per_payment', 'median_paired_local_over_four', 'four_faster_pairs')}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path, help='reuse public payment vectors from a previous dataset')
    run(parser.parse_args().replay)
