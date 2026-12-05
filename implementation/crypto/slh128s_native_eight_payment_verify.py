"""Verify independent FIPS 205 SHA2-128s payments on eight AVX2 lanes.

Run without arguments to generate public fixtures. Use --save FILE to retain
those exact fixtures and --load FILE to replay them. Each record contains a
32-byte public key, a 32-byte message and a 7,856-byte pure-mode signature.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs

ALGORITHM = 'SLH_DSA_PURE_SHA2_128S'
RECORD = 32 + 32 + 7856
BATCH = 8
NATIVE = r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <openssl/sha.h>

using Byte = unsigned char;
using Word = uint32_t;
using Vec = Word __attribute__((vector_size(32)));
using Block = Byte[64];
using Node = Byte[16];
constexpr int record_size = 7920;
constexpr Word k[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};

static Word read32(const Byte* p) {
  return (Word(p[0])<<24) | (Word(p[1])<<16) | (Word(p[2])<<8) | p[3];
}
static void write32(Byte* p, Word x) {
  for (int i=3; i>=0; --i) { p[i]=Byte(x); x>>=8; }
}
static Vec rotate(Vec x, int n) { return (x>>n) | (x<<(32-n)); }

// All lanes have absorbed one complete PK.seed block. The caller supplies
// one padded suffix per lane and receives its 16-byte truncated digest.
static void hash8(const Vec iv[8], const Block blocks[8], Node result[8]) {
  Vec w[64];
  for (int i=0; i<16; ++i)
    for (int j=0; j<8; ++j) w[i][j]=read32(blocks[j]+4*i);
  for (int i=16; i<64; ++i) {
    Vec x=w[i-15], y=w[i-2];
    w[i]=w[i-16]+(rotate(x,7)^rotate(x,18)^(x>>3))+w[i-7]+(rotate(y,17)^rotate(y,19)^(y>>10));
  }
  Vec a=iv[0], b=iv[1], c=iv[2], d=iv[3], e=iv[4], f=iv[5], g=iv[6], h=iv[7];
  for (int i=0; i<64; ++i) {
    Vec t=h+(rotate(e,6)^rotate(e,11)^rotate(e,25))+((e&f)^((~e)&g))+k[i]+w[i];
    Vec u=(rotate(a,2)^rotate(a,13)^rotate(a,22))+((a&b)^(a&c)^(b&c));
    h=g; g=f; f=e; e=d+t; d=c; c=b; b=a; a=t+u;
  }
  Vec digest[4]={a+iv[0],b+iv[1],c+iv[2],d+iv[3]};
  for (int j=0; j<8; ++j)
    for (int i=0; i<4; ++i) write32(result[j]+4*i,digest[i][j]);
}

struct Payment {
  const Byte* pk;
  const Byte* sig;
  SHA256_CTX prefix;
  uint64_t tree;
  unsigned leaf;
  Byte md[21], digit[35], order[35];
  Node root, fors[14], ends[35];
};
static void address(Byte* out, const Payment& p, int layer, int type, Word key, Word u, Word v) {
  out[0]=Byte(layer);
  write32(out+1,Word(p.tree>>32)); write32(out+5,Word(p.tree)); out[9]=Byte(type);
  write32(out+10,key); write32(out+14,u); write32(out+18,v);
}
static void short_hash(Block& b, const Payment& p, int layer, int type, Word key,
                       Word u, Word v, const Byte* left, const Byte* right=nullptr) {
  std::memset(b,0,sizeof(b)); address(b,p,layer,type,key,u,v);
  std::memcpy(b+22,left,16);
  if (right) std::memcpy(b+38,right,16);
  int used=right ? 54 : 38;
  b[used]=0x80; write32(b+60,(64+used)*8);
}
static void compress_roots(Payment& p, int layer, int type, const void* roots, size_t size) {
  Byte adr[22], out[32]; address(adr,p,layer,type,p.leaf,0,0);
  SHA256_CTX ctx=p.prefix;
  SHA256_Update(&ctx,adr,sizeof(adr)); SHA256_Update(&ctx,roots,size); SHA256_Final(out,&ctx);
  std::memcpy(p.root,out,16);
}
static void initialize(Payment& p, const Byte* record) {
  p.pk=record; p.sig=record+64;
  Block seed={}; std::memcpy(seed,p.pk,16);
  SHA256_Init(&p.prefix); SHA256_Update(&p.prefix,seed,64);
  Byte first[82]={}, mgf[68]={}, out[32];
  // R || PK.seed || PK.root || pure-mode prefix 00 00 || message.
  std::memcpy(first,p.sig,16); std::memcpy(first+16,p.pk,32); std::memcpy(first+50,record+32,32);
  std::memcpy(mgf,p.sig,16); std::memcpy(mgf+16,p.pk,16);
  SHA256(first,sizeof(first),mgf+32); SHA256(mgf,sizeof(mgf),out);
  std::memcpy(p.md,out,21); p.tree=0;
  for (int i=21; i<28; ++i) p.tree=(p.tree<<8)|out[i];
  p.tree &= (uint64_t(1)<<54)-1;
  p.leaf=((unsigned(out[28])<<8)|out[29])&511;
}
static void digits(Payment& p, bool ranked) {
  unsigned sum=0;
  for (int i=0; i<32; ++i) {
    p.digit[i]=(p.root[i/2]>>(i%2 ? 0 : 4))&15; sum+=15-p.digit[i];
  }
  for (int i=0; i<3; ++i) p.digit[32+i]=(sum>>(8-4*i))&15;
  for (int i=0; i<35; ++i) p.order[i]=Byte(i);
  if (ranked) std::sort(p.order,p.order+35,[&](Byte a,Byte b) {
    return p.digit[a]!=p.digit[b] ? p.digit[a]<p.digit[b] : a<b;
  });
}
extern "C" int verify8(const Byte* records, size_t size, int ranked, unsigned* wots_calls) {
  if (size!=8*record_size || (ranked!=0 && ranked!=1)) return -1;
  Payment p[8]; Vec iv[8]; Block blocks[8]; Node nodes[8], next[8];
  for (int j=0; j<8; ++j) {
    initialize(p[j],records+j*record_size);
    for (int i=0; i<8; ++i) iv[i][j]=p[j].prefix.h[i];
  }
  for (unsigned t=0; t<14; ++t) {
    unsigned index[8];
    for (int j=0; j<8; ++j) {
      auto& s=p[j]; const Byte* bits=s.md+3*(t/2);
      unsigned local=t%2 ? ((bits[1]&15)<<8)|bits[2] : (unsigned(bits[0])<<4)|(bits[1]>>4);
      index[j]=4096*t+local;
      short_hash(blocks[j],s,0,3,s.leaf,0,index[j],s.sig+16+208*t);
    }
    hash8(iv,blocks,nodes);
    for (unsigned h=0; h<12; ++h) {
      for (int j=0; j<8; ++j) {
        auto& s=p[j]; const Byte* sibling=s.sig+16+208*t+16*(1+h);
        bool right=(index[j]>>h)&1;
        short_hash(blocks[j],s,0,3,s.leaf,h+1,index[j]>>(h+1),right?sibling:nodes[j],right?nodes[j]:sibling);
      }
      hash8(iv,blocks,nodes);
    }
    for (int j=0; j<8; ++j) std::memcpy(p[j].fors[t],nodes[j],16);
  }
  for (auto& s:p) compress_roots(s,0,4,s.fors,sizeof(s.fors));
  *wots_calls=0;
  for (unsigned layer=0; layer<7; ++layer) {
    unsigned offset=16+14*208+layer*704;
    for (auto& s:p) digits(s,ranked);
    for (int rank=0; rank<35; ++rank) {
      unsigned chain[8], start[8], longest=0;
      for (int j=0; j<8; ++j) {
        chain[j]=p[j].order[rank]; start[j]=p[j].digit[chain[j]];
        longest=std::max(longest,15-start[j]);
        std::memcpy(nodes[j],p[j].sig+offset+16*chain[j],16);
      }
      for (unsigned step=0; step<longest; ++step) {
        for (int j=0; j<8; ++j)
          short_hash(blocks[j],p[j],layer,0,p[j].leaf,chain[j],std::min(14u,start[j]+step),nodes[j]);
        hash8(iv,blocks,next); ++*wots_calls;
        for (int j=0; j<8; ++j)
          if (start[j]+step<15) std::memcpy(nodes[j],next[j],16);
      }
      for (int j=0; j<8; ++j) std::memcpy(p[j].ends[chain[j]],nodes[j],16);
    }
    for (int j=0; j<8; ++j) {
      compress_roots(p[j],layer,1,p[j].ends,sizeof(p[j].ends)); std::memcpy(nodes[j],p[j].root,16);
    }
    for (unsigned h=0; h<9; ++h) {
      for (int j=0; j<8; ++j) {
        auto& s=p[j]; const Byte* sibling=s.sig+offset+560+16*h;
        bool right=(s.leaf>>h)&1;
        short_hash(blocks[j],s,layer,2,0,h+1,s.leaf>>(h+1),right?sibling:nodes[j],right?nodes[j]:sibling);
      }
      hash8(iv,blocks,nodes);
    }
    for (int j=0; j<8; ++j) {
      std::memcpy(p[j].root,nodes[j],16); p[j].leaf=p[j].tree&511; p[j].tree>>=9;
    }
  }
  int mask=0;
  for (int j=0; j<8; ++j) if (!std::memcmp(p[j].pk+16,p[j].root,16)) mask|=1<<j;
  return mask;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def create_corpus():
    rows = []
    for i in range(16):
        message = hashlib.sha256(b'Sitoshi/native-eight/payments/v1/' + bytes([i])).digest()
        with oqs.Signature(ALGORITHM) as signer:
            pk = signer.generate_keypair()
            signature = signer.sign(message)
        require((len(pk), len(signature)) == (32, 7856), 'algorithm framing')
        rows.append(pk + message + signature)
    return b''.join(rows)


def split_records(blob):
    return [(blob[i:i+32], blob[i+32:i+64], blob[i+64:i+RECORD])
            for i in range(0, len(blob), RECORD)]


def stock_mask(verifier, rows):
    return sum(int(verifier.verify(message, sig, pk)) << j
               for j, (pk, message, sig) in enumerate(rows))


def benchmark(kernel, verifier, corpus):
    def native(blob, ranked):
        calls = ct.c_uint()
        mask = kernel(blob, len(blob), ranked, ct.byref(calls))
        return mask, calls.value

    batches = [corpus[i:i+BATCH*RECORD] for i in range(0, len(corpus), BATCH*RECORD)]
    rows = [split_records(blob) for blob in batches]
    require(len({pk for group in rows for pk, _, _ in group}) == 16, 'distinct keys')
    require(all(stock_mask(verifier, group) == 255 for group in rows), 'invalid corpus')
    require(native(batches[0][:-1], 0)[0] == -1, 'short frame')
    counts = {name: [] for name in ('wire_order', 'length_rank')}
    for mode, name in enumerate(counts):
        for blob in batches:
            mask, calls = native(blob, mode)
            require(mask == 255, f'{name}: valid roots, mask={mask}')
            counts[name].append(calls)
    # Each lane keeps its own message and seed even after the chains are ranked.
    # Exercise PK.seed, PK.root, message, R, FORS, WOTS+ and tree paths.
    offsets = (0, 16, 32, 64, 80, 64+16+14*208, 64+16+14*208+560, RECORD-1)
    controls = 0
    for blob in batches:
        for invalid in (0x01, 0x80, 0x55, 0xaa, 0xff):
            for rotation in range(8):
                changed = bytearray(blob)
                for j in range(8):
                    if invalid & (1 << j):
                        changed[j*RECORD + offsets[(j+rotation)%8]] ^= 1
                changed = bytes(changed)
                expected = 255 ^ invalid
                require(stock_mask(verifier, split_records(changed)) == expected, 'control oracle')
                require(all(native(changed, mode)[0] == expected for mode in (0, 1)), 'mixed roots')
                controls += 1
    def run(name):
        if name == 'liboqs':
            return [stock_mask(verifier, group) for group in rows]
        return [native(blob, int(name == 'length_rank'))[0] for blob in batches]

    names = ('wire_order', 'length_rank', 'liboqs')
    samples = {name: [] for name in names}
    for name in names:
        require(run(name) == [255, 255], 'warmup')
    for order in list(itertools.permutations(names)) * 2:
        for name in order:
            begin = time.thread_time_ns()
            masks = run(name)
            elapsed = time.thread_time_ns() - begin
            require(masks == [255, 255], 'timed masks')
            samples[name].append(elapsed)
    def paired(a, b):
        return statistics.median(x/y for x, y in zip(samples[a], samples[b]))
    return dict(raw_thread_ns_per_16=samples, mixed_batches_checked=controls,
                wots_vector_calls_per_batch=counts,
                median_us_per_payment={k: statistics.median(v)/16000 for k,v in samples.items()},
                paired_wire_over_rank=paired('wire_order', 'length_rank'),
                paired_liboqs_over_rank=paired('liboqs', 'length_rank'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--load', type=Path)
    parser.add_argument('--save', type=Path)
    args = parser.parse_args()
    cpuinfo = Path('/proc/cpuinfo').read_text()
    require(platform.machine() == 'x86_64' and 'avx2' in cpuinfo.split(), 'requires AVX2')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    corpus = args.load.read_bytes() if args.load else create_corpus()
    require(len(corpus) == 16*RECORD, 'expected exactly 16 fixed-length records')
    if args.save:
        with args.save.open('xb') as out:
            out.write(corpus)
    compiler = shutil.which('g++')
    require(compiler, 'g++ missing')
    flags = ['-std=c++11', '-O3', '-mavx2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature(ALGORITHM) as verifier:
        src, lib = Path(tmp)/'verify.cpp', Path(tmp)/'verify.so'
        src.write_text(NATIVE)
        subprocess.run([compiler, *flags, str(src), '-o', str(lib), '-lcrypto'], check=True)
        handle = ct.CDLL(str(lib))
        kernel = handle.verify8
        kernel.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.POINTER(ct.c_uint)]
        kernel.restype = ct.c_int
        result = benchmark(kernel, verifier, corpus)
    print(json.dumps(dict(status='PASS', algorithm=ALGORITHM, cpu=cpu,
        cpu_model=next((line.partition(':')[2].strip() for line in cpuinfo.splitlines() if line.startswith('model name')), 'unknown'),
        compiler=subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
        flags=flags, liboqs=oqs.oqs_version(), corpus_sha256=hashlib.sha256(corpus).hexdigest(),
        native_sha256=hashlib.sha256(NATIVE.encode()).hexdigest(), **result,
        scope='Two hot public batches on one pinned core. Both native modes include message hashing, chain scheduling, all tree checks and result masks. Stock uses one Python liboqs call per payment. The comparison between native schedules has identical call overhead. No block parsing or consensus work calibration.'), sort_keys=True))


if __name__ == '__main__':
    main()
