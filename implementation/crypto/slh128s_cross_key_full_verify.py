"""Compare per-key and pooled WOTS+ SIMD schedules inside full SHA2-128s verification.

Run on Linux x86-64 with AVX2, g++, OpenSSL headers and the council's liboqs.
The optional corpus contains only public keys, messages and standard signatures.
"""
import argparse
import ctypes
import hashlib
import json
import os
import platform
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

BATCH = 8
N = 16
CHAINS = 35
LAYERS = 7
SIG_BYTES = 7856
RECORD = 32 + 32 + SIG_BYTES

CPP = r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <numeric>
#include <openssl/sha.h>
using U = uint32_t;
using V = U __attribute__((vector_size(32)));
static const U K[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static U load32(const unsigned char *p) {
  return (U(p[0])<<24) | (U(p[1])<<16) | (U(p[2])<<8) | U(p[3]);
}
static void put32(unsigned char *p, U x) {
  for (int j=3;j>=0;--j) { p[j]=x&255; x>>=8; }
}
static inline V rr(V x, int n) { return (x>>n) | (x<<(32-n)); }
// Each job is compressed address (22), current node (16), starting step (1).
// The key index is the original job index divided by 35, even after sorting.
extern "C" int layer(const unsigned char *seeds, const unsigned char *jobs,
                     int pooled, unsigned char *output) {
  U mids[8][8];
  for (int key=0;key<8;++key) {
    unsigned char prefix[64]={}; std::memcpy(prefix,seeds+16*key,16);
    SHA256_CTX ctx; SHA256_Init(&ctx); SHA256_Update(&ctx,prefix,64);
    for (int j=0;j<8;++j) mids[key][j]=ctx.h[j];
  }
  const int count=280, group=pooled ? count : 35;
  int order[count]; std::iota(order,order+count,0);
  int compressions=0;
  for (int first=0;first<count;first+=group) {
    std::stable_sort(order+first,order+first+group,[&](int a,int b) {
      return jobs[39*a+38]<jobs[39*b+38];
    });
    for (int pos=first;pos<first+group;pos+=8) {
      const int used=std::min(8,first+group-pos);
      V initial[8]={}, address[5]={}, node[4]={}, starts={};
      int steps=0;
      for (int lane=0;lane<8;++lane) {
        const int id=order[pos+(lane<used ? lane : 0)];
        const unsigned char *job=jobs+39*id;
        const int start=lane<used ? job[38] : 15;
        if (start>15) return -1;
        starts[lane]=start; steps=std::max(steps,15-start);
        for (int j=0;j<8;++j) initial[j][lane]=mids[id/35][j];
        for (int j=0;j<5;++j) address[j][lane]=load32(job+4*j);
        for (int j=0;j<4;++j) node[j][lane]=load32(job+22+4*j);
      }
      compressions+=steps;
      for (int r=0;r<steps;++r) {
        V w[64]={};
        for (int j=0;j<5;++j) w[j]=address[j];
        V step=starts+U(r);
        w[5]=(step<<16)|(node[0]>>16);
        for (int j=0;j<3;++j) w[6+j]=(node[j]<<16)|(node[j+1]>>16);
        w[9]=(node[3]<<16)|U(0x8000); w[15]+=U((64+22+16)*8);
        for (int j=16;j<64;++j) {
          V x=w[j-15],y=w[j-2];
          w[j]=w[j-16]+(rr(x,7)^rr(x,18)^(x>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>10));
        }
        V a=initial[0],b=initial[1],c=initial[2],d=initial[3];
        V e=initial[4],f=initial[5],g=initial[6],h=initial[7];
        for (int j=0;j<64;++j) {
          V t=h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^((~e)&g))+K[j]+w[j];
          V u=(rr(a,2)^rr(a,13)^rr(a,22))+((a&b)^(a&c)^(b&c));
          h=g;g=f;f=e;e=d+t;d=c;c=b;b=a;a=t+u;
        }
        V next[4]={a+initial[0],b+initial[1],c+initial[2],d+initial[3]};
        V active=(V)(step<U(15));
        for (int j=0;j<4;++j) node[j]=(next[j]&active)|(node[j]&~active);
      }
      for (int lane=0;lane<used;++lane)
        for (int j=0;j<4;++j) put32(output+16*order[pos+lane]+4*j,node[j][lane]);
    }
  }
  return compressions;
}
'''


def address(layer, tree, kind, keypair, height=0, index=0):
    return (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) +
            keypair.to_bytes(4, 'big') + height.to_bytes(4, 'big') + index.to_bytes(4, 'big'))


def thash(prefix, addr, payload):
    h = prefix.copy()
    h.update(addr)
    h.update(payload)
    return h.digest()[:N]


def ascend(prefix, layer, tree, kind, keypair, node, index, auth):
    for offset in range(0, len(auth), N):
        sibling = auth[offset:offset + N]
        pair = sibling + node if index & 1 else node + sibling
        index >>= 1
        node = thash(prefix, address(layer, tree, kind, keypair, offset // N + 1, index), pair)
    return node


def fors(pk, msg, sig, prefix):
    r = sig[:N]
    inner = hashlib.sha256(r + pk + b'\x00\x00' + msg).digest()
    digest = hashlib.sha256(r + pk[:N] + inner + bytes(4)).digest()[:30]
    md = int.from_bytes(digest[:21], 'big')
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:], 'big') & 511
    roots = bytearray()
    cursor = N
    for i in range(14):
        index = (i << 12) | ((md >> (12 * (13 - i))) & 4095)
        node = thash(prefix, address(0, tree, 3, leaf, 0, index), sig[cursor:cursor + N])
        cursor += N
        roots.extend(ascend(prefix, 0, tree, 3, leaf, node, index, sig[cursor:cursor + 12*N]))
        cursor += 12*N
    return thash(prefix, address(0, tree, 4, leaf), roots), tree, leaf, cursor


def digits(root):
    result = [nibble for b in root for nibble in (b >> 4, b & 15)]
    checksum = sum(15 - v for v in result)
    return result + [checksum >> 8, (checksum >> 4) & 15, checksum & 15]


def full_verify(records, kernel, pooled, check_endpoints=False):
    if len(records) != BATCH or any((len(k), len(m), len(s)) != (32, 32, SIG_BYTES) for k, m, s in records):
        raise ValueError('expected eight complete public benchmark records')
    seeds = b''.join(pk[:N] for pk, _, _ in records)
    prefixes = [hashlib.sha256(pk[:N] + bytes(48)) for pk, _, _ in records]
    states = [fors(pk, msg, sig, prefix) for (pk, msg, sig), prefix in zip(records, prefixes)]
    calls = []
    for layer in range(LAYERS):
        jobs = bytearray()
        for (_, _, sig), (root, tree, leaf, cursor) in zip(records, states):
            for chain, start in enumerate(digits(root)):
                offset = cursor + N * chain
                jobs.extend(address(layer, tree, 0, leaf, chain, 0) + sig[offset:offset+N] + bytes([start]))
        ends = ctypes.create_string_buffer(BATCH*CHAINS*N)
        raw_jobs = bytes(jobs)
        count = kernel(seeds, raw_jobs, int(pooled), ends)
        if count < 0:
            raise RuntimeError('native chain input rejected')
        calls.append(count)
        nodes = ends.raw
        if check_endpoints:
            for job in range(BATCH*CHAINS):
                data = raw_jobs[39*job:39*(job+1)]
                node = data[22:38]
                for step in range(data[38], 15):
                    node = thash(prefixes[job//CHAINS], data[:21] + bytes([step]), node)
                if node != nodes[N*job:N*(job+1)]:
                    raise AssertionError(('chain endpoint', pooled, layer, job))
        for i, ((_, _, sig), prefix) in enumerate(zip(records, prefixes)):
            _, tree, leaf, cursor = states[i]
            wots = nodes[i*CHAINS*N:(i+1)*CHAINS*N]
            node = thash(prefix, address(layer, tree, 1, leaf), wots)
            cursor += CHAINS*N
            root = ascend(prefix, layer, tree, 2, 0, node, leaf, sig[cursor:cursor+9*N])
            states[i] = root, tree >> 9, tree & 511, cursor + 9*N
    if any(cursor != SIG_BYTES or tree != 0 for _, tree, _, cursor in states):
        raise AssertionError('unfinished hypertree')
    return [state[0] == record[0][N:] for state, record in zip(states, records)], calls


def public_corpus(path, name):
    if path is None or not path.exists():
        chunks = []
        for i in range(BATCH):
            msg = hashlib.sha256(b'Sitoshi/SLH-pool8/v1' + bytes([i])).digest()
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
            if len(pk) != 32 or len(sig) != SIG_BYTES:
                raise ValueError('unexpected liboqs framing')
            chunks.append(pk + msg + sig)
        raw = b''.join(chunks)
        if path is not None:
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
                temp = Path(f.name)
                f.write(raw)
            try:
                try:
                    os.link(temp, path)
                except FileExistsError:
                    pass
            finally:
                temp.unlink()
    if path is not None:
        raw = path.read_bytes()
    if len(raw) != BATCH*RECORD:
        raise ValueError('invalid public corpus length')
    records = [(raw[i:i+32], raw[i+32:i+64], raw[i+64:i+RECORD]) for i in range(0, len(raw), RECORD)]
    if len({r[0] for r in records}) != BATCH:
        raise ValueError('benchmark requires distinct public keys')
    return raw, records


def corrupt(records):
    result = list(records)
    for i, offset in ((0, 16), (3, 16 + 14*13*16), (7, SIG_BYTES - 1)):
        pk, msg, sig = result[i]
        changed = bytearray(sig)
        changed[offset] ^= 1
        result[i] = pk, msg, bytes(changed)
    pk, _, sig = result[5]
    result[5] = pk, records[4][1], sig
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, help='create or replay a public binary corpus')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if 'avx2' not in Path('/proc/cpuinfo').read_text().split():
        raise RuntimeError('AVX2 required')
    names = {''.join(c for c in name.lower() if c.isalnum()): name for name in oqs.get_enabled_sig_mechanisms()}
    name = names.get('slhdsapuresha2128s') or names.get('slhdsasha2128s')
    if not name:
        raise RuntimeError('pure SLH-DSA-SHA2-128s required')
    raw, records = public_corpus(args.corpus, name)
    compiler = shutil.which('g++')
    if not compiler:
        raise RuntimeError('g++ required')
    with tempfile.TemporaryDirectory() as d, oqs.Signature(name) as verifier:
        src, so = Path(d)/'layer.cpp', Path(d)/'layer.so'
        src.write_text(CPP)
        flags = ['-std=c++11', '-O3', '-mavx2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
        subprocess.run([compiler, *flags, str(src), '-o', str(so), '-lcrypto'], check=True)
        kernel = ctypes.CDLL(str(so)).layer
        kernel.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int, ctypes.POINTER(ctypes.c_char)]
        kernel.restype = ctypes.c_int
        def ordinary(rows):
            return [bool(verifier.verify(msg, sig, pk)) for pk, msg, sig in rows]
        valid = [True]*BATCH
        assert ordinary(records) == valid
        calls = {}
        for mode in (False, True):
            mask, counts = full_verify(records, kernel, mode, check_endpoints=True)
            assert mask == valid
            calls['pooled' if mode else 'per_key'] = counts
        assert all(a <= b for a,b in zip(calls['pooled'], calls['per_key']))
        mixed = corrupt(records)
        mixed_mask = [i not in (0, 3, 5, 7) for i in range(BATCH)]
        for rows, expected in ((mixed, mixed_mask), (mixed[::-1], mixed_mask[::-1])):
            assert ordinary(rows) == expected
            for mode in (False, True):
                assert full_verify(rows, kernel, mode)[0] == expected
        runs = {'per_key': [], 'pooled': [], 'liboqs': []}
        # All six execution orders occur twice. Controls and corpus I/O are outside timing.
        from itertools import permutations
        for order in list(permutations(runs))*2:
            for label in order:
                start = time.process_time_ns()
                mask = ordinary(records) if label == 'liboqs' else full_verify(records, kernel, label == 'pooled')[0]
                elapsed = time.process_time_ns() - start
                assert mask == valid
                runs[label].append(elapsed)
    print(json.dumps({'status': 'PASS', 'algorithm': name, 'batch': BATCH, 'cpu': cpu,
        'arch': platform.machine(), 'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
        'flags': flags, 'liboqs_version': oqs.oqs_version() if hasattr(oqs, 'oqs_version') else 'unreported',
        'public_corpus_sha256': hashlib.sha256(raw).hexdigest(), 'corpus_file': str(args.corpus) if args.corpus else None,
        'signature_bytes_each': SIG_BYTES, 'chain_endpoints_checked_per_schedule': BATCH*CHAINS*LAYERS,
        'mixed_accept_mask': mixed_mask, 'vector_compressions_by_layer': calls,
        'full_batch_cpu_ns': runs, 'median_full_batch_ms': {k: statistics.median(v)/1e6 for k,v in runs.items()},
        'median_paired_per_key_over_pooled': statistics.median(a/b for a,b in zip(runs['per_key'], runs['pooled'])),
        'scope': 'Each signature authenticates its own key and message. Custom full-verifier timings include Python FORS, tree hashing, marshaling, native sorting and SIMD chains. liboqs is timed through its Python API. One hot public batch on one AVX2 core. Bitcoin transaction parsing, IBD and physical signing are outside this measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
