"""Compare two public-data WOTS+ verification schedules on independent FIPS 205 keys.

Run with --save-fixture PATH to retain the public corpus and --replay PATH to
repeat an exact comparison. The fixture contains only keys, messages and signatures.
"""
import argparse
import ctypes as ct
import hashlib
import hmac
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs

N = 16
LAYERS = 22
CHAINS = 35
SIG_BYTES = 17088
RECORD = 32 + 32 + SIG_BYTES
COUNT = 64
MAGIC = b'SLW1'

KERNEL = r'''
#include <openssl/sha.h>
#include <stdint.h>
#include <string.h>

typedef uint32_t V __attribute__((vector_size(32)));
static const uint32_t K[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};
static inline V rot(V x, int n) { return (x >> n) | (x << (32-n)); }
static inline uint32_t load32(const uint8_t *p) {
    return ((uint32_t)p[0]<<24) | ((uint32_t)p[1]<<16) | ((uint32_t)p[2]<<8) | p[3];
}
static inline void store32(uint8_t *p, uint32_t x) {
    p[0]=x>>24; p[1]=x>>16; p[2]=x>>8; p[3]=x;
}
/* Each lane starts from its own SHA-256 state after the padded public seed.
   The final block contains a 22-byte compressed address and a 16-byte node. */
static void compress8(const V state[8], V words[64], V digest[4]) {
    for (int i=16; i<64; ++i) {
        V x=words[i-15], y=words[i-2];
        words[i]=words[i-16]+(rot(x,7)^rot(x,18)^(x>>3))+words[i-7]+(rot(y,17)^rot(y,19)^(y>>10));
    }
    V a=state[0], b=state[1], c=state[2], d=state[3];
    V e=state[4], f=state[5], g=state[6], h=state[7];
    for (int i=0; i<64; ++i) {
        V t=h+(rot(e,6)^rot(e,11)^rot(e,25))+(g^(e&(f^g)))+K[i]+words[i];
        V u=(rot(a,2)^rot(a,13)^rot(a,22))+((a&b)^(c&(a^b)));
        h=g; g=f; f=e; e=d+t; d=c; c=b; b=a; a=t+u;
    }
    digest[0]=state[0]+a; digest[1]=state[1]+b;
    digest[2]=state[2]+c; digest[3]=state[3]+d;
}
/* pre contains the first 14 address bytes per key. end contains 35 nodes per key.
   Zero-step chains are copied in both modes. Grouping uses only public digits. */
int endpoints(unsigned n, unsigned grouped, const uint8_t *seeds, const uint8_t *pre,
              const uint8_t *messages, const uint8_t *sig, uint8_t *end, uint64_t *counts) {
    if (!n || n>64 || grouped>1) return 0;
    SHA256_CTX states[64];
    uint8_t digit[64*35];
    unsigned order[64*35], bins[16]={0}, next[16]={0};
    memcpy(end,sig,n*35*16);
    for (unsigned r=0; r<n; ++r) {
        uint8_t padded[64]={0};
        memcpy(padded,seeds+16*r,16);
        if (!SHA256_Init(&states[r]) || !SHA256_Update(&states[r],padded,64)) return 0;
        unsigned sum=0;
        uint8_t *digits=digit+35*r;
        for (unsigned j=0; j<32; ++j) {
            digits[j]=(messages[16*r+j/2] >> ((j%2)?0:4)) & 15;
            sum+=15-digits[j];
        }
        digits[32]=sum>>8; digits[33]=(sum>>4)&15; digits[34]=sum&15;
    }
    uint64_t active_steps=0, vectors=0;
    for (unsigned i=0; i<n*35; ++i) { ++bins[digit[i]]; active_steps+=15-digit[i]; }
    for (int i=1; i<16; ++i) next[i]=next[i-1]+bins[i-1];
    unsigned used=0;
    for (unsigned i=0; i<n*35; ++i) {
        if (digit[i]==15) continue;
        if (grouped) order[next[digit[i]]++]=i; else order[used]=i;
        ++used;
    }
    for (unsigned base=0; base<used; base+=8) {
        V state[8], words[64]={0}, node[4], step;
        unsigned lanes=used-base<8 ? used-base : 8, rounds=0;
        for (unsigned l=0; l<8; ++l) {
            unsigned job=order[base+(l<lanes?l:0)], row=job/35;
            uint8_t head[16]={0};
            memcpy(head,pre+14*row,14);
            for (int w=0; w<4; ++w) words[w][l]=load32(head+4*w);
            words[4][l]=(job%35)<<16;
            words[15][l]=(64+22+16)*8;
            for (int w=0; w<8; ++w) state[w][l]=states[row].h[w];
            for (int w=0; w<4; ++w) node[w][l]=load32(sig+16*job+4*w);
            step[l]=digit[job];
            unsigned length=15-digit[job];
            if (length>rounds) rounds=length;
        }
        vectors+=rounds;
        for (unsigned t=0; t<rounds; ++t) {
            V active=(V)(step<15u), out[4];
            words[5]=(step<<16)|(node[0]>>16);
            for (int w=1; w<4; ++w) words[5+w]=(node[w-1]<<16)|(node[w]>>16);
            words[9]=(node[3]<<16)|0x8000u;
            compress8(state,words,out);
            for (int w=0; w<4; ++w) node[w]=(out[w]&active)|(node[w]&~active);
            step+=1u;
        }
        for (unsigned l=0; l<lanes; ++l) {
            unsigned job=order[base+l];
            for (int w=0; w<4; ++w) store32(end+16*job+4*w,node[w][l]);
        }
    }
    counts[0]=active_steps; counts[1]=vectors;
    return 1;
}
'''


def address(layer, tree, domain, keypair=0, height=0, index=0):
    return (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([domain])
            + keypair.to_bytes(4, 'big') + height.to_bytes(4, 'big') + index.to_bytes(4, 'big'))


def thash(state, addr, data):
    ctx = state.copy()
    ctx.update(addr)
    ctx.update(data)
    return ctx.digest()[:N]


def ascend(state, node, siblings, layer, tree, domain, keypair, index):
    for level, start in enumerate(range(0, len(siblings), N), 1):
        sibling = siblings[start:start + N]
        pair = sibling + node if index & 1 else node + sibling
        index >>= 1
        node = thash(state, address(layer, tree, domain, keypair, level, index), pair)
    return node


def fors(pk, msg, sig, state):
    randomizer = sig[:N]
    inner = hashlib.sha256(randomizer + pk + b'\x00\x00' + msg).digest()
    seed = randomizer + pk[:N] + inner
    expanded = b''.join(hashlib.sha256(seed + i.to_bytes(4, 'big')).digest() for i in (0, 1))[:34]
    indices = int.from_bytes(expanded[:25], 'big') >> 2
    tree = int.from_bytes(expanded[25:33], 'big') & ((1 << 63) - 1)
    leaf = expanded[33] & 7
    roots = bytearray()
    for j in range(33):
        index = 64*j + ((indices >> (6*(32-j))) & 63)
        pos = N + j*7*N
        node = thash(state, address(0, tree, 3, leaf, 0, index), sig[pos:pos + N])
        roots.extend(ascend(state, node, sig[pos + N:pos + 7*N], 0, tree, 3, leaf, index))
    return thash(state, address(0, tree, 4, leaf), roots), tree, leaf


def verify_panel(kernel, rows, grouped):
    if not 1 <= len(rows) <= COUNT or any((len(k), len(m), len(s)) != (32, 32, SIG_BYTES) for k, m, s in rows):
        raise ValueError('record length')
    states = [hashlib.sha256(pk[:N] + bytes(48)) for pk, _, _ in rows]
    heads = [fors(pk, msg, sig, st) for (pk, msg, sig), st in zip(rows, states)]
    nodes, trees, leaves = map(list, zip(*heads))
    seeds = b''.join(pk[:N] for pk, _, _ in rows)
    output = ct.create_string_buffer(len(rows)*CHAINS*N)
    counts = (ct.c_uint64 * 2)()
    steps = vectors = 0
    for layer in range(LAYERS):
        pos = N + 33*7*N + layer*(CHAINS + 3)*N
        split = pos + CHAINS*N
        addresses = b''.join(address(layer, tree, 0, leaf)[:14] for tree, leaf in zip(trees, leaves))
        wots = b''.join(sig[pos:split] for _, _, sig in rows)
        if kernel(len(rows), grouped, seeds, addresses, b''.join(nodes), wots, output, counts) != 1:
            raise RuntimeError('native WOTS failure')
        steps += counts[0]
        vectors += counts[1]
        endpoints = output.raw
        for i, (_, _, sig) in enumerate(rows):
            st, tree, leaf = states[i], trees[i], leaves[i]
            chains = endpoints[i*CHAINS*N:(i+1)*CHAINS*N]
            node = thash(st, address(layer, tree, 1, leaf), chains)
            nodes[i] = ascend(st, node, sig[split:split + 3*N], layer, tree, 2, 0, leaf)
            leaves[i], trees[i] = tree & 7, tree >> 3
    if any(not hmac.compare_digest(node, row[0][N:]) for node, row in zip(nodes, rows)):
        raise ValueError('public root mismatch')
    return steps, vectors


def open_kernel(folder):
    if 'avx2' not in Path('/proc/cpuinfo').read_text().split():
        raise RuntimeError('AVX2 required for this host comparison')
    src = Path(folder) / 'wots.c'
    lib = Path(folder) / 'wots.so'
    src.write_text(KERNEL)
    compiler = shutil.which('gcc') or 'cc'
    flags = ['-O3', '-std=gnu11', '-mavx2', '-shared', '-fPIC', '-Wno-deprecated-declarations']
    subprocess.run([compiler, *flags, str(src), '-o', str(lib), '-lcrypto'], check=True)
    fn = ct.CDLL(str(lib)).endpoints
    fn.argtypes = [ct.c_uint, ct.c_uint, *([ct.c_char_p] * 4), ct.c_void_p, ct.POINTER(ct.c_uint64)]
    fn.restype = ct.c_int
    print(json.dumps({'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0], 'flags': flags, 'kernel_sha256': hashlib.sha256(KERNEL.encode()).hexdigest()}))
    return fn


def scheme_name():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = name.upper().replace('-', '_')
        if normalized in ('SLH_DSA_PURE_SHA2_128F', 'SLH_DSA_SHA2_128F'):
            return name
    raise RuntimeError('pure FIPS 205 SHA2-128f unavailable')


def corpus(opts, scheme):
    if opts.replay:
        blob = opts.replay.read_bytes()
    else:
        parts = [MAGIC]
        for i in range(COUNT):
            msg = hashlib.sha256(b'Sitoshi SLH independent verifier v1' + i.to_bytes(4, 'big')).digest()
            with oqs.Signature(scheme) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
            if (len(pk), len(sig)) != (32, SIG_BYTES):
                raise ValueError('scheme dimensions')
            parts.extend((pk, msg, sig))
        blob = b''.join(parts)
    if blob[:4] != MAGIC or len(blob) != 4 + COUNT*RECORD:
        raise ValueError('fixture framing')
    rows = [(blob[p:p+32], blob[p+32:p+64], blob[p+64:p+RECORD]) for p in range(4, len(blob), RECORD)]
    if len({k for k, _, _ in rows}) != COUNT or len({m for _, m, _ in rows}) != COUNT:
        raise ValueError('duplicate key or payment')
    if opts.save_fixture:
        with opts.save_fixture.open('xb') as f:
            f.write(blob)
    return rows, hashlib.sha256(blob).hexdigest()


def stock(verifier, rows):
    for pk, msg, sig in rows:
        if not verifier.verify(msg, sig, pk):
            raise ValueError('stock rejection')


def negatives(kernel, verifier, rows):
    pk, msg, sig = rows[0]
    other_pk, other_msg, other_sig = rows[1]
    damaged = sig[:-1] + bytes([sig[-1] ^ 1])
    cases = [(other_pk, msg, sig), (pk, other_msg, sig), (pk, msg, other_sig), (pk, msg, damaged),
             (pk, msg, sig[:-1]), (pk, msg, sig + b'\x00')]
    for i, row in enumerate(cases):
        k, m, s = row
        if i < 4 and verifier.verify(m, s, k):
            raise RuntimeError('stock accepted mutation')
        for mode in (0, 1):
            try:
                verify_panel(kernel, [rows[2], row], mode)
            except ValueError as exc:
                expected = 'public root mismatch' if i < 4 else 'record length'
                if str(exc) != expected:
                    raise
            else:
                raise RuntimeError('schedule accepted mutation')
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--replay', type=Path)
    group.add_argument('--save-fixture', type=Path)
    opts = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    scheme = scheme_name()
    with tempfile.TemporaryDirectory(prefix='slh-wots-') as folder, oqs.Signature(scheme) as verifier:
        kernel = open_kernel(folder)
        rows, checksum = corpus(opts, scheme)
        stock(verifier, rows)
        print(json.dumps({'scheme': scheme, 'liboqs': oqs.oqs_version() if hasattr(oqs, 'oqs_version') else 'unreported', 'cpu': cpu, 'corpus_sha256': checksum, 'independent_keys': len(rows)}))
        bad = negatives(kernel, verifier, rows)
        for n in (1, 16, 64):
            panel = rows[:n]
            calls = {'stock': lambda: stock(verifier, panel), 'fifo': lambda: verify_panel(kernel, panel, 0),
                     'grouped': lambda: verify_panel(kernel, panel, 1)}
            work = {name: call() for name, call in calls.items()}
            steps, fifo = work['fifo']
            other_steps, grouped = work['grouped']
            if steps != other_steps or not 0 < grouped <= fifo or steps > 8*grouped:
                raise RuntimeError('hash work accounting')
            samples = {name: [] for name in calls}
            orders = [('stock','fifo','grouped'), ('fifo','grouped','stock'), ('grouped','stock','fifo'),
                      ('grouped','fifo','stock'), ('stock','grouped','fifo'), ('fifo','stock','grouped')]
            for order in orders:
                for name in order:
                    start = time.process_time_ns()
                    result = calls[name]()
                    elapsed = time.process_time_ns() - start
                    if result != work[name]:
                        raise RuntimeError('inconsistent work')
                    samples[name].append(elapsed)
            med = {k: statistics.median(v)/1e6 for k, v in samples.items()}
            print(json.dumps({'payments': n, 'signature_B': sum(len(s) for _, _, s in panel),
                              'active_WOTS_hash_steps': steps, 'eight_lane_compressions': {'fifo': fifo, 'grouped': grouped},
                              'lane_utilization': {'fifo': steps/(8*fifo), 'grouped': steps/(8*grouped)},
                              'all_verify_cpu_ns': samples, 'median_verify_ms': med,
                              'grouped_over_stock_cpu': med['grouped']/med['stock'],
                              'grouped_over_fifo_cpu': med['grouped']/med['fifo']}), flush=True)
    print(json.dumps({'status': 'verified', 'negative_cases_per_schedule': bad,
                      'scope': 'Independent synthetic keys, pure FIPS 205, warm single-core host. Complete verification includes Python orchestration, FORS and Merkle hashing. SIMD counters cover WOTS chain steps only. No Bitcoin block validation or hardware-signer measurement.'}))


if __name__ == '__main__':
    main()
