"""Certify eight-lane WOTS+ schedules and time the same real chain workloads.

Run from the repository on a Linux AVX2 Core pod with liboqs-python, Z3,
OpenSSL development headers and a C++17 compiler. --archive additionally
replays R8.3 and privately compiles the archival Typst update.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
R83 = ROOT / 'specs/drafts/sit_bip_0413_r8_3_atomic_set_reservation.py'
R83_SHA = '213254c56a884cc4b3934e3e601f5b3bbf48978a7181705d89166469113bee43'
V07_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
BEGIN = '// BEGIN release-slh-wots-lane-schedule\n'
END = '// END release-slh-wots-lane-schedule\n'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def addr(layer, tree, kind, keypair, a, b):
    return bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) + b''.join(x.to_bytes(4, 'big') for x in (keypair, a, b))


def thash(seed, address, data):
    return sha(seed + bytes(48) + address + data)[:16]


def parent_path(seed, layer, tree, kind, kp, index, value, siblings):
    for height, sibling in enumerate(siblings, 1):
        pair = sibling + value if index & 1 else value + sibling
        index >>= 1
        value = thash(seed, addr(layer, tree, kind, kp, height, index), pair)
    return value


def digits(message):
    first = [int(ch, 16) for ch in message.hex()]
    checksum = sum(15 - digit for digit in first)
    return first + [checksum >> 8, (checksum >> 4) & 15, checksum & 15]


def layers(pk, message, signature):
    check(len(pk) == 32 and len(signature) == 7856, 'unexpected SLH layout')
    seed = pk[:16]
    randomizer = signature[:16]
    inner = sha(randomizer + pk + b'\x00\x00' + message)
    digest = sha(randomizer + seed + inner + bytes(4))[:30]
    tree = int.from_bytes(digest[21:28], 'big') % (1 << 54)
    leaf = int.from_bytes(digest[28:], 'big') % 512
    forest = int.from_bytes(digest[:21], 'big')
    pos = 16

    def take():
        nonlocal pos
        out = signature[pos:pos + 16]
        pos += 16
        check(len(out) == 16, 'signature underflow')
        return out

    roots = []
    for i in range(14):
        local = (forest >> (12 * (13 - i))) & 4095
        index = 4096 * i + local
        value = thash(seed, addr(0, tree, 3, leaf, 0, index), take())
        roots.append(parent_path(seed, 0, tree, 3, leaf, index, value, [take() for _ in range(12)]))
    value = thash(seed, addr(0, tree, 4, leaf, 0, 0), b''.join(roots))
    records = []
    for layer in range(7):
        row = bytearray(seed)
        endpoints = []
        starts = digits(value)
        for i, start in enumerate(starts):
            node = take()
            address = addr(layer, tree, 0, leaf, i, 0)
            row.extend(address + bytes([start]) + node)
            for step in range(start, 15):
                node = thash(seed, address[:-1] + bytes([step]), node)
            row.extend(node)
            endpoints.append(node)
        records.append((bytes(row), starts))
        value = thash(seed, addr(layer, tree, 1, leaf, 0, 0), b''.join(endpoints))
        value = parent_path(seed, layer, tree, 2, 0, leaf, value, [take() for _ in range(9)])
        leaf, tree = tree & 511, tree >> 9
    check(pos == len(signature) and tree == 0 and value == pk[16:], 'independent verification failed at funded root')
    return records


def schedule(starts):
    lengths = [15 - x for x in starts]
    def cost(order):
        return sum(max(order[i:i + 8]) for i in range(0, len(order), 8))
    direct = cost(lengths)
    ordered = cost(sorted(lengths, reverse=True))
    # At depth d each live chain needs a distinct lane. Summing these
    # necessary bounds also permits repacking between steps for free.
    groups = z3.IntVector('groups', 15)
    solver = z3.Solver()
    for depth, g in enumerate(groups, 1):
        active = sum(n >= depth for n in lengths)
        solver.add(8 * g >= active)
    solver.push()
    solver.add(z3.Sum(groups) < ordered)
    check(solver.check() == z3.unsat, 'strictly cheaper schedule survived')
    solver.pop()
    solver.add(z3.Sum(groups) == ordered)
    check(solver.check() == z3.sat, 'minimum unreachable')
    return direct, ordered


CPP = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <openssl/sha.h>
using U=uint32_t;
using V=U __attribute__((vector_size(32)));
using Block=std::array<unsigned char,64>;
using Node=std::array<unsigned char,16>;
static const U K[64]={ K_VALUES };
static U load32(const unsigned char* p){return U(p[0])<<24|U(p[1])<<16|U(p[2])<<8|p[3];}
static void store32(unsigned char* p,U x){for(int i=3;i>=0;--i){p[i]=x&255;x>>=8;}}
static V splat(U x){return V{x,x,x,x,x,x,x,x};}
static V rot(V x,int n){return (x>>n)|(x<<(32-n));}
struct Chain {Block input{}; Node expected{}; int start=0;};
struct Layer {SHA256_CTX seeded; std::array<Chain,35> chains;};
static void readn(std::ifstream& in,void* p,size_t n){if(!in.read(static_cast<char*>(p),n))throw std::runtime_error("truncated fixture");}
static Layer read_layer(std::ifstream& in){
    Layer layer{}; Block seed{}; readn(in,seed.data(),16);
    SHA256_Init(&layer.seeded); SHA256_Transform(&layer.seeded,seed.data());
    for(auto& c:layer.chains){
        readn(in,c.input.data(),22); unsigned char start; readn(in,&start,1);
        if(start>15)throw std::runtime_error("chain digit");
        c.start=start;readn(in,c.input.data()+22,16);readn(in,c.expected.data(),16);
        c.input[38]=128;store32(c.input.data()+60,816);
    }return layer;
}
static void compress8(const SHA256_CTX& seeded,std::array<Block,8>& block,int count){
    V w[64];
    for(int t=0;t<16;++t){V v{};for(int j=0;j<8;++j)v[j]=load32(block[j].data()+4*t);w[t]=v;}
    for(int t=16;t<64;++t){V x=w[t-15],y=w[t-2];w[t]=w[t-16]+(rot(x,7)^rot(x,18)^(x>>3))+w[t-7]+(rot(y,17)^rot(y,19)^(y>>10));}
    V a=splat(seeded.h[0]),b=splat(seeded.h[1]),c=splat(seeded.h[2]),d=splat(seeded.h[3]);
    V e=splat(seeded.h[4]),f=splat(seeded.h[5]),g=splat(seeded.h[6]),h=splat(seeded.h[7]);
    for(int t=0;t<64;++t){
        V t1=h+(rot(e,6)^rot(e,11)^rot(e,25))+(g^(e&(f^g)))+splat(K[t])+w[t];
        V t2=(rot(a,2)^rot(a,13)^rot(a,22))+((a&b)|(c&(a|b)));
        h=g;g=f;f=e;e=d+t1;d=c;c=b;b=a;a=t1+t2;
    }
    V word[4]={a+splat(seeded.h[0]),b+splat(seeded.h[1]),c+splat(seeded.h[2]),d+splat(seeded.h[3])};
    for(int j=0;j<count;++j)for(int t=0;t<4;++t)store32(block[j].data()+22+4*t,word[t][j]);
}
static int run_layer(const Layer& l,int mode){
    int calls=0;std::array<int,35> order;std::iota(order.begin(),order.end(),0);
    if(mode==2)std::sort(order.begin(),order.end(),[&](int a,int b){return l.chains[a].start<l.chains[b].start;});
    if(mode==0){
        for(const auto& c:l.chains){Block b=c.input;for(int s=c.start;s<15;++s){
            b[21]=s;auto ctx=l.seeded;SHA256_Transform(&ctx,b.data());
            for(int j=0;j<4;++j)store32(b.data()+22+4*j,ctx.h[j]);++calls;
        }if(memcmp(b.data()+22,c.expected.data(),16))throw std::runtime_error("scalar endpoint");}
    }else for(int base=0;base<35;base+=8){
        int n=std::min(8,35-base),first=15;std::array<Block,8> blocks{};
        for(int j=0;j<n;++j){auto& c=l.chains[order[base+j]];blocks[j]=c.input;first=std::min(first,c.start);}
        for(int s=first;s<15;++s){
            // A lane joins at its own start digit. Install its original node
            // at that instant, after any dummy computations in earlier steps.
            for(int j=0;j<n;++j){auto& c=l.chains[order[base+j]];if(s==c.start)blocks[j]=c.input;blocks[j][21]=s;}
            compress8(l.seeded,blocks,n);++calls;
        }
        for(int j=0;j<n;++j){auto& c=l.chains[order[base+j]];const auto& b=c.start==15?c.input:blocks[j];
            if(memcmp(b.data()+22,c.expected.data(),16))throw std::runtime_error("vector endpoint");}
    }return calls;
}
int main(int argc,char** argv){
    if(argc!=2)return 2;std::ifstream in(argv[1],std::ios::binary);std::vector<Layer> panel;
    for(int i=0;i<28;++i)panel.push_back(read_layer(in));if(in.peek()!=EOF)return 3;
    for(int r=-1;r<12;++r)for(int k=0;k<3;++k){int mode=(k+r+3)%3;int calls=0;
        auto begin=std::chrono::steady_clock::now();for(auto& l:panel)calls+=run_layer(l,mode);
        auto ns=std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now()-begin).count();
        if(r>=0)std::printf("%d %d %lld\n",mode,calls,(long long)ns);
    }
}
'''


def sha_constants():
    # FIPS SHA-256 constants from the fractional cube roots of the first
    # 64 primes. Integer arithmetic avoids host floating-point differences.
    primes = []
    n = 2
    while len(primes) < 64:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    out = []
    for p in primes:
        target = p << 96
        lo, hi = 0, 1 << 36
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid ** 3 <= target:
                lo = mid
            else:
                hi = mid
        out.append(hex(lo & 0xffffffff) + 'u')
    check(out[0] == '0x428a2f98u' and out[-1] == '0xc67178f2u', 'SHA constant generation')
    return ','.join(out)


def measure():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check('avx2' in Path('/proc/cpuinfo').read_text().split(), 'AVX2 required for this panel')
    enabled = oqs.get_enabled_sig_mechanisms()
    name = next(x for x in enabled if re.sub('[^A-Z0-9]', '', x.upper()) in ('SLHDSAPURESHA2128S', 'SLHDSASHA2128S'))
    records, keys = [], set()
    for i in range(4):
        msg = sha(b'Sitoshi/wots-lane-schedule/' + bytes([i]))
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            check(signer.verify(msg, sig, pk) and not signer.verify(msg + b'x', sig, pk), 'native message binding')
        keys.add(pk)
        records.extend(layers(pk, msg, sig))
    check(len(keys) == 4 and len(records) == 28, 'fixture cardinality')
    bounds = [schedule(starts) for _, starts in records]
    # Deliberately uneven chain lengths exercise empty lanes and a strict gap.
    stress = [0, 15] * 17 + [0]
    check(schedule(stress) == (75, 45), 'schedule positive control')
    fixture = b''.join(row for row, _ in records)
    raw_calls = sum(15 - v for _, starts in records for v in starts)
    counts = [raw_calls] + [sum(row[i] for row in bounds) for i in (0, 1)]
    times = [[], [], []]
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        src, exe, data = p / 'sha8.cpp', p / 'sha8', p / 'panel.bin'
        src.write_text(CPP.replace('K_VALUES', sha_constants()))
        data.write_bytes(fixture)
        subprocess.run(['g++', '-O3', '-std=c++17', '-mavx2', '-Wno-deprecated-declarations', str(src), '-lcrypto', '-o', str(exe)], check=True)
        cp = subprocess.run([str(exe), str(data)], check=True, text=True, capture_output=True)
        for line in cp.stdout.splitlines():
            mode, calls, ns = map(int, line.split())
            check(0 <= mode < 3 and calls == counts[mode] and ns > 0, 'native work count')
            times[mode].append(ns)
        # Corrupt a reference endpoint. The first evaluated backend must fail.
        bad = bytearray(fixture)
        bad[16 + 22 + 1 + 16] ^= 1
        data.write_bytes(bad)
        control = subprocess.run([str(exe), str(data)], cwd=td, capture_output=True)
        check(control.returncode != 0 and b'endpoint' in control.stderr, 'corrupt endpoint accepted or unrelated failure')
    check(all(len(x) == 12 for x in times), 'timing repeats')
    labels = ['scalar_OpenSSL', 'original_AVX2', 'sorted_AVX2']
    return {'algorithm': name, 'keys': 4, 'layers': 28, 'cpu': cpu, 'fixture_sha256': sha(fixture).hex(), 'scalar_hashes': counts[0], 'original_vector_steps': counts[1], 'minimum_vector_steps': counts[2], 'strict_lower_bounds_unsat': len(bounds), 'minimum_feasible_sat': len(bounds), 'timing_unit': 'ms per 28 WOTS+ layers including grouping and endpoint comparison', 'median_ms': {s: statistics.median(ns) / 1e6 for s, ns in zip(labels, times)}, 'samples_ns': dict(zip(labels, times)), 'z3_version': z3.get_version_string()}


def archive(result):
    import sys
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    check(sha(public.read_bytes()).hex() == V07_SHA, 'public v0.7 digest mismatch')
    check(sha(R83.read_bytes()).hex() == R83_SHA, 'R8.3 replay source changed')
    replay = subprocess.run([sys.executable, str(R83)], cwd=ROOT, check=True, text=True, capture_output=True)
    check('60766 states explored' in replay.stdout and '3/3 ablations sat' in replay.stdout and '0 double-signs, 0 deadlocks' in replay.stdout, 'R8.3 replay differed')
    typ = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = typ.read_bytes()
    prior = before.decode('utf-8')
    check(prior.count(BEGIN) == prior.count(END) <= 1, 'archive markers')
    m = result['median_ms']
    section = BEGIN + '= SLH-DSA verification on eight SHA-256 lanes\n\n'
    section += f"Four independently keyed SLH-DSA-SHA2-128s signatures supplied 28 WOTS+ layers. Independent SHA-256 reconstruction reached all four funded roots. The chains required {result['scalar_hashes']:,} scalar hashes. In groups of eight, signature order consumed {result['original_vector_steps']:,} vector steps. Sorting each layer by remaining chain length consumed {result['minimum_vector_steps']:,}. Z3 certified the latter minimum for each layer. At each chain depth a vector step can serve up to eight live chains, and the sorted groups attain the sum of those depth bounds.\n\n"
    section += f"Median elapsed time for all 28 layers on one pinned core was {m['scalar_OpenSSL']:.3f} ms with scalar OpenSSL, {m['original_AVX2']:.3f} ms with original-order AVX2, and {m['sorted_AVX2']:.3f} ms with sorted AVX2. Each median covers 12 samples and includes grouping and endpoint checks. These timings cover WOTS+ chain traversal only. Aggregate proof size, whole-block CPU and consumer-hardware replication remain open. The ordinary signature is 7,856 bytes.\n\n"
    section += 'The Turn 1365 CPU audit retained the 3,256 WU ML-DSA row and both 1,446 WU Falcon rows across four tested profiles. Physical consumer-CPU replication remains open. A separate replay of SIT-BIP-0413 R8.3 reproduced 60,766 model states, zero double-signs, zero deadlocks and three satisfiable ablation controls.\n' + END
    if BEGIN in prior:
        prefix, rest = prior.split(BEGIN)
        _, suffix = rest.split(END)
        new = prefix + section + suffix
    else:
        new = prior.rstrip('\n') + '\n\n' + section
    with tempfile.NamedTemporaryFile(dir=typ.parent, suffix='.typ', delete=False) as temp:
        candidate = Path(temp.name)
    try:
        candidate.write_bytes(new.encode('utf-8'))
        with tempfile.TemporaryDirectory() as td:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(td) / 'private.pdf')], cwd=ROOT, check=True)
        check(typ.read_bytes() == before, 'archive changed during private compile')
        shutil.copymode(typ, candidate)
        os.replace(candidate, typ)
    finally:
        candidate.unlink(missing_ok=True)
    return {'draft': 'updated after private compile', 'R83_replay_states': 60766, 'public_v07_sha256': V07_SHA}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    result = measure()
    if args.archive:
        result['archive'] = archive(result)
    print(json.dumps({'status': 'PASS', **result}, sort_keys=True))
