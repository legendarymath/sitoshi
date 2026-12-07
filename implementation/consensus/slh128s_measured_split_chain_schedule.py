"""Compare two native WOTS+ schedules on layers extracted from real SLH-DSA signatures."""
import hashlib
import json
import os
import platform
import random
import statistics
import struct
import subprocess
import tempfile
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/slh128s_measured_split_chain_schedule.json'
ALG = 'SLH_DSA_PURE_SHA2_128S'
PAYMENTS = 16
N = 16


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def address(layer, tree, kind, keypair, x=0, y=0):
    return struct.pack('>BQBIII', layer, tree, kind, keypair, x, y)


def hash_function(seed):
    prefix = hashlib.sha256(seed + bytes(48))

    def thash(addr, value):
        h = prefix.copy()
        h.update(addr)
        h.update(value)
        return h.digest()[:N]

    return thash


def digits(message):
    values = [v for b in message for v in (b >> 4, b & 15)]
    checksum = sum(15 - v for v in values)
    return values + [checksum >> 8, (checksum >> 4) & 15, checksum & 15]


def ascend(thash, node, path, layer, tree, kind, keypair, index):
    for height, sibling in enumerate(path, 1):
        pair = sibling + node if index & 1 else node + sibling
        index >>= 1
        node = thash(address(layer, tree, kind, keypair, height, index), pair)
    return node


def endpoints(thash, layer, tree, leaf, message, openings):
    result = []
    for j, (start, value) in enumerate(zip(digits(message), openings, strict=True)):
        for step in range(start, 15):
            value = thash(address(layer, tree, 0, leaf, j, step), value)
        result.append(value)
    return b''.join(result)


def extract(pk, msg, sig):
    check(len(pk) == 32 and len(sig) == 7856, 'unexpected SLH parameters')
    seed, root = pk[:N], pk[N:]
    thash = hash_function(seed)
    framed = b'\x00\x00' + msg  # Pure SLH-DSA, empty context.
    r = sig[:N]
    digest = hashlib.sha256(r + pk + framed).digest()
    expanded = hashlib.sha256(r + seed + digest + bytes(4)).digest()[:30]
    md = int.from_bytes(expanded[:21], 'big')
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(expanded[28:], 'big') & 511
    parts = iter(sig[pos:pos + N] for pos in range(N, len(sig), N))
    roots = []
    for i in range(14):
        index = (i << 12) | ((md >> (12 * (13 - i))) & 4095)
        node = thash(address(0, tree, 3, leaf, 0, index), next(parts))
        roots.append(ascend(thash, node, [next(parts) for _ in range(12)],
                            0, tree, 3, leaf, index))
    message = thash(address(0, tree, 4, leaf), b''.join(roots))
    records = []
    for layer in range(7):
        openings = [next(parts) for _ in range(35)]
        ends = endpoints(thash, layer, tree, leaf, message, openings)
        records.append(seed + address(layer, tree, 0, leaf) + message + b''.join(openings) + ends)
        node = thash(address(layer, tree, 1, leaf), ends)
        message = ascend(thash, node, [next(parts) for _ in range(9)], layer, tree, 2, 0, leaf)
        leaf, tree = tree & 511, tree >> 9
    check(next(parts, None) is None and message == root, 'independent public root mismatch')
    return records


def zero_control():
    seed, msg = bytes(range(N)), bytes(N)
    openings = [hashlib.sha256(bytes([j])).digest()[:N] for j in range(35)]
    ends = endpoints(hash_function(seed), 0, 0, 0, msg, openings)
    return seed + address(0, 0, 0, 0) + msg + b''.join(openings) + ends


NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <time.h>
#include <immintrin.h>
#include <openssl/sha.h>
using Byte = uint8_t;
using Word = uint32_t;
using V = __m256i;
using Node = std::array<Byte,16>;
using Ends = std::array<Node,35>;
constexpr int idle = 35;
static void require(bool ok, const char* why) { if (!ok) throw std::runtime_error(why); }
struct Record {
    Node seed, msg;
    std::array<Byte,22> addr;
    Ends openings, expected;
    Word mid[8];
};
template<class T> static void read_field(std::istream& in, T& field) {
    in.read(reinterpret_cast<char*>(field.data()), sizeof(field));
    require(bool(in), "short fixture");
}
static Record read_record(std::istream& in) {
    Record r{};
    read_field(in,r.seed); read_field(in,r.addr); read_field(in,r.msg);
    read_field(in,r.openings); read_field(in,r.expected);
    Byte prefix[64]{};
    std::memcpy(prefix,r.seed.data(),16);
    SHA256_CTX ctx;
    require(SHA256_Init(&ctx) && SHA256_Update(&ctx,prefix,sizeof(prefix)), "SHA init");
    std::copy(ctx.h,ctx.h+8,r.mid);
    return r;
}
static constexpr Word K[64] = {
0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static inline V add(V a,V b) { return _mm256_add_epi32(a,b); }
template<int n> static inline V rot(V a) { return _mm256_srli_epi32(a,n) | _mm256_slli_epi32(a,32-n); }
static inline Word load_be(const Byte* p) { Word x; std::memcpy(&x,p,4); return __builtin_bswap32(x); }
static inline void store_be(Byte* p, Word x) { x=__builtin_bswap32(x); std::memcpy(p,&x,4); }
// Every lane hashes 64 bytes of preseed, 22 address bytes and a 16-byte chain node.
static void hash8(const Word mid[8], const Byte block[8][64], Node out[8]) {
    V w[64];
    for (int i=0;i<10;++i) {
        const int j=4*i;
        w[i]=_mm256_setr_epi32(load_be(block[0]+j),load_be(block[1]+j),load_be(block[2]+j),load_be(block[3]+j),
                               load_be(block[4]+j),load_be(block[5]+j),load_be(block[6]+j),load_be(block[7]+j));
    }
    for (int i=10;i<15;++i) w[i]=_mm256_setzero_si256();
    w[15]=_mm256_set1_epi32(816);
    for (int i=16;i<64;++i) {
        V x=w[i-15],y=w[i-2];
        V s0=rot<7>(x)^rot<18>(x)^_mm256_srli_epi32(x,3);
        V s1=rot<17>(y)^rot<19>(y)^_mm256_srli_epi32(y,10);
        w[i]=add(add(w[i-16],w[i-7]),add(s0,s1));
    }
    V state[8]; for (int i=0;i<8;++i) state[i]=_mm256_set1_epi32(mid[i]);
    V a=state[0],b=state[1],c=state[2],d=state[3],e=state[4],f=state[5],g=state[6],h=state[7];
    for (int i=0;i<64;++i) {
        V s1=rot<6>(e)^rot<11>(e)^rot<25>(e);
        V ch=g^(e&(f^g));
        V t1=add(add(add(h,s1),ch),add(w[i],_mm256_set1_epi32(K[i])));
        V s0=rot<2>(a)^rot<13>(a)^rot<22>(a);
        V t2=add(s0,(a&b)^(a&c)^(b&c));
        h=g; g=f; f=e; e=add(d,t1); d=c; c=b; b=a; a=add(t1,t2);
    }
    V digest[4]={add(a,state[0]),add(b,state[1]),add(c,state[2]),add(d,state[3])};
    for (int i=0;i<4;++i) {
        alignas(32) Word lane[8]; _mm256_store_si256(reinterpret_cast<V*>(lane),digest[i]);
        for (int l=0;l<8;++l) store_be(out[l].data()+4*i,lane[l]);
    }
}
using Digits = std::array<int,35>;
static Digits starts(const Node& msg) {
    Digits s{}; int checksum=0;
    for (int i=0;i<32;++i) { s[i]=(i%2 ? msg[i/2]&15 : msg[i/2]>>4); checksum+=15-s[i]; }
    s[32]=checksum>>8; s[33]=(checksum>>4)&15; s[34]=checksum&15; return s;
}
struct Plan { std::array<std::array<Byte,8>,75> lane; int rounds=0; };
static Plan schedule(const Digits& s, bool movable) {
    Plan p; for (auto& row:p.lane) row.fill(idle);
    if (movable) {
        int work=0,longest=0;
        for (int start:s) { work+=15-start; longest=std::max(longest,15-start); }
        p.rounds=std::max(longest,(work+7)/8);
        // Fill the schedule one lane at a time. A wrapped chain runs its early-time
        // segment first. Its length is at most p.rounds, so its segments never overlap.
        int cursor=0;
        for (int j=0;j<35;++j) for (int k=s[j];k<15;++k,++cursor)
            p.lane[cursor%p.rounds][cursor/p.rounds]=j;
    } else {
        std::array<int,35> order; for (int j=0;j<35;++j) order[j]=j;
        std::sort(order.begin(),order.end(),[&](int a,int b){return s[a]!=s[b] ? s[a]<s[b] : a<b;});
        for (int base=0;base<35;base+=8) {
            for (int l=0;l<8 && base+l<35;++l) {
                int j=order[base+l]; for (int t=0;t<15-s[j];++t) p.lane[p.rounds+t][l]=j;
            }
            p.rounds+=15-s[order[base]];
        }
    }
    return p;
}
static void validate(const Plan& p,const Digits& s) {
    Digits counts{};
    for (int t=0;t<p.rounds;++t) {
        uint64_t seen=0;
        for (int j:p.lane[t]) if (j!=idle) {
            require(j<35 && !(seen&(uint64_t(1)<<j)),"concurrent steps of one chain");
            seen|=uint64_t(1)<<j; ++counts[j];
        }
    }
    for (int j=0;j<35;++j) require(counts[j]==15-s[j],"chain length mismatch");
}
static void verify_layer(const Record& r,bool movable) {
    Digits step=starts(r.msg); Plan p=schedule(step,movable); Ends values=r.openings;
    Byte blocks[8][64]{}; Node hashed[8];
    for (auto& b:blocks) { std::memcpy(b,r.addr.data(),22); b[38]=0x80; }
    for (int t=0;t<p.rounds;++t) {
        for (int l=0;l<8;++l) {
            int j=p.lane[t][l]; if (j==idle) continue;
            blocks[l][17]=j; blocks[l][21]=step[j]++;
            std::memcpy(blocks[l]+22,values[j].data(),16);
        }
        hash8(r.mid,blocks,hashed);
        for (int l=0;l<8;++l) { int j=p.lane[t][l]; if (j!=idle) values[j]=hashed[l]; }
    }
    require(values==r.expected,"chain endpoint disagreement");
}
static int64_t cpu_ns() {
    timespec ts{}; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID,&ts)==0,"thread clock");
    return int64_t(ts.tv_sec)*1000000000+ts.tv_nsec;
}
int main(int argc,char** argv) {
    require(argc==3,"expected corpus and order"); std::ifstream in(argv[1],std::ios::binary);
    std::vector<Record> rows; while (in.peek()!=std::char_traits<char>::eof()) rows.push_back(read_record(in));
    require(rows.size()>1,"missing corpus"); Record control=rows.back(); rows.pop_back();
    auto zeros=starts(control.msg);
    require(schedule(zeros,false).rounds==75 && schedule(zeros,true).rounds==64,"zero-digest schedule");
    verify_layer(control,false); verify_layer(control,true);
    int fixed=0,moved=0,useful=0;
    for (const auto& r:rows) {
        auto s=starts(r.msg); auto a=schedule(s,false),b=schedule(s,true);
        validate(a,s); validate(b,s); require(b.rounds<=a.rounds && b.rounds<=64,"round bound");
        fixed+=a.rounds; moved+=b.rounds; for (int start:s) useful+=15-start;
        verify_layer(r,false); verify_layer(r,true);
    }
    std::cout<<"{\"layers\":"<<rows.size()<<",\"fixed_rounds\":"<<fixed<<",\"movable_rounds\":"<<moved
             <<",\"chain_hashes\":"<<useful<<",\"paired_panel_thread_ns\":[";
    const std::string order(argv[2]);
    for (size_t i=0;i<order.size();++i) {
        int64_t times[2]{}; bool first=order[i]=='1';
        for (int side=0;side<2;++side) {
            bool move=side ? !first : first; auto start=cpu_ns();
            for (const auto& r:rows) verify_layer(r,move);
            times[move]=cpu_ns()-start; require(times[move]>0,"empty timing");
        }
        if(i) std::cout<<',';
        std::cout<<"{\"movable_first\":"<<(first?"true":"false")<<",\"fixed\":"<<times[0]<<",\"movable\":"<<times[1]<<'}';
    }
    std::cout<<"]}\n";
}
'''


def main():
    cpu_flags = Path('/proc/cpuinfo').read_text().splitlines()
    flags = next((s.partition(':')[2].split() for s in cpu_flags if s.startswith('flags')), [])
    check(platform.machine() == 'x86_64' and 'avx2' in flags, 'requires native x86_64 AVX2')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check(os.sched_getaffinity(0) == {cpu}, 'CPU affinity mismatch')
    model = next((s.partition(':')[2].strip() for s in cpu_flags if s.startswith('model name')), 'unknown')
    records, keys = [], set()
    corpus = hashlib.sha256()
    order = list('01' * 6)
    random.Random(2411).shuffle(order)
    flags = ['-std=c++17', '-O3', '-mavx2', '-Wno-deprecated-declarations']
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        cpp, exe, fixture = (work / f for f in ('schedule.cpp', 'schedule', 'layers.bin'))
        cpp.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['g++', *flags, str(cpp), '-lcrypto', '-o', str(exe)], check=True)
        for i in range(PAYMENTS):
            msg = hashlib.sha256(b'Sitoshi/WOTS-schedule/payment/' + i.to_bytes(4, 'big')).digest()
            with oqs.Signature(ALG) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
                check(signer.verify(msg, sig, pk), 'liboqs rejected payment')
                check(not signer.verify(msg, sig[:-1] + bytes([sig[-1] ^ 1]), pk), 'corrupt signature passed')
            keys.add(pk)
            corpus.update(pk + msg + sig)
            records.extend(extract(pk, msg, sig))
        check(len(keys) == PAYMENTS and len(records) == PAYMENTS * 7, 'incomplete payment corpus')
        fixture.write_bytes(b''.join(records) + zero_control())
        result = json.loads(subprocess.check_output([str(exe), str(fixture), ''.join(order)], text=True))
    trials = result['paired_panel_thread_ns']
    check(len(trials) == 12 and result['layers'] == len(records), 'incomplete native receipt')
    check([int(t['movable_first']) for t in trials] == list(map(int, order)), 'trial order mismatch')
    for variant in ('fixed', 'movable'):
        result[variant + '_unused_lane_steps'] = 8 * result[variant + '_rounds'] - result['chain_hashes']
        result[variant + '_median_ns_per_layer'] = statistics.median(t[variant] for t in trials) / len(records)
    result.update(status='PASS', algorithm=ALG, payments=PAYMENTS, pinned_cpu=cpu, cpu_model=model,
                  liboqs=oqs.oqs_version(), compiler=subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                  compiler_flags=flags, corpus_sha256=corpus.hexdigest(), native_sha256=hashlib.sha256(NATIVE.encode()).hexdigest(),
                  harness_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  movable_faster_pairs=sum(t['movable'] < t['fixed'] for t in trials),
                  median_paired_fixed_over_movable=statistics.median(t['fixed'] / t['movable'] for t in trials),
                  zero_digest_control_rounds={'fixed': 75, 'movable': 64},
                  scope='Resident signed layers on one AVX2 host. Timing includes digit decoding, scheduling, packing, chain hashing and endpoint comparison. FORS, Merkle paths, public-seed midstate setup and transaction processing are outside the timer. Synthetic zero-digest control is excluded from timings.')
    payload = json.dumps(result, indent=2, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, suffix='.tmp', delete=False, encoding='utf-8') as out:
        out.write(payload)
        temp = Path(out.name)
    try:
        os.replace(temp, DATA)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATA.relative_to(ROOT)), **result}, allow_nan=False))


if __name__ == '__main__':
    main()
