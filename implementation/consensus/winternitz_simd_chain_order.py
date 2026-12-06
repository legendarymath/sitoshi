"""Single-core fixed-sum Winternitz verification on identical signed fixtures.

Run from the repository root on x86-64 Linux with AVX2, g++ and OpenSSL headers.
The public tree and payment digests are external verifier inputs. Wire format:
FSX1, big-endian u16 count, 24 openings per input, then right sibling nodes
from low to high. This fixture authorizes a consecutive prefix of a 128-leaf
tree. All three implementations use the same synthetic chain domain and keys.
"""
import ctypes as ct
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import platform
import statistics
import struct
import subprocess
import tempfile
import time


WIDTH = 24
TOTAL = 21963
TREE = 128
DOMAIN = 0x574f5453
MODES = ('scalar', 'avx2_input_order', 'avx2_length_order')
OUT = Path('benchmarks/winternitz_simd_chain_order.json')
NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <numeric>
#include <vector>
#include <openssl/crypto.h>
#include <openssl/sha.h>

using U = uint32_t;
using V = U __attribute__((vector_size(32)));
static constexpr U domain = 0x574f5453;
static constexpr U iv[] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
static constexpr U k[] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};

static U read_be(const unsigned char* p) {
    return (U(p[0])<<24) | (U(p[1])<<16) | (U(p[2])<<8) | U(p[3]);
}
static void put_be(unsigned char* p, U x) {
    p[0]=x>>24; p[1]=x>>16; p[2]=x>>8; p[3]=x;
}
static V all(U x) { return V{} + x; }
static V rot(V x, int n) { return (x>>n) | (x<<(32-n)); }

// Each message is exactly 48 bytes, hence one padded SHA-256 block.
static void scalar(U id, U lo, U hi, const unsigned char* in, unsigned char* out) {
    unsigned char block[64]{};
    std::memcpy(block,in,32);
    put_be(block+32,domain); put_be(block+36,id/24); put_be(block+40,id%24);
    block[48]=0x80; put_be(block+60,384);
    SHA256_CTX ctx{};
    for (U step=lo; step<hi; ++step) {
        put_be(block+44,step);
        std::memcpy(ctx.h,iv,sizeof(iv));
        SHA256_Transform(&ctx,block);
        for (int j=0;j<8;++j) put_be(block+4*j,ctx.h[j]);
    }
    std::memcpy(out,block,32);
}

static void hop(V value[8], V leaves, V chains, V steps, V live) {
    V w[64];
    for (int j=0;j<8;++j) w[j]=value[j];
    w[8]=all(domain); w[9]=leaves; w[10]=chains; w[11]=steps;
    w[12]=all(0x80000000); w[13]=V{}; w[14]=V{}; w[15]=all(384);
    for (int j=16;j<64;++j) {
        V x=w[j-15], y=w[j-2];
        w[j]=w[j-16]+(rot(x,7)^rot(x,18)^(x>>3))+w[j-7]+(rot(y,17)^rot(y,19)^(y>>10));
    }
    V a=all(iv[0]), b=all(iv[1]), c=all(iv[2]), d=all(iv[3]);
    V e=all(iv[4]), f=all(iv[5]), g=all(iv[6]), h=all(iv[7]);
    for (int j=0;j<64;++j) {
        V t=h+(rot(e,6)^rot(e,11)^rot(e,25))+((e&f)^((~e)&g))+all(k[j])+w[j];
        V u=(rot(a,2)^rot(a,13)^rot(a,22))+((a&b)^(a&c)^(b&c));
        h=g; g=f; f=e; e=d+t; d=c; c=b; b=a; a=t+u;
    }
    V state[]={a,b,c,d,e,f,g,h};
    for (int j=0;j<8;++j) value[j]=(live&(state[j]+all(iv[j]))) | ((~live)&value[j]);
}

extern "C" const char* backend() { return OpenSSL_version(OPENSSL_VERSION); }
extern "C" uint64_t run(int mode,U n,const U* lo,const U* hi,const unsigned char* in,unsigned char* out) {
    uint64_t slots=0;
    if (mode==0) {
        for (U i=0;i<n;++i) {
            scalar(i,lo[i],hi[i],in+32*i,out+32*i);
            slots+=hi[i]-lo[i];
        }
        return slots;
    }
    std::vector<U> order(n);
    std::iota(order.begin(),order.end(),0);
    if (mode==2) std::stable_sort(order.begin(),order.end(),[&](U a,U b){return hi[a]-lo[a]<hi[b]-lo[b];});
    for (U base=0;base<n;base+=8) {
        V value[8]{},leaves{},chains{},starts{},lengths{};
        U limit=0, lanes=std::min(8u,n-base);
        for (U lane=0;lane<lanes;++lane) {
            U id=order[base+lane];
            leaves[lane]=id/24; chains[lane]=id%24; starts[lane]=lo[id]; lengths[lane]=hi[id]-lo[id];
            limit=std::max(limit,hi[id]-lo[id]);
            for (int j=0;j<8;++j) value[j][lane]=read_be(in+32*id+4*j);
        }
        for (U i=0;i<limit;++i) hop(value,leaves,chains,starts+all(i),(V)(all(i)<lengths));
        slots+=uint64_t(limit)*8;
        for (U lane=0;lane<lanes;++lane) {
            U id=order[base+lane];
            for (int j=0;j<8;++j) put_be(out+32*id+4*j,value[j][lane]);
        }
    }
    return slots;
}
'''


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def cumulative(k, s, cap):
    # Inclusion-exclusion counts length-k vectors whose coordinate sum is <= s.
    if s < 0:
        return 0
    return sum((-1)**j * math.comb(k, j) * math.comb(s-j*(cap+1)+k, k)
               for j in range(min(k, s//(cap+1))+1))


class Codec:
    def __init__(self):
        low, high = 0, TOTAL
        while low < high:
            mid = (low+high)//2
            capacity = cumulative(WIDTH, TOTAL, mid)-cumulative(WIDTH, TOTAL-1, mid)
            if capacity >= 1 << 256:
                high = mid
            else:
                low = mid+1
        self.cap = low
        self.rows = [[1]*(TOTAL+1)]
        for _ in range(WIDTH):
            prev = self.rows[-1]
            row = []
            acc = 0
            for s in range(TOTAL+1):
                acc += prev[s] - (prev[s-low-1] if s > low else 0)
                row.append(acc)
            self.rows.append(row)
        self.capacity = self.rows[-1][-1]-self.rows[-1][-2]
        check(self.capacity >= 1 << 256, 'digest space too small')
        check(self.capacity == cumulative(WIDTH, TOTAL, low)-cumulative(WIDTH, TOTAL-1, low), 'capacity mismatch')

    def lengths(self, digest):
        rank = int.from_bytes(digest, 'big')
        s = TOTAL
        out = []
        for k in reversed(range(WIDTH)):
            row = self.rows[k]
            low, high = 0, min(s, self.cap)
            while low < high:
                mid = (low+high)//2
                through = row[s] - (row[s-mid-1] if s > mid else 0)
                if rank < through:
                    high = mid
                else:
                    low = mid+1
            rank -= row[s]-row[s-low]
            s -= low
            out.append(low)
        check(rank == s == 0, 'unranking failed')
        return out

    def check_rank(self, digest):
        s, rank = TOTAL, 0
        for k, digit in zip(reversed(range(WIDTH)), self.lengths(digest)):
            rank += cumulative(k, s, self.cap)-cumulative(k, s-digit, self.cap)
            s -= digit
        check(s == 0 and rank == int.from_bytes(digest, 'big'), 'independent rank mismatch')


class Kernel:
    def __init__(self, directory):
        src = directory/'chains.cpp'
        lib = directory/'chains.so'
        src.write_text(NATIVE)
        self.flags = ['-std=c++17', '-O3', '-mavx2', '-shared', '-fPIC', '-Wno-deprecated-declarations']
        subprocess.run(['g++', *self.flags, str(src), '-o', str(lib), '-lcrypto'], check=True)
        self.lib = ct.CDLL(str(lib))
        ptr = ct.POINTER(ct.c_uint32)
        self.lib.run.argtypes = [ct.c_int, ct.c_uint32, ptr, ptr, ct.c_char_p, ct.c_void_p]
        self.lib.run.restype = ct.c_uint64
        self.lib.backend.restype = ct.c_char_p

    def run(self, mode, values, lo, hi):
        count = len(lo)
        check(len(values) == 32*count and len(hi) == count, 'bad kernel dimensions')
        words = ct.c_uint32*count
        out = ct.create_string_buffer(len(values))
        slots = self.lib.run(mode, count, words(*lo), words(*hi), values, out)
        return out.raw, slots


def expected_slots(lengths, mode):
    if mode == 0:
        return sum(lengths)
    ordered = sorted(lengths) if mode == 2 else lengths
    return sum(8*max(ordered[i:i+8]) for i in range(0, len(ordered), 8))


def check_kernel(kernel):
    lengths = [0, 1, 2, 3, 16, 31, 8, 9, 0, 1, 12]
    starts = [300*i for i in range(len(lengths))]
    values = [sha(bytes([i])) for i in range(len(lengths))]
    ends = [a+b for a,b in zip(starts, lengths)]
    expected = []
    for i, val in enumerate(values):
        for step in range(starts[i], ends[i]):
            val = sha(val+struct.pack('>4I', DOMAIN, i//WIDTH, i%WIDTH, step))
        expected.append(val)
    for mode in range(3):
        result, slots = kernel.run(mode, b''.join(values), starts, ends)
        check(result == b''.join(expected) and slots == expected_slots(lengths, mode), 'hashlib or tail-lane mismatch')


def node(left, right):
    return sha(b'\x01'+left+right)


def levels(endpoints):
    stride = 32*WIDTH
    layer = [sha(b'\x00'+endpoints[i:i+stride]) for i in range(0, len(endpoints), stride)]
    tree = [layer]
    while len(layer) > 1:
        layer = [node(layer[i], layer[i+1]) for i in range(0, len(layer), 2)]
        tree.append(layer)
    return tree


def verify(kernel, codec, mode, wire, digests, public_root):
    n = len(digests)
    if n not in (16, 64) or wire[:6] != struct.pack('>4sH', b'FSX1', n):
        return False, 0
    proof_start = 6+n*WIDTH*32
    siblings = (TREE//n).bit_length()-1
    if len(wire) != proof_start+32*siblings or any(len(d) != 32 for d in digests):
        return False, 0
    lo = [codec.cap-r for d in digests for r in codec.lengths(d)]
    endpoints, slots = kernel.run(mode, wire[6:proof_start], lo, [codec.cap]*len(lo))
    root = levels(endpoints)[-1][0]
    for i in range(proof_start, len(wire), 32):
        root = node(root, wire[i:i+32])
    return root == public_root, slots


def flip(data, index):
    return data[:index]+bytes([data[index]^1])+data[index+1:]


def panel(kernel, codec, n, openings, tree, payments):
    digests = payments[:n]
    first_level = n.bit_length()-1
    proof = b''.join(layer[1] for layer in tree[first_level:-1])
    wire = struct.pack('>4sH', b'FSX1', n)+openings[:32*WIDTH*n]+proof
    root = tree[-1][0]
    lengths = [r for d in digests for r in codec.lengths(d)]
    counts = [expected_slots(lengths, m) for m in range(3)]
    check(counts[0] == TOTAL*n and counts[0] <= counts[2] <= counts[1], 'work accounting')
    check(len(wire) == {16:12390,64:49190}[n], 'wire accounting')
    controls = [(flip(wire, 6), digests), (flip(wire, -1 % len(wire)), digests),
                (wire, [flip(digests[0], 0), *digests[1:]]), (wire[:-1], digests),
                (wire+b'\x00', digests), (flip(wire, 5), digests)]
    for m in range(3):
        check(verify(kernel, codec, m, wire, digests, root) == (True, counts[m]), 'warmup mismatch')
        for altered, msgs in controls:
            check(not verify(kernel, codec, m, altered, msgs, root)[0], 'accepted altered fixture')
    samples = []
    for order in itertools.permutations(range(3)):
        times = {}
        for m in order:
            start = time.thread_time_ns()
            result = verify(kernel, codec, m, wire, digests, root)
            elapsed = time.thread_time_ns()-start
            check(result == (True, counts[m]), 'timed verification mismatch')
            times[MODES[m]] = elapsed
        samples.append({'order':[MODES[m] for m in order], 'verify_thread_ns':times})
    medians = {name:statistics.median(s['verify_thread_ns'][name] for s in samples)/1e6 for name in MODES}
    def ratio(numerator, denominator):
        return statistics.median(s['verify_thread_ns'][numerator]/s['verify_thread_ns'][denominator] for s in samples)
    return {'inputs':n, 'wire_B':len(wire), 'wire_sha256':sha(wire).hex(), 'tree_proof_B':len(proof),
            'useful_hashes':counts[0], 'issued_lane_slots':dict(zip(MODES, counts)), 'median_verify_ms':medians,
            'median_paired_length_over_input':ratio(MODES[2], MODES[1]),
            'median_paired_length_over_scalar':ratio(MODES[2], MODES[0]), 'timing_pairs':samples,
            'negative_controls_per_mode':len(controls)}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    cpuinfo = Path('/proc/cpuinfo').read_text().split('\n\n')
    fields = [dict(line.split(':', 1) for line in block.splitlines() if ':' in line) for block in cpuinfo]
    core = next(clean for group in fields if (clean := {k.strip():v.strip() for k,v in group.items()}).get('processor') == str(cpu))
    check('avx2' in core.get('flags', '').split(), 'selected CPU requires AVX2')
    with tempfile.TemporaryDirectory() as folder:
        kernel = Kernel(Path(folder))
        check_kernel(kernel)
        codec = Codec()
        payments = [sha(b'fsx1/payment/'+struct.pack('>I', i)) for i in range(64)]
        for digest in [bytes(32), bytes([255])*32, *payments]:
            codec.check_rank(digest)
        total_chains = TREE*WIDTH
        seeds = b''.join(sha(b'fsx1/public-test-seed/'+struct.pack('>I', i)) for i in range(total_chains))
        # Establish the public root independently of all messages and signatures.
        ends, _ = kernel.run(0, seeds, [0]*total_chains, [codec.cap]*total_chains)
        tree = levels(ends)
        positions = [codec.cap-r for digest in payments for r in codec.lengths(digest)]
        openings, _ = kernel.run(0, seeds[:32*len(positions)], [0]*len(positions), positions)
        rows = [panel(kernel, codec, n, openings, tree, payments) for n in (16,64)]
        data = {'status':'PASS', 'verify_cmd':'python3 implementation/consensus/winternitz_simd_chain_order.py',
                'source_sha256':sha(Path(__file__).read_bytes()).hex(), 'cpu':core.get('model name'), 'logical_cpu':cpu,
                'machine':platform.machine(), 'python':platform.python_version(), 'openssl':kernel.lib.backend().decode(),
                'compiler':subprocess.check_output(['g++','--version'], text=True).splitlines()[0], 'compiler_flags':kernel.flags,
                'chain_count':WIDTH, 'chain_cap':codec.cap, 'fixed_sum':TOTAL, 'tree_leaves':TREE,
                'digest_codewords':str(codec.capacity), 'public_root':tree[-1][0].hex(), 'rows':rows,
                'scope':'Independent public synthetic fixture. Timings include parsing, digest unranking, ordering, hashing and root comparison with a warm codec table. Key generation and signing are outside the interval. Measures host verifier CPU. Bitcoin transaction framing, Core acceptance, wallet restore safety and cryptographic security are outside this experiment.'}
    OUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=OUT.parent, delete=False, suffix='.tmp') as stream:
        json.dump(data, stream, indent=2, allow_nan=False)
        stream.write('\n')
        tmp = Path(stream.name)
    os.replace(tmp, OUT)
    print(json.dumps({'status':'PASS', 'dataset':str(OUT), 'sha256':sha(OUT.read_bytes()).hex(),
                      'rows':[{k:v for k,v in r.items() if k != 'timing_pairs'} for r in rows]}))


if __name__ == '__main__':
    main()
