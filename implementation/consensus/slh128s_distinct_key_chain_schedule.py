"""Compare two AVX2 WOTS+ schedules on independently verified SHA2-128s signatures."""
import argparse
import ctypes as ct
import hashlib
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


DATASET = Path('benchmarks/slh128s_distinct_key_chain_schedule.json')
KEYS = 16
PASSES = 12
CHAINS = 35
LAYERS = 7
JOB_BYTES = 16 + 16 + CHAINS + CHAINS * 16

# Each lane hashes ADRSc (22 bytes) followed by one 16-byte chain value.
# The first SHA-256 block, PK.seed padded to 64 bytes, is common to a job.
NATIVE = r'''
#include <immintrin.h>
#include <openssl/sha.h>
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <numeric>

using V = __m256i;
using Byte = unsigned char;
using U = uint32_t;
static const unsigned N = 35;
static const unsigned JOB = 16 + 16 + N + 16*N;
static const U K[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};

static U read32(const Byte* p) {
    return (U(p[0])<<24) | (U(p[1])<<16) | (U(p[2])<<8) | U(p[3]);
}
static void write32(Byte* p, U v) {
    p[0]=Byte(v>>24); p[1]=Byte(v>>16); p[2]=Byte(v>>8); p[3]=Byte(v);
}
static V splat(U x) { return _mm256_set1_epi32(static_cast<int>(x)); }
static V load(const U* p) { return _mm256_loadu_si256(reinterpret_cast<const V*>(p)); }
static V add(V a,V b) { return _mm256_add_epi32(a,b); }
template<int n> static V rot(V x) {
    return _mm256_or_si256(_mm256_srli_epi32(x,n),_mm256_slli_epi32(x,32-n));
}
static V join16(V left,V right) {
    return _mm256_or_si256(_mm256_slli_epi32(left,16),_mm256_srli_epi32(right,16));
}
static void hash_step(const V mid[8], const V prefix[4], V chain, unsigned step,
                      V active, V x[4]) {
    V w[64];
    for (int i=0;i<4;++i) w[i]=prefix[i];
    w[4]=_mm256_slli_epi32(chain,16);
    w[5]=join16(splat(step),x[0]);
    for (int i=1;i<4;++i) w[5+i]=join16(x[i-1],x[i]);
    w[9]=_mm256_or_si256(_mm256_slli_epi32(x[3],16),splat(0x8000));
    for (int i=10;i<15;++i) w[i]=_mm256_setzero_si256();
    w[15]=splat((64+22+16)*8);
    for (int i=16;i<64;++i) {
        V p=w[i-15], q=w[i-2];
        V s0=rot<7>(p)^rot<18>(p)^_mm256_srli_epi32(p,3);
        V s1=rot<17>(q)^rot<19>(q)^_mm256_srli_epi32(q,10);
        w[i]=add(add(w[i-16],s0),add(w[i-7],s1));
    }
    V a=mid[0], b=mid[1], c=mid[2], d=mid[3];
    V e=mid[4], f=mid[5], g=mid[6], h=mid[7];
    for (int i=0;i<64;++i) {
        V ch=g^(e&(f^g));
        V maj=(a&b)^(c&(a^b));
        V s1=rot<6>(e)^rot<11>(e)^rot<25>(e);
        V s0=rot<2>(a)^rot<13>(a)^rot<22>(a);
        V t1=add(add(h,s1),add(ch,add(splat(K[i]),w[i])));
        V t2=add(s0,maj);
        h=g; g=f; f=e; e=add(d,t1); d=c; c=b; b=a; a=add(t1,t2);
    }
    const V out[4]={a,b,c,d};
    for (int i=0;i<4;++i) x[i]=_mm256_blendv_epi8(x[i],add(mid[i],out[i]),active);
}

extern "C" uint64_t endpoints(const Byte* jobs, size_t count, int sorted, Byte* dest) {
    uint64_t batches=0;
    for (size_t j=0;j<count;++j) {
        const Byte* job=jobs+j*JOB;
        const Byte* digits=job+32;
        const Byte* sig=digits+N;
        Byte seedblock[64]={}; std::memcpy(seedblock,job,16);
        SHA256_CTX ctx; SHA256_Init(&ctx); SHA256_Transform(&ctx,seedblock);
        V mid[8], prefix[4];
        for (int i=0;i<8;++i) mid[i]=splat(ctx.h[i]);
        for (int i=0;i<4;++i) prefix[i]=splat(read32(job+16+4*i));
        unsigned order[N]; std::iota(order,order+N,0u);
        if (sorted) std::sort(order,order+N,[&](unsigned a,unsigned b){
            return digits[a]!=digits[b] ? digits[a]<digits[b] : a<b;
        });
        for (unsigned base=0;base<N;base+=8) {
            U starts[8], ids[8]={}, words[4][8]={};
            std::fill(starts,starts+8,15u);
            unsigned used=std::min(8u,N-base);
            for (unsigned lane=0;lane<used;++lane) {
                unsigned id=order[base+lane]; ids[lane]=id; starts[lane]=digits[id];
                for (int k=0;k<4;++k) words[k][lane]=read32(sig+16*id+4*k);
            }
            V start=load(starts), chain=load(ids), x[4];
            for (int k=0;k<4;++k) x[k]=load(words[k]);
            for (unsigned t=*std::min_element(starts,starts+used);t<15;++t) {
                V active=_mm256_cmpgt_epi32(splat(t+1),start);
                hash_step(mid,prefix,chain,t,active,x); ++batches;
            }
            for (int k=0;k<4;++k) {
                _mm256_storeu_si256(reinterpret_cast<V*>(words[k]),x[k]);
                for (unsigned lane=0;lane<used;++lane)
                    write32(dest+(j*N+ids[lane])*16+4*k,words[k][lane]);
            }
        }
    }
    return batches;
}
'''


def sha(data):
    return hashlib.sha256(data).digest()


def addr(layer, tree, kind, leaf=0, height=0, index=0):
    return (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) +
            b''.join(x.to_bytes(4, 'big') for x in (leaf, height, index)))


def tweak(seed, address, payload):
    return sha(seed + bytes(48) + address + payload)[:16]


def ascend(seed, node, siblings, index, address_at):
    for height, sibling in enumerate(siblings, 1):
        pair = sibling + node if index & 1 else node + sibling
        index >>= 1
        node = tweak(seed, address_at(height, index), pair)
    return node


def nibbles(message):
    digits = [v for byte in message for v in (byte >> 4, byte & 15)]
    checksum = sum(15 - d for d in digits)
    return bytes(digits + [(checksum >> shift) & 15 for shift in (8, 4, 0)])


def reference_ends(job):
    assert len(job) == JOB_BYTES
    seed, prefix = job[:16], job[16:32]
    result = bytearray()
    for chain, start in enumerate(job[32:67]):
        value = job[67 + 16*chain:83 + 16*chain]
        for step in range(start, 15):
            suffix = chain.to_bytes(2, 'big') + step.to_bytes(4, 'big')
            value = tweak(seed, prefix + suffix, value)
        result.extend(value)
    return bytes(result)


def reconstruct(pk, msg, sig, legacy):
    assert len(pk) == 32 and len(sig) == 7856
    seed, public_root = pk[:16], pk[16:]
    framed = msg if legacy else bytes(2) + msg
    r = sig[:16]
    inner = sha(r + pk + framed)
    digest = sha(r + seed + inner + bytes(4))
    byteorder = 'little' if legacy else 'big'
    fors_digits = int.from_bytes(digest[:21], byteorder)
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:30], 'big') & 511
    pos = 16

    def take(count):
        nonlocal pos
        data = sig[pos:pos + count]
        assert len(data) == count
        pos += count
        return data

    roots = []
    for i in range(14):
        shift = 12*i if legacy else 12*(13-i)
        index = (i << 12) + ((fors_digits >> shift) & 4095)
        def fors_address(height, node_index):
            return addr(0, tree, 3, leaf, height, node_index)
        node = tweak(seed, fors_address(0, index), take(16))
        roots.append(ascend(seed, node, [take(16) for _ in range(12)], index, fors_address))
    node = tweak(seed, addr(0, tree, 4, leaf), b''.join(roots))
    jobs, answers = [], []
    for layer in range(LAYERS):
        job = seed + addr(layer, tree, 0, leaf)[:16] + nibbles(node) + take(CHAINS*16)
        ends = reference_ends(job)
        jobs.append(job)
        answers.append(ends)
        node = tweak(seed, addr(layer, tree, 1, leaf), ends)
        def tree_address(height, node_index):
            return addr(layer, tree, 2, 0, height, node_index)
        node = ascend(seed, node, [take(16) for _ in range(9)], leaf, tree_address)
        leaf, tree = tree & 511, tree >> 9
    assert pos == len(sig) and node == public_root, 'independent public root mismatch'
    return jobs, answers


def choose_algorithm():
    import re
    names = {re.sub('[^a-z0-9]', '', name.lower()): name for name in oqs.get_enabled_sig_mechanisms()}
    for key in ('slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure'):
        if key in names:
            return names[key], False
    key = 'sphincssha2128ssimple'
    if key in names:
        return names[key], True
    raise RuntimeError('No supported SHA2-128s signature mechanism')


def make_fixtures(algorithm):
    fixtures = []
    for i in range(KEYS):
        msg = sha(b'Sitoshi distinct-key WOTS+ schedule fixture' + i.to_bytes(4, 'big'))
        with oqs.Signature(algorithm) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        fixtures.append({'public_key': pk.hex(), 'message': msg.hex(), 'signature': sig.hex()})
    return fixtures


def build(tmp):
    compiler = shutil.which('g++')
    if compiler is None:
        raise RuntimeError('g++ is required')
    src, so = Path(tmp)/'chains.cpp', Path(tmp)/'chains.so'
    src.write_text(NATIVE, encoding='utf-8')
    flags = ['-std=c++11', '-O3', '-mavx2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    subprocess.run([compiler, *flags, str(src), '-o', str(so), '-lcrypto'], check=True)
    fn = ct.CDLL(str(so)).endpoints
    fn.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_int, ct.c_void_p]
    fn.restype = ct.c_uint64
    version = subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]
    return fn, version, flags


def expected_batches(jobs, ordered):
    count = 0
    for job in jobs:
        digits = job[32:67]
        if ordered:
            digits = sorted(digits)
        count += sum(15-min(digits[i:i+8]) for i in range(0, CHAINS, 8))
    return count


def runner(fn, jobs, expected):
    assert len(jobs) == len(expected) and all(len(x) == JOB_BYTES for x in jobs)
    blob = ct.create_string_buffer(b''.join(jobs))
    answer = b''.join(expected)
    out = ct.create_string_buffer(len(answer))
    counts = [expected_batches(jobs, ordered) for ordered in (False, True)]
    def run(mode):
        ct.memset(out, 0xa5, len(answer))
        before = time.thread_time_ns()
        batches = fn(blob, len(jobs), mode, out)
        elapsed = time.thread_time_ns() - before
        assert out.raw == answer, 'AVX2 endpoint mismatch'
        assert batches == counts[mode] and elapsed > 0
        return elapsed
    return run, counts


def publish(data):
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False, encoding='utf-8') as f:
        tmp = Path(f.name)
        try:
            json.dump(data, f, separators=(',', ':'), allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        decoded = json.loads(tmp.read_bytes())
        assert decoded == data
        digest = hashlib.sha256(tmp.read_bytes()).hexdigest()
        os.replace(tmp, DATASET)
        return digest
    finally:
        tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path, help='reuse public fixtures from a prior JSON receipt')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('verification requires Python assertions')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    cpuinfo = Path('/proc/cpuinfo').read_text().strip().split('\n\n')
    records = [dict((k.strip(), v.strip()) for k, v in (line.split(':', 1) for line in block.splitlines() if ':' in line)) for block in cpuinfo]
    host = next(row for row in records if row.get('processor') == str(cpu))
    if 'avx2' not in host.get('flags', '').split():
        raise RuntimeError('selected CPU lacks AVX2')
    algorithm, legacy = choose_algorithm()
    with tempfile.TemporaryDirectory() as tmp:
        fn, compiler, flags = build(tmp)
        if args.replay:
            prior = json.loads(args.replay.read_bytes())
            algorithm = prior['algorithm']
            supported = set(oqs.get_enabled_sig_mechanisms())
            assert algorithm in supported
            legacy = algorithm.lower().startswith('sphincs')
            fixtures = prior['public_fixtures']
        else:
            fixtures = make_fixtures(algorithm)
        assert len(fixtures) == KEYS
        assert len({f['public_key'] for f in fixtures}) == KEYS
        assert len({f['message'] for f in fixtures}) == KEYS
        jobs, answers = [], []
        with oqs.Signature(algorithm) as verifier:
            for f in fixtures:
                pk, msg, sig = (bytes.fromhex(f[k]) for k in ('public_key', 'message', 'signature'))
                assert verifier.verify(msg, sig, pk) and not verifier.verify(msg+b'!', sig, pk)
                js, ends = reconstruct(pk, msg, sig, legacy)
                jobs.extend(js)
                answers.extend(ends)
        edge = [jobs[0][:32] + digits + jobs[0][67:] for digits in
                (bytes(CHAINS), bytes([15])*CHAINS, bytes(15*(i%2) for i in range(CHAINS)))]
        edge_run, _ = runner(fn, edge, [reference_ends(j) for j in edge])
        edge_run(0)
        edge_run(1)
        assert len(jobs) == KEYS*LAYERS
        run, counts = runner(fn, jobs, answers)
        run(0)
        run(1)
        rows = []
        for i in range(PASSES):
            order = [i%2, 1-i%2]
            ns = [0, 0]
            for mode in order:
                ns[mode] = run(mode)
            rows.append({'order': order, 'ordinary_ns': ns[0], 'sorted_ns': ns[1]})
    ratio = statistics.median(r['ordinary_ns']/r['sorted_ns'] for r in rows)
    result = {'status': 'PASS', 'algorithm': algorithm,
              'signature_profile': 'legacy SPHINCS+ simple' if legacy else 'pure SLH-DSA',
              'cpu': cpu, 'model': host['model name'], 'machine': platform.machine(),
              'compiler': compiler, 'compiler_flags': flags, 'python': platform.python_version(),
              'native_source_sha256': hashlib.sha256(NATIVE.encode()).hexdigest(),
              'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'public_fixtures': fixtures, 'verified_distinct_roots': KEYS,
              'wrong_message_rejections': KEYS, 'layers_checked': len(jobs), 'edge_jobs': len(edge),
              'logical_chain_hashes': sum(15-d for job in jobs for d in job[32:67]),
              'ordinary_eight_lane_compressions': counts[0], 'sorted_eight_lane_compressions': counts[1],
              'paired_thread_cpu_ns': rows, 'median_paired_ordinary_over_sorted': ratio,
              'scope': 'One native batch call per observation. Includes per-layer seed setup, ordering, chain hashing and canonical endpoint writes. Excludes FORS, tree paths, WOTS public-key compression, fixture validation and file I/O. Ratio above one favors sorting. No end-to-end signature or block throughput claim.'}
    digest = publish(result)
    print(json.dumps({'status': 'PASS', 'algorithm': algorithm, 'verified_roots': KEYS,
                      'eight_lane_compressions_ordinary_sorted': counts,
                      'median_paired_ordinary_over_sorted': ratio, 'dataset': str(DATASET),
                      'dataset_sha256': digest}, sort_keys=True))


if __name__ == '__main__':
    main()
