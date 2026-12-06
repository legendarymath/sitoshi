"""Check BIP341 round reuse for the SIT-BIP-0002 default script-path layout."""
import argparse
import ctypes as ct
import hashlib
import json
import os
import shutil
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RECEIPTS = {
    'benchmarks/pq_batch_tapsighash_prefix_state.json': 'c49c1cf803e611da79bde177bc160d4bae150bf1040d1e464ee27713022f99fd',
    'specs/releases/Sitoshi-PQ-BTC-v1.2.pdf': '36bc8ea020a31376dfedcd37ecee1ec1f66e754369ef3c77696ecf5c2d3de158',
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tag_prefix(name):
    return sha(name) * 2


def le32(n):
    return struct.pack('<I', n)


def fixture(n, alternate=False, locktime=0):
    prevouts = b''.join(sha(b'fund' + le32(i)) + le32(0) for i in range(n))
    amounts = b''.join(struct.pack('<Q', 10000 + i) for i in range(n))
    scripts = b''.join(b'\x22\x51\x20' + sha(b'key' + le32(i)) for i in range(n))
    sequences = le32(0xfffffffd) * n
    outputs = b''.join(struct.pack('<Q', 9000 + i) + b'\x22\x51\x20' + sha(b'pay' + le32(i)) for i in range(n))
    # Epoch, DEFAULT, transaction fields, five component hashes, ext_flag=1, annex_present=0.
    prefix = b'\0\0' + le32(2) + le32(locktime) + b''.join(map(sha, (prevouts, amounts, scripts, sequences, outputs))) + b'\x02'
    leaves = [sha(tag_prefix(b'TapLeaf') + b'\xc0\x01' + bytes([op])) for op in (0x51, 0x52)]
    tag = tag_prefix(b'TapSighash')
    rows, expected = [], []
    for i in range(n):
        extension = leaves[i % 2 if alternate else 0] + b'\0' + le32(0xffffffff)
        msg = tag + prefix + le32(i) + extension
        expected.append(sha(msg))
        padded = msg + b'\x80' + bytes((55 - len(msg)) % 64) + struct.pack('>Q', 8 * len(msg))
        rows.append(padded[64:])
    require(len(prefix) == 171 and all(len(row) == 256 for row in rows), 'unexpected block layout')
    require(len(set(expected)) == n, 'fixture digest collision')
    return b''.join(rows), b''.join(expected)


def prove_word_boundary():
    common = z3.BitVec('common_43_bytes', 43 * 8)
    i, j = z3.BitVecs('index_i index_j', 32)
    a, b = z3.BitVecs('remaining_block_a remaining_block_b', 17 * 8)

    def block(index, suffix):
        little = [z3.Extract(k + 7, k, index) for k in range(0, 32, 8)]
        return z3.Concat(common, *little, suffix)

    x, y = block(i, a), block(j, b)
    first_ten = lambda v: z3.Extract(511, 192, v)
    word_ten = lambda v: z3.Extract(191, 160, v)
    obligations = {
        'first_ten_words_differ': (first_ten(x) != first_ten(y), z3.unsat),
        'word_10_equality_disagrees_with_low_index_byte': ((word_ten(x) == word_ten(y)) != (z3.Extract(7, 0, i) == z3.Extract(7, 0, j)), z3.unsat),
        'adjacent_indices_change_word_10': (z3.And(i == 255, j == 256, word_ten(x) != word_ten(y)), z3.sat),
    }
    results = {}
    for name, (formula, wanted) in obligations.items():
        solver = z3.Solver()
        solver.add(formula)
        result = solver.check()
        require(result == wanted, name + ' returned ' + str(result))
        results[name] = str(result)
    return results


NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
using U = std::uint32_t;
using B = unsigned char;
using State = std::array<U,8>;
using Words = std::array<U,64>;
constexpr State iv{0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
constexpr Words k{
0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
template<unsigned Count> constexpr U rotr(U value) {
    static_assert(Count > 0 && Count < 32);
    return (value >> Count) | (value << (32 - Count));
}
U load_word(const B* p) {
    return (U(p[0])<<24) | (U(p[1])<<16) | (U(p[2])<<8) | U(p[3]);
}
Words expand(const B* p) {
    Words w;
    for (int t=0;t<16;++t) w[t]=load_word(p+4*t);
    for (int t=16;t<64;++t) {
        U x=w[t-15], y=w[t-2];
        U s0=rotr<7>(x)^rotr<18>(x)^(x>>3);
        U s1=rotr<17>(y)^rotr<19>(y)^(y>>10);
        w[t]=w[t-16]+s0+w[t-7]+s1;
    }
    return w;
}
State rounds(State s,const Words& w,int begin,int end) {
    for (int t=begin;t<end;++t) {
        auto [a,b,c,d,e,f,g,h]=s;
        U sigma1=rotr<6>(e)^rotr<11>(e)^rotr<25>(e);
        U sigma0=rotr<2>(a)^rotr<13>(a)^rotr<22>(a);
        U t1=h+sigma1+((e&f)^(~e&g))+k[t]+w[t];
        U t2=sigma0+((a&b)^(a&c)^(b&c));
        s={t1+t2,a,b,c,d+t1,e,f,g};
    }
    return s;
}
State feed(State incoming,const State& finished) {
    for (int i=0;i<8;++i) incoming[i]+=finished[i];
    return incoming;
}
State compress(State s,const Words& w) { return feed(s,rounds(s,w,0,64)); }
extern "C" void tag_state(const B* tag,U* out) {
    auto s=compress(iv,expand(tag));
    std::copy(s.begin(),s.end(),out);
}
// Each call contains one transaction with one common 171-byte prefix.
// Both paths reuse the most recent final schedule by exact block equality.
template<bool reuse> void batch(const B* rows,std::size_t n,const U* tag,B* out) {
    State base;
    std::copy_n(tag,8,base.begin());
    base=compress(compress(base,expand(rows)),expand(rows+64));
    State after_ten{};
    Words final_words;
    const B* last_tail=nullptr;
    for (std::size_t i=0;i<n;++i) {
        const B* middle=rows+256*i+128;
        auto w=expand(middle);
        State s;
        if constexpr (reuse) {
            if (i==0) after_ten=rounds(base,w,0,10);
            s=feed(base,rounds(after_ten,w,10,64));
        } else {
            s=compress(base,w);
        }
        const B* tail=middle+64;
        if (!last_tail || std::memcmp(last_tail,tail,64)!=0) final_words=expand(tail);
        last_tail=tail;
        s=compress(s,final_words);
        for (int j=0;j<32;++j) out[32*i+j]=B(s[j/4]>>(24-8*(j%4)));
    }
}
extern "C" void digest_batch(const B* rows,std::size_t n,const U* tag,int reuse,B* out) {
    if (reuse) batch<true>(rows,n,tag,out); else batch<false>(rows,n,tag,out);
}
'''


def run_native(tmp):
    src = tmp / 'rounds.cpp'
    libpath = tmp / 'rounds.so'
    src.write_text(NATIVE)
    subprocess.run(['g++', '-std=c++17', '-O3', '-fPIC', '-shared', str(src), '-o', str(libpath)], check=True)
    lib = ct.CDLL(str(libpath))
    state_ptr = ct.POINTER(ct.c_uint32)
    lib.tag_state.argtypes = [ct.c_char_p, state_ptr]
    lib.digest_batch.argtypes = [ct.c_char_p, ct.c_size_t, state_ptr, ct.c_int, ct.POINTER(ct.c_ubyte)]
    lib.tag_state.restype = lib.digest_batch.restype = None
    tag = (ct.c_uint32 * 8)()
    lib.tag_state(tag_prefix(b'TapSighash'), tag)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    timings, checked = [], 0
    for n, alternate, locktime in [(1, False, 0), (16, False, 0), (64, False, 0), (16, True, 0), (257, True, 1), (16, False, 2)]:
        rows, expected = fixture(n, alternate, locktime)
        out = (ct.c_ubyte * (32*n))()
        for mode in (0, 1):
            lib.digest_batch(rows, n, tag, mode, out)
            require(bytes(out) == expected, f'digest mismatch for {(n, alternate, locktime, mode)}')
        checked += n
        if alternate or locktime:
            continue
        pairs = []
        repetitions = max(32, 4096 // n)
        for trial in range(12):
            pair = [0, 0]
            for mode in ((0, 1) if trial % 2 == 0 else (1, 0)):
                start = time.thread_time_ns()
                for _ in range(repetitions):
                    lib.digest_batch(rows, n, tag, mode, out)
                pair[mode] = time.thread_time_ns() - start
                require(bytes(out) == expected, 'timed digest mismatch')
            pairs.append(pair)
        timings.append({'inputs': n, 'rounds_saved_by_loop_bounds': 10*(n-1), 'calls_per_arm': repetitions, 'paired_thread_ns_baseline_then_reuse': pairs, 'median_ratio': statistics.median(b/a for a,b in pairs), 'faster_pairs': sum(b<a for a,b in pairs)})
    return {'cpu': cpu, 'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0], 'hashlib_digests_checked_per_path': checked, 'panels': timings}


def archive(report):
    marker = '// release-bip341-shared-round-prefix-v1'
    old = DRAFT.read_bytes()
    if marker.encode() in old:
        return 'previous verified run already recorded'
    panels = report['native']['panels']
    timing_lines = [f"- {p['inputs']} input(s) used {p['rounds_saved_by_loop_bounds']} fewer rounds. The median CPU-time ratio was {p['median_ratio']:.5f}. The reuse path finished faster in {p['faster_pairs']} of 12 pairs." for p in panels]
    section = '\n'.join(['', '', marker, '== Sharing the first ten SHA-256 rounds across payment inputs', '', 'For BIP341 default script-path payments without an annex, the four-byte little-endian input index starts at byte 43 of the third block after the tag. The first ten message words and the incoming chaining state are common to every input in the transaction. A verifier can save the working state after ten rounds, complete the block for each input, and add the original incoming state at feed-forward. The saved state is scoped to this transaction and layout.', '', f"Both scalar C++ implementations matched hashlib on {report['native']['hashlib_digests_checked_per_path']} fixture digests, including alternating leaves, a changed locktime and the index transition from 255 to 256. Z3 checked the word boundary with arbitrary index and suffix bits.", '', *timing_lines, '', 'Both paths used exact final-block schedule reuse. The timing includes the native call and digest output on one pinned Linux CPU with padded messages and the tag state ready. Transaction serialization, component hashing, hardware SHA instructions and signature verification fall outside the timing. Each input still needs its own authorization.', ''])
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as name:
        stage = Path(name) / DRAFT.name
        stage.write_bytes(old + section.encode())
        shutil.copymode(DRAFT, stage)
        # Compile adjacent to the original so relative includes and assets resolve identically.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as adjacent:
            candidate = Path(adjacent.name)
        try:
            shutil.copy2(stage, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(name)/'check.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == old, 'archival draft changed during compilation')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    for path, digest in RECEIPTS.items():
        require(sha((ROOT/path).read_bytes()).hex() == digest, 'receipt mismatch for ' + path)
    proof = prove_word_boundary()
    with tempfile.TemporaryDirectory() as name:
        native = run_native(Path(name))
    report = {'z3': proof, 'native': native, 'receipt_sha256': RECEIPTS}
    report['archive'] = archive(report) if args.archive else 'check only'
    print(json.dumps({'status': 'PASS', **report}, sort_keys=True))


if __name__ == '__main__':
    main()
