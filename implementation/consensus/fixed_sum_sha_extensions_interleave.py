"""Measure interleaved SHA-256 instructions on an honest fixed-sum OTS fixture.

Run from any directory on Linux x86 with CPU SHA extensions, g++ and liboqs-python.
The public deterministic fixture keys are for measurement only. A funded key would
commit to the key nonce and all chain endpoints before the payment is known.
No Bitcoin consensus changes or production security claims are made here.
"""
import bisect
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

N, WIDTH, CAP = 23, 28, 3369
TOTAL = N * CAP // 2
KEYS, ROUNDS = 7, 9
OUT = Path(__file__).resolve().parents[2] / 'benchmarks/fixed_sum_sha_extensions_interleave.json'
U8 = ctypes.c_ubyte
U16 = ctypes.c_uint16
FLAGS = ['-std=c++11', '-O3', '-msha', '-mssse3', '-msse4.1', '-fPIC', '-shared']
NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <immintrin.h>
#include <numeric>

using Word = uint32_t;
using Block = std::array<Word,16>;
constexpr int count = 23;
static const Word k[64] = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};
static Word read_be(const uint8_t *p) {
  return (Word(p[0])<<24) | (Word(p[1])<<16) | (Word(p[2])<<8) | p[3];
}
static void write_be(uint8_t *p, Word x) {
  for (int i=3;i>=0;--i) { p[i]=uint8_t(x); x>>=8; }
}
// Each lane is a separate SHA-256 state. The CPU can overlap round dependencies
// across states. SHA256MSG1/2 expand the four-word circular message schedule.
template<int L> static inline void step(Block *(&blocks)[L]) {
  const __m128i initial_a = _mm_setr_epi32(0x9b05688c,0x510e527f,0xbb67ae85,0x6a09e667);
  const __m128i initial_b = _mm_setr_epi32(0x5be0cd19,0x1f83d9ab,0xa54ff53a,0x3c6ef372);
  __m128i a[L], b[L], w[L][4];
  for (int j=0;j<L;++j) {
    a[j]=initial_a; b[j]=initial_b;
    for (int t=0;t<4;++t) w[j][t]=_mm_loadu_si128(reinterpret_cast<const __m128i*>(blocks[j]->data()+4*t));
  }
  for (int g=0;g<16;++g) {
    const int t=g&3;
    const __m128i constants=_mm_loadu_si128(reinterpret_cast<const __m128i*>(k+4*g));
    for (int j=0;j<L;++j) {
      if (g>=4) {
        __m128i x=_mm_sha256msg1_epu32(w[j][t],w[j][(t+1)&3]);
        x=_mm_add_epi32(x,_mm_alignr_epi8(w[j][(t+3)&3],w[j][(t+2)&3],4));
        w[j][t]=_mm_sha256msg2_epu32(x,w[j][(t+3)&3]);
      }
      __m128i msg=_mm_add_epi32(w[j][t],constants);
      b[j]=_mm_sha256rnds2_epu32(b[j],a[j],msg);
      a[j]=_mm_sha256rnds2_epu32(a[j],b[j],_mm_shuffle_epi32(msg,0x0e));
    }
  }
  for (int j=0;j<L;++j) {
    __m128i x=_mm_shuffle_epi32(_mm_add_epi32(a[j],initial_a),0x1b);
    __m128i y=_mm_shuffle_epi32(_mm_add_epi32(b[j],initial_b),0xb1);
    __m128i first=_mm_blend_epi16(x,y,0xf0), last=_mm_alignr_epi8(y,x,8);
    std::memcpy(blocks[j]->data(),&first,16);
    std::memcpy(blocks[j]->data()+4,&last,12);
    ++(*blocks[j])[11];
  }
}
template<int L> static void walk(Block (&jobs)[count],const uint16_t *starts,int cap) {
  std::array<int,count> order;
  std::iota(order.begin(),order.end(),0);
  std::sort(order.begin(),order.end(),[&](int a,int b){
    return starts[a]!=starts[b] ? starts[a]<starts[b] : a<b;
  });
  int next=0,remaining[L]={};
  Block idle[L]={};
  Block *active[L];
  while (true) {
    int span=cap+1;
    for (int j=0;j<L;++j) {
      if (!remaining[j]) {
        active[j]=&idle[j];
        if (next<count && starts[order[next]]<cap) {
          int id=order[next++]; active[j]=&jobs[id]; remaining[j]=cap-starts[id];
        }
      }
      if (remaining[j]) span=std::min(span,remaining[j]);
    }
    if (span==cap+1) return;
    for (int t=0;t<span;++t) step<L>(active);
    for (int j=0;j<L;++j) if (remaining[j]) remaining[j]-=span;
  }
}
extern "C" int endpoints(int lanes,uint8_t *values,const uint8_t *nonce,const uint16_t *starts,int cap) {
  if (cap<0 || cap>65535) return -1;
  Block jobs[count]={};
  for (int i=0;i<count;++i) {
    if (starts[i]>cap) return -1;
    auto &p=jobs[i];
    for (int j=0;j<7;++j) p[j]=read_be(values+28*i+4*j);
    for (int j=0;j<4;++j) p[7+j]=read_be(nonce+4*j);
    p[11]=(Word(i)<<16)|starts[i]; p[12]=0x46533141; // ASCII FS1A
    p[13]=0x80000000; p[15]=52*8;
  }
  switch (lanes) {
    case 1: walk<1>(jobs,starts,cap); break;
    case 2: walk<2>(jobs,starts,cap); break;
    case 4: walk<4>(jobs,starts,cap); break;
    default: return -1;
  }
  for (int i=0;i<count;++i) for (int j=0;j<7;++j) write_be(values+28*i+4*j,jobs[i][j]);
  return 0;
}
'''


def require(value, message):
    if not value:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def prefix_counts():
    # Row m holds the cumulative number of bounded compositions with m parts.
    rows = [[1]]
    for m in range(1, N + 1):
        prev = rows[-1]
        last = len(prev) - 1
        row, acc = [], 0
        for s in range(min(TOTAL, m * CAP) + 1):
            acc += prev[min(s, last)]
            if s > CAP:
                acc -= prev[min(s - CAP - 1, last)]
            row.append(acc)
        rows.append(row)
    require(rows[N][-1] - rows[N][-2] >= 2**256, 'digest rank capacity')
    return rows


def unrank(rows, rank):
    remaining, digits = TOTAL, []
    for m in range(N - 1, -1, -1):
        row = rows[m]
        lo, hi = max(0, remaining - CAP), min(remaining, len(row) - 1)
        base = row[lo - 1] if lo else 0
        selected = bisect.bisect_right(row, rank + base, lo, hi + 1)
        require(selected <= hi, 'rank out of range')
        rank += base - (row[selected - 1] if selected else 0)
        digits.append(remaining - selected)
        remaining = selected
    require(rank == remaining == 0 and sum(digits) == TOTAL, 'unranking invariant')
    return digits


def positions(rows, pk, nonce, payment):
    return unrank(rows, int.from_bytes(digest(b'FS1A/payment' + pk + nonce + payment), 'big'))


def reference(value, nonce, index, first, stop):
    prefix = nonce + index.to_bytes(2, 'big')
    for s in range(first, stop):
        value = digest(value + prefix + s.to_bytes(2, 'big') + b'FS1A')[:WIDTH]
    return value


def commit(nonce, ends):
    return digest(b'FS1A/endpoints' + nonce + ends)


def fixture(rows, index, payment):
    seed = digest(b'Sitoshi public interleave fixture v1' + bytes([index]))
    nonce = digest(b'nonce' + seed)[:16]
    secrets = [digest(b'chain' + seed + bytes([i]))[:WIDTH] for i in range(N)]
    ends = b''.join(reference(v, nonce, i, 0, CAP) for i, v in enumerate(secrets))
    pk = commit(nonce, ends)
    starts = positions(rows, pk, nonce, payment)
    values = b''.join(reference(v, nonce, i, 0, starts[i]) for i, v in enumerate(secrets))
    return pk, nonce + values, starts, ends


def load_engine(directory):
    source, library = directory / 'chains.cpp', directory / 'chains.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['g++', *FLAGS, str(source), '-o', str(library)], check=True)
    fn = ctypes.CDLL(str(library)).endpoints
    fn.argtypes = [ctypes.c_int, ctypes.POINTER(U8), ctypes.POINTER(U8), ctypes.POINTER(U16), ctypes.c_int]
    fn.restype = ctypes.c_int
    return fn


def native(fn, lanes, values, nonce, starts, cap=CAP):
    data = (U8 * (WIDTH * N)).from_buffer_copy(values)
    addr = (U8 * 16).from_buffer_copy(nonce)
    offsets = (U16 * N)(*starts)
    require(fn(lanes, data, addr, offsets, cap) == 0, 'native chain arguments')
    return bytes(data)


def verify(fn, rows, lanes, pk, sig, payment):
    if len(pk) != 32 or len(sig) != 16 + N * WIDTH or len(payment) != 32:
        return False
    nonce = sig[:16]
    starts = positions(rows, pk, nonce, payment)
    return commit(nonce, native(fn, lanes, sig[16:], nonce, starts)) == pk


def kernel_controls(fn):
    nonce = bytes(range(16))
    values = [digest(bytes([i]))[:WIDTH] for i in range(N)]
    for cap, starts in [(0, [0]*N), (1, [i % 2 for i in range(N)]), (257, [257-i*11 for i in range(N)])]:
        expected = b''.join(reference(v, nonce, i, starts[i], cap) for i, v in enumerate(values))
        for lanes in (1, 2, 4):
            require(native(fn, lanes, b''.join(values), nonce, starts, cap) == expected, 'kernel control')


def sample(call):
    start = time.thread_time_ns()
    result = call()
    return result, time.thread_time_ns() - start


def panel(fn, rows, oqs, scheme):
    records = []
    rng = random.Random(141503)
    for key in range(KEYS):
        payment = digest(b'Sitoshi interleave payment' + bytes([key]))
        pk, sig, offsets, expected = fixture(rows, key, payment)
        require(len(sig) == 660, 'fixture size')
        other = bytes([payment[0] ^ 1]) + payment[1:]
        with oqs.Signature(scheme) as stock:
            stock_pk = stock.generate_keypair()
            stock_sig = stock.sign(payment)
            def full(lanes):
                if lanes == 0:
                    return stock.verify(payment, stock_sig, stock_pk)
                return verify(fn, rows, lanes, pk, sig, payment)
            def chains(lanes):
                return native(fn, lanes, sig[16:], sig[:16], offsets)
            require(not stock.verify(other, stock_sig, stock_pk), 'stock payment binding')
            for lanes in (1, 2, 4):
                require(chains(lanes) == expected, 'all 23 native endpoints must match hashlib')
                require(not verify(fn, rows, lanes, pk, sig, other), 'payment binding')
                require(not verify(fn, rows, lanes, pk, sig[:-1] + bytes([sig[-1]^1]), payment), 'signature binding')
                require(not verify(fn, rows, lanes, pk, sig[:-1], payment), 'short wire')
            for method in (0, 1, 2, 4):
                require(full(method), 'warmup')
            times = {str(l): [] for l in (0, 1, 2, 4)}
            walks = {str(l): [] for l in (1, 2, 4)}
            for _ in range(ROUNDS):
                cells = [('full', l) for l in (0, 1, 2, 4)] + [('walk', l) for l in (1, 2, 4)]
                rng.shuffle(cells)
                for kind, l in cells:
                    if kind == 'full':
                        ok, ns = sample(lambda: full(l))
                        require(ok, 'timed verification')
                        times[str(l)].append(ns)
                    else:
                        ends, ns = sample(lambda: chains(l))
                        require(ends == expected, 'timed endpoints')
                        walks[str(l)].append(ns)
            records.append({'key': key, 'payment_hex': payment.hex(), 'pk_hex': pk.hex(),
                            'signature_sha256': digest(sig).hex(), 'starts': offsets,
                            'stock_signature_bytes': len(stock_sig), 'full_ns': times, 'walk_ns': walks})
    return records


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    blocks = Path('/proc/cpuinfo').read_text().strip().split('\n\n')
    fields = [dict(line.split(':', 1) for line in block.splitlines() if ':' in line) for block in blocks]
    fields = [{k.strip(): v.strip() for k, v in f.items()} for f in fields]
    info = next(f for f in fields if f.get('processor') == str(cpu))
    require({'sha_ni', 'ssse3', 'sse4_1'} <= set(info['flags'].split()), 'pinned CPU lacks required x86 instructions')
    import oqs
    enabled = set(oqs.get_enabled_sig_mechanisms())
    scheme = next((s for s in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s') if s in enabled), None)
    require(scheme is not None, 'stock FIPS 205 SHA2-128s unavailable')
    rows, setup_ns = sample(prefix_counts)
    for rank in (0, 1, 2**256-1):
        digits = unrank(rows, rank)
        require(all(0 <= d <= CAP for d in digits), 'edge rank digit')
    with tempfile.TemporaryDirectory() as tmp:
        fn = load_engine(Path(tmp))
        kernel_controls(fn)
        records = panel(fn, rows, oqs, scheme)
    med = statistics.median
    def median_us(field, method):
        return med(med(r[field][str(method)]) for r in records) / 1000
    def paired(a, b):
        return med(med(r['full_ns'][str(a)]) / med(r['full_ns'][str(b)]) for r in records)
    summary = {'full_verify_us': {str(l): median_us('full_ns', l) for l in (0, 1, 2, 4)},
               'chain_walk_us': {str(l): median_us('walk_ns', l) for l in (1, 2, 4)},
               'paired_full_over_single_stream': {str(l): paired(l, 1) for l in (2, 4)},
               'paired_full_over_stock_slh': {str(l): paired(l, 0) for l in (1, 2, 4)}}
    report = {'status': 'PASS', 'schema': 1, 'stock_method': '0', 'scheme': scheme,
              'cpu': info['model name'], 'pinned_logical_cpu': cpu, 'kernel': platform.release(),
              'python': platform.python_version(), 'oqs': oqs.oqs_version(), 'flags': FLAGS,
              'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
              'clock': 'thread_time_ns', 'aggregation': 'median of per-key medians; ratios paired within key',
              'fixture': 'FS1A v1; nonce committed with endpoints; keys and payments reproducible from source',
              'key_count': KEYS, 'rounds_per_key': ROUNDS, 'candidate_payload_bytes': 16 + N*WIDTH,
              'one_item_witness_bytes': 1 + 3 + 16 + N*WIDTH, 'chain_cap': CAP,
              'verify_links_per_payment': N*CAP-TOTAL, 'unrank_table_setup_cpu_ns': setup_ns,
              'scope': 'One host, hot table, honest payments. Walk includes scheduling and Python/native marshalling. Full checks include rank decoding and commitment. Cross-turn fixtures differ. Security, restore and consensus pricing remain open.',
              'summary': summary, 'samples': records}
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUT.parent, delete=False) as f:
        tmp_name = f.name
        json.dump(report, f, indent=2, allow_nan=False)
        f.write('\n')
    try:
        require(json.loads(Path(tmp_name).read_text()) == report, 'dataset round trip')
        os.replace(tmp_name, OUT)
    finally:
        Path(tmp_name).unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + OUT.name, **summary}))


if __name__ == '__main__':
    main()
