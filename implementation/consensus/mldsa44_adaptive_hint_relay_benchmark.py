"""Measure two reversible ML-DSA-44 relay codecs against stock verification.

Run from the repository root with the RunPod liboqs Python environment.
The experiment supplies its own wire vectors. The fixed comparator implements
weight-ordered colex ranks, little-endian. It compares with Turn 1778 on size.
The adaptive format uses the enclosing signature item's length to select the
codec. A peer would have to negotiate this format before interpreting an item.
"""
import ctypes as ct
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/mldsa44_adaptive_hint_relay.json'
PREFIX = 2336
FIXED = 51
TRIALS = 12

CPP = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>

namespace {
using Byte = unsigned char;
using Wide = unsigned __int128;
using Num = std::array<uint64_t, 7>;
using Positions = std::array<int, 80>;
Num choose[1025][81]{};
Num offset[82]{};

void add(Num& a, const Num& b) {
    Wide carry = 0;
    for (unsigned i = 0; i < a.size(); ++i) {
        Wide sum = Wide(a[i]) + b[i] + carry;
        a[i] = uint64_t(sum);
        carry = sum >> 64;
    }
}
void subtract(Num& a, const Num& b) {
    Wide borrow = 0;
    for (unsigned i = 0; i < a.size(); ++i) {
        Wide rhs = Wide(b[i]) + borrow;
        borrow = Wide(a[i]) < rhs;
        a[i] = uint64_t(Wide(a[i]) - rhs);
    }
}
bool less(const Num& a, const Num& b) {
    for (int i = 6; i >= 0; --i) {
        if (a[i] != b[i]) return a[i] < b[i];
    }
    return false;
}
int read_stock(const Byte* stock, Positions& p) {
    int begin = 0;
    for (int poly = 0; poly < 4; ++poly) {
        int end = stock[80 + poly];
        if (end < begin || end > 80) return -1;
        for (int i = begin; i < end; ++i) {
            if (i > begin && stock[i] <= stock[i-1]) return -1;
            p[i] = 256 * poly + stock[i];
        }
        begin = end;
    }
    for (int i = begin; i < 80; ++i) if (stock[i]) return -1;
    return begin;
}
void write_stock(const Positions& p, int n, Byte* stock) {
    std::memset(stock, 0, 84);
    int i = 0;
    for (int poly = 0; poly < 4; ++poly) {
        while (i < n && p[i] / 256 == poly) {
            stock[i] = Byte(p[i] % 256);
            ++i;
        }
        stock[80 + poly] = Byte(i);
    }
}
void rank_set(const Positions& p, int n, Byte* out) {
    Num rank = offset[n];
    for (int i = 0; i < n; ++i) add(rank, choose[p[i]][i+1]);
    for (int j = 0; j < 51; ++j) out[j] = Byte(rank[j/8] >> (8*(j%8)));
}
int unrank(const Byte* in, Positions& p) {
    Num rank{};
    for (int j = 0; j < 51; ++j) rank[j/8] |= uint64_t(in[j]) << (8*(j%8));
    if (!less(rank, offset[81])) return -1;
    int n = 0;
    while (!less(rank, offset[n+1])) ++n;
    subtract(rank, offset[n]);
    int upper = 1023;
    for (int i = n; i >= 1; --i) {
        int lo = i-1, hi = upper;
        while (lo < hi) {
            int mid = (lo + hi + 1)/2;
            if (less(rank, choose[mid][i])) hi = mid-1;
            else lo = mid;
        }
        p[i-1] = lo;
        subtract(rank, choose[lo][i]);
        upper = lo-1;
    }
    return n;
}
int gap_bytes(const Positions& p, int n) {
    int bits = 0, prev = -1;
    for (int i = 0; i < n; ++i) {
        int gap = p[i] - prev - 1;
        bits += 4 + gap/8;
        prev = p[i];
    }
    return (bits + 7)/8;
}
void set_bit(Byte* out, int i) { out[i/8] |= Byte(1u << (7-i%8)); }
int bit(const Byte* in, int i) { return (in[i/8] >> (7-i%8)) & 1; }
void write_gaps(const Positions& p, int n, Byte* out, int bytes) {
    std::memset(out, 0, bytes);
    int cursor = 0, prev = -1;
    for (int i = 0; i < n; ++i) {
        int gap = p[i] - prev - 1;
        cursor += gap/8;
        set_bit(out, cursor++);
        for (int b = 2; b >= 0; --b) {
            if ((gap >> b) & 1) set_bit(out, cursor);
            ++cursor;
        }
        prev = p[i];
    }
}
int read_gaps(const Byte* in, int bytes, Positions& p) {
    int cursor = 0, n = 0, prev = -1, end = 8*bytes;
    while (cursor < end) {
        int start = cursor;
        while (cursor < end && !bit(in, cursor)) ++cursor;
        if (cursor == end) return cursor-start <= 7 ? n : -1;
        int q = cursor-start;
        ++cursor;
        if (end-cursor < 3 || n == 80) return -1;
        int r = 0;
        for (int j = 0; j < 3; ++j) r = 2*r + bit(in, cursor++);
        prev += 1 + 8*q + r;
        if (prev >= 1024) return -1;
        p[n++] = prev;
    }
    return n;
}
}
extern "C" size_t init_tables() {
    choose[0][0][0] = 1;
    for (int row = 1; row <= 1024; ++row) {
        choose[row][0][0] = 1;
        for (int k = 1; k <= std::min(row, 80); ++k) {
            choose[row][k] = choose[row-1][k-1];
            add(choose[row][k], choose[row-1][k]);
        }
    }
    for (int k = 0; k <= 80; ++k) {
        offset[k+1] = offset[k];
        add(offset[k+1], choose[1024][k]);
    }
    return sizeof(choose) + sizeof(offset);
}
extern "C" int encode_tail(const Byte* stock, int adaptive, Byte* out) {
    Positions p;
    int n = read_stock(stock, p);
    if (n < 0) return -1;
    if (adaptive) {
        int bytes = gap_bytes(p, n);
        if (bytes < 51) { write_gaps(p, n, out, bytes); return bytes; }
    }
    rank_set(p, n, out);
    return 51;
}
extern "C" int decode_tail(const Byte* in, int len, int adaptive, Byte* stock) {
    Positions p;
    int n;
    if (len == 51) {
        n = unrank(in, p);
        if (n < 0 || (adaptive && gap_bytes(p, n) < 51)) return -1;
    } else {
        if (!adaptive || len < 0 || len > 50) return -1;
        n = read_gaps(in, len, p);
        if (n < 0) return -1;
    }
    write_stock(p, n, stock);
    return 84;
}
'''


def require(condition, message):
    if not condition:
        raise AssertionError(message)


class Codec:
    def __init__(self, directory):
        src = directory / 'hint.cc'
        lib = directory / 'hint.so'
        src.write_text(CPP, encoding='ascii')
        subprocess.run(['g++', '-O3', '-std=c++17', '-shared', '-fPIC', str(src), '-o', str(lib)], check=True)
        self.native = ct.CDLL(str(lib))
        self.native.init_tables.argtypes = []
        self.native.init_tables.restype = ct.c_size_t
        self.table_bytes = self.native.init_tables()
        self.enc = self.native.encode_tail
        self.dec = self.native.decode_tail
        self.enc.argtypes = [ct.c_char_p, ct.c_int, ct.c_void_p]
        self.dec.argtypes = [ct.c_char_p, ct.c_int, ct.c_int, ct.c_void_p]
        self.enc.restype = self.dec.restype = ct.c_int
        self.encoded = ct.create_string_buffer(51)
        self.decoded = ct.create_string_buffer(84)

    def encode(self, stock, adaptive):
        require(len(stock) == 84, 'stock hint length')
        size = self.enc(stock, adaptive, self.encoded)
        require(0 <= size <= 51, 'invalid stock tail')
        return self.encoded.raw[:size]

    def decode(self, wire, adaptive):
        size = self.dec(wire, len(wire), adaptive, self.decoded)
        require(size == 84, 'invalid relay tail')
        return self.decoded.raw


def stock_tail(positions):
    body = bytes(p % 256 for p in positions)
    ends = bytes(sum(p < end for p in positions) for end in (256, 512, 768, 1024))
    return body.ljust(80, b'\x00') + ends


def oracle(positions):
    k = len(positions)
    rank = sum(math.comb(1024, i) for i in range(k))
    rank += sum(math.comb(p, i) for i, p in enumerate(positions, 1))
    fixed = rank.to_bytes(51, 'little')
    bits = ''
    prev = -1
    for p in positions:
        q, r = divmod(p-prev-1, 8)
        bits += '0'*q + '1' + format(r, '03b')
        prev = p
    bits += '0' * (-len(bits) % 8)
    gaps = bytes(int(bits[i:i+8], 2) for i in range(0, len(bits), 8))
    return fixed, gaps if len(gaps) < FIXED else fixed


def check_vectors(codec):
    rng = random.Random(1780)
    cases = []
    for k in range(81):
        cases.extend([list(range(k)), list(range(1024-k, 1024)), sorted(rng.sample(range(1024), k))])
    # For 80 positions, varying the first gap alone reaches both sides of the switch.
    cases.extend(list(range(start, start+80)) for start in range(0, 945, 8))
    lengths = set()
    for positions in cases:
        tail = stock_tail(positions)
        expected = oracle(positions)
        for mode, wire in enumerate(expected):
            require(codec.encode(tail, mode) == wire, 'encoder differs from independent oracle')
            require(codec.decode(wire, mode) == tail, 'tail round trip')
        lengths.add(len(expected[1]))
        if len(expected[1]) < FIXED:
            require(codec.dec(expected[0], FIXED, 1, codec.decoded) < 0, 'duplicate fixed encoding')
    require({0, 49, 50, 51} <= lengths, 'switch boundary coverage')
    first_invalid_rank = sum(math.comb(1024, k) for k in range(81)).to_bytes(51, 'little')
    for wire in (b'\x00', b'\x01', first_invalid_rank, bytes(52)):
        require(codec.dec(wire, len(wire), 1, codec.decoded) < 0, 'malformed tail accepted')
    return len(cases)


def frame(signature):
    require(253 <= len(signature) <= 65535, 'unexpected CompactSize range')
    return b'\xfd' + len(signature).to_bytes(2, 'little') + signature


def receive(item, mode, codec):
    size = int.from_bytes(item[1:3], 'little')
    require(item[:1] == b'\xfd' and size == len(item)-3 and size >= 253, 'item framing')
    body = item[3:]
    if mode == 0:
        require(len(body) == 2420, 'stock length')
        return body
    require(PREFIX <= len(body) <= PREFIX + FIXED, 'relay length')
    return body[:PREFIX] + codec.decode(body[PREFIX:], mode == 2)


def run(codec):
    vectors = check_vectors(codec)
    rows, corpus = [], []
    fallback = 0
    with oqs.Signature('ML-DSA-44') as verifier:
        for key in range(8):
            with oqs.Signature('ML-DSA-44') as signer:
                pk = signer.generate_keypair()
                for sample in range(24):
                    msg = hashlib.sha256(f'Sitoshi/MLDSA44/relay/{key}/{sample}'.encode()).digest()
                    stock = signer.sign(msg)
                    require(len(stock) == 2420, 'unexpected liboqs signature size')
                    tail = stock[PREFIX:]
                    positions = []
                    begin = 0
                    for poly, end in enumerate(tail[80:]):
                        positions.extend(256*poly + x for x in tail[begin:end])
                        begin = end
                    require(stock_tail(positions) == tail, 'noncanonical liboqs hint')
                    fixed, adaptive = oracle(positions)
                    require((codec.encode(tail, 0), codec.encode(tail, 1)) == (fixed, adaptive), 'live oracle mismatch')
                    items = tuple(map(frame, (stock, stock[:PREFIX]+fixed, stock[:PREFIX]+adaptive)))
                    for mode, item in enumerate(items):
                        require(receive(item, mode, codec) == stock, 'full signature restoration')
                    require(verifier.verify(msg, stock, pk), 'stock verification')
                    fallback += int(len(adaptive) == FIXED)
                    rows.append({'key_index': key, 'sample': sample, 'signature_sha256': hashlib.sha256(stock).hexdigest(), 'stock_hint_hex': tail.hex(), 'hint_count': len(positions), 'framed_bytes': list(map(len, items))})
                    corpus.append((pk, msg, items))

        def verify_batch(mode, order):
            accepted = 0
            start = time.thread_time_ns()
            for i in order:
                pk, msg, items = corpus[i]
                accepted += verifier.verify(msg, receive(items[mode], mode, codec), pk)
            elapsed = time.thread_time_ns() - start
            require(accepted == len(order), 'liboqs verification batch')
            return elapsed

        rng = random.Random(1781)
        order = list(range(len(corpus)))
        for mode in range(3):
            verify_batch(mode, order)
        orders = list(itertools.permutations(range(3))) * 2
        rng.shuffle(orders)
        raw = []
        for modes in orders:
            rng.shuffle(order)
            times = [0]*3
            for mode in modes:
                times[mode] = verify_batch(mode, order)
            raw.append({'mode_order': modes, 'batch_thread_cpu_ns': times})
    require(len(raw) == TRIALS, 'unbalanced timing design')
    savings = [r['framed_bytes'][1] - r['framed_bytes'][2] for r in rows]
    return {'status': 'PASS', 'algorithm': 'ML-DSA-44', 'modes': ['stock', 'fixed_colex', 'adaptive_rice3_or_fixed'], 'synthetic_cases': vectors, 'keys': 8, 'live_signatures': len(rows), 'fixed_fallback_count': fallback, 'adaptive_bytes_saved_vs_fixed': {'minimum': min(savings), 'median': statistics.median(savings), 'maximum': max(savings), 'total': sum(savings)}, 'median_receive_verify_ns_per_signature': [statistics.median(r['batch_thread_cpu_ns'][m] for r in raw)/len(rows) for m in range(3)], 'median_paired_adaptive_over_stock': statistics.median(r['batch_thread_cpu_ns'][2]/r['batch_thread_cpu_ns'][0] for r in raw), 'median_paired_adaptive_over_fixed': statistics.median(r['batch_thread_cpu_ns'][2]/r['batch_thread_cpu_ns'][1] for r in raw), 'native_shared_rank_tables_bytes': codec.table_bytes, 'cpu_affinity': sorted(os.sched_getaffinity(0)), 'host': platform.uname()._asdict(), 'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0], 'liboqs_version': oqs.oqs_version() if hasattr(oqs, 'oqs_version') else None, 'native_source_sha256': hashlib.sha256(CPP.encode()).hexdigest(), 'raw_trials': raw, 'rows': rows, 'scope': 'Resident length-prefixed signature items through liboqs verification. Batch CPU includes Python framing, copies and foreign function calls. Native rank table initialization, signing, network transport, peer negotiation and Bitcoin script execution are outside the interval. Fixed-rank interoperability with Turn 1778 is untested. Framed byte counts apply to a negotiated relay format. Consensus uses the restored stock signature.'}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as directory:
        result = run(Codec(Path(directory)))
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf8', dir=DATA.parent, delete=False) as out:
        pending = Path(out.name)
        try:
            json.dump(result, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(pending.read_bytes())['status'] == 'PASS', 'dataset readback')
        os.replace(pending, DATA)
    finally:
        pending.unlink(missing_ok=True)
    summary = {k: v for k, v in result.items() if k not in ('rows', 'raw_trials', 'host', 'scope')}
    summary.update(dataset=str(DATA.relative_to(ROOT)), dataset_sha256=hashlib.sha256(DATA.read_bytes()).hexdigest())
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
