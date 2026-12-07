"""Compare lossless relay encodings of FIPS 204 ML-DSA-44 signatures.

Run from any directory with the pod's Python and C++ compiler. With no arguments,
write a public, independently replayable dataset after a fresh-process check.
--replay FILE verifies its records, encodings, item lengths and timing arithmetic.
"""
import argparse
import ctypes as ct
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'mldsa44_remaining_hint_relay.json'
NATIVE, PREFIX, OMEGA = 2420, 2336, 80
N = 96
SCALE, LOWER = 4096, 1 << 23
MODES = ('original', 'trim', 'elias_fano_fixed_universe', 'remaining_count_rans')

CPP = r'''
#include <cstddef>
#include <cstdint>
#include <cstring>
using Byte = unsigned char;
constexpr unsigned prefix = 2336, siglen = 2420, lower = 1u << 23;

struct Hints {
    Byte* bytes;
    unsigned count = 0, counts[4] = {};
    int previous = -1;
    bool put(unsigned position) {
        if (position >= 1024 || int(position) <= previous || count == 80) return false;
        previous = int(position);
        bytes[count++] = Byte(position & 255);
        ++counts[position >> 8];
        return true;
    }
    void finish() {
        unsigned end = 0;
        for (unsigned i = 0; i < 4; ++i) bytes[80+i] = Byte(end += counts[i]);
    }
};

bool decode_ef(const Byte* p, size_t size, unsigned k, Hints& h) {
    if (!k) return !size;
    unsigned l = 0;
    while ((2u << l) <= 1024/k) ++l;
    unsigned highbits = (1023u >> l) + k, total = k*l + highbits;
    if (size != (total+7)/8) return false;
    if ((total & 7) && (p[size-1] >> (total & 7))) return false;
    auto bit = [&](unsigned i) { return (p[i/8] >> (i%8)) & 1u; };
    for (unsigned j = 0; j < highbits; ++j) {
        if (!bit(k*l+j)) continue;
        unsigned i = h.count, lo = 0;
        if (i >= k) return false;
        for (unsigned b = 0; b < l; ++b) lo |= bit(i*l+b) << b;
        if (!h.put(((j-i) << l) | lo)) return false;
    }
    return h.count == k;
}

bool decode_ans(const Byte* p, size_t size, unsigned k, Hints& h) {
    if (size < 4) return false;
    uint32_t x = (uint32_t(p[0]) << 24) | (uint32_t(p[1]) << 16) |
                 (uint32_t(p[2]) << 8) | p[3];
    if (x < lower || x >= lower*256u) return false;
    size_t cursor = 4;
    for (unsigned pos = 0; pos < 1024 && k; ++pos) {
        unsigned left = 1024-pos;
        bool one = true;
        if (k != left) {
            unsigned f1 = (4096*k + left/2)/left, f0 = 4096-f1;
            unsigned slot = x & 4095u;
            one = slot >= f0;
            x = (one ? f1 : f0)*(x >> 12) + (one ? slot-f0 : slot);
            while (x < lower) {
                if (cursor == size) return false;
                x = (x << 8) | p[cursor++];
            }
        }
        if (one) { if (!h.put(pos)) return false; --k; }
    }
    return !k && x == lower && cursor == size;
}

bool decode(unsigned mode, const Byte* p, size_t size, Byte* out) {
    if (mode == 0) {
        if (size != siglen) return false;
        std::memcpy(out, p, siglen);
        return true;
    }
    if (size < prefix+1) return false;
    std::memcpy(out, p, prefix);
    std::memset(out+prefix, 0, 84);
    p += prefix; size -= prefix;
    Hints h{out+prefix};
    if (mode == 1) {
        if (size < 4 || size != 4u+p[3] || p[3] > 80) return false;
        for (unsigned row = 0; row < 4; ++row) {
            if (p[row] < h.count || p[row] > p[3]) return false;
            while (h.count < p[row]) if (!h.put(row*256+p[4+h.count])) return false;
        }
    } else {
        unsigned k = *p++;
        if (k > 80) return false;
        --size;
        if (mode == 2) { if (!decode_ef(p,size,k,h)) return false; }
        else if (mode == 3) { if (!decode_ans(p,size,k,h)) return false; }
        else return false;
        if (h.count != k) return false;
    }
    h.finish();
    return true;
}

extern "C" int panel(unsigned mode, const Byte* data, size_t size,
                      const uint32_t* offsets, unsigned count, Byte* out) {
    if (offsets[0] || offsets[count] != size) return 0;
    for (unsigned i = 0; i < count; ++i) {
        if (offsets[i+1] < offsets[i] || offsets[i+1] > size) return 0;
        if (!decode(mode, data+offsets[i], offsets[i+1]-offsets[i], out+i*siglen)) return 0;
    }
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compile_decoder(tmp):
    src, lib = tmp / 'decoder.cpp', tmp / 'decoder.so'
    src.write_text(CPP, encoding='utf-8')
    subprocess.run(['c++', '-O3', '-std=c++17', '-shared', '-fPIC', str(src), '-o', str(lib)], check=True)
    dll = ct.CDLL(str(lib))
    dll.panel.argtypes = [ct.c_uint, ct.c_void_p, ct.c_size_t, ct.POINTER(ct.c_uint32), ct.c_uint, ct.c_void_p]
    dll.panel.restype = ct.c_int
    return dll


def hint_field(positions):
    require(len(positions) <= OMEGA and positions == sorted(set(positions)), 'positions')
    require(all(0 <= x < 1024 for x in positions), 'position outside universe')
    ends = bytes(sum(x < limit for x in positions) for limit in (256, 512, 768, 1024))
    return bytes(x % 256 for x in positions).ljust(OMEGA, b'\0') + ends


def split(sig):
    require(len(sig) == NATIVE, 'ML-DSA-44 signature length')
    field = sig[PREFIX:]
    start, pos = 0, []
    for row, end in enumerate(field[80:]):
        require(start <= end <= OMEGA, 'hint endpoints')
        pos.extend(256*row + x for x in field[start:end])
        start = end
    require(hint_field(pos) == field, 'noncanonical hint field')
    return pos


def ef(pos):
    k = len(pos)
    if not k:
        return b'\0'
    l = (1024//k).bit_length()-1
    bits = 0
    for i, x in enumerate(pos):
        bits |= (x % (1 << l)) << (i*l)
        bits |= 1 << (k*l+(x >> l)+i)
    width = (k*l + (1023 >> l) + k + 7)//8
    return bytes([k]) + bits.to_bytes(width, 'little')


def ans(pos):
    # Walk backward so that k/left is the same suffix fraction the decoder sees.
    occupied = set(pos)
    state, k = LOWER, 0
    flushed = bytearray()
    for index in range(1023, -1, -1):
        left = 1024-index
        one = index in occupied
        k += one
        if k == 0 or k == left:
            continue
        f1 = (SCALE*k + left//2)//left
        freq, start = (f1, SCALE-f1) if one else (SCALE-f1, 0)
        threshold = ((LOWER//SCALE) << 8)*freq
        while state >= threshold:
            flushed.append(state & 255)
            state >>= 8
        state = (state//freq)*SCALE + state%freq + start
    return bytes([k]) + state.to_bytes(4, 'big') + flushed[::-1]


def variants(sig):
    pos = split(sig)
    prefix = sig[:PREFIX]
    return (sig, prefix + sig[-4:] + sig[PREFIX:PREFIX+len(pos)], prefix + ef(pos), prefix + ans(pos))


class Panel:
    def __init__(self, frames):
        offsets = [0]
        for frame in frames:
            offsets.append(offsets[-1]+len(frame))
        self.count = len(frames)
        self.data = b''.join(frames)
        self.offsets = (ct.c_uint32 * len(offsets))(*offsets)
        self.out = ct.create_string_buffer(self.count*NATIVE)

    def run(self, dll, mode):
        return dll.panel(mode, self.data, len(self.data), self.offsets, self.count, self.out)


def conformance(dll):
    rng = random.Random(2430)
    signatures = []
    for k in range(81):
        for pos in (list(range(k)), list(range(1024-k, 1024)), sorted(rng.sample(range(1024), k))):
            signatures.append(bytes(PREFIX)+hint_field(pos))
    frames = list(zip(*(variants(s) for s in signatures)))
    for m, group in enumerate(frames):
        p = Panel(group)
        require(p.run(dll, m) and p.out.raw == b''.join(signatures), 'count-grid reconstruction')
        for altered in (group[-1][:-1], group[-1]+b'\0'):
            require(not Panel([altered]).run(dll, m), 'accepted wrong frame length')
    for tail in (b'\x51'+LOWER.to_bytes(4,'big'), b'\0'+bytes(4), b'\0'+(LOWER+1).to_bytes(4,'big')):
        require(not Panel([bytes(PREFIX)+tail]).run(dll, 3), 'accepted invalid count or rANS state')


def digest(i, pk):
    return hashlib.sha256(b'Sitoshi/MLDSA44/hint-relay/v1\0'+i.to_bytes(4,'big')+pk).digest()


def fresh():
    rows = []
    for i in range(N):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            rows.append({'pk': pk.hex(), 'sig': signer.sign(digest(i, pk)).hex()})
    return rows


def item(body):
    require(253 <= len(body) <= 65535, 'CompactSize range')
    return b'\xfd' + len(body).to_bytes(2,'little') + body


def records_hash(rows):
    return hashlib.sha256(b''.join(bytes.fromhex(r['pk'])+bytes.fromhex(r['sig']) for r in rows)).hexdigest()


def inspect(rows, dll):
    require(len(rows) == N and len({r['pk'] for r in rows}) == N, 'independent public key count')
    keys = [bytes.fromhex(r['pk']) for r in rows]
    require(all(len(k) == 1312 for k in keys), 'ML-DSA-44 public key length')
    sigs = [bytes.fromhex(r['sig']) for r in rows]
    groups = list(zip(*(variants(s) for s in sigs)))
    panels = [Panel(group) for group in groups]
    sizes = {}
    with oqs.Signature('ML-DSA-44') as verifier:
        for m, (group, panel) in enumerate(zip(groups, panels)):
            require(panel.run(dll, m) and panel.out.raw == b''.join(sigs), 'signed record reconstruction')
            output = panel.out.raw
            for i, pk in enumerate(keys):
                restored = output[i*NATIVE:(i+1)*NATIVE]
                require(verifier.verify(digest(i,pk), restored, pk), 'stock verification')
            sizes[MODES[m]] = {
                'body_bytes': [len(s) for s in group],
                'signature_item_bytes_total': sum(len(item(s)) for s in group),
                'signature_plus_disclosed_key_item_bytes_total': sum(len(item(s))+len(item(pk)) for s,pk in zip(group,keys)),
            }
        require(not verifier.verify(digest(1,keys[0]), sigs[0], keys[0]), 'payment binding control')
    counts = [len(split(s)) for s in sigs]
    # Fixed-width subset rank given k, rounded separately for each payment.
    floor = [1+((math.comb(1024,k)-1).bit_length()+7)//8 for k in counts]
    return panels, {'modes': sizes, 'hint_counts': counts, 'fixed_width_subset_rank_bytes_including_count': floor}


def measure(panels, dll):
    raw = []
    for order in timing_orders():
        sample = {}
        for m in order:
            p = panels[m]
            require(p.run(dll,m), 'warmup')
            start = time.thread_time_ns()
            for _ in range(8):
                require(p.run(dll,m), 'timed decode')
            sample[MODES[m]] = time.thread_time_ns()-start
        raw.append(sample)
    return raw


def timing_orders():
    # Each decoder occupies each ordinal position once per four rounds.
    base = (0,1,3,2)
    return [[(x+i)%4 for x in base] for i in range(4)]*3


def summary(sizes, raw):
    require(len(raw) == 12 and all(set(row) == set(MODES) and all(type(t) is int and t > 0 for t in row.values()) for row in raw), 'timing panel shape')
    totals = {m:sizes['modes'][m]['signature_item_bytes_total'] for m in MODES}
    return {'signed_payments': N, 'signature_item_bytes_total': totals,
            'rans_bytes_saved_vs_ef': totals[MODES[2]]-totals[MODES[3]],
            'rans_bytes_saved_vs_trim': totals[MODES[1]]-totals[MODES[3]],
            'median_warm_thread_ns_per_signature': {m:statistics.median(r[m]/(8*N) for r in raw) for m in MODES}}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', type=Path)
    replay = parser.parse_args().replay
    with tempfile.TemporaryDirectory() as directory:
        dll = compile_decoder(Path(directory))
        conformance(dll)
        if replay:
            d = json.loads(replay.read_text(encoding='utf-8'))
            require(d['schema'] == 1 and records_hash(d['records']) == d['records_sha256'], 'corpus identity')
            _, sizes = inspect(d['records'], dll)
            require(sizes == d['wire'] and summary(sizes,d['panel_thread_ns']) == d['summary'], 'receipt mismatch')
            print(json.dumps({'status':'PASS','replayed':d['records_sha256'],'stock_verifications':len(MODES)*N}))
            return
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0,{cpu})
        require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
        rows = fresh()
        panels, sizes = inspect(rows, dll)
        raw = measure(panels,dll)
        d = {'schema':1, 'machine':platform.machine(), 'cpu_affinity':[cpu], 'python':platform.python_version(),
             'compiler':subprocess.check_output(['c++','--version'],text=True).splitlines()[0],
             'liboqs':oqs.oqs_version(), 'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             'records':rows, 'records_sha256':records_hash(rows), 'wire':sizes, 'panel_thread_ns':raw,
             'orders':[[MODES[i] for i in order] for order in timing_orders()], 'passes_per_panel':8,
             'summary':summary(sizes,raw),
             'scope':'Synthetic payment digests. Relay mode agreed out of band. Sizes cover CompactSize-framed signature and optional public key only. EF is the fixed-universe layout defined here. Timing includes a full signature copy and one Python/native call per panel pass. Transaction parsing, cryptographic verification and network negotiation are outside the timer. Consensus receives the original signature.'}
        DATA.parent.mkdir(parents=True,exist_ok=True)
        with tempfile.NamedTemporaryFile('w',dir=DATA.parent,encoding='utf-8',delete=False) as f:
            tmp = Path(f.name)
            try:
                json.dump(d,f,separators=(',',':'),allow_nan=False)
                f.flush()
                os.fsync(f.fileno())
            except BaseException:
                tmp.unlink(missing_ok=True)
                raise
        try:
            subprocess.run([sys.executable,str(Path(__file__).resolve()),'--replay',str(tmp)],check=True)
            os.replace(tmp,DATA)
        finally:
            tmp.unlink(missing_ok=True)
        print(json.dumps({'status':'PASS','dataset':str(DATA.relative_to(ROOT)),**d['summary']}))


if __name__ == '__main__':
    main()
