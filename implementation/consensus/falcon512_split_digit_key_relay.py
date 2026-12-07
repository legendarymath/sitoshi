"""Compare two fixed-width relay encodings of stock Falcon-512 public keys.

Each 17-byte record holds ten coefficients. The radix control stores two
five-coefficient ranks, each in 68 bits. The split encoding stores two selectors
and ten 12-bit fields. A selector below 243 encodes five ternary high digits.
Selectors 243..247 name the first coefficient equal to 12288. Its otherwise
zero low field stores the other four high digits, two bits each. This also
handles multiple occurrences of 12288. The final two coefficients use one
four-byte record in both formats. A typed Falcon field supplies the algorithm.
The receipt separately counts a one-byte format selector for standalone relay.

Run from the repository root on the Core pod. No private keys are archived.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import random
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

Q = 12289
ALG = 'Falcon-padded-512'
NKEYS = 64
ROUNDS = 12
REPEATS = 16
WIRE = 871
STOCK = 897
MODES = ('radix', 'split')
ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks/falcon512_split_digit_key_relay.json'
FLAGS = ['-std=c++17', '-O3', '-DNDEBUG', '-fPIC', '-shared']

CPP = r'''
#include <array>
#include <cstddef>
#include <cstdint>
using Byte = uint8_t;
using Word = uint16_t;
constexpr unsigned q = 12289;
using Table = std::array<std::array<Byte, 5>, 243>;
constexpr Table make_table() {
    Table t{};
    for (unsigned i = 0; i < t.size(); ++i) {
        unsigned digits = i;
        for (auto &v : t[i]) { v = digits % 3; digits /= 3; }
    }
    return t;
}
constexpr auto table = make_table();

bool expand_five(unsigned selector, Word *v) {
    if (selector < table.size()) {
        for (int j = 0; j < 5; ++j) v[j] |= Word(table[selector][j]) << 12;
        return true;
    }
    if (selector >= 248) return false;
    const int pivot = int(selector) - 243;
    unsigned high = v[pivot];
    if (high > 255) return false;
    for (int j = 0; j < 5; ++j) {
        if (j == pivot) { v[j] = q - 1; continue; }
        const unsigned digit = high & 3;
        high >>= 2;
        if (digit == 3 && (j < pivot || v[j] != 0)) return false;
        v[j] |= Word(digit) << 12;
    }
    return true;
}

bool split_ten(const Byte *p, Word *v) {
    for (int j = 0; j < 5; ++j) {
        const Byte *b = p + 2 + 3*j;
        v[2*j] = (unsigned(b[0]) << 4) | (b[1] >> 4);
        v[2*j+1] = ((b[1] & 15u) << 8) | b[2];
    }
    return expand_five(p[0], v) && expand_five(p[1], v + 5);
}

bool radix_five(unsigned top, const Byte *p, Word *v) {
    uint64_t low = 0;
    for (int j = 0; j < 8; ++j) low = (low << 8) | p[j];
    using Wide = unsigned __int128;
    const Wide rank = (Wide(top) << 64) | low;
    uint64_t rest = uint64_t(rank / q);
    v[0] = Word(rank - Wide(rest)*q);
    for (int j = 1; j < 4; ++j) { v[j] = rest % q; rest /= q; }
    if (rest >= q) return false;
    v[4] = Word(rest);
    return true;
}

bool radix_ten(const Byte *p, Word *v) {
    return radix_five(p[0] >> 4, p+1, v) && radix_five(p[0] & 15, p+9, v+5);
}

template<bool split>
bool decode_one(const Byte *p, Byte *out) {
    std::array<Word, 512> v;
    for (int j = 0; j < 51; ++j, p += 17) {
        Word *dst = v.data() + 10*j;
        if (!(split ? split_ten(p, dst) : radix_ten(p, dst))) return false;
    }
    uint32_t t = 0;
    for (int j = 0; j < 4; ++j) t = (t << 8) | p[j];
    v[510] = t >> 18;
    v[511] = (t >> 4) & 16383;
    if ((t & 15) || v[510] >= q || v[511] >= q) return false;
    *out++ = 9;
    for (int j = 0; j < 512; j += 4) {
        uint64_t bits = 0;
        for (int k = 0; k < 4; ++k) bits = (bits << 14) | v[j+k];
        for (int k = 6; k >= 0; --k) { out[k] = Byte(bits); bits >>= 8; }
        out += 7;
    }
    return true;
}

extern "C" int decode(unsigned mode, const Byte *p, size_t size,
                      Byte *out, size_t out_size, size_t count) {
    if (mode > 1 || !count || size % 871 || size/871 != count ||
        out_size % 897 || out_size/897 != count) return 0;
    for (size_t i = 0; i < count; ++i, p += 871, out += 897) {
        if (!(mode ? decode_one<true>(p, out) : decode_one<false>(p, out))) return 0;
    }
    return 1;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def native(directory):
    src = Path(directory) / 'decode.cpp'
    lib = Path(directory) / 'decode.so'
    src.write_text(CPP)
    subprocess.run(['c++', *FLAGS, str(src), '-o', str(lib)], check=True)
    api = ct.CDLL(str(lib)).decode
    api.argtypes = [ct.c_uint, ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t, ct.c_size_t]
    api.restype = ct.c_int
    return api


def stock_key(v):
    require(len(v) == 512 and all(0 <= x < Q for x in v), 'invalid coefficient vector')
    bits = 0
    for x in v:
        bits = (bits << 14) | x
    return bytes([9]) + bits.to_bytes(896, 'big')


def coefficients(pk):
    require(len(pk) == STOCK and pk[0] == 9, 'stock public key framing')
    bits = int.from_bytes(pk[1:], 'big')
    v = [(bits >> (14*j)) & 16383 for j in reversed(range(512))]
    require(stock_key(v) == pk, 'stock reserialization')
    return v


def split_five(group):
    low = [x & 4095 for x in group]
    if Q-1 not in group:
        return sum((x >> 12)*3**j for j, x in enumerate(group)), low
    pivot = group.index(Q-1)
    others = group[:pivot] + group[pivot+1:]
    low[pivot] = sum((x >> 12) << (2*j) for j, x in enumerate(others))
    return 243+pivot, low


def encode(v, mode):
    wire = bytearray()
    for i in range(0, 510, 10):
        groups = [v[i:i+5], v[i+5:i+10]]
        if mode == 'radix':
            a, b = [sum(x*Q**j for j, x in enumerate(g)) for g in groups]
            wire.append(((a >> 64) << 4) | (b >> 64))
            for rank in (a, b):
                wire.extend((rank & ((1 << 64)-1)).to_bytes(8, 'big'))
        else:
            (a, first), (b, second) = map(split_five, groups)
            wire.extend([a, b])
            packed = 0
            for x in first+second:
                packed = (packed << 12) | x
            wire.extend(packed.to_bytes(15, 'big'))
    wire.extend(((v[510] << 18) | (v[511] << 4)).to_bytes(4, 'big'))
    require(len(wire) == WIRE, 'encoded length')
    return bytes(wire)


def one(api, wire, mode):
    out = ct.create_string_buffer(STOCK)
    if api(MODES.index(mode), wire, len(wire), out, STOCK, 1):
        return out.raw
    return None


def controls(api):
    # Cycle all 4^5 high-digit tuples through BOTH selector positions. Use
    # several tuples per key and an independently packed expected stock key.
    tuples = list(itertools.product(range(4), repeat=5))
    seen = [set(), set()]
    for start in range(0, len(tuples), 51):
        v = []
        for j in range(51):
            for side in range(2):
                d = tuples[(start+j+side*503) % len(tuples)]
                seen[side].add(d)
                v.extend(12288 if h == 3 else (h << 12) | ((j*311+k*17+side) & 4095) for k, h in enumerate(d))
        v.extend([0, 12288])
        for mode in MODES:
            require(one(api, encode(v, mode), mode) == stock_key(v), 'synthetic tuple replay')
    require(all(len(s) == 1024 for s in seen), 'tuple coverage')
    bad = []
    zero = bytes(WIRE)
    for mode in MODES:
        bad.extend((mode, w) for w in (zero[:-1], zero+b'\0', zero[:-1]+b'\1', zero[:-4]+(Q << 18).to_bytes(4, 'big'), zero[:-4]+(Q << 4).to_bytes(4, 'big')))
    for pos in range(2):
        for selector in range(248, 256):
            w = bytearray(zero)
            w[pos] = selector
            bad.append(('split', bytes(w)))
        # First unrepresentable radix rank, on each side independently.
        rank = Q**5
        w = bytearray(zero)
        w[0] = (rank >> 64) << (4 if pos == 0 else 0)
        offset = 1 + 8*pos
        w[offset:offset+8] = (rank & ((1 << 64)-1)).to_bytes(8, 'big')
        bad.append(('radix', bytes(w)))
    # Reserved metadata bits, an earlier exception, and a high digit 3 with
    # nonzero low bits all have to fail before a stock key is returned.
    for selector, low in [(243, [256,0,0,0,0]), (244, [0,3,0,0,0]), (243, [3,1,0,0,0])]:
        w = bytearray(zero)
        w[0] = selector
        x = 0
        for digit in low+[0]*5:
            x = (x << 12) | digit
        w[2:17] = x.to_bytes(15, 'big')
        bad.append(('split', bytes(w)))
    for mode, w in bad:
        require(one(api, w, mode) is None, 'noncanonical record accepted: '+mode)
    return {'high_digit_tuples_per_selector_position': list(map(len, seen)), 'rejected_records': len(bad)}


def message(i, pk):
    return hashlib.sha256(b'Sitoshi/FalconRelayKey/1\0'+i.to_bytes(4, 'big')+pk).digest()


def fixtures():
    rows = []
    for i in range(NKEYS):
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message(i, pk))
        v = coefficients(pk)
        rows.append({'pk': pk.hex(), 'signature': sig.hex(), **{m: encode(v, m).hex() for m in MODES}})
    return rows


def validate_keys(api, rows):
    require(len(rows) == NKEYS and len({r['pk'] for r in rows}) == NKEYS, 'distinct enrollment count')
    exceptional = 0
    with oqs.Signature(ALG) as verifier:
        for i, row in enumerate(rows):
            pk, sig = bytes.fromhex(row['pk']), bytes.fromhex(row['signature'])
            v = coefficients(pk)
            exceptional += sum(12288 in v[j:j+5] for j in range(0, 510, 5))
            msg = message(i, pk)
            require(len(sig) == 666, 'signature length')
            for mode in MODES:
                wire = bytes.fromhex(row[mode])
                require(wire == encode(v, mode), 'wire replay')
                restored = one(api, wire, mode)
                require(restored == pk and verifier.verify(msg, sig, restored), 'restored signature check')
            require(not verifier.verify(bytes([msg[0]^1])+msg[1:], sig, pk), 'message binding')
    return exceptional


def timed(api, rows):
    rng = random.Random(2554)
    order = list(range(NKEYS))
    samples = []
    for r in range(ROUNDS):
        rng.shuffle(order)
        expected = b''.join(bytes.fromhex(rows[i]['pk']) for i in order)
        pair = {}
        for mode in (MODES if r % 2 == 0 else MODES[::-1]):
            packet = b''.join(bytes.fromhex(rows[i][mode]) for i in order)
            out = ct.create_string_buffer(len(expected))
            args = (MODES.index(mode), packet, len(packet), out, len(expected), NKEYS)
            require(api(*args) == 1 and out.raw == expected, 'warm batch')
            accepted = 0
            start = time.thread_time_ns()
            for _ in range(REPEATS):
                accepted += api(*args)
            elapsed = time.thread_time_ns()-start
            require(accepted == REPEATS and out.raw == expected, 'timed batch')
            pair[mode] = elapsed
        samples.append(pair)
    return samples


def summarize(samples):
    require(len(samples) == ROUNDS and all(set(p) == set(MODES) and all(type(v) is int and v > 0 for v in p.values()) for p in samples), 'CPU samples')
    n = NKEYS*REPEATS
    diff = [p['split']-p['radix'] for p in samples]
    return {'stock_key_B': STOCK, 'typed_field_B': WIRE, 'with_one_format_byte_B': 1+WIRE, 'median_cpu_ns_per_key': {m: statistics.median(p[m] for p in samples)/n for m in MODES}, 'paired_median_split_minus_radix_ns_per_key': statistics.median(diff)/n, 'rounds_split_faster': sum(x < 0 for x in diff)}


def source_hash():
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def replay(api, data):
    require(data['schema'] == 'sit-falcon-split-digit-relay/1' and data['source_sha256'] == source_hash(), 'receipt identity')
    require(data['parameters'] == [NKEYS, ROUNDS, REPEATS], 'panel parameters')
    require(data['controls'] == controls(api), 'codec controls')
    require(data['exceptional_groups'] == validate_keys(api, data['rows']), 'signed corpus replay')
    require(data['summary'] == summarize(data['paired_thread_cpu_ns']), 'summary replay')


def measure(api):
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    checks = controls(api)
    rows = fixtures()
    exceptional = validate_keys(api, rows)
    samples = timed(api, rows)
    return {'schema': 'sit-falcon-split-digit-relay/1', 'source_sha256': source_hash(), 'parameters': [NKEYS, ROUNDS, REPEATS], 'host': {'machine': platform.machine(), 'kernel': platform.release(), 'cpu': cpu, 'compiler': subprocess.check_output(['c++', '--version'], text=True).splitlines()[0], 'flags': FLAGS, 'liboqs': str(oqs.oqs_version())}, 'controls': checks, 'rows': rows, 'exceptional_groups': exceptional, 'paired_thread_cpu_ns': samples, 'summary': summarize(samples), 'scope': 'Warm single-thread CPU time for checked conversion to the complete stock key. Key generation, transport, signature verification and Python encoding are outside timing. Both native paths use the same stock-key packer. The radix control uses native integer division and is distinct from the archived T2554 decoder.'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        api = native(directory)
        if not args.replay and not RECEIPT.exists():
            data = measure(api)
            with tempfile.NamedTemporaryFile(mode='w', dir=RECEIPT.parent, delete=False, suffix='.tmp') as f:
                tmp = Path(f.name)
            try:
                tmp.write_text(json.dumps(data, separators=(',', ':'))+'\n')
                replay(api, json.loads(tmp.read_text()))
                try:
                    os.link(tmp, RECEIPT)
                except FileExistsError:
                    pass
            finally:
                tmp.unlink(missing_ok=True)
        data = json.loads(RECEIPT.read_text())
        replay(api, data)
        print(json.dumps({'status': 'replay_passed', 'receipt': str(RECEIPT.relative_to(ROOT)), 'controls': data['controls'], 'exceptional_groups': data['exceptional_groups'], 'summary': data['summary']}))


if __name__ == '__main__':
    main()
