"""Measure fixed-header Falcon relay codecs against the same unmodified liboqs verifier."""
import base64
import ctypes as ct
import ctypes.util
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

import oqs


Q = 12289
DEGREE = 512
ALGORITHM = 'Falcon-padded-512'
KEY_BYTES = 897
SIG_BYTES = 666
MODES = (0, 5, 17)
KEY_LENGTH = {0: KEY_BYTES, 5: 872, 17: 871}
OWNERS = 64
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/falcon_first_use_radix17_relay.json'

# Each group is an unsigned base-q rank, least significant coefficient first.
# Adjacent ranks share bytes. The stock Falcon polynomial uses big-endian bits.
NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>

using byte = std::uint8_t;
constexpr unsigned q = 12289;
constexpr std::size_t stock_size = 897;

class RankReader {
    const byte* next;
    const byte* end;
    std::uint64_t reservoir = 0;
    unsigned available = 0;
public:
    RankReader(const byte* first, const byte* last) : next(first), end(last) {}
    bool take(unsigned width, std::uint32_t& result) {
        while (available < width) {
            if (next == end) return false;
            reservoir |= std::uint64_t(*next++) << available;
            available += 8;
        }
        result = std::uint32_t(reservoir & ((std::uint64_t(1) << width) - 1));
        reservoir >>= width;
        available -= width;
        return true;
    }
    bool canonical_end() const { return next == end && reservoir == 0; }
};

template<unsigned group, unsigned full_bits, std::size_t wire_size>
bool expand(const byte* wire, std::size_t len, byte* stock) {
    if (len != wire_size || wire[0] != 9) return false;
    RankReader reader(wire + 1, wire + len);
    stock[0] = 9;
    std::size_t out = 1;
    std::uint32_t reservoir = 0;
    unsigned available = 0;
    for (unsigned first = 0; first < 512; first += group) {
        const unsigned count = std::min(group, 512u - first);
        // Both partitions end in exactly two coefficients.
        unsigned bits = count == group ? full_bits : 28;
        std::array<std::uint32_t, (full_bits + 31) / 32> limbs{};
        unsigned used = 0;
        while (bits) {
            const unsigned width = std::min(bits, 32u);
            if (!reader.take(width, limbs[used++])) return false;
            bits -= width;
        }
        for (unsigned i = 0; i < count; ++i) {
            std::uint64_t rem = 0;
            for (unsigned k = used; k > 0; --k) {
                const std::uint64_t word = (rem << 32) | limbs[k - 1];
                limbs[k - 1] = std::uint32_t(word / q);
                rem = word % q;
            }
            while (used && !limbs[used - 1]) --used;
            reservoir = (reservoir << 14) | std::uint32_t(rem);
            available += 14;
            while (available >= 8) {
                available -= 8;
                stock[out++] = byte(reservoir >> available);
            }
        }
        if (used) return false;  // Rank was outside [0, q^count).
    }
    return out == stock_size && available == 0 && reader.canonical_end();
}

extern "C" int decode(int mode, const byte* wire, std::size_t len, byte* stock) {
    if (mode == 5) return expand<5, 68, 872>(wire, len, stock);
    if (mode == 17) return expand<17, 231, 871>(wire, len, stock);
    return 0;
}

using Verify = int (*)(const void*, const byte*, std::size_t, const byte*, std::size_t, const byte*);
extern "C" int batch(Verify verify, const void* alg, int mode, std::size_t count,
                     const byte* keys, const byte* messages, const byte* signatures) {
    if (mode != 0 && mode != 5 && mode != 17) return 0;
    const std::size_t stride = mode == 0 ? stock_size : (mode == 5 ? 872 : 871);
    std::array<byte, stock_size> restored;
    for (std::size_t i = 0; i < count; ++i) {
        const byte* key = keys + i * stride;
        if (mode) {
            if (!decode(mode, key, stride, restored.data())) return 0;
            key = restored.data();
        }
        if (verify(alg, messages + i * 32, 32, signatures + i * 666, 666, key) != 0) return 0;
    }
    return 1;
}
'''


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def stock_coefficients(key):
    require(len(key) == KEY_BYTES and key[0] == 9, 'stock Falcon header or length')
    number = int.from_bytes(key[1:], 'big')
    coeffs = [(number >> (14 * i)) & 16383 for i in reversed(range(DEGREE))]
    require(max(coeffs) < Q, 'noncanonical stock coefficient')
    return coeffs


def encode(key, group):
    coeffs = stock_coefficients(key)
    payload = offset = 0
    for first in range(0, DEGREE, group):
        digits = coeffs[first:first + group]
        rank = 0
        for digit in reversed(digits):
            rank = rank * Q + digit
        payload |= rank << offset
        offset += (Q ** len(digits) - 1).bit_length()
    return key[:1] + payload.to_bytes((offset + 7) // 8, 'little')


def load_libraries(tmp):
    source = tmp / 'codec.cpp'
    obj = tmp / 'codec.so'
    source.write_text(NATIVE, encoding='utf-8')
    flags = ['-std=c++11', '-O3', '-fPIC', '-shared']
    subprocess.run(['g++', *flags, str(source), '-o', str(obj)], check=True)
    native = ct.CDLL(str(obj))
    native.decode.argtypes = [ct.c_int, ct.c_char_p, ct.c_size_t, ct.c_void_p]
    native.decode.restype = ct.c_int
    native.batch.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_int, ct.c_size_t, ct.c_char_p, ct.c_char_p, ct.c_char_p]
    native.batch.restype = ct.c_int
    loaded = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        cols = line.split(maxsplit=5)
        if len(cols) == 6 and Path(cols[5]).name.split('.so')[0] == 'liboqs':
            loaded.add(cols[5])
    require(len(loaded) <= 1, 'ambiguous loaded liboqs versions')
    lib = ct.CDLL(next(iter(loaded)) if loaded else (ctypes.util.find_library('oqs') or 'liboqs.so'))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    compiler = subprocess.check_output(['g++', '--version'], text=True).splitlines()[0]
    return native, lib, {'compiler': compiler, 'flags': flags, 'liboqs': lib.OQS_version().decode()}


def restored(native, group, wire):
    destination = ct.create_string_buffer(KEY_BYTES)
    if native.decode(group, wire, len(wire), destination):
        return destination.raw
    return None


def codec_checks(native, stock, group):
    for value in (0, 1, Q - 1):
        polynomial = 0
        for _ in range(DEGREE):
            polynomial = (polynomial << 14) | value
        edge = bytes([9]) + polynomial.to_bytes(KEY_BYTES - 1, 'big')
        require(restored(native, group, encode(edge, group)) == edge, 'edge polynomial')
    wire = encode(stock, group)
    bits = (Q ** group - 1).bit_length()
    payload = int.from_bytes(wire[1:], 'little')
    tail_start = (DEGREE // group) * bits
    def frame(number):
        return wire[:1] + number.to_bytes(len(wire) - 1, 'little')
    bad = {'truncation': wire[:-1], 'trailing': wire + bytes(1), 'header': bytes([10]) + wire[1:],
           'padding': wire[:-1] + bytes([wire[-1] | 128]),
           'first_rank': frame(((payload >> bits) << bits) | Q ** group),
           'tail_rank': frame((payload & ((1 << tail_start) - 1)) | ((Q * Q) << tail_start))}
    for reason, record in bad.items():
        require(restored(native, group, record) is None, 'accepted ' + reason)
    return list(bad)


def make_fixtures(native):
    keys = {mode: [] for mode in MODES}
    messages, signatures = [], []
    for owner in range(OWNERS):
        msg = hashlib.sha256(b'Sitoshi/Falcon/relay-benchmark/v1' + owner.to_bytes(4, 'big')).digest()
        with oqs.Signature(ALGORITHM) as signer:
            stock = signer.generate_keypair()
            sig = signer.sign(msg)
            require(len(sig) == SIG_BYTES and signer.verify(msg, sig, stock), 'stock fixture')
        keys[0].append(stock)
        for group in MODES[1:]:
            record = encode(stock, group)
            require(len(record) == KEY_LENGTH[group], 'wire length')
            require(restored(native, group, record) == stock, 'changed signed witness key')
            keys[group].append(record)
        messages.append(msg)
        signatures.append(sig)
    require(len(set(keys[0])) == OWNERS, 'duplicate generated key')
    return keys, messages, signatures


def timed_panel(native, lib, alg, keys, messages, signatures):
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    for mode in MODES:
        require(native.batch(verify, alg, mode, 1, keys[mode][0], messages[0], signatures[0]), 'warm verification')
        require(not native.batch(verify, alg, mode, 1, keys[mode][0], messages[1], signatures[0]), 'accepted different payment digest')
        require(not native.batch(verify, alg, mode, 1, keys[mode][1], messages[0], signatures[0]), 'accepted different owner')
    trials = []
    orders = list(itertools.permutations(MODES))
    rng = random.Random(169617)
    for cycle in range(2):
        rng.shuffle(orders)
        for order in orders:
            indices = list(range(OWNERS))
            rng.shuffle(indices)
            msg_buf = b''.join(messages[i] for i in indices)
            sig_buf = b''.join(signatures[i] for i in indices)
            key_bufs = {mode: b''.join(keys[mode][i] for i in indices) for mode in MODES}
            sample = {}
            for mode in order:
                start = time.thread_time_ns()
                valid = native.batch(verify, alg, mode, OWNERS, key_bufs[mode], msg_buf, sig_buf)
                elapsed = time.thread_time_ns() - start
                require(valid and elapsed > 0, 'timed verification')
                sample[mode] = elapsed
            trials.append({'cycle': cycle, 'order': order, 'owners': indices, 'batch_thread_cpu_ns': sample})
    return trials


def b64(data):
    return base64.b64encode(data).decode('ascii')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'affinity')
    with tempfile.TemporaryDirectory() as directory:
        native, lib, build = load_libraries(Path(directory))
        keys, messages, signatures = make_fixtures(native)
        rejected = {g: codec_checks(native, keys[0][0], g) for g in MODES[1:]}
        alg = lib.OQS_SIG_new(ALGORITHM.encode())
        require(alg, 'liboqs algorithm unavailable')
        try:
            trials = timed_panel(native, lib, alg, keys, messages, signatures)
        finally:
            lib.OQS_SIG_free(alg)
    sizes = {mode: len(keys[mode][0]) for mode in MODES}
    # Both item lengths use a three-byte CompactSize. Stack count and script are excluded.
    item_bytes = {mode: size + SIG_BYTES + 6 for mode, size in sizes.items()}
    fixed_header_floor = 1 + ((Q ** DEGREE - 1).bit_length() + 7) // 8
    require(sizes[17] == fixed_header_floor, 'fixed-header counting bound for all q^512 polynomials')
    ratios = {}
    for a, b in ((5, 0), (17, 0), (17, 5)):
        name = f'{a}_over_{b}'
        ratios[name] = statistics.median(t['batch_thread_cpu_ns'][a] / t['batch_thread_cpu_ns'][b] for t in trials)
    summary = {'key_bytes': sizes, 'two_framed_items_bytes': item_bytes, 'median_paired_cpu_ratios': ratios,
               'median_cpu_us_per_payment': {m: statistics.median(t['batch_thread_cpu_ns'][m] for t in trials) / (1000 * OWNERS) for m in MODES}}
    result = {'status': 'PASS', 'summary': summary, 'algorithm': ALGORITHM, 'mode_legend': {'0': 'stock', '5': 'five-coefficient ranks', '17': 'seventeen-coefficient ranks'},
              'full_q_polynomial_fixed_header_floor_bytes': fixed_header_floor, 'rejected_wire_cases': rejected,
              'scope': 'Experimental relay framing with a fixed externally selected codec and synthetic 32-byte payment digests. Timed batches include native key expansion and stock signature verification. Codec negotiation, full transactions, block validation and ARM64 qualification are outside this panel.',
              'build': build, 'cpu_affinity': [cpu], 'platform': platform.platform(), 'architecture': platform.machine(),
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'trials': trials,
              'fixtures_base64': [{'stock_key': b64(k), 'message': b64(m), 'signature': b64(s)} for k, m, s in zip(keys[0], messages, signatures, strict=True)]}
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, prefix='.falcon_radix17_', suffix='.tmp', delete=False, encoding='utf-8') as output:
        pending = Path(output.name)
    try:
        pending.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        check = json.loads(pending.read_bytes())
        require(len(check['fixtures_base64']) == OWNERS and len(check['trials']) == 12, 'dataset readback')
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), **summary}))


if __name__ == '__main__':
    main()
