"""Benchmark a native receiver for independently framed ML-DSA-44 hint ranks.

Each frame carries CompactSize, the stock signature prefix, then the minimal
little-endian global rank. Zero has an empty tail. The transport mode is known
to both peers. Only the original signature is handed to liboqs.
"""
import ctypes as ct
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import shlex
import statistics
import subprocess
import tempfile
import time
from contextlib import ExitStack

import oqs

NAME = 'ML-DSA-44'
POSITIONS = 1024
MAX_HINTS = 80
PREFIX = 2336
SIG_BYTES = 2420
PK_BYTES = 1312
KEYS = 16
SIZES = (16, 64, 256, 1024)
ROUNDS = 10
OFFSETS = [0]
for count in range(MAX_HINTS + 1):
    OFFSETS.append(OFFSETS[-1] + math.comb(POSITIONS, count))

NATIVE = r'''
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <oqs/oqs.h>

namespace {
using Byte = std::uint8_t;
using Wide = std::array<std::uint64_t, 7>;
constexpr unsigned positions = 1024, max_hints = 80;
constexpr std::size_t prefix = 2336, signature_size = 2420, key_size = 1312;
Wide choose[max_hints + 1][positions + 1];
Wide offset[max_hints + 2];
OQS_SIG *algorithm = nullptr;

bool add(const Wide &a, const Wide &b, Wide &out) {
    unsigned __int128 carry = 0;
    for (std::size_t i = 0; i < a.size(); ++i) {
        const unsigned __int128 sum = carry + a[i] + b[i];
        out[i] = static_cast<std::uint64_t>(sum);
        carry = sum >> 64;
    }
    return carry == 0;
}

bool less(const Wide &a, const Wide &b) {
    for (std::size_t i = a.size(); i-- > 0;) {
        if (a[i] != b[i]) return a[i] < b[i];
    }
    return false;
}

// All callers establish a >= b before subtraction.
void subtract(Wide &a, const Wide &b) {
    std::uint64_t borrow = 0;
    for (std::size_t i = 0; i < a.size(); ++i) {
        const std::uint64_t original = a[i];
        a[i] = original - b[i] - borrow;
        borrow = (original < b[i]) || (borrow && original == b[i]);
    }
}
}

extern "C" std::size_t table_bytes() { return sizeof(choose) + sizeof(offset); }
extern "C" const char *backend_version() { return OQS_version(); }

extern "C" int setup() {
    for (unsigned n = 0; n <= positions; ++n) choose[0][n][0] = 1;
    for (unsigned k = 1; k <= max_hints; ++k) {
        for (unsigned n = k; n <= positions; ++n) {
            if (!add(choose[k][n-1], choose[k-1][n-1], choose[k][n])) return 0;
        }
    }
    for (unsigned k = 0; k <= max_hints; ++k) {
        if (!add(offset[k], choose[k][positions], offset[k+1])) return 0;
    }
    algorithm = OQS_SIG_new("ML-DSA-44");
    return algorithm && algorithm->length_public_key == key_size &&
           algorithm->length_signature == signature_size;
}

extern "C" void finish() { OQS_SIG_free(algorithm); algorithm = nullptr; }

extern "C" int decode_hint(const Byte *tail, std::size_t length, Byte *out) {
    Wide rank{};
    if (length > rank.size() * 8 || (length && tail[length-1] == 0)) return 0;
    for (std::size_t i = 0; i < length; ++i) {
        rank[i/8] |= std::uint64_t(tail[i]) << (8 * (i % 8));
    }
    if (!less(rank, offset[max_hints+1])) return 0;
    unsigned first = 0, last = max_hints + 1;
    while (last - first > 1) {
        const unsigned mid = (first + last) / 2;
        if (less(rank, offset[mid])) last = mid;
        else first = mid;
    }
    subtract(rank, offset[first]);
    std::memset(out, 0, 84);
    unsigned ceiling = positions;
    for (unsigned k = first; k > 0; --k) {
        // C(k-1,k)=0 admits the left endpoint, including residual rank zero.
        unsigned lo = k-1, hi = ceiling;
        while (hi - lo > 1) {
            const unsigned mid = (lo + hi) / 2;
            if (less(rank, choose[k][mid])) hi = mid;
            else lo = mid;
        }
        subtract(rank, choose[k][lo]);
        out[k-1] = static_cast<Byte>(lo % 256);
        ++out[80 + lo/256];
        ceiling = lo;
    }
    for (unsigned i = 81; i < 84; ++i) out[i] += out[i-1];
    return rank == Wide{};
}

// The driver supplies 16 concatenated public keys and count 32-byte messages.
// Stock verification reads directly from the frame. Ranked verification pays
// for copying the prefix and rebuilding the complete stock hint field.
extern "C" int verify_batch(int ranked, const Byte *frames, std::size_t length,
                            const Byte *keys, const Byte *messages, std::size_t count) {
    if (!algorithm) return 0;
    std::array<Byte, signature_size> restored;
    for (std::size_t i = 0; i < count; ++i) {
        if (length < 3 || frames[0] != 253) return 0;
        const std::size_t size = frames[1] + (std::size_t(frames[2]) << 8);
        if (size > length - 3 || size < prefix) return 0;
        const Byte *signature = frames + 3;
        if (ranked) {
            if (!decode_hint(signature + prefix, size - prefix, restored.data() + prefix)) return 0;
            std::memcpy(restored.data(), signature, prefix);
            signature = restored.data();
        } else if (size != signature_size) return 0;
        if (OQS_SIG_verify(algorithm, messages + 32*i, 32, signature, signature_size,
                           keys + key_size*(i % 16)) != OQS_SUCCESS) return 0;
        frames += size + 3;
        length -= size + 3;
    }
    return length == 0;
}
'''


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def load_native(directory):
    source = directory / 'receiver.cpp'
    library = directory / 'receiver.so'
    source.write_text(NATIVE, encoding='utf-8')
    try:
        flags = shlex.split(subprocess.check_output(
            ['pkg-config', '--cflags', '--libs', 'liboqs'], text=True,
            stderr=subprocess.DEVNULL))
    except (FileNotFoundError, subprocess.CalledProcessError):
        flags = ['-loqs']
    compiler = shlex.split(os.environ.get('CXX') or 'g++')
    subprocess.run(compiler + ['-std=c++14', '-O3', '-fPIC', '-shared', str(source),
                               '-o', str(library)] + flags + ['-pthread'], check=True)
    lib = ct.CDLL(str(library))
    lib.table_bytes.restype = ct.c_size_t
    lib.backend_version.restype = ct.c_char_p
    lib.finish.restype = None
    lib.decode_hint.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p]
    lib.verify_batch.argtypes = [ct.c_int, ct.c_char_p, ct.c_size_t, ct.c_char_p,
                                 ct.c_char_p, ct.c_size_t]
    return lib


def integer_bytes(value):
    return value.to_bytes((value.bit_length() + 7) // 8, 'little')


def encode_positions(points):
    rank = OFFSETS[len(points)] + sum(math.comb(p, k) for k, p in enumerate(points, 1))
    return integer_bytes(rank)


def stock_hint(points):
    local = bytes(p % 256 for p in points)
    ends = bytes(sum(p < limit for p in points) for limit in (256, 512, 768, 1024))
    return local.ljust(MAX_HINTS, b'\0') + ends


def read_stock_hint(hint):
    require(len(hint) == 84, 'stock hint length')
    points = []
    begin = 0
    for poly, end in enumerate(hint[80:]):
        require(begin <= end <= MAX_HINTS, 'stock polynomial bounds')
        points.extend(256 * poly + p for p in hint[begin:end])
        begin = end
    require(points == sorted(set(points)) and not any(hint[begin:80]), 'stock hint canonicality')
    return points


def recover(lib, tail):
    out = ct.create_string_buffer(84)
    if lib.decode_hint(tail, len(tail), out):
        return out.raw
    return None


def codec_controls(lib):
    rng = random.Random(2636)
    checked = 0
    for count in range(MAX_HINTS + 1):
        samples = [list(range(count)), list(range(POSITIONS-count, POSITIONS)),
                   sorted(rng.sample(range(POSITIONS), count))]
        require(encode_positions(samples[0]) == integer_bytes(OFFSETS[count]), 'lower endpoint')
        require(encode_positions(samples[1]) == integer_bytes(OFFSETS[count+1]-1), 'upper endpoint')
        for points in samples:
            tail = encode_positions(points)
            require(recover(lib, tail) == stock_hint(points), 'independent rank recovery')
            require(recover(lib, tail + b'\0') is None, 'redundant high zero')
            checked += 1
    for point in range(POSITIONS):
        require(recover(lib, encode_positions([point])) == stock_hint([point]), 'singleton position')
    for invalid in (integer_bytes(OFFSETS[-1]), integer_bytes(OFFSETS[-1]+1), b'\xff'*57):
        require(recover(lib, invalid) is None, 'invalid rank accepted')
    return {'cardinality_cases': checked, 'singleton_positions': POSITIONS}


def frame(payload):
    require(253 <= len(payload) <= 65535, 'benchmark CompactSize range')
    return b'\xfd' + len(payload).to_bytes(2, 'little') + payload


def fixtures(lib):
    frames = [[], []]
    messages = []
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(NAME)) for _ in range(KEYS)]
        public = [s.generate_keypair() for s in signers]
        require(all(len(pk) == PK_BYTES for pk in public), 'public key length')
        for i in range(max(SIZES)):
            msg = hashlib.sha256(b'Sitoshi ML-DSA rank receiver v1\0' + i.to_bytes(4, 'little')).digest()
            sig = signers[i % KEYS].sign(msg)
            require(len(sig) == SIG_BYTES, 'stock signature length')
            tail = encode_positions(read_stock_hint(sig[PREFIX:]))
            require(recover(lib, tail) == sig[PREFIX:], 'signed hint recovery')
            messages.append(msg)
            frames[0].append(frame(sig))
            frames[1].append(frame(sig[:PREFIX] + tail))
    return frames, b''.join(public), b''.join(messages)


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as cleanup:
        lib = load_native(Path(tmp))
        start = time.thread_time_ns()
        require(lib.setup(), 'native setup or liboqs layout')
        setup_ns = time.thread_time_ns() - start
        cleanup.callback(lib.finish)
        checks = codec_controls(lib)
        frames, keys, messages = fixtures(lib)
        for mode in (0, 1):
            for i in range(KEYS):
                msg = messages[32*i:32*(i+1)]
                changed = bytes([msg[0] ^ 1]) + msg[1:]
                entry = frames[mode][i]
                keyring = keys[PK_BYTES*i:] + keys[:PK_BYTES*i]
                require(lib.verify_batch(mode, entry, len(entry), keyring, msg, 1), 'control signature')
                require(not lib.verify_batch(mode, entry, len(entry), keyring, changed, 1), 'changed payment')
            first = frames[mode][0]
            for broken in (first[:-1], first + b'\0', b'\xfe' + first[1:3] + b'\0\0' + first[3:]):
                require(not lib.verify_batch(mode, broken, len(broken), keys, messages, 1), 'frame boundary')
        rows = []
        for size in SIZES:
            buffers = [b''.join(stream[:size]) for stream in frames]
            def checked_batch(mode):
                data = buffers[mode]
                return lib.verify_batch(mode, data, len(data), keys, messages, size)
            for mode in (0, 1):
                require(checked_batch(mode), 'warm batch')
            timings = []
            for r in range(ROUNDS):
                pair = [0, 0]
                for mode in (r % 2, 1 - r % 2):
                    start = time.thread_time_ns()
                    result = checked_batch(mode)
                    pair[mode] = time.thread_time_ns() - start
                    require(result, 'timed batch')
                timings.append(pair)
            saved = len(buffers[0]) - len(buffers[1])
            extra_ns = statistics.median(b-a for a, b in timings)
            rows.append({'payments': size, 'stock_B': len(buffers[0]), 'rank_B': len(buffers[1]),
                         'saved_B': saved, 'paired_stock_rank_cpu_ns': timings,
                         'median_paired_cpu_ratio': statistics.median(b/a for a, b in timings),
                         'median_paired_extra_cpu_ns': extra_ns,
                         'serial_break_even_Mbit_s': saved*8000/extra_ns if extra_ns > 0 and saved > 0 else None})
        print(json.dumps({'schema': 'sitoshi-native-mldsa44-hint-rank/1', 'status': 'passed',
                          'cpu': cpu, 'architecture': platform.machine(), 'liboqs': lib.backend_version().decode(),
                          'static_table_B': lib.table_bytes(), 'table_and_backend_setup_cpu_ns': setup_ns,
                          'peak_canonical_tail_B': len(integer_bytes(OFFSETS[-1]-1)), 'codec_controls': checks,
                          'exact_stock_recoveries': len(frames[0]), 'changed_payment_rejections': 2*KEYS,
                          'stock_corpus_sha256': hashlib.sha256(keys+messages+b''.join(frames[0])).hexdigest(),
                          'batches': rows, 'scope': 'Fresh keys and signatures over synthetic payment digests. Both native paths parse frames and call the same stock verifier. Setup is charged separately. The table size counts static array storage. Link crossover models serial reception and decoding on one warm host core. Consensus charges, sender CPU, device RAM and physical verifier timing require separate evidence.'}))


if __name__ == '__main__':
    run()
