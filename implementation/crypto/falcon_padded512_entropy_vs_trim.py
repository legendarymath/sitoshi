'''Measure public Falcon payment encodings against exact zero-tail trimming.

Use --save-public FILE to retain the public fixtures, then --replay FILE to
repeat the byte comparison exactly. Timings measure this host and build.
Every representation assumes an outer record length. All three omit the
same outer framing. The decoder table is fixed by the program, independent
of the keys and signatures. The signing algorithm is stock liboqs.
'''
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

import oqs

COUNT = 64
PAD = 666
CAP = 1389
SCALE = 14
TOTAL = 1 << SCALE
LOWER = 1 << 23
NAME = 'Falcon-padded-512'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fixed_frequencies():
    # Integer approximation to a half-normal shape, grouped by 16 magnitude
    # units. Every possible symbol gets a positive frequency, including tails.
    base = 128 * 851
    numerator = 10**12 * base**128
    weights = [numerator // (base + (2*j + 1)**2)**128 for j in range(128)]
    mass = sum(weights)
    divisions = [divmod(w * (TOTAL - len(weights)), mass) for w in weights]
    freq = [1 + q for q, _ in divisions]
    order = sorted(range(128), key=lambda j: (-divisions[j][1], j))
    for j in order[:TOTAL - sum(freq)]:
        freq[j] += 1
    require(sum(freq) == TOTAL and min(freq) >= 1, 'bad model')
    return freq


FREQ = fixed_frequencies()
START = list(itertools.accumulate([0] + FREQ))[:-1]


def unpack_stock(sig):
    require(len(sig) == PAD and sig[0] == 0x39, 'stock signature framing')
    payload = int.from_bytes(sig[41:], 'big')
    remaining = 8 * (PAD - 41)

    def take(width):
        nonlocal remaining
        require(remaining >= width, 'truncated stock encoding')
        remaining -= width
        return (payload >> remaining) & ((1 << width) - 1)

    folded = []
    for _ in range(512):
        sign_and_low = take(8)
        magnitude = sign_and_low & 127
        while take(1) == 0:
            magnitude += 128
            require(magnitude <= 2047, 'coefficient range')
        negative = sign_and_low >> 7
        require(magnitude or not negative, 'negative zero')
        folded.append(2 * magnitude - negative)
    require(payload & ((1 << remaining) - 1) == 0, 'nonzero stock padding')
    # Keep the partially occupied last byte, even when its value is zero.
    return folded, sig[:PAD - remaining // 8]


def encode(sig):
    folded, trimmed = unpack_stock(sig)
    low_bits = sum((v & 31) << (5*i) for i, v in enumerate(folded))
    state = LOWER
    emitted = bytearray()
    for value in reversed(folded):
        symbol = value >> 5
        freq = FREQ[symbol]
        threshold = ((LOWER >> SCALE) << 8) * freq
        while state >= threshold:
            emitted.append(state & 255)
            state >>= 8
        quotient, remainder = divmod(state, freq)
        state = (quotient << SCALE) + remainder + START[symbol]
    wire = b'\xb9' + sig[1:41] + state.to_bytes(4, 'little')
    wire += low_bits.to_bytes(320, 'little') + emitted[::-1]
    require(len(wire) <= CAP, 'encoded record bound')
    return trimmed, wire


NATIVE = r'''
#include <oqs/oqs.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#define LOWER (1u << 23)
#define TOTAL (1u << 14)
#define CAP 1389
#define PAD 666
static const uint16_t freq[128] = {@FREQ@};
static uint16_t start[128];
static unsigned char symbol_at[TOTAL];
int init_table(void) {
    unsigned pos = 0;
    for (unsigned j = 0; j < 128; ++j) {
        if (!freq[j] || pos + freq[j] > TOTAL) return 0;
        start[j] = pos;
        memset(symbol_at + pos, j, freq[j]);
        pos += freq[j];
    }
    return pos == TOTAL;
}
struct writer { unsigned char *out; unsigned pos, bits; uint32_t pending; };
static int put(struct writer *w, unsigned value, unsigned width) {
    w->pending = (w->pending << width) | value;
    w->bits += width;
    while (w->bits >= 8) {
        if (w->pos >= PAD) return 0;
        w->bits -= 8;
        w->out[w->pos++] = (unsigned char)(w->pending >> w->bits);
    }
    w->pending &= (1u << w->bits) - 1u;
    return 1;
}
int expand(const unsigned char *in, size_t n, unsigned char *out) {
    if (n < 365 || n > CAP || in[0] != 0xb9) return 0;
    uint32_t x = (uint32_t)in[41] | ((uint32_t)in[42] << 8)
               | ((uint32_t)in[43] << 16) | ((uint32_t)in[44] << 24);
    if (x < LOWER || x >= (LOWER << 8)) return 0;
    memset(out, 0, PAD);
    out[0] = 0x39;
    memcpy(out + 1, in + 1, 40);
    struct writer w = {out, 41, 0, 0};
    size_t cursor = 365;
    for (unsigned i = 0; i < 512; ++i) {
        unsigned slot = x & (TOTAL - 1), sym = symbol_at[slot];
        unsigned bit = 5*i, idx = 45 + bit/8, shift = bit%8;
        unsigned low = in[idx];
        if (shift > 3) low |= (unsigned)in[idx + 1] << 8;
        unsigned v = 32*sym + ((low >> shift) & 31);
        unsigned mag = (v + 1)/2;
        if (mag > 2047) return 0;
        if (!put(&w, ((v & 1) << 7) | (mag & 127), 8)) return 0;
        if (!put(&w, 1, 1 + mag/128)) return 0;
        x = freq[sym]*(x >> 14) + (slot - start[sym]);
        while (x < LOWER) {
            if (cursor >= n) return 0;
            x = (x << 8) | in[cursor++];
        }
    }
    if (x != LOWER || cursor != n) return 0;
    if (w.bits && !put(&w, 0, 8 - w.bits)) return 0;
    return 1;
}
int batch(OQS_SIG *alg, unsigned mode, const unsigned char *records,
          const uint16_t *lens, const unsigned char *pks,
          const unsigned char *msgs, unsigned count) {
    unsigned char restored[PAD];
    for (unsigned i = 0; i < count; ++i) {
        const unsigned char *sig = records + i*CAP;
        if (mode == 2) {
            if (!expand(sig, lens[i], restored)) return 0;
            sig = restored;
        } else if (mode == 1) {
            if (lens[i] > PAD) return 0;
            memcpy(restored, sig, lens[i]);
            memset(restored + lens[i], 0, PAD - lens[i]);
            sig = restored;
        } else if (mode != 0 || lens[i] != PAD) return 0;
        if (OQS_SIG_verify(alg, msgs + i*32, 32, sig, PAD, pks + i*897)
                != OQS_SUCCESS) return 0;
    }
    return 1;
}
'''


def fixtures(args):
    if args.replay:
        raw = json.loads(Path(args.replay).read_text())
        return [tuple(bytes.fromhex(x) for x in row) for row in raw]
    rows = []
    for slot in range(COUNT):
        digest = hashlib.sha256(b'Sitoshi Falcon relay comparison v1\0' + bytes([slot])).digest()
        with oqs.Signature(NAME) as signer:
            pk = signer.generate_keypair()
            rows.append((pk, digest, signer.sign(digest)))
    if args.save_public:
        with open(args.save_public, 'x') as out:
            json.dump([[x.hex() for x in row] for row in rows], out)
    return rows


def compile_driver(directory):
    src, so = directory / 'driver.c', directory / 'driver.so'
    src.write_text(NATIVE.replace('@FREQ@', ','.join(map(str, FREQ))))
    subprocess.run(['cc', '-std=c99', '-O3', '-shared', '-fPIC', str(src), '-o', str(so), '-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs', '-Wl,--no-as-needed', '-lpthread', '-lcrypto', '-Wl,--as-needed'], check=True)
    lib = ct.CDLL(str(so))
    lib.init_table.argtypes = []
    lib.expand.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p]
    lib.batch.argtypes = [ct.c_void_p, ct.c_uint, ct.c_char_p, ct.POINTER(ct.c_uint16), ct.c_char_p, ct.c_char_p, ct.c_uint]
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    require(lib.init_table() == 1, 'native frequency table')
    return lib


def measure(lib, rows):
    require(len(rows) == COUNT, 'fixture count')
    for col in range(3):
        require(len({row[col] for row in rows}) == COUNT, 'fixtures must be distinct')
    groups = [[], [], []]
    scratch = ct.create_string_buffer(PAD)
    with oqs.Signature(NAME) as verifier:
        for pk, msg, sig in rows:
            require(len(pk) == 897 and len(msg) == 32, 'key or message framing')
            trimmed, wire = encode(sig)
            require(trimmed.ljust(PAD, b'\0') == sig, 'trim round trip')
            require(lib.expand(wire, len(wire), scratch) == 1 and scratch.raw == sig, 'exact native expansion')
            changed = bytes([msg[0] ^ 1]) + msg[1:]
            require(verifier.verify(msg, scratch.raw, pk) and not verifier.verify(changed, scratch.raw, pk), 'payment binding')
            for bad in (wire[:-1], wire + b'\0'):
                require(lib.expand(bad, len(bad), scratch) == 0, 'record boundary')
            for group, item in zip(groups, (sig, trimmed, wire)):
                group.append(item)
    flat = [b''.join(x.ljust(CAP, b'\0') for x in group) for group in groups]
    sizes = [[len(x) for x in group] for group in groups]
    lens = [(ct.c_uint16 * COUNT)(*size) for size in sizes]
    keys = b''.join(pk for pk, _, _ in rows)
    messages = b''.join(msg for _, msg, _ in rows)
    alg = lib.OQS_SIG_new(NAME.encode())
    require(alg, 'native stock algorithm')
    rounds = []
    try:
        def visit(mode):
            return lib.batch(alg, mode, flat[mode], lens[mode], keys, messages, COUNT)
        for mode in range(3):
            require(visit(mode) == 1, 'warm-up verification')
        for order in list(itertools.permutations(range(3))) * 2:
            elapsed = [0] * 3
            for mode in order:
                before = time.thread_time_ns()
                ok = visit(mode)
                elapsed[mode] = time.thread_time_ns() - before
                require(ok == 1 and elapsed[mode] > 0, 'timed verification')
            rounds.append({'order': order, 'ns_per_64': elapsed})
    finally:
        lib.OQS_SIG_free(alg)
    saved = [t-w for t, w in zip(sizes[1], sizes[2])]
    times = [r['ns_per_64'] for r in rounds]
    return {'order_of_columns': ['padded', 'trimmed', 'entropy'], 'bytes_per_record': list(zip(*sizes)), 'total_record_bytes': list(map(sum, sizes)), 'entropy_bytes_saved_vs_trim': sum(saved), 'per_record_savings_range': [min(saved), max(saved)], 'entropy_smaller_equal_larger_counts': [sum(x > 0 for x in saved), sum(x == 0 for x in saved), sum(x < 0 for x in saved)], 'timing_rounds': rounds, 'median_us_per_payment': [statistics.median(t[i] for t in times)/(COUNT*1000) for i in range(3)], 'median_paired_entropy_over_trim_time': statistics.median(t[2]/t[1] for t in times), 'exact_round_trips': COUNT, 'wrong_payment_rejections': COUNT, 'record_boundary_rejections': 2*COUNT}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--save-public')
    group.add_argument('--replay')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = fixtures(args)
    with tempfile.TemporaryDirectory() as tmp:
        result = measure(compile_driver(Path(tmp)), rows)
    result.update({'cpu': cpu, 'architecture': platform.machine(), 'fixture_sha256': hashlib.sha256(b''.join(b''.join(row) for row in rows)).hexdigest(), 'scope': 'One host, public synthetic payment digests, equal record strides, native reconstruction plus stock verification. Byte totals count the actual variable records. Consensus uses the original padded bytes.'})
    print(json.dumps(result, separators=(',', ':')))


if __name__ == '__main__':
    main()
