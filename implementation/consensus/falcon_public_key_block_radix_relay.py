"""Measure two fixed-width Falcon public-key relay layouts against literal keys.

The two experimental wire formats have local type bytes. Both reconstruct the
stock public key before checking SHA256(pk). The whole-key control uses OpenSSL
BIGNUM. The grouped decoder uses eight uint32_t limbs and uint64_t arithmetic.
The timed operation ends at the commitment comparison. Stock signature checks
run separately. All inputs, raw timing rounds and the native source hash are
archived so replay can check the reported differences without retiming them.
"""
import argparse
import ctypes as ct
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
KEYS = 64
PASSES = 4
METHODS = ('literal', 'whole', 'grouped')
SIZES = (897, 871, 871)
GROUPS = (17,) * 30 + (2,)
RECEIPT = Path('benchmarks/falcon_public_key_block_radix_relay.json')
SCHEME = 'Falcon-padded-512'
SCHEMA = 'sitoshi/falcon-public-key-block-radix/1'
U8P = ct.POINTER(ct.c_ubyte)

NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <openssl/bn.h>
#include <openssl/sha.h>

using Byte = unsigned char;
using Digits = std::array<uint16_t, 512>;
constexpr uint32_t Q = 12289;
constexpr uint32_t Q2 = Q * Q;

// Each read is at most 32 bits. After it, at most seven buffered bits remain.
struct Reader {
    const Byte* next;
    uint64_t buffer = 0;
    unsigned available = 0;
    uint32_t take(unsigned bits) {
        while (available < bits) {
            buffer |= uint64_t(*next++) << available;
            available += 8;
        }
        uint32_t value = uint32_t(buffer & ((uint64_t(1) << bits) - 1));
        buffer >>= bits;
        available -= bits;
        return value;
    }
};

static bool group(Reader& reader, unsigned count, unsigned bits, uint16_t* out) {
    std::array<uint32_t, 8> words{};
    unsigned used = 0;
    while (bits) {
        unsigned width = std::min(bits, 32u);
        words[used++] = reader.take(width);
        bits -= width;
    }
    unsigned digit = 0;
    while (digit + 1 < count) {
        uint64_t remainder = 0;
        for (unsigned k = used; k > 0; --k) {
            uint64_t value = (remainder << 32) | words[k - 1];
            words[k - 1] = uint32_t(value / Q2);
            remainder = value % Q2;
        }
        out[digit++] = uint16_t(remainder % Q);
        out[digit++] = uint16_t(remainder / Q);
        while (used && words[used - 1] == 0) --used;
    }
    if (digit == count) return used == 0;
    if (used > 1 || words[0] >= Q) return false;
    out[digit] = uint16_t(words[0]);
    return true;
}

static bool whole(const Byte* payload, BIGNUM* number, Digits& out) {
    if (!BN_lebin2bn(payload, 870, number)) return false;
    constexpr unsigned step = sizeof(BN_ULONG) >= 8 ? 4u : 2u;
    BN_ULONG radix = 1;
    for (unsigned j = 0; j < step; ++j) radix *= Q;
    for (unsigned i = 0; i < out.size(); i += step) {
        BN_ULONG part = BN_div_word(number, radix);
        if (part == static_cast<BN_ULONG>(-1)) return false;
        for (unsigned j = 0; j < step; ++j) {
            out[i + j] = uint16_t(part % Q);
            part /= Q;
        }
    }
    return BN_is_zero(number);
}

static void stock_bytes(const Digits& digits, Byte* out) {
    *out++ = 9;
    uint32_t acc = 0;
    unsigned bits = 0;
    for (uint16_t d : digits) {
        acc = (acc << 14) | d;
        bits += 14;
        while (bits >= 8) {
            bits -= 8;
            *out++ = Byte(acc >> bits);
        }
    }
}

static bool decode(int method, const Byte* wire, size_t size, Byte* out, BIGNUM* scratch) {
    if (method == 0) {
        if (size != 897 || wire[0] != 9) return false;
        std::memcpy(out, wire, size);
        return true;
    }
    if ((method != 1 && method != 2) || size != 871 || wire[0] != method) return false;
    Digits digits;
    if (method == 1) {
        if (!scratch || !whole(wire + 1, scratch, digits)) return false;
    } else {
        Reader r{wire + 1};
        for (unsigned i = 0; i < 510; i += 17) {
            if (!group(r, 17, 231, digits.data() + i)) return false;
        }
        if (!group(r, 2, 28, digits.data() + 510)) return false;
        if (r.next != wire + size || r.available != 2 || r.buffer != 0) return false;
    }
    stock_bytes(digits, out);
    return true;
}

extern "C" int restore(int method, const Byte* wire, size_t size, Byte* out) {
    BIGNUM* scratch = method == 1 ? BN_new() : nullptr;
    bool ok = decode(method, wire, size, out, scratch);
    BN_free(scratch);
    return ok;
}

extern "C" int receive(int method, const Byte* wires, const Byte* commitments,
                        size_t count, size_t passes) {
    const size_t stride = method == 0 ? 897 : 871;
    BIGNUM* scratch = method == 1 ? BN_new() : nullptr;
    Byte key[897], digest[32];
    bool ok = true;
    for (size_t p = 0; ok && p < passes; ++p) {
        for (size_t j = 0; j < count; ++j) {
            const Byte* record = wires + stride * j;
            const Byte* pk = record;
            if (method != 0) {
                if (!decode(method, record, stride, key, scratch)) { ok = false; break; }
                pk = key;
            } else if (pk[0] != 9) { ok = false; break; }
            if (!SHA256(pk, 897, digest) || std::memcmp(digest, commitments + 32*j, 32)) {
                ok = false;
                break;
            }
        }
    }
    BN_free(scratch);
    return ok;
}
'''


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def native(directory):
    src = Path(directory) / 'radix.cpp'
    lib = Path(directory) / 'radix.so'
    src.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['c++', '-O3', '-std=c++17', '-fPIC', '-shared', str(src), '-o', str(lib), '-lcrypto'], check=True)
    api = ct.CDLL(str(lib))
    api.restore.argtypes = [ct.c_int, U8P, ct.c_size_t, U8P]
    api.receive.argtypes = [ct.c_int, U8P, U8P, ct.c_size_t, ct.c_size_t]
    api.restore.restype = api.receive.restype = ct.c_int
    return api


def buf(value):
    return (ct.c_ubyte * len(value)).from_buffer_copy(value)


def unpack_stock(key):
    check(len(key) == 897 and key[0] == 9, 'stock key header or length')
    value = int.from_bytes(key[1:], 'big')
    digits = [(value >> (14 * i)) & 16383 for i in reversed(range(512))]
    check(max(digits) < Q, 'stock coefficient outside field')
    return digits


def rank(digits):
    value = 0
    for d in reversed(digits):
        value = value * Q + d
    return value


def record(tag, value):
    return bytes([tag]) + value.to_bytes(870, 'little')


def layouts(key):
    digits = unpack_stock(key)
    start = shift = packed = 0
    for count in GROUPS:
        packed |= rank(digits[start:start + count]) << shift
        shift += (Q**count - 1).bit_length()
        start += count
    check(start == 512 and shift == 6958, 'group layout width')
    return key, record(1, rank(digits)), record(2, packed)


def restored(api, method, wire):
    out = (ct.c_ubyte * 897)()
    if api.restore(method, buf(wire), len(wire), out):
        return bytes(out)
    return None


def controls(api):
    count = 0
    for d in (0, 1, Q - 1):
        raw = b'\x09' + sum(d << (14*i) for i in range(512)).to_bytes(896, 'big')
        for method, wire in enumerate(layouts(raw)):
            check(restored(api, method, wire) == raw, 'boundary key restore')
            for invalid in (wire[:-1], wire + b'\0', bytes([255]) + wire[1:]):
                check(restored(api, method, invalid) is None, 'framing accepted')
                count += 1
    shift = 0
    for width in GROUPS:
        check(restored(api, 2, record(2, Q**width << shift)) is None, 'out-of-range group accepted')
        count += 1
        shift += (Q**width - 1).bit_length()
    for pad in (1, 2, 3):
        check(restored(api, 2, record(2, pad << shift)) is None, 'nonzero padding accepted')
        count += 1
    check(restored(api, 1, record(1, Q**512)) is None, 'out-of-range whole key accepted')
    return count + 1


def message(i):
    return sha(b'Sitoshi Falcon public-key relay fixture v1\0' + i.to_bytes(4, 'big'))


def fixtures():
    bank = []
    for i in range(KEYS):
        with oqs.Signature(SCHEME) as signer:
            key = signer.generate_keypair()
            sig = signer.sign(message(i))
            bank.append({'pk': key.hex(), 'sig': sig.hex()})
    return bank


def prepare(api, bank):
    check(len(bank) == KEYS and len({r['pk'] for r in bank}) == KEYS, 'distinct fixture keys')
    columns = [bytearray() for _ in METHODS]
    commitments = bytearray()
    with oqs.Signature(SCHEME) as verifier:
        for i, row in enumerate(bank):
            pk, sig = bytes.fromhex(row['pk']), bytes.fromhex(row['sig'])
            check(len(sig) == 666, 'padded signature length')
            commitments.extend(sha(pk))
            for method, wire in enumerate(layouts(pk)):
                recovered = restored(api, method, wire)
                check(len(wire) == SIZES[method] and recovered == pk, 'exact public-key restoration')
                check(verifier.verify(message(i), sig, recovered), 'signature verification')
                check(not verifier.verify(message(i + KEYS), sig, recovered), 'changed digest accepted')
                columns[method].extend(wire)
    inputs = [buf(c) for c in columns]
    commit = buf(commitments)
    wrong = bytearray(commitments)
    wrong[-1] ^= 1
    for method, wires in enumerate(inputs):
        check(api.receive(method, wires, commit, KEYS, 1), 'commitment comparison')
        check(not api.receive(method, wires, buf(wrong), KEYS, 1), 'changed commitment accepted')
    return inputs, commit


def schedule():
    orders = list(itertools.permutations(range(3))) * 2
    random.Random(2544).shuffle(orders)
    return [list(order) for order in orders]


def measure(api, inputs, commit):
    rows = []
    for order in schedule():
        durations = [0] * 3
        for method in order:
            start = time.thread_time_ns()
            ok = api.receive(method, inputs[method], commit, KEYS, PASSES)
            durations[method] = time.thread_time_ns() - start
            check(ok, 'timed verification failed')
        rows.append({'order': order, 'cpu_ns': durations})
    return rows


def summarize(rows):
    check([r['order'] for r in rows] == schedule(), 'round schedule')
    raw = [r['cpu_ns'] for r in rows]
    check(all(len(r) == 3 and all(type(x) is int and x > 0 for x in r) for r in raw), 'timing values')
    calls = KEYS * PASSES
    median = statistics.median
    pairs = {}
    for a, b in ((2, 1), (2, 0), (1, 0)):
        differences = [r[a] - r[b] for r in raw]
        pairs[METHODS[a] + '_minus_' + METHODS[b]] = {
            'median_paired_ns_per_key': median(differences) / calls,
            'rounds_first_faster': sum(x < 0 for x in differences)}
    return {'wire_bytes': dict(zip(METHODS, SIZES)),
            'median_cpu_ns_per_key': {name: median(r[i] for r in raw) / calls for i, name in enumerate(METHODS)},
            'paired': pairs}


def validate(api, data):
    check(data['schema'] == SCHEMA and data['native_source_sha256'] == sha(NATIVE.encode()).hex(), 'receipt version')
    check(data['keys'] == KEYS and data['passes_per_round'] == PASSES, 'workload dimensions')
    check(data['negative_wire_controls'] == controls(api), 'wire controls')
    prepare(api, data['fixtures'])
    check(data['summary'] == summarize(data['rounds']), 'summary differs from raw timings')


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=('measure', 'replay'))
    parser.add_argument('--receipt', type=Path, default=RECEIPT)
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as directory:
        api = native(directory)
        if args.mode == 'measure':
            bank = fixtures()
            inputs, commit = prepare(api, bank)
            rows = measure(api, inputs, commit)
            data = {'schema': SCHEMA, 'native_source_sha256': sha(NATIVE.encode()).hex(),
                    'machine': platform.machine(), 'kernel': platform.release(), 'cpu': cpu,
                    'compiler': subprocess.check_output(['c++', '--version'], text=True).splitlines()[0],
                    'liboqs_version': oqs.oqs_version(), 'keys': KEYS, 'passes_per_round': PASSES,
                    'clock': 'thread_time_ns', 'negative_wire_controls': controls(api),
                    'scope': 'Warm receiver decode and SHA256 commitment comparison. Literal keys are hashed in place. PQ signature checks are outside timing. Local transport tags. No consensus weight or physical peer latency measured.',
                    'fixtures': bank, 'rounds': rows, 'summary': summarize(rows)}
            args.receipt.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(mode='w', dir=args.receipt.parent, delete=False, encoding='utf-8') as tmp:
                staged = Path(tmp.name)
            try:
                staged.write_text(json.dumps(data, indent=2) + '\n', encoding='utf-8')
                validate(api, json.loads(staged.read_text(encoding='utf-8')))
                os.replace(staged, args.receipt)
            finally:
                staged.unlink(missing_ok=True)
        else:
            data = json.loads(args.receipt.read_text(encoding='utf-8'))
            validate(api, data)
        print(json.dumps({'status': args.mode + '_passed', 'receipt': str(args.receipt),
                          'negative_wire_controls': data['negative_wire_controls'], 'summary': data['summary']}))


if __name__ == '__main__':
    run()
