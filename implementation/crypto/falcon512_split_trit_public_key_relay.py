"""Experimental receive codec for Falcon-512 public keys. Run directly on the Core pod.

The private fixture tag distinguishes this format from a stock key. Deployment
would require relay negotiation. A receiver restores a stock key before use.
Within each field, wire bits are least significant first. Group order and
coefficient order follow the stock key. The native receiver uses uint64_t or
smaller integers. The arbitrary-precision Python encoder is its fixture oracle.
"""
import ctypes
import hashlib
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
EXCEPTION = Q - 1
TAG = 0xD9
GROUP_BITS = 435
RELAY = 871
STOCK = 897
KEYS = 64
SCHEME = 'Falcon-padded-512'
C = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

typedef struct { const uint8_t *p; uint64_t acc; unsigned bits; } reader;

/* Every grammar branch consumes exactly 435 bits. The caller checks the
   complete input length first. The largest field is 55 bits, so refilling
   with whole bytes holds at most 62 bits. */
static uint64_t take(reader *r, unsigned width) {
    while (r->bits < width) {
        r->acc |= (uint64_t)*r->p++ << r->bits;
        r->bits += 8;
    }
    uint64_t value = r->acc & ((UINT64_C(1) << width) - 1);
    r->acc >>= width;
    r->bits -= width;
    return value;
}

static int ordinary(reader *r, unsigned tag, uint16_t *v) {
    const uint32_t radix = 43046721u; /* 3^16 */
    uint64_t trits = ((uint64_t)tag << 48) | take(r, 48);
    if (trits >= (uint64_t)radix * radix) return 0;
    uint32_t halves[2] = {(uint32_t)(trits % radix), (uint32_t)(trits / radix)};
    for (unsigned h = 0; h < 2; ++h) {
        uint32_t t = halves[h];
        for (unsigned i = 0; i < 16; ++i) {
            v[16*h+i] = (uint16_t)(4096u * (t % 3u) + take(r, 12));
            t /= 3u;
        }
    }
    return 1;
}

static int exceptional(reader *r, uint16_t *v) {
    unsigned first = (unsigned)take(r, 5);
    unsigned pos = 0;
    v[first] = 12288;
    for (unsigned chunk = 0; chunk < 8; ++chunk) {
        unsigned count = chunk == 7 ? 3 : 4;
        uint64_t x = take(r, count == 3 ? 41 : 55);
        for (unsigned i = 0; i < count; ++i) {
            if (pos == first) ++pos;
            uint16_t digit = (uint16_t)(x % 12289u);
            if (pos < first && digit == 12288) return 0;
            v[pos++] = digit;
            x /= 12289u;
        }
        if (x != 0) return 0;
    }
    return take(r, 1) == 0;
}

int restore_one(const uint8_t *wire, size_t n, uint8_t *stock) {
    if (n != 871 || wire[0] != 0xd9) return 0;
    reader r = {wire + 1, 0, 0};
    stock[0] = 9;
    unsigned out = 1;
    for (unsigned g = 0; g < 16; ++g) {
        uint16_t v[32];
        unsigned tag = (unsigned)take(&r, 3);
        if (!(tag == 7 ? exceptional(&r, v) : ordinary(&r, tag, v))) return 0;
        uint32_t acc = 0;
        unsigned bits = 0;
        for (unsigned i = 0; i < 32; ++i) {
            acc = (acc << 14) | v[i];
            bits += 14;
            while (bits >= 8) {
                bits -= 8;
                stock[out++] = (uint8_t)(acc >> bits);
            }
        }
    }
    return out == 897 && r.bits == 0 && r.p == wire + n;
}

int restore_batch(const uint8_t *wire, uint8_t *out, size_t count) {
    for (size_t i = 0; i < count; ++i)
        if (!restore_one(wire + 871*i, 871, out + 897*i)) return 0;
    return 1;
}
int copy_batch(const uint8_t *stock, uint8_t *out, size_t count) {
    for (size_t i = 0; i < count; ++i) memcpy(out + 897*i, stock + 897*i, 897);
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def stock_key(values):
    require(len(values) == 512 and all(0 <= x < Q for x in values), 'coefficient domain')
    body = 0
    for value in values:
        body = (body << 14) | value
    return b'\x09' + body.to_bytes(896, 'big')


def coefficients(key):
    require(len(key) == STOCK and key[0] == 9, 'stock key framing')
    body = int.from_bytes(key[1:], 'big')
    result = [(body >> (14*i)) & 16383 for i in reversed(range(512))]
    require(stock_key(result) == key, 'stock key round trip')
    return result


def fields(group, force_first=None):
    if EXCEPTION not in group and force_first is None:
        trits = sum((x >> 12) * 3**i for i, x in enumerate(group))
        yield trits >> 48, 3
        yield trits & ((1 << 48) - 1), 48
        for x in group:
            yield x & 4095, 12
        return
    first = group.index(EXCEPTION) if force_first is None else force_first
    yield 7, 3
    yield first, 5
    rest = group[:first] + group[first + 1:]
    for i in range(0, 31, 4):
        chunk = rest[i:i + 4]
        yield sum(x * Q**j for j, x in enumerate(chunk)), 55 if len(chunk) == 4 else 41
    yield 0, 1


def group_word(parts):
    word = 0
    used = 0
    for value, width in parts:
        require(0 <= value < (1 << width), 'field overflow')
        word |= value << used
        used += width
    require(used == GROUP_BITS, 'group length')
    return word


def encode(values):
    words = [group_word(fields(values[i:i + 32])) for i in range(0, 512, 32)]
    require(len(words) == 16, 'group count')
    body = sum(w << (GROUP_BITS*i) for i, w in enumerate(words))
    return bytes([TAG]) + body.to_bytes(RELAY - 1, 'little')


def build(tmp):
    source = Path(tmp) / 'receive.c'
    binary = Path(tmp) / 'receive.so'
    source.write_text(C, encoding='ascii')
    flags = ['-std=c99', '-O3', '-Wall', '-Wextra', '-fPIC', '-shared']
    subprocess.run(['cc', *flags, str(source), '-o', str(binary)], check=True)
    lib = ctypes.CDLL(str(binary))
    lib.restore_one.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p]
    for fn in (lib.copy_batch, lib.restore_batch):
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t]
        fn.restype = ctypes.c_int
    return lib, flags


def restore(lib, blob):
    out = ctypes.create_string_buffer(STOCK)
    return out.raw if lib.restore_one(blob, len(blob), out) else None


def edge_tests(lib):
    require(3**32 <= 7 * 2**48 and Q**4 <= 2**55 and Q**3 <= 2**41, 'field capacity')
    rng = random.Random(1877)
    for first in range(32):
        groups = []
        for j in range(16):
            g = [rng.randrange(EXCEPTION) for _ in range(32)]
            g[first] = EXCEPTION
            if j % 2:
                g[first:] = [EXCEPTION] * (32 - first)
            groups.extend(g)
        require(restore(lib, encode(groups)) == stock_key(groups), 'exception index')
    for value in (0, 4095, 4096, 8191, 8192, 12287, 12288):
        values = [value] * 512
        require(restore(lib, encode(values)) == stock_key(values), 'boundary coefficient')
    valid = encode([0] * 512)
    invalid = [valid[:-1], valid + b'\x00', b'\x09' + valid[1:]]
    trits = 3**32
    invalid_group = [(trits >> 48) | ((trits & ((1 << 48) - 1)) << 3)]
    parts = list(fields([EXCEPTION] * 32))
    for index, value in ((2, Q**4), (9, Q**3), (10, 1)):
        damaged = parts.copy()
        damaged[index] = (value, parts[index][1])
        invalid_group.append(group_word(damaged))
    invalid_group.append(group_word(fields([EXCEPTION] * 32, force_first=31)))
    for slot in range(16):
        for word in invalid_group:
            invalid.append(bytes([TAG]) + (word << (GROUP_BITS*slot)).to_bytes(870, 'little'))
    require(all(restore(lib, blob) is None for blob in invalid), 'canonical framing')
    return len(invalid)


def measure(lib, keys):
    values = [coefficients(k) for k in keys]
    wire = b''.join(encode(v) for v in values)
    stock = b''.join(keys)
    count = len(keys)
    src = [ctypes.create_string_buffer(stock), ctypes.create_string_buffer(wire)]
    out = ctypes.create_string_buffer(len(stock))
    funcs = [lib.copy_batch, lib.restore_batch]
    for fn, buf in zip(funcs, src):
        require(fn(buf, out, count) == 1 and out.raw == stock, 'batch restoration')
    repeats = 16
    rows = []
    for rnd in range(32):
        pair = [0, 0]
        for which in ((0, 1) if rnd % 2 == 0 else (1, 0)):
            fn, buf = funcs[which], src[which]
            start = time.thread_time_ns()
            for _ in range(repeats):
                if fn(buf, out, count) != 1:
                    raise RuntimeError('timed batch rejected')
            pair[which] = time.thread_time_ns() - start
            require(out.raw == stock, 'timed output')
        rows.append(pair)
    delta = statistics.median(b - a for a, b in rows) / (count * repeats)
    return {'keys': count, 'exception_groups': sum(EXCEPTION in v[i:i+32] for v in values for i in range(0, 512, 32)), 'paired_batch_ns_copy_restore': rows, 'keys_per_timed_cell': repeats*count, 'median_extra_receive_ns_per_key': delta, 'serial_break_even_decimal_Mbit_s': 208000 / delta if delta > 0 else None, 'stock_corpus_sha256': hashlib.sha256(stock).hexdigest()}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rng = random.Random(512435)
    with tempfile.TemporaryDirectory() as tmp:
        lib, flags = build(tmp)
        rejected = edge_tests(lib)
        keys = []
        with oqs.Signature(SCHEME) as signer:
            for i in range(KEYS):
                key = signer.generate_keypair()
                msg = hashlib.sha256(b'Sitoshi split-trit relay fixture' + bytes([i])).digest()
                sig = signer.sign(msg)
                recovered = restore(lib, encode(coefficients(key)))
                require(recovered == key and len(sig) == 666, 'stock fixture')
                require(signer.verify(msg, sig, recovered), 'stock verifier')
                require(not signer.verify(msg + b'x', sig, recovered), 'message binding')
                keys.append(key)
        require(len(set(keys)) == KEYS, 'distinct stock keys')
        panels = {'fresh_stock_keys': measure(lib, keys)}
        for name in ('ordinary_only', 'exception_in_every_group'):
            synthetic = []
            for _ in range(KEYS):
                v = [rng.randrange(EXCEPTION) for _ in range(512)]
                if name == 'exception_in_every_group':
                    for start in range(0, 512, 32):
                        v[start + rng.randrange(32)] = EXCEPTION
                synthetic.append(stock_key(v))
            panels[name] = measure(lib, synthetic)
        print(json.dumps({'status': 'PASS', 'scheme': SCHEME, 'liboqs': oqs.oqs_version(), 'cpu': cpu, 'arch': platform.machine(), 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0], 'flags': flags, 'native_source_sha256': hashlib.sha256(C.encode('ascii')).hexdigest(), 'relay_bytes': RELAY, 'stock_bytes': STOCK, 'saved_bytes': STOCK - RELAY, 'fresh_signatures_verified': len(keys), 'invalid_encodings_rejected': rejected, 'panels': panels, 'scope': 'Experimental relay body distinct from Turn 1877. Warm receive buffers on one pinned core. Break-even models serial transfer of pre-encoded keys and receive CPU, with identical outer framing. Synthetic keys exercise codec branches only. Signer hardware, energy, encoder time and live network latency remain unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
