"""Compare two fixed-width Falcon public-key relay encodings on one RunPod core."""
import argparse
import ctypes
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

Q = 12289
L = Q * Q
N = 512
WIRE = 871
STOCK = 897
COUNT = 32
SCHEME = 'Falcon-padded-512'
MODES = ('stock_copy', 'group435', 'bounded_state')
WIDTH = (STOCK, WIRE, WIRE)
DATA = Path(__file__).resolve().parents[2] / 'benchmarks/falcon512_bounded_state_relay_panel.json'
FLAGS = ['-O3', '-std=c11', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC']

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#define Q 12289u
#define LOW ((uint64_t)Q * Q)

static void stock_key(const uint16_t c[512], uint8_t *out) {
    out[0] = 9;
    for (unsigned i = 0; i < 128; ++i) {
        const uint16_t *p = c + 4*i;
        uint64_t word = ((uint64_t)p[0] << 42) | ((uint64_t)p[1] << 28) |
                        ((uint64_t)p[2] << 14) | p[3];
        for (unsigned j = 0; j < 7; ++j)
            out[1 + 7*i + j] = (uint8_t)(word >> (48 - 8*j));
    }
}

/* The group reference holds a base-q rank in little-endian 32-bit limbs. */
static int group_key(const uint8_t *src, uint16_t c[512]) {
    if (*src++ != 0xa0) return 0;
    unsigned pos = 0, bits = 0;
    uint64_t reservoir = 0;
    for (unsigned g = 0; g < 16; ++g) {
        uint32_t limbs[14];
        for (unsigned i = 0; i < 14; ++i) {
            unsigned need = (i == 13) ? 19 : 32;
            while (bits < need) {
                if (pos >= 870) return 0;
                reservoir |= (uint64_t)src[pos++] << bits;
                bits += 8;
            }
            limbs[i] = (uint32_t)(reservoir & ((UINT64_C(1) << need) - 1));
            reservoir >>= need;
            bits -= need;
        }
        unsigned active = 14;
        for (unsigned i = 0; i < 32; ++i) {
            uint64_t rem = 0;
            for (unsigned j = active; j > 0; --j) {
                uint64_t v = (rem << 32) | limbs[j-1];
                uint32_t quotient = (uint32_t)(v / Q);
                limbs[j-1] = quotient;
                rem = v - (uint64_t)quotient * Q;
            }
            c[32*g+i] = (uint16_t)rem;
            while (active && limbs[active-1] == 0) --active;
        }
        if (active) return 0;
    }
    return pos == 870 && bits == 0;
}

/* Consume the most significant end of the fixed-width little-endian payload. */
static int state_key(const uint8_t *src, uint16_t c[512]) {
    if (*src++ != 0xa1) return 0;
    unsigned left = 870;
    uint64_t x = 0;
    while (x < LOW) {
        if (!left) return 0;
        x = (x << 8) | src[--left];
    }
    for (unsigned i = 511; i >= 2; --i) {
        uint64_t quotient = x / Q;
        c[i] = (uint16_t)(x - quotient * Q);
        x = quotient;
        while (x < LOW) {
            if (!left) return 0;
            x = (x << 8) | src[--left];
        }
    }
    if (left || x >= 2*LOW) return 0;
    x -= LOW;
    c[0] = (uint16_t)(x / Q);
    c[1] = (uint16_t)(x % Q);
    return 1;
}

int restore(unsigned mode, const uint8_t *src, size_t bytes, uint8_t *out, size_t count) {
    if (mode > 2) return 0;
    size_t stride = mode == 0 ? 897 : 871;
    if (bytes % stride || bytes / stride != count) return 0;
    for (size_t i = 0; i < count; ++i, src += stride, out += 897) {
        if (mode == 0) {
            if (*src != 9) return 0;
            memcpy(out, src, 897);
        } else {
            uint16_t c[512];
            if (!(mode == 1 ? group_key(src, c) : state_key(src, c))) return 0;
            stock_key(c, out);
        }
    }
    return 1;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def coefficients(pk):
    require(len(pk) == STOCK and pk[0] == 9, 'stock key framing')
    packed = int.from_bytes(pk[1:], 'big')
    c = [(packed >> (14 * i)) & 16383 for i in reversed(range(N))]
    require(max(c) < Q, 'stock coefficient range')
    return c


def stock(c):
    packed = 0
    for value in c:
        packed = (packed << 14) | value
    return b'\x09' + packed.to_bytes(896, 'big')


def groups(c):
    packed = 0
    for start in range(0, N, 32):
        rank = 0
        for value in reversed(c[start:start+32]):
            rank = rank * Q + value
        packed |= rank << ((start // 32) * 435)
    return b'\xa0' + packed.to_bytes(870, 'little')


def state(c):
    x = L + c[0]*Q + c[1]
    wire = bytearray()
    for value in c[2:]:
        while x >= 256*Q:
            wire.append(x & 255)
            x >>= 8
        x = Q*x + value
    wire.extend(x.to_bytes((x.bit_length()+7)//8, 'little'))
    require(len(wire) <= 870, 'state exceeded proven payload bound')
    return b'\xa1' + bytes(wire).ljust(870, b'\x00')


def integer_bounds():
    # If j bytes spill, y=floor(x/256^j) lies in [Q,256Q). Hence
    # (Q*y+c+1)*256^j <= (Q+1)*y*256^j <= (Q+1)*x.
    # The little-endian spilled suffix is strictly below 256^total_spills.
    # Starting below 2L, the entire payload integer is below this upper bound.
    upper = 2*L*(Q+1)**(N-2)
    require(upper <= 1 << 6960, 'fixed frame proof')
    require(256*L <= 1 << 36, 'native state bound')
    require((1 << 6952) < Q**N <= (1 << 6960), 'fixed payload minimum')
    require((Q**32-1).bit_length() == 435, 'group width')
    return {'payload_capacity_bits': 6960, 'upper_bound_bits': upper.bit_length(),
            'minimum_fixed_payload_bytes': 870, 'max_normalized_state': 256*L-1}


def build(tmp):
    folder = Path(tmp)
    src, so = folder/'panel.c', folder/'panel.so'
    src.write_text(NATIVE)
    subprocess.run(['cc', *FLAGS, str(src), '-o', str(so)], check=True)
    lib = ctypes.CDLL(str(so))
    fn = lib.restore
    fn.argtypes = [ctypes.c_uint, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
    fn.restype = ctypes.c_int
    return fn


def self_test(fn):
    rng = random.Random(1877)
    vectors = [[0]*N, [Q-1]*N, [0, Q-1]*(N//2)]
    vectors.extend([[(start+i) % Q for i in range(N)] for start in range(0, Q, N)])
    vectors.extend([[rng.randrange(Q) for _ in range(N)] for _ in range(32)])
    buf = ctypes.create_string_buffer(STOCK)
    for c in vectors:
        pk = stock(c)
        require(coefficients(pk) == c, 'stock packing oracle')
        for mode, wire in enumerate((pk, groups(c), state(c))):
            require(fn(mode, wire, len(wire), buf, 1) and buf.raw == pk, 'native boundary replay')
    for mode, tag in ((1, 160), (2, 161)):
        good = (groups if mode == 1 else state)(vectors[0])
        for bad in (good[:-1], good+b'\0', b'\0'+good[1:], bytes([tag])+b'\xff'*870):
            require(not fn(mode, bad, len(bad), buf, 1), 'accepted invalid framing or rank')
    require(not fn(2, b'\xa1'+bytes(870), WIRE, buf, 1), 'accepted empty state')
    return len(vectors)


def fresh():
    rows = []
    for i in range(COUNT):
        msg = hashlib.sha256(f'Sitoshi bounded-state panel/{i}'.encode()).digest()
        with oqs.Signature(SCHEME) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        rows.append({'pk': pk.hex(), 'message': msg.hex(), 'signature': sig.hex()})
    return rows


def prepare(fn, rows):
    require(len(rows) == COUNT and len({r['pk'] for r in rows}) == COUNT, 'key fixture count')
    corpora = [bytearray() for _ in MODES]
    buf = ctypes.create_string_buffer(STOCK)
    with oqs.Signature(SCHEME) as verifier:
        for r in rows:
            pk, msg, sig = (bytes.fromhex(r[k]) for k in ('pk', 'message', 'signature'))
            c = coefficients(pk)
            require(len(sig) == 666 and len(msg) == 32, 'signed fixture framing')
            require(not verifier.verify(msg+b'!', sig, pk), 'changed message verified')
            for m, wire in enumerate((pk, groups(c), state(c))):
                require(len(wire) == WIDTH[m], 'wire width')
                require(fn(m, wire, len(wire), buf, 1) and buf.raw == pk, 'fresh key restoration')
                require(verifier.verify(msg, sig, buf.raw), 'stock signature failed')
                corpora[m].extend(wire)
    return list(map(bytes, corpora))


ORDERS = list(itertools.permutations(range(3))) * 6


def measure(fn, corpora):
    buf = ctypes.create_string_buffer(STOCK*COUNT)
    out = []
    for order in ORDERS:
        row = {'order': list(order), 'batch_thread_ns': {}}
        for m in order:
            wire = corpora[m]
            start = time.thread_time_ns()
            ok = fn(m, wire, len(wire), buf, COUNT)
            elapsed = time.thread_time_ns() - start
            require(ok and buf.raw == corpora[0], 'timed batch differs')
            row['batch_thread_ns'][MODES[m]] = elapsed
        out.append(row)
    return out


def summarize(rows):
    require([r['order'] for r in rows] == list(map(list, ORDERS)), 'timing order mismatch')
    times = [r['batch_thread_ns'] for r in rows]
    require(all(set(t) == set(MODES) and all(type(n) is int and n > 0 for n in t.values()) for t in times), 'timing record')
    ratios = [t['bounded_state']/t['group435'] for t in times]
    return {'median_batch_ns_per_key': {m: statistics.median(t[m] for t in times)/COUNT for m in MODES},
            'median_paired_state_over_group': statistics.median(ratios),
            'state_faster_rounds': sum(r < 1 for r in ratios), 'rounds': len(times)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    replay = parser.parse_args().replay
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'pinning failed')
    old = json.loads(DATA.read_text()) if replay else None
    with tempfile.TemporaryDirectory() as tmp:
        fn = build(tmp)
        bounds = integer_bounds()
        boundary_count = self_test(fn)
        fixtures = old['signed_fixtures'] if replay else fresh()
        corpora = prepare(fn, fixtures)
        checks = {'scheme': SCHEME, 'integer_bounds': bounds, 'boundary_vectors': boundary_count,
                  'bytes_per_key': dict(zip(MODES, WIDTH)), 'script_sha256': sha(Path(__file__).read_bytes()),
                  'corpus_sha256': {m: sha(w) for m, w in zip(MODES, corpora)}}
        if replay:
            require(all(old[k] == v for k, v in checks.items()), 'dataset replay mismatch')
            summary = summarize(old['trials'])
            require(summary == old['timing_summary'], 'timing summary mismatch')
        else:
            trials = measure(fn, corpora)
            summary = summarize(trials)
            record = dict(checks, signed_fixtures=fixtures, trials=trials, timing_summary=summary,
                          host=platform.uname()._asdict(), pinned_cpu=cpu, compile_flags=FLAGS,
                          compiler=subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                          liboqs_version=oqs.oqs_version(), clock='thread_time_ns',
                          scope='Warm single-core relay restoration. Both native codecs use the same stock-key writer. Group435 is an independent implementation of the 32-coefficient grouping. Signing, stock verification, network transport and sender encoding are outside the timers. The two mode bytes are experimental.')
            DATA.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False) as f:
                json.dump(record, f, sort_keys=True, indent=2, allow_nan=False)
                f.write('\n')
            os.replace(f.name, DATA)
    print(json.dumps({'status': 'PASS', 'replay': replay, 'dataset': DATA.name,
                      'sha256': sha(DATA.read_bytes()), 'timing_summary': summary}))


if __name__ == '__main__':
    main()
