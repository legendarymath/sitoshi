"""Measure a reversible Falcon-padded-512 first-use public-key encoding.

Each five-residue group stores the low nibble of its first residue separately.
The remaining integer fits in 64 bits. Two such groups share one nibble byte.
The final two residues use a four-byte little-endian radix-q integer. The header
is retained for comparison. A protocol carrying this research format would
need to identify it explicitly. Stock liboqs receives only standard keys.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs

Q = 12289
N = 512
STOCK = 897
PACKED = 872
SIG = 666
CASES = 128
ALG = 'Falcon-padded-512'
U8 = ct.POINTER(ct.c_uint8)

C = r'''
#include <oqs/oqs.h>
#include <stddef.h>
#include <stdint.h>

#define Q 12289u
#define STOCK 897u
#define PACKED 872u
#define SIGLEN 666u

struct writer {
    uint8_t *out;
    uint32_t bits;
    unsigned used;
    size_t pos;
};

static void put14(struct writer *w, unsigned v) {
    w->bits = (w->bits << 14) | v;
    w->used += 14;
    while (w->used >= 8) {
        w->used -= 8;
        w->out[w->pos++] = (uint8_t)(w->bits >> w->used);
    }
}

static uint64_t load_le(const uint8_t *p, unsigned n) {
    uint64_t x = 0;
    for (unsigned i = 0; i < n; ++i) x |= (uint64_t)p[i] << (8 * i);
    return x;
}

static int five(struct writer *w, const uint8_t *p, unsigned low) {
    uint64_t x = load_le(p, 8);
    unsigned v[5];
    for (unsigned i = 4; i > 0; --i) {
        v[i] = (unsigned)(x % Q);
        x /= Q;
    }
    if (x > (Q - 1) / 16) return 0;
    v[0] = (unsigned)(16 * x) + low;
    if (v[0] >= Q) return 0;
    for (unsigned i = 0; i < 5; ++i) put14(w, v[i]);
    return 1;
}

int expand_key(const uint8_t *src, size_t len, uint8_t *dst) {
    if (len != PACKED || src[0] != 9) return 0;
    dst[0] = 9;
    struct writer w = {dst, 0, 0, 1};
    const uint8_t *p = src + 1;
    for (unsigned pair = 0; pair < 51; ++pair, p += 17) {
        if (!five(&w, p + 1, p[0] & 15)) return 0;
        if (!five(&w, p + 9, p[0] >> 4)) return 0;
    }
    uint32_t tail = (uint32_t)load_le(p, 4);
    if (tail >= Q * Q) return 0;
    put14(&w, tail / Q);
    put14(&w, tail % Q);
    return w.pos == STOCK && w.used == 0;
}

int check_panel(const OQS_SIG *alg, const uint8_t *keys, int packed,
                const uint8_t *messages, const uint8_t *sigs, size_t count) {
    uint8_t stock[STOCK];
    size_t stride = packed ? PACKED : STOCK;
    for (size_t i = 0; i < count; ++i) {
        const uint8_t *key = keys + i * stride;
        if (packed) {
            if (!expand_key(key, stride, stock)) return 0;
            key = stock;
        }
        if (OQS_SIG_verify(alg, messages + i * 32, 32, sigs + i * SIGLEN,
                           SIGLEN, key) != OQS_SUCCESS) return 0;
    }
    return 1;
}
'''


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def stock_bytes(values):
    require(len(values) == N and all(0 <= x < Q for x in values), 'residue range')
    x = 0
    for v in values:
        x = (x << 14) | v
    return b'\x09' + x.to_bytes(STOCK - 1, 'big')


def read_stock(key):
    require(len(key) == STOCK and key[0] == 9, 'stock key framing')
    x = int.from_bytes(key[1:], 'big')
    values = [(x >> (14 * i)) & 16383 for i in reversed(range(N))]
    require(stock_bytes(values) == key, 'stock key round-trip')
    return values


def pack(values):
    require(len(values) == N and all(0 <= v < Q for v in values), 'encoder range')
    result = bytearray([9])
    for start in range(0, 510, 10):
        result.append((values[start] & 15) | ((values[start + 5] & 15) << 4))
        for k in (start, start + 5):
            x = values[k] // 16
            for v in values[k + 1:k + 5]:
                x = x * Q + v
            result.extend(x.to_bytes(8, 'little'))
    result.extend((values[-2] * Q + values[-1]).to_bytes(4, 'little'))
    require(len(result) == PACKED, 'packed length')
    return bytes(result)


def array(data):
    return (ct.c_uint8 * len(data)).from_buffer_copy(data)


def loaded_oqs():
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.name.startswith('liboqs.so') and path.is_file():
                return path.resolve()
    raise RuntimeError('Cannot locate the liboqs shared object loaded by oqs-python')


def build(directory, library):
    source = directory / 'codec.c'
    output = directory / 'codec.so'
    source.write_text(C)
    cc = os.environ.get('CC', 'cc')
    includes = ['-I' + str(library.parent.parent / 'include')]
    if shutil.which('pkg-config'):
        import shlex
        flags = subprocess.run(['pkg-config', '--cflags-only-I', 'liboqs'], capture_output=True, text=True)
        if flags.returncode == 0:
            includes.extend(shlex.split(flags.stdout))
    subprocess.run([cc, '-std=c11', '-O3', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared', *includes, str(source), str(library), '-o', str(output)], check=True)
    native = ct.CDLL(str(output))
    native.expand_key.argtypes = [U8, ct.c_size_t, U8]
    native.expand_key.restype = ct.c_int
    native.check_panel.argtypes = [ct.c_void_p, U8, ct.c_int, U8, U8, ct.c_size_t]
    native.check_panel.restype = ct.c_int
    compiler = subprocess.check_output([cc, '--version'], text=True).splitlines()[0]
    return native, compiler


def expand(native, wire):
    dst = (ct.c_uint8 * STOCK)()
    ok = native.expand_key(array(wire), len(wire), dst)
    return bytes(dst) if ok else None


def boundaries(native):
    largest_word = ((Q - 1) // 16 + 1) * Q**4 - 1
    require(largest_word < 2**64, 'word width')
    for vector in ([0] * N, [Q - 1] * N, [0, Q - 1] * 256, [15, 16, 12287, 12288] * 128):
        require(expand(native, pack(vector)) == stock_bytes(vector), 'boundary vector')
    zero = pack([0] * N)
    malformed = [zero[:-1], zero + b'\x00', b'\x08' + zero[1:], zero[:-4] + (Q * Q).to_bytes(4, 'little')]
    # An initial residue of 12289 is the first invalid one, even though its
    # high part fits the same 64-bit range used by the valid residue 12288.
    for pair in range(51):
        pos = 1 + 17 * pair
        for side in range(2):
            item = bytearray(zero)
            item[pos] = 1 << (4 * side)
            j = pos + 1 + 8 * side
            item[j:j + 8] = ((Q // 16) * Q**4).to_bytes(8, 'little')
            malformed.append(bytes(item))
            item[j:j + 8] = b'\xff' * 8
            malformed.append(bytes(item))
    require(all(expand(native, w) is None for w in malformed), 'accepted malformed compact key')
    return len(malformed)


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    library = loaded_oqs()
    base = ct.CDLL(str(library))
    base.OQS_SIG_new.argtypes = [ct.c_char_p]
    base.OQS_SIG_new.restype = ct.c_void_p
    base.OQS_SIG_free.argtypes = [ct.c_void_p]
    base.OQS_SIG_free.restype = None
    with tempfile.TemporaryDirectory() as tmp:
        native, compiler = build(Path(tmp), library)
        rejected = boundaries(native)
        keys, wires, messages, sigs = [], [], [], []
        for i in range(CASES):
            message = hashlib.sha256(b'Sitoshi/Falcon/disclosure/radix68/v1' + i.to_bytes(4, 'little')).digest()
            with oqs.Signature(ALG) as signer:
                key = signer.generate_keypair()
                sig = signer.sign(message)
                require(len(sig) == SIG and signer.verify(message, sig, key), 'stock payment')
                wire = pack(read_stock(key))
                rebuilt = expand(native, wire)
                require(rebuilt == key and signer.verify(message, sig, rebuilt), 'expanded payment')
                changed = bytes([message[0] ^ 1]) + message[1:]
                require(not signer.verify(changed, sig, rebuilt), 'changed payment')
            keys.append(key)
            wires.append(wire)
            messages.append(message)
            sigs.append(sig)
        require(len(set(keys)) == CASES, 'owner key collision')
        with oqs.Signature(ALG) as verifier:
            for i in range(CASES):
                foreign = expand(native, wires[(i + 1) % CASES])
                require(not verifier.verify(messages[i], sigs[i], foreign), 'foreign key')
        key_arrays = [array(b''.join(records)) for records in (keys, wires)]
        msg_array, sig_array = array(b''.join(messages)), array(b''.join(sigs))
        alg = base.OQS_SIG_new(ALG.encode())
        require(alg, 'native Falcon unavailable')
        trials = []
        try:
            def panel(mode):
                return native.check_panel(alg, key_arrays[mode], mode, msg_array, sig_array, CASES)
            for mode in (0, 1):
                require(panel(mode) == 1, 'warmup verification')
            for i in range(12):
                order = (i % 2, 1 - i % 2)
                times = [0, 0]
                for mode in order:
                    start = time.thread_time_ns()
                    ok = panel(mode)
                    times[mode] = time.thread_time_ns() - start
                    require(ok == 1, 'native batch verification')
                trials.append({'first': ['stock', 'packed'][order[0]], 'stock_ns': times[0], 'packed_ns': times[1]})
        finally:
            base.OQS_SIG_free(alg)
        floor_bytes = ((Q**N - 1).bit_length() + 7) // 8
        require(PACKED - 1 == floor_bytes + 1, 'full residue-space bound')
        # Both item lengths occupy three CompactSize bytes in both encodings.
        item_totals = {label: sum(3 + len(k) + 3 + len(s) for k, s in zip(records, sigs)) for label, records in [('stock', keys), ('packed', wires)]}
        require(item_totals['stock'] - item_totals['packed'] == 25 * CASES, 'wire delta')
        print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'machine': platform.machine(), 'cpu': cpu, 'compiler': compiler, 'liboqs': oqs.oqs_version(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'distinct_keys': len(set(keys)), 'exact_restores': CASES, 'changed_payment_rejections': CASES, 'foreign_key_rejections': CASES, 'malformed_codec_rejections': rejected, 'stock_key_bytes': len(keys[0]), 'packed_key_bytes': len(wires[0]), 'full_residue_vector_fixed_width_floor_excluding_header': floor_bytes, 'key_and_signature_item_bytes': item_totals, 'median_verify_us_per_payment': {label: statistics.median(t[label + '_ns'] for t in trials) / (CASES * 1000) for label in ('stock', 'packed')}, 'median_paired_packed_over_stock': statistics.median(t['packed_ns'] / t['stock_ns'] for t in trials), 'paired_panel_thread_ns': trials, 'scope': 'Disposable keys, distinct payment digests and warm native liboqs verification. The size floor covers all residue vectors. Wire totals cover two framed items only. Timing excludes transaction parsing, commitment hashing and signer work. Consumer-node block pricing, device RAM and FN-DSA conformance require separate evidence.'}, sort_keys=True))


if __name__ == '__main__':
    run()
