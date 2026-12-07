"""Measure two fixed-width Falcon public-key relay encodings on signed first disclosures.

Run from any directory with Python 3, liboqs-python, and a native C11 compiler.
The pair codec emits low bits after each radix-q-squared step. The schedule
uses upper bounds on the carry, so every public key follows the same schedule.
The output replaces the public key only in a negotiated two-item relay vector.
"""
import ctypes
import hashlib
import json
import os
import platform
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'falcon_pair_carry_relay.json'
SUITE = 'Falcon-padded-512'
Q = 12289
N = 512
COUNT = 256
PAIRS = 15
KEY_BYTES = 897
CONTROL = 0
CARRY = 1

C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#define Q UINT64_C(12289)
#define KEY 897u
#define N 512u
#define PAIR_RADIX (Q * Q)
#define FOUR_RADIX (PAIR_RADIX * PAIR_RADIX)

static unsigned widths[N / 2], offsets[N / 2], final_bits, final_offset;
static uint64_t final_states;
static unsigned used_bits(uint64_t x) {
    unsigned n = 0;
    while (x) { ++n; x >>= 1; }
    return n;
}
unsigned init_plan(void) {
    uint64_t states = 1;
    unsigned offset = 0;
    for (unsigned i = 0; i < N / 2; ++i) {
        uint64_t span = states * PAIR_RADIX;
        unsigned bits = used_bits(span - 1);
        unsigned width = bits > 32 ? bits - 32 : 0;
        widths[i] = width;
        offsets[i] = offset;
        offset += width;
        states = 1 + ((span - 1) >> width);
    }
    final_states = states;
    final_bits = used_bits(states - 1);
    final_offset = offset;
    return offset + final_bits;
}
static unsigned body_bits(int codec) {
    return codec == 1 ? final_offset + final_bits : (N / 4) * 55;
}
/* Fields are little-endian bit strings. Destination starts zeroed. */
static void put(uint8_t *dst, unsigned pos, unsigned width, uint64_t value) {
    while (width) {
        unsigned shift = pos & 7u, take = 8u - shift;
        if (take > width) take = width;
        unsigned mask = (1u << take) - 1u;
        dst[pos / 8] |= (uint8_t)((value & mask) << shift);
        pos += take; width -= take; value >>= take;
    }
}
static uint64_t get(const uint8_t *src, unsigned pos, unsigned width) {
    uint64_t value = 0;
    unsigned written = 0;
    while (width) {
        unsigned shift = pos & 7u, take = 8u - shift;
        if (take > width) take = width;
        unsigned mask = (1u << take) - 1u;
        value |= (uint64_t)((src[pos / 8] >> shift) & mask) << written;
        pos += take; written += take; width -= take;
    }
    return value;
}
static int unpack_key(const uint8_t *key, uint16_t *a) {
    if (key[0] != 9) return 0;
    for (unsigned i = 0; i < N / 4; ++i) {
        uint64_t word = 0;
        for (unsigned j = 0; j < 7; ++j) word = (word << 8) | key[1 + 7*i + j];
        for (unsigned j = 4; j-- > 0;) {
            unsigned d = (unsigned)(word & 16383u);
            if (d >= Q) return 0;
            a[4*i + j] = (uint16_t)d;
            word >>= 14;
        }
    }
    return 1;
}
static void pack_key(const uint16_t *a, uint8_t *key) {
    key[0] = 9;
    for (unsigned i = 0; i < N / 4; ++i) {
        uint64_t word = 0;
        for (unsigned j = 0; j < 4; ++j) word = (word << 14) | a[4*i + j];
        for (unsigned j = 7; j-- > 0;) {
            key[1 + 7*i + j] = (uint8_t)word;
            word >>= 8;
        }
    }
}
static int encode(int codec, const uint8_t *key, uint8_t *body) {
    uint16_t a[N];
    if (!unpack_key(key, a)) return 0;
    memset(body, 0, (body_bits(codec) + 7) / 8);
    if (codec == 1) {
        uint64_t carry = 0;
        for (unsigned i = 0; i < N / 2; ++i) {
            uint64_t word = carry * PAIR_RADIX + a[2*i] * Q + a[2*i + 1];
            put(body, offsets[i], widths[i], word);
            carry = word >> widths[i];
        }
        put(body, final_offset, final_bits, carry);
    } else {
        for (unsigned i = 0; i < N / 4; ++i) {
            uint64_t word = 0;
            for (unsigned j = 0; j < 4; ++j) word = word * Q + a[4*i+j];
            put(body, 55*i, 55, word);
        }
    }
    return 1;
}
static int decode(int codec, const uint8_t *body, uint8_t *key) {
    uint16_t a[N];
    if (codec == 1) {
        unsigned bits = body_bits(codec);
        if ((bits & 7u) && (body[bits / 8] >> (bits & 7u))) return 0;
        uint64_t carry = get(body, final_offset, final_bits);
        if (carry >= final_states) return 0;
        for (unsigned i = N / 2; i-- > 0;) {
            uint64_t word = (carry << widths[i]) | get(body, offsets[i], widths[i]);
            uint64_t digit = word % PAIR_RADIX;
            carry = word / PAIR_RADIX;
            a[2*i] = (uint16_t)(digit / Q);
            a[2*i + 1] = (uint16_t)(digit % Q);
        }
        if (carry) return 0;
    } else {
        for (unsigned i = 0; i < N / 4; ++i) {
            uint64_t word = get(body, 55*i, 55);
            if (word >= FOUR_RADIX) return 0;
            for (unsigned j = 4; j-- > 0;) {
                a[4*i+j] = (uint16_t)(word % Q);
                word /= Q;
            }
        }
    }
    pack_key(a, key);
    return 1;
}
int convert(int codec, int inverse, const uint8_t *src, size_t in_size,
            uint8_t *dst, size_t out_size) {
    if (!final_states || (codec != 0 && codec != 1)) return 0;
    size_t body = (body_bits(codec) + 7) / 8;
    size_t in_step = inverse ? body : KEY, out_step = inverse ? KEY : body;
    if (!in_size || in_size % in_step || out_size % out_step ||
        in_size / in_step != out_size / out_step) return 0;
    while (in_size) {
        int ok = inverse ? decode(codec, src, dst) : encode(codec, src, dst);
        if (!ok) return 0;
        src += in_step; dst += out_step; in_size -= in_step;
    }
    return 1;
}
'''


def require(value, message):
    if not value:
        raise RuntimeError(message)


def schedule():
    states = 1
    widths = []
    peak_bits = 0
    for _ in range(N // 2):
        span = states * Q**2
        peak_bits = max(peak_bits, (span - 1).bit_length())
        width = max(0, (span - 1).bit_length() - 32)
        widths.append(width)
        states = (span + (1 << width) - 1) // (1 << width)
        require(states <= 2**32, 'carry bound exceeded')
    return widths, states, peak_bits


def canonical_key(digits):
    value = 0
    for digit in digits:
        value = (value << 14) | digit
    return b'\x09' + value.to_bytes(KEY_BYTES - 1, 'big')


def oracle(body, codec, widths, states):
    value = int.from_bytes(body, 'little')
    reverse = []
    if codec == CARRY:
        offset = sum(widths)
        carry = value >> offset
        require(carry < states, 'oracle terminal carry')
        for width in reversed(widths):
            offset -= width
            low = (value >> offset) & ((1 << width) - 1)
            carry, digit = divmod((carry << width) + low, Q**2)
            first, second = divmod(digit, Q)
            reverse.extend((second, first))
        require(carry == 0, 'oracle initial carry')
    else:
        for offset in reversed(range(0, 55 * (N // 4), 55)):
            digit = (value >> offset) & ((1 << 55) - 1)
            for _ in range(4):
                digit, last = divmod(digit, Q)
                reverse.append(last)
            require(digit == 0, 'oracle four-digit overflow')
    return canonical_key(reversed(reverse))


def build(tmp):
    cc = shlex.split(os.environ.get('CC') or 'cc')
    require(cc and shutil.which(cc[0]), 'C compiler unavailable')
    flags = ['-O3', '-std=c11', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC']
    src, lib = tmp / 'codec.c', tmp / 'codec.so'
    src.write_text(C_SOURCE, encoding='utf-8')
    subprocess.run([*cc, *flags, str(src), '-o', str(lib)], check=True)
    native = ctypes.CDLL(str(lib))
    native.init_plan.argtypes = []
    native.init_plan.restype = ctypes.c_uint
    native.convert.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
                               ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
    native.convert.restype = ctypes.c_int
    version = subprocess.check_output([*cc, '--version'], text=True).splitlines()[0]
    return native, {'command': cc, 'version': version, 'flags': flags}


def invoke(native, codec, inverse, data, size, accepted=True):
    out = ctypes.create_string_buffer(size)
    ok = native.convert(codec, inverse, data, len(data), out, size)
    require(bool(ok) == accepted, f'unexpected result for codec={codec} inverse={inverse}')
    return out.raw


def fixtures():
    records = []
    for i in range(COUNT):
        msg = hashlib.sha256(b'Sitoshi Falcon relay payment\x00' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(SUITE) as signer:
            key = signer.generate_keypair()
            sig = signer.sign(msg)
        require(len(key) == KEY_BYTES and len(sig) == 666, 'unexpected suite dimensions')
        records.append((key, msg, sig))
    require(len({row[0] for row in records}) == COUNT, 'repeated public key')
    return records


def vector(key_field, sig):
    def item(data):
        require(253 <= len(data) <= 65535, 'CompactSize domain for this fixture')
        return b'\xfd' + len(data).to_bytes(2, 'little') + data
    return b'\x02' + item(sig) + item(key_field)


def timing(native, inputs, output_sizes, inverse):
    outputs = [ctypes.create_string_buffer(n) for n in output_sizes]
    def run(codec):
        src, dst = inputs[codec], outputs[codec]
        start = time.thread_time_ns()
        ok = native.convert(codec, inverse, src, len(src), dst, len(dst))
        elapsed = time.thread_time_ns() - start
        require(ok and elapsed > 0, 'timed call failed')
        return elapsed
    run(CONTROL)
    run(CARRY)
    samples = [[], []]
    for r in range(PAIRS):
        order = (CONTROL, CARRY) if r % 2 == 0 else (CARRY, CONTROL)
        for codec in order:
            samples[codec].append(run(codec))
    return {'four_digit_batch_ns': samples[CONTROL], 'pair_carry_batch_ns': samples[CARRY],
            'four_digit_median_ns_per_key': statistics.median(samples[CONTROL]) / COUNT,
            'pair_carry_median_ns_per_key': statistics.median(samples[CARRY]) / COUNT,
            'paired_ns_per_key_saved_by_carry': [float(a-b) / COUNT for a,b in zip(*samples)],
            'pairs_carry_faster': sum(b < a for a,b in zip(*samples))}


def main():
    widths, states, peak = schedule()
    bits = sum(widths) + (states - 1).bit_length()
    minimum = ((Q**N - 1).bit_length() + 7) // 8
    sizes = [55 * (N // 4) // 8, (bits + 7) // 8]
    require(peak <= 64 and sizes[CARRY] == minimum, 'width or full-domain size gate')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    records = fixtures()
    raw = b''.join(row[0] for row in records)
    names = ['four_digit', 'pair_carry']
    totals = {'canonical': sum(len(vector(k,s)) for k,_,s in records)}
    bodies = []
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature(SUITE) as verifier:
        native, compiler = build(Path(tmp))
        require(native.init_plan() == bits, 'native schedule disagrees')
        for codec, size in enumerate(sizes):
            body = invoke(native, codec, False, raw, COUNT * size)
            restored = invoke(native, codec, True, body, len(raw))
            require(restored == raw, 'canonical key mismatch')
            total = 0
            for i, (key, msg, sig) in enumerate(records):
                part = body[i*size:(i+1)*size]
                checked = oracle(part, codec, widths, states)
                require(checked == key and verifier.verify(msg, sig, checked), 'signature replay')
                total += len(vector(bytes([codec + 1]) + part, sig))
            totals[names[codec]] = total
            bodies.append(body)
            for digits in ([0]*N, [Q-1]*N, [0,Q-1]*(N//2), [Q-1,0]*(N//2)):
                key = canonical_key(digits)
                part = invoke(native, codec, False, key, size)
                require(invoke(native, codec, True, part, KEY_BYTES) == key, 'boundary key')
                require(oracle(part, codec, widths, states) == key, 'oracle boundary key')
            invoke(native, codec, False, canonical_key([Q]+[0]*(N-1)), size, False)
            invoke(native, codec, False, bytes(KEY_BYTES), size, False)
            invoke(native, codec, True, body[:size-1], KEY_BYTES, False)
            invoke(native, codec, True, body[:size+1], KEY_BYTES, False)
        invalid = (Q**4).to_bytes(sizes[CONTROL], 'little')
        invoke(native, CONTROL, True, invalid, KEY_BYTES, False)
        for invalid_word in (states << sum(widths), 1 << bits):
            invoke(native, CARRY, True, invalid_word.to_bytes(sizes[CARRY], 'little'), KEY_BYTES, False)
        # The final carry is in range here. An unused low-field pattern still has to fail.
        offset = 0
        for width in widths:
            offset += width
            if width and (1 << offset) > 1:
                break
        # Use the maximum representable low fields at the last reachable carry.
        # This integer exceeds the reachable predecessor span when a ceiling rounded up.
        full_low = (states << sum(widths)) - 1
        try:
            oracle(full_low.to_bytes(sizes[CARRY], 'little'), CARRY, widths, states)
        except RuntimeError as err:
            require(str(err) == 'oracle initial carry', 'unexpected oracle rejection')
        else:
            raise RuntimeError('unused low-field control was accepted')
        invoke(native, CARRY, True, full_low.to_bytes(sizes[CARRY], 'little'), KEY_BYTES, False)
        timings = {'encode': timing(native, [raw,raw], [len(b) for b in bodies], False),
                   'decode': timing(native, bodies, [len(raw),len(raw)], True)}
    require(totals['canonical'] - totals['pair_carry'] == COUNT*(KEY_BYTES-1-minimum),
            'serialized vector accounting')
    report = {'status': 'PASS', 'suite': SUITE, 'keys': COUNT, 'verified_per_codec': COUNT,
              'body_B': dict(zip(names,sizes)), 'full_domain_minimum_body_B': minimum,
              'pair_carry_stream_bits': bits, 'maximum_intermediate_bits': peak,
              'relay_tag_B': 1, 'two_item_vectors_B': totals, 'timing': timings,
              'compiler': compiler, 'cpu_affinity': cpu, 'machine': platform.machine(),
              'liboqs': str(oqs.oqs_version()), 'corpus_key_sha256': hashlib.sha256(raw).hexdigest(),
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'scope': 'Public-key conversion and serialized vectors for independently signed digests. Timings exclude key generation, signature verification and transport. Both codecs preserve the canonical key. The four-digit control is local to this benchmark. T2359 used a different grouped codec.'}
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        json.dump(report, out, indent=2, allow_nan=False)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), **report}, allow_nan=False))


if __name__ == '__main__':
    main()
