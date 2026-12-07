"""Compare two full-domain relay encodings for Falcon-padded-512 public keys.

Both experimental frames have a one-byte layout tag followed by a big-endian
bitstream. Each group is the base-12289 integer of its coefficients in Falcon
wire order. Group widths are fixed. The last byte is right-padded with zeros.
The receiver restores the original Falcon key before checking the signature.
"""
import ctypes
import hashlib
import json
import os
import platform
import random
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

Q = 12289
N = 512
COUNT = 256
SUITE = 'Falcon-padded-512'
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/falcon_first_disclosure_grouped_radix.json'
TAGS = {512: 0xa1, 17: 0xa2}
RAW = 897
FRAME = 871
ROUNDS = 12

NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>

namespace {
constexpr unsigned q = 12289;
constexpr int count = 512;
using Coeffs = std::array<uint16_t, count>;
using Words = std::array<uint32_t, 218>;

struct Reader {
    const uint8_t* p;
    uint64_t buf = 0;
    unsigned bits = 0;
    uint32_t take(unsigned width) {
        while (bits < width) {
            buf = (buf << 8) | *p++;
            bits += 8;
        }
        bits -= width;
        return uint32_t((buf >> bits) & ((uint64_t(1) << width) - 1));
    }
    bool zero_tail() const { return (buf & ((uint64_t(1) << bits) - 1)) == 0; }
};

struct Writer {
    uint8_t* p;
    uint64_t buf = 0;
    unsigned bits = 0;
    void put(unsigned width, uint32_t value) {
        buf = (buf << width) | value;
        bits += width;
        while (bits >= 8) {
            bits -= 8;
            *p++ = uint8_t(buf >> bits);
        }
    }
    void finish() { if (bits) *p++ = uint8_t(buf << (8 - bits)); }
};

unsigned width_for(int size) {
    if (size == 512) return 6956;
    if (size == 17) return 231;
    return 28;  // The final two coefficients of the grouped layout.
}

void encode_group(const uint16_t* coeff, int size, Writer& out) {
    Words words;
    words[0] = 0;
    int used = 1;
    for (int i = 0; i < size; ++i) {
        uint64_t carry = coeff[i];
        for (int j = 0; j < used; ++j) {
            uint64_t value = uint64_t(words[j]) * q + carry;
            words[j] = uint32_t(value);
            carry = value >> 32;
        }
        if (carry) words[used++] = uint32_t(carry);
    }
    unsigned width = width_for(size);
    int high = int((width - 1) / 32);
    for (int j = high; j >= 0; --j) {
        out.put(j == high ? width - 32 * high : 32, j < used ? words[j] : 0);
    }
}

bool decode_group(Reader& in, uint16_t* coeff, int size) {
    Words words;
    unsigned width = width_for(size);
    int used = int((width + 31) / 32);
    for (int j = used - 1; j >= 0; --j) {
        words[j] = in.take(j == used - 1 ? width - 32 * j : 32);
    }
    for (int i = size - 1; i >= 0; --i) {
        uint64_t rem = 0;
        for (int j = used - 1; j >= 0; --j) {
            uint64_t value = (rem << 32) | words[j];
            words[j] = uint32_t(value / q);
            rem = value % q;
        }
        coeff[i] = uint16_t(rem);
        while (used > 1 && words[used - 1] == 0) --used;
    }
    return used == 1 && words[0] == 0;
}

bool convert(const uint8_t* src, uint8_t* dst, int group, bool decode) {
    const uint8_t tag = group == 17 ? 0xa2 : 0xa1;
    if (src[0] != (decode ? tag : 9)) return false;
    Reader in{src + 1};
    Writer out{dst + 1};
    Coeffs coeff;
    dst[0] = decode ? 9 : tag;
    if (!decode) {
        for (auto& c : coeff) {
            c = uint16_t(in.take(14));
            if (c >= q) return false;
        }
    }
    for (int i = 0; i < count; i += group) {
        int size = std::min(group, count - i);
        if (decode) {
            if (!decode_group(in, coeff.data() + i, size)) return false;
        } else {
            encode_group(coeff.data() + i, size, out);
        }
    }
    if (!in.zero_tail()) return false;
    if (decode) for (auto c : coeff) out.put(14, c);
    out.finish();
    return true;
}
}

extern "C" int run_batch(const uint8_t* src, size_t src_bytes, uint8_t* dst,
                         size_t dst_bytes, size_t n, int group, int decode) {
    if ((group != 512 && group != 17) || (decode != 0 && decode != 1)) return 0;
    size_t step = decode ? 871 : 897;
    size_t out_step = decode ? 897 : 871;
    if (n != src_bytes / step || src_bytes % step ||
        n != dst_bytes / out_step || dst_bytes % out_step) return 0;
    for (size_t i = 0; i < n; ++i) {
        if (!convert(src + i * step, dst + i * out_step, group, decode)) return 0;
    }
    return 1;
}
'''


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def pack(fields):
    value = width = 0
    for integer, bits in fields:
        check(0 <= integer < 1 << bits, 'oracle field exceeds width')
        value = (value << bits) | integer
        width += bits
    return (value << (-width % 8)).to_bytes((width + 7) // 8, 'big')


def layout(group):
    return [min(group, N - i) for i in range(0, N, group)]


def oracle(raw, group):
    check(len(raw) == RAW and raw[0] == 9, 'unexpected Falcon public-key format')
    body = int.from_bytes(raw[1:], 'big')
    coeff = [(body >> (14 * (N - i - 1))) & 16383 for i in range(N)]
    check(max(coeff) < Q, 'noncanonical Falcon coefficient')
    fields = []
    offset = 0
    for size in layout(group):
        value = 0
        for c in coeff[offset:offset + size]:
            value = Q * value + c
        fields.append((value, (Q**size - 1).bit_length()))
        offset += size
    return bytes([TAGS[group]]) + pack(fields)


def build(directory):
    compiler = shutil.which('g++')
    check(compiler, 'g++ missing')
    src = directory / 'codec.cpp'
    lib = directory / 'codec.so'
    src.write_text(NATIVE, encoding='utf-8')
    flags = ['-std=c++14', '-O3', '-fPIC', '-shared', '-Wall', '-Wextra', '-Werror']
    subprocess.run([compiler, *flags, str(src), '-o', str(lib)], check=True)
    fn = ctypes.CDLL(str(lib)).run_batch
    ptr, size = ctypes.c_void_p, ctypes.c_size_t
    fn.argtypes = [ptr, size, ptr, size, size, ctypes.c_int, ctypes.c_int]
    fn.restype = ctypes.c_int
    version = subprocess.check_output([compiler, '--version'], text=True).splitlines()[0]
    return fn, version, flags


def buffer(data):
    return ctypes.create_string_buffer(data, len(data))


def convert_once(fn, data, group, decode, valid):
    dst = ctypes.create_string_buffer(RAW if decode else FRAME)
    rc = fn(buffer(data), len(data), dst, len(dst), 1, group, decode)
    check(rc == int(valid), f'unexpected codec status group={group} decode={decode}')
    return dst.raw


def controls(fn, group):
    for digits in ([0] * N, [Q - 1] * N, [0, Q - 1] * (N // 2)):
        raw = b'\x09' + pack((c, 14) for c in digits)
        wire = oracle(raw, group)
        check(convert_once(fn, raw, group, False, True) == wire, 'edge encode')
        check(convert_once(fn, wire, group, True, True) == raw, 'edge decode')
    invalid_raw = b'\x09' + pack((c, 14) for c in [Q] + [0] * (N - 1))
    convert_once(fn, invalid_raw, group, False, False)
    zeros = bytes([TAGS[group]]) + bytes(FRAME - 1)
    for malformed in (zeros[:-1], zeros + b'\x00', b'\xff' + zeros[1:], zeros[:-1] + b'\x01'):
        convert_once(fn, malformed, group, True, False)
    sizes = layout(group)
    for pos, size in enumerate(sizes):
        fields = [(Q**s if i == pos else 0, (Q**s - 1).bit_length()) for i, s in enumerate(sizes)]
        convert_once(fn, bytes([TAGS[group]]) + pack(fields), group, True, False)


def corpus():
    keys, messages, signatures = [], [], []
    for index in range(COUNT):
        msg = hashlib.sha256(b'Sitoshi/Falcon/first-disclosure/v1' + index.to_bytes(4, 'big')).digest()
        with oqs.Signature(SUITE) as signer:
            key = signer.generate_keypair()
            sig = signer.sign(msg)
        check(len(key) == RAW and len(sig) == 666, 'suite width changed')
        keys.append(key)
        messages.append(msg)
        signatures.append(sig)
    check(len(set(keys)) == COUNT, 'duplicate key')
    return keys, messages, signatures


def vector(key, sig):
    def field(data):
        check(253 <= len(data) <= 65535, 'unexpected CompactSize range')
        return b'\xfd' + len(data).to_bytes(2, 'little') + data
    return b'\x02' + field(key) + field(sig)


def experiment(fn):
    keys, messages, sigs = corpus()
    raw = b''.join(keys)
    jobs, lengths, widths = {}, {}, {}
    for group in TAGS:
        sizes = layout(group)
        widths[group] = sum((Q**s - 1).bit_length() for s in sizes)
        minimum = ((Q**N - 1).bit_length() + 7) // 8
        check((widths[group] + 7) // 8 == minimum == FRAME - 1, 'full-domain byte bound')
        controls(fn, group)
        frames = [oracle(k, group) for k in keys]
        encoded = b''.join(frames)
        for decode, source, expected in ((0, raw, encoded), (1, encoded, raw)):
            jobs[group, decode] = (buffer(source), ctypes.create_string_buffer(len(expected)), expected)
        lengths[group] = sum(len(vector(k, s)) for k, s in zip(frames, sigs))
    canonical = sum(len(vector(k, s)) for k, s in zip(keys, sigs))

    def sample(job):
        group, decode = job
        src, dst, expected = jobs[job]
        args = (src, len(src), dst, len(dst), COUNT, group, decode)
        start = time.thread_time_ns()
        rc = fn(*args)
        elapsed = time.thread_time_ns() - start
        check(rc == 1 and dst.raw == expected and elapsed > 0, 'native batch or oracle mismatch')
        return elapsed

    for job in jobs:
        sample(job)
    order = list(jobs)
    random.Random(2355).shuffle(order)
    timings = {job: [] for job in jobs}
    for r in range(ROUNDS):
        shift = r % len(order)
        rotated = order[shift:] + order[:shift]
        for job in rotated:
            timings[job].append(sample(job))

    with oqs.Signature(SUITE) as verifier:
        for group in TAGS:
            restored = jobs[group, 1][1].raw
            for i, (msg, sig) in enumerate(zip(messages, sigs)):
                pk = restored[i * RAW:(i + 1) * RAW]
                check(verifier.verify(msg, sig, pk), 'restored public key failed verification')
                changed = bytes([msg[0] ^ 1]) + msg[1:]
                check(not verifier.verify(changed, sig, pk), 'changed digest accepted')

    cpu = {}
    for decode, name in ((0, 'encode'), (1, 'decode')):
        whole, grouped = timings[512, decode], timings[17, decode]
        cpu[name] = {
            'whole_batch_thread_ns': whole, 'grouped_batch_thread_ns': grouped,
            'median_whole_ns_per_key': statistics.median(whole) / COUNT,
            'median_grouped_ns_per_key': statistics.median(grouped) / COUNT,
            'median_paired_whole_over_grouped': statistics.median(a / b for a, b in zip(whole, grouped)),
            'pairs_grouped_faster': sum(b < a for a, b in zip(whole, grouped)),
        }
    check(all(canonical - size == COUNT * (RAW - FRAME) for size in lengths.values()), 'framing delta')
    return {
        'suite': SUITE, 'independent_keys': COUNT, 'paired_rounds': ROUNDS,
        'public_corpus_sha256': hashlib.sha256(b''.join(k + m + s for k, m, s in zip(keys, messages, sigs))).hexdigest(),
        'framed_key_B': FRAME, 'payload_bits_before_final_padding_by_group_size': widths,
        'canonical_two_item_vectors_B': canonical, 'relay_two_item_vectors_B_by_group_size': lengths,
        'valid_signatures_per_layout': COUNT, 'changed_digest_rejections_per_layout': COUNT,
        'timing': cpu,
        'scope': 'Fresh public keys. Hot batch on one host core. Timed regions cover key encoding or decoding only. The whole-key arm is a same-kernel baseline. Both layouts are experimental relay formats. No consensus price or deployment verdict follows from this run.'
    }


def main():
    with tempfile.TemporaryDirectory() as tmp:
        fn, compiler, flags = build(Path(tmp))
        allowed = os.sched_getaffinity(0)
        core = min(allowed)
        os.sched_setaffinity(0, {core})
        try:
            check(os.sched_getaffinity(0) == {core}, 'CPU pin failed')
            report = experiment(fn)
        finally:
            os.sched_setaffinity(0, allowed)
    cpuinfo = Path('/proc/cpuinfo').read_text()
    model = next((line.partition(':')[2].strip() for line in cpuinfo.splitlines() if line.startswith('model name')), platform.machine())
    report.update(status='PASS', cpu=core, cpu_model=model, host_arch=platform.machine(), compiler=compiler,
                  flags=flags, liboqs=oqs.oqs_version(), source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
        staging = Path(out.name)
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
    try:
        check(json.loads(staging.read_text())['status'] == 'PASS', 'dataset readback failed')
        os.replace(staging, DATA)
    finally:
        staging.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'timing': report['timing'],
                      'canonical_vectors_B': report['canonical_two_item_vectors_B'],
                      'relay_vectors_B': report['relay_two_item_vectors_B_by_group_size'],
                      'verified_per_layout': COUNT}, sort_keys=True))


if __name__ == '__main__':
    main()
