"""Measure a native Falcon-padded-512 relay codec. Run from any directory."""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
M = 65536
L = 1 << 23
STOCK = 666
MARK = '// release-falcon-native-relay-roundtrip-v1'
REPLAYS = (
    'implementation/formal/release_mldsa44_hint_reference_crossover_z3.py',
    'implementation/formal/release_sr1h_scalar_range_prefix_deficits_z3.py',
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def model():
    # Fixed model, independent of keys and samples. Eight folded integers per bin.
    unit = 1 << 48
    scale = 512 * 166 ** 2
    weights = [0] * 512
    for u in range(4095):
        magnitude = (u + 1) // 2
        mass = unit * scale // (scale + magnitude ** 2)
        for _ in range(8):
            mass = mass * mass // unit
        weights[u >> 3] += mass
    total = sum(weights)
    free = M - len(weights)
    freq = [1 + w * free // total for w in weights]
    order = sorted(range(512), key=lambda i: (-(weights[i] * free % total), i))
    for i in order[:M - sum(freq)]:
        freq[i] += 1
    base = [0]
    for f in freq:
        base.append(base[-1] + f)
    require(base[-1] == M and min(freq) >= 1, 'frequency partition')
    return base


def certificate(base):
    f, state, q, rem, start = z3.Ints('frequency state quotient remainder start')
    answers = {}

    def exclude(name, assumptions, disagreement):
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(*assumptions, disagreement)
        result = str(solver.check())
        require(result == 'unsat', name + ' returned ' + result)
        answers[name] = result

    # A spill at threshold 32768*f lands at or above the inverse threshold 128*f.
    # Starting below the spill threshold also satisfies that lower bound.
    domain = [f >= 1, f <= M, state >= L, state < 256 * L]
    exclude('no_spill_lower_bound', domain + [state < 32768 * f], state < 128 * f)
    exclude('spill_lower_bound', [f >= 1, state >= 32768 * f], state / 256 < 128 * f)
    exclude('at_most_two_spills', domain, state / 65536 >= 32768 * f)
    exclude('inverse_reads_each_spill', domain, state / 256 >= L)
    packed = q * M + start + rem
    normalized = [q >= 128, q < 32768, rem >= 0, rem < f, start >= 0, start + f <= M]
    exclude('packed_state_and_inverse_slot', normalized,
            z3.Or(packed < L, packed >= 256 * L, packed / M != q, packed % M - start != rem))
    # Bind the abstract quotient to every frequency actually used by the codec.
    for width in sorted(set(b - a for a, b in zip(base, base[1:]))):
        exclude('quotient_' + str(width), [state >= 128 * width, state < 32768 * width],
                z3.Or(state / width < 128, state / width >= 32768))
    return {'solver': z3.get_version_string(), 'unsat_obligations': len(answers),
            'alphabet_bins': len(base) - 1, 'state_upper_exclusive': 256 * L}


NATIVE = r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
#include "table.h"
namespace {
const uint32_t L = 1u << 23;
const unsigned N = 666, START = 237;
uint16_t inverse_slot[65536];
struct Bits {
    unsigned pos, end;
    bool read(const uint8_t *p, unsigned n, unsigned &v) {
        if (pos + n > end) return false;
        v = 0;
        while (n--) { v = (v << 1) | ((p[pos >> 3] >> (7 - (pos & 7))) & 1); ++pos; }
        return true;
    }
    bool write(uint8_t *p, unsigned n, unsigned v) {
        if (pos + n > end) return false;
        while (n--) { p[pos >> 3] |= ((v >> n) & 1) << (7 - (pos & 7)); ++pos; }
        return true;
    }
};
unsigned encode(const uint8_t *raw, uint8_t *out) {
    if (raw[0] != 0x39) return 0;
    uint16_t high[512];
    uint8_t spills[1024];
    unsigned count = 0;
    std::memset(out, 0, N);
    out[0] = 0xa1;
    std::memcpy(out + 1, raw + 1, 40);
    Bits stock{41*8, N*8}, low{41*8, 233*8};
    for (unsigned i = 0; i < 512; ++i) {
        unsigned head, bit;
        if (!stock.read(raw, 8, head)) return 0;
        unsigned mag = head & 127;
        for (;;) {
            if (!stock.read(raw, 1, bit)) return 0;
            if (bit) break;
            mag += 128;
            if (mag > 2047) return 0;
        }
        if (head >= 128 && !mag) return 0;
        unsigned u = 2*mag - (head >> 7);
        high[i] = u >> 3;
        if (!low.write(out, 3, u & 7)) return 0;
    }
    while (stock.pos < stock.end) {
        unsigned pad;
        stock.read(raw, 1, pad);
        if (pad) return 0;
    }
    uint32_t state = L;
    for (int i = 511; i >= 0; --i) {
        unsigned b = high[i];
        uint32_t freq = base[b+1] - base[b];
        while (state >= 32768u * freq) {
            if (count == sizeof(spills)) return 0;
            spills[count++] = uint8_t(state);
            state >>= 8;
        }
        state = ((state / freq) << 16) + base[b] + state % freq;
    }
    if (START + count >= N) { std::memcpy(out, raw, N); return N; }
    for (unsigned i = 0; i < 4; ++i) out[233+i] = uint8_t(state >> (8*i));
    std::reverse_copy(spills, spills + count, out + START);
    return START + count;
}
bool decode(const uint8_t *wire, unsigned size, uint8_t *out) {
    if (size == N && wire[0] == 0x39) {
        uint8_t scratch[N];
        if (encode(wire, scratch) != N) return false;
        std::memcpy(out, wire, N);
        return true;
    }
    if (size < START || size >= N || wire[0] != 0xa1) return false;
    uint32_t state = 0;
    for (unsigned i = 0; i < 4; ++i) state |= uint32_t(wire[233+i]) << (8*i);
    if (state < L || state >= 256u*L) return false;
    std::memset(out, 0, N);
    out[0] = 0x39;
    std::memcpy(out + 1, wire + 1, 40);
    Bits low{41*8, 233*8}, stock{41*8, N*8};
    unsigned offset = START;
    for (unsigned i = 0; i < 512; ++i) {
        uint32_t slot = state & 65535;
        unsigned b = inverse_slot[slot], tail;
        state = (base[b+1] - base[b]) * (state >> 16) + slot - base[b];
        while (state < L) {
            if (offset == size) return false;
            state = (state << 8) | wire[offset++];
        }
        if (!low.read(wire, 3, tail)) return false;
        unsigned u = 8*b + tail, mag = (u+1) >> 1;
        if (mag > 2047 || !stock.write(out, 8, ((u & 1) << 7) | (mag & 127))) return false;
        if (!stock.write(out, (mag >> 7) + 1, 1)) return false;
    }
    return state == L && offset == size;
}
}
extern "C" void setup() {
    for (unsigned b = 0; b < 512; ++b)
        std::fill(inverse_slot + base[b], inverse_slot + base[b+1], uint16_t(b));
}
extern "C" int batch(int direction, unsigned rows, const uint8_t *src, uint8_t *dst, uint16_t *sizes) {
    for (unsigned i = 0; i < rows; ++i, src += N, dst += N) {
        if (direction == 0) { unsigned n = encode(src, dst); if (!n) return 0; sizes[i] = n; }
        else if (!decode(src, sizes[i], dst)) return 0;
    }
    return 1;
}
'''


def reference(raw, base):
    require(len(raw) == STOCK and raw[0] == 0x39, 'stock header')
    bits = ''.join(format(b, '08b') for b in raw[41:])
    cursor, folded = 0, []
    for _ in range(512):
        head = int(bits[cursor:cursor + 8], 2)
        cursor += 8
        stop = bits.index('1', cursor)
        mag = (head & 127) + 128 * (stop - cursor)
        require(mag <= 2047 and (mag or head < 128), 'stock coefficient')
        folded.append(2 * mag - (head >> 7))
        cursor = stop + 1
    require('1' not in bits[cursor:], 'stock padding')
    low = int(''.join(format(u & 7, '03b') for u in folded), 2).to_bytes(192, 'big')
    state, spill = L, bytearray()
    for u in reversed(folded):
        b = u >> 3
        width = base[b+1] - base[b]
        while state >= (L // M) * 256 * width:
            spill.append(state % 256)
            state //= 256
        quotient, remainder = divmod(state, width)
        state = M * quotient + base[b] + remainder
    coded = bytes([0xa1]) + raw[1:41] + low + state.to_bytes(4, 'little') + spill[::-1]
    return (coded if len(coded) < STOCK else raw), 41 + (cursor + 7) // 8


def benchmark(tmp, base):
    (tmp / 'table.h').write_text('static const uint32_t base[] = {' + ','.join(map(str, base)) + '};\n')
    (tmp / 'codec.cpp').write_text(NATIVE)
    subprocess.run(['g++', '-O3', '-std=c++11', '-shared', '-fPIC', str(tmp / 'codec.cpp'), '-o', str(tmp / 'codec.so')], check=True)
    lib = ct.CDLL(str(tmp / 'codec.so'))
    lib.setup.argtypes, lib.setup.restype = [], None
    lib.setup()
    lib.batch.argtypes = [ct.c_int, ct.c_uint, ct.c_void_p, ct.c_void_p, ct.POINTER(ct.c_uint16)]
    lib.batch.restype = ct.c_int
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    alg = 'Falcon-padded-512'
    records = []
    for key in range(8):
        with oqs.Signature(alg) as signer:
            pk = signer.generate_keypair()
            for i in range(16):
                msg = b'Sitoshi native relay v1\x00' + bytes([key, i])
                sig = bytes(signer.sign(msg))
                expected, unpadded = reference(sig, base)
                records.append((pk, msg, sig, expected, unpadded))
    n = len(records)
    raw = ct.create_string_buffer(b''.join(r[2] for r in records))
    wire = ct.create_string_buffer(n * STOCK)
    restored = ct.create_string_buffer(n * STOCK)
    sizes = (ct.c_uint16 * n)()

    def call(direction):
        src, dst = (wire, restored) if direction else (raw, wire)
        return lib.batch(direction, n, src, dst, sizes)

    require(call(0) == 1 and call(1) == 1, 'native round trip')
    samples = [[], []]
    for trial in range(11):
        for d in ((1, 0) if trial % 2 else (0, 1)):
            before = time.thread_time_ns()
            ok = call(d)
            elapsed = time.thread_time_ns() - before
            require(ok == 1, 'timed batch')
            samples[d].append(elapsed)
    panel = []
    wire_bytes, decoded = wire.raw, restored.raw
    with oqs.Signature(alg) as verifier:
        for i, (pk, msg, sig, expected, unpadded) in enumerate(records):
            start = i * STOCK
            got = decoded[start:start + STOCK]
            require(wire_bytes[start:start + sizes[i]] == expected, 'Python/native wire disagreement')
            require(got == sig and verifier.verify(msg, got, pk), 'stock restore or verify')
            panel.append({'key': i // 16, 'sample': i % 16, 'stock_unpadded_B': unpadded,
                          'wire_B': sizes[i], 'signature_sha256': hashlib.sha256(sig).hexdigest()})

    def single(direction, payload):
        require(len(payload) <= STOCK, 'test slot overflow')
        size = (ct.c_uint16 * 1)(len(payload))
        src = ct.create_string_buffer(payload.ljust(STOCK, b'\x00'))
        dst = ct.create_string_buffer(STOCK)
        ok = lib.batch(direction, 1, src, dst, size)
        return ok, dst.raw[:STOCK if direction else size[0]]

    # Syntactic boundary fixture only. It exercises the raw fallback without a signing key.
    bits = ('0111111101' * 384 + '011111111' * 128).ljust(5000, '0')
    fallback = b'\x39' + bytes(40) + int(bits, 2).to_bytes(625, 'big')
    require(reference(fallback, base)[0] == fallback, 'fallback fixture premise')
    require(single(0, fallback) == (1, fallback) and single(1, fallback) == (1, fallback), 'fallback control')
    compact_sig = next(r for r in records if len(r[3]) < STOCK)
    enc = compact_sig[3]
    controls = [compact_sig[2], enc[:-1], enc + b'\x00', bytes([0]) + enc[1:],
                enc[:233] + bytes(4) + enc[237:], fallback[:-1] + b'\x01']
    for invalid in controls:
        require(single(1, invalid)[0] == 0, 'invalid relay accepted')
    lengths = [r['wire_B'] for r in panel]
    return {'rows': panel, 'signatures': n, 'wire_min_B': min(lengths), 'wire_median_B': statistics.median(lengths),
            'wire_max_B': max(lengths), 'median_paired_saving_vs_unpadded_B': statistics.median(r['stock_unpadded_B'] - r['wire_B'] for r in panel),
            'sample_fallbacks': lengths.count(STOCK), 'invalid_controls_rejected': len(controls), 'raw_fallback_control': 'PASS',
            'pinned_cpu': core, 'batch_thread_cpu_ns': {'encode': samples[0], 'decode': samples[1]},
            'median_encode_us_per_signature': statistics.median(samples[0]) / (1000*n),
            'median_decode_us_per_signature': statistics.median(samples[1]) / (1000*n),
            'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0]}


def replay():
    results = []
    for rel in REPLAYS:
        path = ROOT / rel
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
        require(run.returncode == 0, rel + '\n' + run.stdout[-2000:])
        results.append({'file': rel, 'sha256': digest, 'exit': run.returncode})
    return results


def archive(m):
    source = DRAFT.read_bytes()
    end = MARK + '-end'
    section = (MARK + '\n== Falcon signature relay on one native core\n\n'
               f"A fixed integer model encoded {m['signatures']} fresh Falcon-padded-512 signatures across eight keys. "
               f"Relay size ranged from {m['wire_min_B']} to {m['wire_max_B']} bytes with a median of {m['wire_median_B']:g} bytes. "
               f"The median paired saving against the same signatures with their stock padding removed was {m['median_paired_saving_vs_unpadded_B']:g} bytes. "
               f"The encoder used the 666-byte fallback on {m['sample_fallbacks']} sampled signatures.\n\n"
               f"Across eleven 128-signature batches pinned to one RunPod core, median thread CPU per signature was {m['median_encode_us_per_signature']:.3f} microseconds to encode and {m['median_decode_us_per_signature']:.3f} microseconds to decode. "
               'Encoding includes parsing the padded coefficients. Decoding includes rebuilding the complete padded signature. Table initialization and liboqs verification ran outside the timers. '
               'An independent Python encoder matched every native wire image. Stock liboqs verified every restored signature against its original key and message. '
               'The experiment measures relay transport. Consensus continues to use the stock signature. Target-device RAM, leakage and ARM64 timing remain open.\n' + end + '\n')
    original = source.decode('utf-8')
    if MARK in original:
        # Preserve the first verified panel on future reproducibility runs.
        require(original.count('\n' + MARK + '\n') == 1 and original.count('\n' + end + '\n') == 1, 'incomplete archival section')
        candidate = source
    else:
        candidate = source + ('\n\n' + section).encode()
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as folder:
        # The source must retain the original directory for relative Typst imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            staged = Path(f.name)
            f.write(candidate)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(folder) / 'private.pdf')], cwd=ROOT, check=True, timeout=180)
            require(DRAFT.read_bytes() == source, 'draft changed during private build')
            if candidate != source:
                os.chmod(staged, DRAFT.stat().st_mode & 0o777)
                os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'added after private build' if candidate != source else 'existing panel privately rebuilt'


def main():
    base = model()
    cert = certificate(base)
    with tempfile.TemporaryDirectory() as folder:
        measured = benchmark(Path(folder), base)
    replays = replay()
    archived = archive(measured)
    print(json.dumps({'per_signature': measured.pop('rows')}))
    print(json.dumps({'status': 'PASS', 'certificate': cert, 'native': measured, 'repository_replays': replays,
                      'archive': archived, 'public_release_requested': False}, sort_keys=True))


if __name__ == '__main__':
    main()
