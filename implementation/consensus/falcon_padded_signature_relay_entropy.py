"""Measure reversible Falcon-padded-512 relay encodings on identical signatures.

Run from any directory with Python, liboqs-python and a C11 compiler. Use
--replay DATASET to repeat the experiment on the archived public signatures.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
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


ALGORITHM = 'Falcon-padded-512'
MODES = ('padded', 'trimmed', 'entropy')
TOTAL = 1 << 14
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'falcon_padded_signature_relay_entropy.json'

# The low five zigzag bits are literal. A fixed model codes the high bits.
# The integer formula and largest-remainder tie break define the complete
# table. It is independent of keys, messages and observations in this run.
def frequencies():
    denominator = 64 * 165**2
    numerator = (1 << 48) * denominator**32
    weights = [numerator // (denominator + (16*g + 8)**2)**32 for g in range(128)]
    mass = sum(weights)
    quotas = [divmod(w * (TOTAL - len(weights)), mass) for w in weights]
    counts = [1 + q for q, _ in quotas]
    order = sorted(range(128), key=lambda g: (-quotas[g][1], g))
    for g in order[:TOTAL - sum(counts)]:
        counts[g] += 1
    require(min(counts) > 0 and sum(counts) == TOTAL, 'invalid model')
    return counts


NATIVE = r'''
#include <stdint.h>
#include <string.h>

enum { N = 512, PAD = 666, PREFIX = 41, LOW_BYTES = 320, SCALE = 14,
       TOTAL_FREQ = 1 << SCALE, LOWER = 1 << 23, FIXED = PREFIX + LOW_BYTES };
static uint32_t freq[128], start[128];
static uint8_t symbol[TOTAL_FREQ];

int install_model(const uint16_t *counts) {
    unsigned pos = 0;
    for (unsigned g = 0; g < 128; ++g) {
        if (!counts[g] || pos + counts[g] > TOTAL_FREQ) return 0;
        freq[g] = counts[g]; start[g] = pos;
        memset(symbol + pos, g, counts[g]); pos += counts[g];
    }
    return pos == TOTAL_FREQ;
}

/* All bit strings are most-significant-bit first. Limits are in bits. */
static int read_bits(const uint8_t *p, int *pos, int limit, int count) {
    if (*pos + count > limit) return -1;
    int value = 0;
    for (int i = 0; i < count; ++i, ++*pos)
        value = 2 * value + ((p[*pos / 8] >> (7 - *pos % 8)) & 1);
    return value;
}
static int put_bits(uint8_t *p, int *pos, int limit, unsigned value, int count) {
    if (*pos + count > limit) return 0;
    for (int i = count - 1; i >= 0; --i, ++*pos)
        p[*pos / 8] |= ((value >> i) & 1u) << (7 - *pos % 8);
    return 1;
}

int encode(const uint8_t *sig, int n, uint8_t *out, int cap) {
    if (n != PAD || sig[0] != 0x39 || cap < FIXED + 4) return -1;
    uint8_t groups[N], renorm[2*N];
    int used = 0, pos = PREFIX*8, low_pos = PREFIX*8;
    memcpy(out, sig, PREFIX); memset(out + PREFIX, 0, LOW_BYTES);
    for (int i = 0; i < N; ++i) {
        int first = read_bits(sig, &pos, PAD*8, 8);
        if (first < 0) return -1;
        int magnitude = first & 127, bit;
        while ((bit = read_bits(sig, &pos, PAD*8, 1)) == 0) {
            magnitude += 128;
            if (magnitude > 2047) return -1;
        }
        if (bit < 0 || (first >= 128 && magnitude == 0)) return -1;
        int zigzag = 2*magnitude - (first >= 128);
        groups[i] = (uint8_t)(zigzag >> 5);
        if (!put_bits(out, &low_pos, FIXED*8, zigzag & 31, 5)) return -1;
    }
    while (pos < PAD*8) if (read_bits(sig, &pos, PAD*8, 1) != 0) return -1;
    uint32_t state = LOWER;
    for (int i = N-1; i >= 0; --i) {
        unsigned g = groups[i];
        uint32_t threshold = ((LOWER >> SCALE) << 8) * freq[g];
        while (state >= threshold) {
            if (used == (int)sizeof(renorm)) return -1;
            renorm[used++] = (uint8_t)state; state >>= 8;
        }
        state = ((state / freq[g]) << SCALE) + state % freq[g] + start[g];
    }
    if (FIXED + 4 + used > cap) return -1;
    for (int j = 0; j < 4; ++j) out[FIXED+j] = (uint8_t)(state >> (8*j));
    for (int j = 0; j < used; ++j) out[FIXED+4+j] = renorm[used-1-j];
    return FIXED + 4 + used;
}

int decode(const uint8_t *in, int n, uint8_t *sig, int cap) {
    if (n < FIXED+4 || n > FIXED+4+2*N || cap < PAD || in[0] != 0x39) return -1;
    uint32_t state = 0;
    for (int j = 0; j < 4; ++j) state |= (uint32_t)in[FIXED+j] << (8*j);
    if (state < LOWER || state >= ((uint32_t)LOWER << 8)) return -1;
    memcpy(sig, in, PREFIX); memset(sig + PREFIX, 0, PAD-PREFIX);
    int stream = FIXED+4, low_pos = PREFIX*8, pos = PREFIX*8;
    for (int i = 0; i < N; ++i) {
        unsigned slot = state & (TOTAL_FREQ-1), g = symbol[slot];
        state = freq[g] * (state >> SCALE) + slot - start[g];
        while (state < LOWER) {
            if (stream == n) return -1;
            state = (state << 8) | in[stream++];
        }
        int low = read_bits(in, &low_pos, FIXED*8, 5);
        if (low < 0) return -1;
        int z = (int)(g << 5) + low, magnitude = (z+1) / 2;
        if (magnitude > 2047) return -1;
        unsigned first = ((z & 1) << 7) | (magnitude & 127);
        if (!put_bits(sig, &pos, PAD*8, first, 8) ||
            !put_bits(sig, &pos, PAD*8, 1, (magnitude >> 7) + 1)) return -1;
    }
    return stream == n && state == LOWER ? PAD : -1;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def native_codec(directory):
    cc = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    require(cc, 'C11 compiler missing')
    source = directory / 'relay.c'
    library = directory / 'relay.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run([cc, '-std=c11', '-O3', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared', str(source), '-o', str(library)], check=True)
    lib = ct.CDLL(str(library))
    lib.install_model.argtypes = [ct.POINTER(ct.c_uint16)]
    lib.install_model.restype = ct.c_int
    model = frequencies()
    require(lib.install_model((ct.c_uint16 * 128)(*model)) == 1, 'model install failed')
    for method in (lib.encode, lib.decode):
        method.argtypes = [ct.c_char_p, ct.c_int, ct.c_void_p, ct.c_int]
        method.restype = ct.c_int
    compiler = subprocess.check_output([cc, '--version'], text=True).splitlines()[0]
    return lib, compiler, model


def convert(method, data, capacity):
    output = ct.create_string_buffer(capacity)
    size = method(data, len(data), output, capacity)
    if size < 0:
        raise ValueError('invalid Falcon relay encoding')
    return output.raw[:size]


def framed(payload):
    # A dedicated relay mode is negotiated once. Each item carries its length.
    n = len(payload)
    require(0 < n <= 65535, 'out-of-scope record size')
    prefix = bytes([n]) if n < 253 else b'\xfd' + n.to_bytes(2, 'little')
    return prefix + payload


def receive(mode, wire, lib):
    require(bool(wire), 'missing length')
    n, offset = wire[0], 1
    if n == 253:
        require(len(wire) >= 3, 'short length')
        n, offset = int.from_bytes(wire[1:3], 'little'), 3
        require(n >= 253, 'nonminimal length')
    else:
        require(n < 253, 'oversized length prefix')
    require(len(wire) == offset + n, 'wrong payload length')
    body = wire[offset:]
    if mode == 'entropy':
        return convert(lib.decode, body, 666)
    if mode == 'trimmed':
        require(41 < n <= 666 and body[-1] != 0, 'noncanonical trimmed item')
        return body.ljust(666, b'\0')
    require(mode == 'padded' and n == 666, 'wrong native size')
    return body


def fresh_corpus():
    corpus = []
    for k in range(8):
        with oqs.Signature(ALGORITHM) as signer:
            pk = signer.generate_keypair()
            payments = []
            for i in range(12):
                digest = hashlib.sha256(b'Sitoshi/FalconRelay/v1' + bytes([k, i]) + pk).digest()
                payments.append({'digest_hex': digest.hex(), 'signature_hex': signer.sign(digest).hex()})
            corpus.append({'pk_hex': pk.hex(), 'payments': payments})
    return corpus


def prepare(corpus, lib, verifier):
    require(len(corpus) == 8 and len({k['pk_hex'] for k in corpus}) == 8, 'key corpus mismatch')
    records, sizes = [], []
    for key_index, key in enumerate(corpus):
        pk = bytes.fromhex(key['pk_hex'])
        require(len(pk) == 897 and len(key['payments']) == 12, 'key panel mismatch')
        for i, payment in enumerate(key['payments']):
            digest = bytes.fromhex(payment['digest_hex'])
            sig = bytes.fromhex(payment['signature_hex'])
            expected = hashlib.sha256(b'Sitoshi/FalconRelay/v1' + bytes([key_index, i]) + pk).digest()
            require(digest == expected and len(sig) == 666, 'fixture shape mismatch')
            coded = convert(lib.encode, sig, 1400)
            wires = dict(zip(MODES, map(framed, (sig, sig.rstrip(b'\0'), coded))))
            for mode, wire in wires.items():
                decoded = receive(mode, wire, lib)
                require(decoded == sig and verifier.verify(digest, decoded, pk), 'round trip failed')
            wrong_digest = bytes([digest[0] ^ 1]) + digest[1:]
            require(not verifier.verify(wrong_digest, sig, pk), 'wrong digest verified')
            for malformed in (coded[:-1], coded + b'\0', b'\0' + coded[1:]):
                try:
                    receive('entropy', framed(malformed), lib)
                except ValueError:
                    continue
                raise ValueError('accepted malformed entropy record')
            sizes.append({mode: len(wire) for mode, wire in wires.items()})
            records.append((pk, digest, wires))
    return records, sizes


def measure(records, lib, verifier):
    samples = []
    for order in itertools.permutations(MODES):
        row = {}
        for mode in order:
            start_ns = time.thread_time_ns()
            for pk, digest, wires in records:
                decoded = receive(mode, wires[mode], lib)
                require(verifier.verify(digest, decoded, pk), 'timed verification failed')
            row[mode] = time.thread_time_ns() - start_ns
        samples.append({'order': list(order), 'batch_cpu_ns': row})
    return samples


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path, help='read public fixture corpus from an earlier dataset')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'affinity gate failed')
    corpus = json.loads(args.replay.read_text())['corpus'] if args.replay else fresh_corpus()
    with tempfile.TemporaryDirectory() as temp, oqs.Signature(ALGORITHM) as verifier:
        lib, compiler, model = native_codec(Path(temp))
        records, sizes = prepare(corpus, lib, verifier)
        samples = measure(records, lib, verifier)
    totals = {m: sum(s[m] for s in sizes) for m in MODES}
    delta = [s['trimmed'] - s['entropy'] for s in sizes]
    summary = {'records': len(records), 'total_framed_B': totals,
               'entropy_bytes_saved_over_trimmed': sum(delta),
               'saving_B_per_signature_min_median_max': [min(delta), statistics.median(delta), max(delta)],
               'entropy_smaller_equal_larger_than_trimmed': [sum(x > 0 for x in delta), delta.count(0), sum(x < 0 for x in delta)],
               'median_decode_verify_us_per_signature': {m: statistics.median(r['batch_cpu_ns'][m] for r in samples) / (1000 * len(records)) for m in MODES},
               'median_paired_entropy_over_trimmed_cpu': statistics.median(r['batch_cpu_ns']['entropy'] / r['batch_cpu_ns']['trimmed'] for r in samples)}
    result = {'status': 'PASS', 'algorithm': ALGORITHM, 'summary': summary, 'corpus': corpus,
              'framed_bytes_in_corpus_order': sizes, 'timings': samples, 'model_frequencies': model,
              'environment': {'logical_cpu': cpu, 'platform': platform.platform(), 'python': platform.python_version(),
                              'compiler': compiler, 'liboqs': str(oqs.oqs_version()) if hasattr(oqs, 'oqs_version') else 'unreported'},
              'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'scope': 'Dedicated relay mode per stream. Bytes include CompactSize per signature. CPU includes item parsing, reconstruction, Python call overhead and liboqs verification of supplied 32-byte digests. Excludes transport negotiation, transaction processing and sighash generation. All modes restore the full consensus signature.'}
    output = (json.dumps(result, indent=2, allow_nan=False) + '\n').encode()
    if args.replay:
        print(json.dumps({'status': 'PASS', 'replayed': str(args.replay), 'summary': summary}))
        return
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as f:
        pending = Path(f.name)
        f.write(output)
    try:
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(output).hexdigest(), 'summary': summary}))


if __name__ == '__main__':
    main()
