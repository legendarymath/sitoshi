"""Surveyor evidence ledger and a relay-only Falcon public-key packing experiment.

Run from the Sitoshi Python environment on Linux with cc available. The receiver
has an independently supplied ordered list of expected SHA-256 key commitments
and payment digests. Each format carries its own key table and every signature.
This benchmark defines its own frame. Compare formats within a panel. Turn 2096
used a different frame. All codec arithmetic operates on public information.
"""
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import random
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


# Council dispositions and their evidentiary limits, from the supplied matrix.
# A council adoption is a research decision and does not establish deployment.
SURVEY = {
    'BIP-360 / P2MR': ['ADOPTED as an opt-in carrier', 'The tree commitment removes the exposed key path. Spend security depends on the selected leaf. Turn 1652 checked recipient binding on deployed BIP342. Execution of the destination covenant under P2MR remains open.'],
    'ML-DSA-44 / FIPS 204': ['ADOPTED', 'Module-lattice signature with a 1,312-byte key and 2,420-byte signature on Turn 2096. First disclosure and key references have different wire costs. Turn 2105 retained 3,834 WU in the tested work model. Turn 2103 measured 56,772 bytes across caller buffers, touched stack and traced heap for signing plus checking on the pod.'],
    'SLH-DSA-SHA2-128s / FIPS 205': ['ADOPTED', 'Stateless hash-based signing avoids a persistent one-time-leaf counter. The matrix records a 32-byte key and 7,856-byte signature. Turn 2100 retained 7,976 WU. Streaming and guarded workspace results are implementation-specific.'],
    'FN-DSA track / padded Falcon-512': ['ADOPTED for the tested padded Falcon implementation', 'NTRU-lattice signature. Turn 2096 measured 897 key bytes and 666 signature bytes. Turn 2103 measured a 48,220-byte signing-plus-checking component sum on the pod. Embedded sampler arithmetic, leakage and board RAM need device-specific evidence. The liboqs algorithm name identifies the implementation tested here. FIPS 206 conformance is outside this experiment.'],
    'XMSS / LMS / WOTS+': ['REJECTED for ordinary restorable wallets', 'Hash-based authentication requires safe one-time-key use. Restoring an older signing state can allocate a used leaf again. The matrix identifies backup rollback as the deciding wallet issue. WOTS+ inside stateless SLH-DSA has a different key-selection mechanism.'],
    'Cross-input STARK aggregation': ['REJECTED for the measured construction', 'A transparent proof must bind all authorized keys and payment digests. The matrix records 578,212 proof bytes for two inputs. A transport codec that sends every signature supplies no aggregate-proof measurement.'],
    'Two-phase commit–reveal': ['ADOPTED within CR-R4/CR-F1 scope', 'Turn 868 recovered unexposed owners at all eight tested offsets in the 144–2016 block window. Migration needs a timely second transaction. Prior key exposure changes the ownership evidence.'],
    'Hourglass / SIT-BIP-0401': ['ADOPTED at frozen R22', 'Covered legacy withdrawals are rate-limited. The mechanism bounds aggregate outflow and leaves competing claims to an exposed scalar unresolved. The delay itself affects migration.'],
    'Hybrid Schnorr plus PQ': ['MERGED into AS-5', 'Joint authorization depends on both signatures binding the intended payment. Turn 829 admitted 9 of 49 tested hash-type pairs per spend path. Wallet approval must enforce the pairing.'],
    'OP_CAT quantum vaults': ['Evidence gap in the supplied matrix', 'A reviewable vault needs the leaf script, the PQ authorization construction, the applicable opcode rules, and a complete spend and recovery transcript. Concatenation alone supplies no signer authentication. The supplied matrix has no standalone catalog ID or measured spend for this family.']
}

N = 512
Q = 12289
PK = 897
SIG = 666
PAYMENTS = 256
FORMATS = ('stock', 'implicit_header', 'radix')
HEADER = struct.Struct('<BHH')
DIGEST = hashlib.sha256

# Each symbol is one canonical Falcon coefficient. At symbol boundaries the
# state lies in [Q*256, Q*65536). Before multiplication the encoder drains
# base-256 digits until the state is in [256, 65536). Both bounds fit uint32_t.
# The decoder reads forward. It knows where the next key starts after exactly
# 512 symbols, so the packed format needs no length prefix for each key.
C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>

#define N 512u
#define Q 12289u
#define L (Q * 256u)
#define PK 897u
#define CAP (2u * N + 4u)

int pack_key(const uint8_t *key, size_t len, uint8_t *out, size_t cap) {
    if (len != PK || key[0] != 9 || cap < CAP) return -1;
    uint16_t coeff[N];
    uint32_t acc = 0;
    unsigned bits = 0;
    size_t pos = 1;
    for (size_t i = 0; i < N; ++i) {
        while (bits < 14) { acc = (acc << 8) | key[pos++]; bits += 8; }
        bits -= 14;
        coeff[i] = (uint16_t)((acc >> bits) & 16383u);
        if (coeff[i] >= Q) return -1;
    }
    uint8_t digits[2u * N];
    size_t count = 0;
    uint32_t state = L;
    for (size_t i = N; i > 0; --i) {
        while (state >= 65536u) {
            if (count == sizeof digits) return -1;
            digits[count++] = (uint8_t)state;
            state >>= 8;
        }
        state = state * Q + coeff[i-1];
    }
    for (unsigned j = 0; j < 4; ++j) out[j] = (uint8_t)(state >> (8u*j));
    for (size_t j = 0; j < count; ++j) out[4+j] = digits[count-1-j];
    return (int)(4 + count);
}

int unpack_table(const uint8_t *src, size_t len, size_t keys,
                 uint8_t *out, size_t outlen) {
    if (!keys || keys > 256u || outlen != keys * PK) return -1;
    size_t pos = 0;
    for (size_t k = 0; k < keys; ++k) {
        if (len - pos < 4) return -1;
        uint32_t state = 0;
        for (unsigned j = 0; j < 4; ++j) state |= (uint32_t)src[pos++] << (8u*j);
        if (state < L || state >= 256u*L) return -1;
        uint8_t *key = out + k * PK;
        key[0] = 9;
        uint32_t acc = 0;
        unsigned bits = 0;
        size_t at = 1;
        for (size_t i = 0; i < N; ++i) {
            uint32_t value = state % Q;
            state /= Q;
            while (state < L) {
                if (pos == len) return -1;
                state = (state << 8) | src[pos++];
            }
            acc = (acc << 14) | value;
            bits += 14;
            while (bits >= 8) { bits -= 8; key[at++] = (uint8_t)(acc >> bits); }
        }
        if (state != L || bits || at != PK) return -1;
    }
    return pos == len ? 0 : -1;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Codec:
    def __init__(self, directory):
        source = Path(directory) / 'codec.c'
        library = Path(directory) / 'codec.so'
        source.write_text(C_SOURCE, encoding='ascii')
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
        self.lib = ct.CDLL(str(library))
        self.lib.pack_key.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p, ct.c_size_t]
        self.lib.unpack_table.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_size_t, ct.c_void_p, ct.c_size_t]
        self.lib.pack_key.restype = self.lib.unpack_table.restype = ct.c_int

    def pack(self, key):
        buf = ct.create_string_buffer(2*N + 4)
        size = self.lib.pack_key(key, len(key), buf, len(buf))
        require(size > 0, 'invalid Falcon coefficient encoding')
        return buf.raw[:size]

    def unpack(self, data, count):
        require(1 <= count <= PAYMENTS, 'key count outside panel')
        buf = ct.create_string_buffer(PK * count)
        require(self.lib.unpack_table(data, len(data), count, buf, len(buf)) == 0, 'invalid packed key table')
        return buf.raw


def stock_key(values):
    word = 0
    for value in values:
        word = (word << 14) | value
    return bytes([9]) + word.to_bytes(PK-1, 'big')


def reference_pack(values):
    state = Q * 256
    digits = bytearray()
    for value in reversed(values):
        while state >= 65536:
            state, digit = divmod(state, 256)
            digits.append(digit)
        state = state * Q + value
    return struct.pack('<I', state) + digits[::-1]


def rejected(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return True
    return False


def test_codec(codec):
    rng = random.Random(360)
    vectors = [[0]*N, [Q-1]*N, [0, Q-1]*(N//2)]
    vectors += [[rng.randrange(Q) for _ in range(N)] for _ in range(64)]
    table = bytearray()
    for values in vectors:
        key = stock_key(values)
        packed = codec.pack(key)
        require(packed == reference_pack(values), 'reference encoder disagrees')
        require(codec.unpack(packed, 1) == key, 'synthetic key round trip')
        table.extend(packed)
    data = bytes(table)
    require(codec.unpack(data, len(vectors)) == b''.join(map(stock_key, vectors)), 'key boundary drift')
    require(rejected(codec.unpack, data[:-1], len(vectors)), 'accepted truncation')
    require(rejected(codec.unpack, data+b'\x00', len(vectors)), 'accepted trailing byte')
    require(rejected(codec.unpack, bytes(4)+data[4:], len(vectors)), 'accepted low state')
    require(rejected(codec.unpack, bytes([255])*4+data[4:], len(vectors)), 'accepted high state')
    require(rejected(codec.pack, stock_key([Q]+[0]*(N-1))), 'accepted out-of-range coefficient')
    require(rejected(codec.pack, bytes([8])+stock_key(vectors[0])[1:]), 'accepted wrong suite header')
    return len(vectors)


def make_frames(codec, keys, records):
    tables = (b''.join(keys), b''.join(key[1:] for key in keys), b''.join(map(codec.pack, keys)))
    return [HEADER.pack(tag, len(keys), PAYMENTS) + table + records for tag, table in enumerate(tables)]


def receive(codec, verifier, frame, commitments, assignments, messages):
    tag, count, payments = HEADER.unpack_from(frame)
    require(count == len(commitments) and payments == len(messages), 'unexpected panel dimensions')
    end = len(frame) - payments*(1+SIG)
    require(end >= HEADER.size, 'truncated payment frame')
    table = frame[HEADER.size:end]
    if tag == 2:
        raw = codec.unpack(table, count)
        keys = [raw[i:i+PK] for i in range(0, len(raw), PK)]
    elif tag in (0, 1):
        width = PK-tag
        require(len(table) == count*width, 'wrong fixed-width table length')
        prefix = bytes([9]) if tag else b''
        keys = [prefix+table[i:i+width] for i in range(0, len(table), width)]
    else:
        raise ValueError('unknown format')
    require([DIGEST(key).digest() for key in keys] == commitments, 'key commitment mismatch')
    for expected_index, message in zip(assignments, messages, strict=True):
        supplied = frame[end]
        require(supplied == expected_index, 'payment key selection mismatch')
        signature = frame[end+1:end+1+SIG]
        require(verifier.verify(message, signature, keys[supplied]), 'payment signature failed')
        end += 1 + SIG
    require(end == len(frame), 'unused payment bytes')


def panel(codec, count, signers, keys, verifier, messages):
    keys = keys[:count]
    commitments = [DIGEST(key).digest() for key in keys]
    assignments = [i % count for i in range(PAYMENTS)]
    signatures = [signers[index].sign(message) for index, message in zip(assignments, messages, strict=True)]
    require(all(len(sig) == SIG for sig in signatures), 'padded signature length changed')
    records = b''.join(bytes([index])+sig for index, sig in zip(assignments, signatures, strict=True))
    frames = make_frames(codec, keys, records)
    packed = b''.join(map(codec.pack, keys))
    require(codec.unpack(packed, count) == b''.join(keys), 'generated key table changed')
    args = (commitments, assignments, messages)
    for frame in frames:
        receive(codec, verifier, frame, *args)
    wrong_commitments = [bytes([commitments[0][0]^1])+commitments[0][1:]] + commitments[1:]
    require(rejected(receive, codec, verifier, frames[2], wrong_commitments, assignments, messages), 'wrong commitment accepted')
    wrong_messages = [messages[1]] + messages[1:]
    require(rejected(receive, codec, verifier, frames[2], commitments, assignments, wrong_messages), 'wrong payment digest accepted')
    times = [[] for _ in FORMATS]
    for order in itertools.permutations(range(len(FORMATS))):
        for tag in order:
            start = time.thread_time_ns()
            receive(codec, verifier, frames[tag], *args)
            times[tag].append(time.thread_time_ns()-start)
    widths = [len(codec.pack(key)) for key in keys]
    return {'distinct_keys': count, 'payments': PAYMENTS, 'packed_key_B_min_max': [min(widths), max(widths)], 'formats': {
        name: {'frame_B': len(frames[i]), 'saved_vs_stock_B': len(frames[0])-len(frames[i]), 'saved_vs_implicit_header_B': len(frames[1])-len(frames[i]), 'receiver_cpu_ns_by_round': times[i], 'median_receiver_ms': statistics.median(times[i])/1e6, 'median_paired_cpu_over_stock': statistics.median(a/b for a,b in zip(times[i], times[0], strict=True))} for i,name in enumerate(FORMATS)}}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    scheme = 'Falcon-padded-512'
    messages = [DIGEST(b'Sitoshi/Falcon/public-key-transport/v1' + struct.pack('<I', i)).digest() for i in range(PAYMENTS)]
    with tempfile.TemporaryDirectory() as directory:
        codec = Codec(directory)
        vectors = test_codec(codec)
        from contextlib import ExitStack
        with ExitStack() as stack:
            verifier = stack.enter_context(oqs.Signature(scheme))
            signers = [stack.enter_context(oqs.Signature(scheme)) for _ in range(PAYMENTS)]
            keys = [signer.generate_keypair() for signer in signers]
            require(len(set(keys)) == PAYMENTS and all(len(k) == PK and k[0] == 9 for k in keys), 'unexpected key corpus')
            panels = [panel(codec, count, signers, keys, verifier, messages) for count in (1,16,256)]
    print(json.dumps({'status':'PASS', 'scheme':scheme, 'architecture':platform.machine(), 'pinned_cpu':cpu, 'synthetic_reference_vectors':vectors, 'panels':panels, 'survey':SURVEY, 'scope':'Fresh signed fixtures. All three frames carry a mode byte, two counts, one key index per payment and all stock signatures. Receiver CPU includes Python parsing, commitments, liboqs verification and native unpacking where used. Sender encoding, network transfer, transaction weight, verifier charging and device signing are outside the measurement.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
