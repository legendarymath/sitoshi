"""Measure the SR-1H receiver from a serialized forest opening to field keys.

Experimental 16-tree framing: magic, forest digest, 16 correction vectors,
then 16 openings. Each opening has a hidden leaf digest followed by eight
sibling seeds in root-to-leaf order. Payment is a detached 32-byte input.
The sender computes columns from all leaves using absolute indices. The
receiver knows only the opening and accumulates subtrees at relative indices.
Field keys use little-endian column bits. This is a component benchmark.
"""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import ssl
import statistics
import subprocess
import tempfile
import time

import numpy as np

WIDTH = 195590
ROW = (WIDTH + 7) // 8
TAIL = (1 << (WIDTH % 8)) - 1
TREES = 16
CAP_NS = 25146000
PREFIX = 36 + TREES * ROW
ZERO_ROW = bytes(ROW)
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks' / 'sr1h_serialized_opening_to_field_keys.json'

try:
    from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

    def expand(seed):
        stream = Cipher(algorithms.AES(seed), modes.CTR(bytes(16))).encryptor()
        return stream.update(ZERO_ROW) + stream.finalize()

    SENDER_AES = 'cryptography AES-128-CTR'
except ImportError:
    from Crypto.Cipher import AES

    def expand(seed):
        return AES.new(seed, AES.MODE_CTR, nonce=b'', initial_value=0).encrypt(ZERO_ROW)

    SENDER_AES = 'PyCryptodome AES-128-CTR'


def sha(data):
    return hashlib.sha256(data).digest()


def require(value, message):
    if not value:
        raise RuntimeError(message)


def fixture(number):
    label = f'sitoshi/sr1h/opening-to-field/v1/{number}'.encode()
    payment = sha(b'payment/' + label)
    witness = np.frombuffer(hashlib.shake_256(b'witness/' + label).digest(ROW), dtype=np.uint8).copy()
    witness[-1] &= TAIL
    forest = hashlib.sha256(b'\x03')
    absolute = np.empty((128, ROW), dtype=np.uint8)
    corrections = []
    levels_by_tree = []
    indices = np.arange(256)
    for tree in range(TREES):
        levels = [[sha(b'root/' + label + bytes([tree]))[:16]]]
        for _ in range(8):
            levels.append([sha(bytes([side]) + seed)[:16] for seed in levels[-1] for side in (0, 1)])
        levels_by_tree.append(levels)
        rows = np.empty((256, ROW), dtype=np.uint8)
        for index, seed in enumerate(levels[-1]):
            forest.update(sha(b'\x02' + seed))
            rows[index] = np.frombuffer(expand(seed), dtype=np.uint8)
        rows[:, -1] &= TAIL
        corrections.append((np.bitwise_xor.reduce(rows, axis=0) ^ witness).tobytes())
        for bit in range(8):
            absolute[8 * tree + bit] = np.bitwise_xor.reduce(rows[(indices & (1 << bit)) != 0], axis=0)
    prefix = b'SH16' + forest.digest() + b''.join(corrections)
    challenge = sha(b'\x04' + payment + prefix)[:TREES]
    openings = []
    for tree, hidden in enumerate(challenge):
        levels = levels_by_tree[tree]
        openings.append(sha(b'\x02' + levels[8][hidden]))
        for depth in range(1, 9):
            openings.append(levels[depth][(hidden >> (8 - depth)) ^ 1])
        for bit in range(8):
            if hidden & (1 << bit):
                absolute[8 * tree + bit] ^= witness
    bits = np.unpackbits(absolute, axis=1, bitorder='little')[:, :WIDTH]
    keys = np.packbits(bits.T, axis=1, bitorder='little')
    return payment, prefix + b''.join(openings), absolute, keys


NATIVE = r'''
#include <openssl/evp.h>
#include <openssl/sha.h>
#include <emmintrin.h>
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <vector>
using Byte = unsigned char;
constexpr int W = 195590, N = (W + 7) / 8, T = 16, OPEN = 32 + 8 * 16;
constexpr int PREFIX = 36 + T * N;
constexpr Byte TAIL = (1u << (W % 8)) - 1;

static void tagged_seed(Byte tag, const Byte* seed, Byte* digest) {
    Byte input[17];
    input[0] = tag;
    std::memcpy(input + 1, seed, 16);
    SHA256_CTX state;
    SHA256_Init(&state);
    SHA256_Update(&state, input, sizeof(input));
    SHA256_Final(digest, &state);
}

static void xor_row(Byte* dest, const Byte* src) {
    for (int i = 0; i < N; ++i) dest[i] ^= src[i];
}

struct Receiver {
    std::unique_ptr<EVP_CIPHER_CTX, decltype(&EVP_CIPHER_CTX_free)> aes{EVP_CIPHER_CTX_new(), EVP_CIPHER_CTX_free};
    std::vector<Byte> scratch = std::vector<Byte>(8 * N);
    std::vector<Byte> zeros = std::vector<Byte>(N);
    SHA256_CTX forest;
    const Byte* opening = nullptr;
    Byte* columns = nullptr;
    int hidden = 0;

    Receiver() {
        if (!aes || !EVP_EncryptInit_ex(aes.get(), EVP_aes_128_ctr(), nullptr, nullptr, nullptr))
            throw std::runtime_error("AES initialization");
        const Byte tag = 3;
        SHA256_Init(&forest);
        SHA256_Update(&forest, &tag, 1);
    }

    void visit(int depth, const Byte* seed, Byte* sum) {
        if (depth == 8) {
            if (!seed) {
                SHA256_Update(&forest, opening, 32);
                std::memset(sum, 0, N);
                return;
            }
            Byte digest[32], counter[16] = {};
            tagged_seed(2, seed, digest);
            SHA256_Update(&forest, digest, 32);
            int written = 0;
            if (!EVP_EncryptInit_ex(aes.get(), nullptr, nullptr, seed, counter) ||
                !EVP_EncryptUpdate(aes.get(), sum, &written, zeros.data(), N) || written != N)
                throw std::runtime_error("AES row expansion");
            sum[N - 1] &= TAIL;
            return;
        }
        const int bit = 7 - depth, hidden_side = (hidden >> bit) & 1;
        Byte hashes[2][32];
        const Byte* children[2] = {};
        if (seed) {
            for (int side = 0; side < 2; ++side) {
                tagged_seed(static_cast<Byte>(side), seed, hashes[side]);
                children[side] = hashes[side];
            }
        } else {
            children[1 - hidden_side] = opening + 32 + 16 * depth;
        }
        Byte* right = scratch.data() + depth * N;
        visit(depth + 1, children[0], sum);
        visit(depth + 1, children[1], right);
        xor_row(columns + bit * N, hidden_side ? sum : right);
        xor_row(sum, right);
    }
};

static void scalar_keys(const Byte* columns, Byte* keys) {
    for (int row = 0; row < W; ++row) {
        for (int group = 0; group < 16; ++group) {
            unsigned packed = 0;
            for (int lane = 0; lane < 8; ++lane) {
                const Byte input = columns[(8 * group + lane) * N + row / 8];
                packed |= ((input >> (row % 8)) & 1u) << lane;
            }
            keys[16 * row + group] = static_cast<Byte>(packed);
        }
    }
}

static void sse_keys(const Byte* columns, Byte* keys) {
    for (int offset = 0; offset < N; ++offset) {
        for (int group = 0; group < 8; ++group) {
            alignas(16) Byte lanes[16];
            for (int lane = 0; lane < 16; ++lane) lanes[lane] = columns[(16 * group + lane) * N + offset];
            __m128i value = _mm_load_si128(reinterpret_cast<const __m128i*>(lanes));
            for (int bit = 7; bit >= 0; --bit) {
                const int row = offset * 8 + bit;
                if (row < W) {
                    const unsigned mask = static_cast<unsigned>(_mm_movemask_epi8(value));
                    keys[16 * row + 2 * group] = static_cast<Byte>(mask);
                    keys[16 * row + 2 * group + 1] = static_cast<Byte>(mask >> 8);
                }
                value = _mm_add_epi8(value, value);
            }
        }
    }
}

extern "C" int receive_keys(const Byte* wire, size_t size, const Byte* payment, int mode, Byte* columns, Byte* keys) {
    if (size != PREFIX + T * OPEN || std::memcmp(wire, "SH16", 4)) return 1;
    if (mode < 0 || mode > 1) return -1;
    for (int t = 0; t < T; ++t) if (wire[36 + (t + 1) * N - 1] & ~TAIL) return 2;
    try {
        Byte digest[32], tag = 4;
        SHA256_CTX transcript;
        SHA256_Init(&transcript);
        SHA256_Update(&transcript, &tag, 1);
        SHA256_Update(&transcript, payment, 32);
        SHA256_Update(&transcript, wire, PREFIX);
        SHA256_Final(digest, &transcript);
        Receiver receiver;
        std::vector<Byte> total(N);
        std::memset(columns, 0, 128 * N);
        for (int tree = 0; tree < T; ++tree) {
            receiver.hidden = digest[tree];
            receiver.opening = wire + PREFIX + tree * OPEN;
            receiver.columns = columns + tree * 8 * N;
            receiver.visit(0, nullptr, total.data());
            for (int bit = 0; bit < 8; ++bit) if ((receiver.hidden >> bit) & 1)
                xor_row(receiver.columns + bit * N, wire + 36 + tree * N);
        }
        Byte commitment[32];
        SHA256_Final(commitment, &receiver.forest);
        if (std::memcmp(commitment, wire + 4, 32)) return 3;
        if (mode) sse_keys(columns, keys); else scalar_keys(columns, keys);
        return 0;
    } catch (...) { return -1; }
}
'''


def flipped(data, offset, mask=1):
    buf = bytearray(data)
    buf[offset] ^= mask
    return bytes(buf)


def controls(run, payment, wire):
    cases = [
        ('short', wire[:-1], payment, 1), ('trailing', wire + b'x', payment, 1),
        ('magic', flipped(wire, 0), payment, 1),
        ('padding', flipped(wire, 36 + ROW - 1, 128), payment, 2),
        ('forest_digest', flipped(wire, 4), payment, 3),
        ('correction', flipped(wire, 36), payment, 3),
        ('hidden_digest', flipped(wire, PREFIX), payment, 3),
        ('sibling_seed', flipped(wire, -1), payment, 3),
        ('payment', wire, flipped(payment, 0), 3)]
    for name, changed_wire, changed_payment, expected in cases:
        for mode in (0, 1):
            require(run(changed_wire, changed_payment, mode) == expected, 'control: ' + name)
    return [item[0] for item in cases]


def measure(native, number):
    payment, wire, expected_columns, expected_keys = fixture(number)
    columns = np.empty_like(expected_columns, order='C')
    keys = np.empty_like(expected_keys, order='C')
    col_ptr, key_ptr = columns.ctypes.data, keys.ctypes.data

    def run(payload, context, mode):
        return native(payload, len(payload), context, mode, col_ptr, key_ptr)

    names = ['scalar', 'sse2']
    rejected = controls(run, payment, wire)

    def trial(mode):
        columns.fill(0xa5)
        keys.fill(0x5a)
        start = time.thread_time_ns()
        rc = run(wire, payment, mode)
        elapsed = time.thread_time_ns() - start
        require(rc == 0, f'valid fixture {number} rejected, code {rc}')
        require(np.array_equal(columns, expected_columns), 'sender column disagreement')
        require(np.array_equal(keys, expected_keys), 'sender field-key disagreement')
        return elapsed

    for mode in (0, 1):
        trial(mode)
    samples = {name: [] for name in names}
    for pair in range(8):
        first = (pair + number) % 2
        for mode in (first, 1 - first):
            samples[names[mode]].append(trial(mode))
    paired = list(zip(samples['scalar'], samples['sse2']))
    medians = {k: statistics.median(v) for k, v in samples.items()}
    return {'fixture': number, 'payment_hex': payment.hex(), 'wire_bytes': len(wire),
            'wire_sha256': sha(wire).hex(), 'field_keys_sha256': sha(keys.tobytes()).hex(),
            'columns_sha256': sha(columns.tobytes()).hex(), 'controls_rejected_by_both': rejected,
            'thread_cpu_ns': samples, 'median_thread_cpu_ns': medians,
            'reference_cap_minus_median_ns': {k: CAP_NS - v for k, v in medians.items()},
            'prefix_trials_over_reference_cap': {k: sum(n > CAP_NS for n in v) for k, v in samples.items()},
            'median_paired_sse2_over_scalar': statistics.median(b / a for a, b in paired),
            'sse2_faster_pairs': sum(b < a for a, b in paired)}


def main():
    require(expand(bytes(16))[:16].hex() == '66e94bd4ef8a2c3b884cfa59ca342b2e', 'sender AES known answer')
    require(platform.machine().lower() in ('x86_64', 'amd64'), 'x86-64 SSE2 profile required')
    allowed = sorted(os.sched_getaffinity(0))
    cpu = allowed[os.getpid() % len(allowed)]
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'thread affinity')
    flags = ['-std=c++11', '-O3', '-msse2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    with tempfile.TemporaryDirectory() as tmp:
        source, library = Path(tmp) / 'receiver.cpp', Path(tmp) / 'receiver.so'
        source.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['g++', *flags, str(source), '-lcrypto', '-o', str(library)], check=True)
        module = ctypes.CDLL(str(library))
        native = module.receive_keys
        native.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p, ctypes.c_int,
                           ctypes.c_void_p, ctypes.c_void_p]
        native.restype = ctypes.c_int
        panels = [measure(native, i) for i in range(3)]
    result = {'status': 'PASS', 'schema': 1, 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'cpu': cpu, 'machine': platform.machine(), 'compiler_flags': flags,
              'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
              'python_ssl': ssl.OPENSSL_VERSION, 'sender_aes': SENDER_AES,
              'native_source_sha256': sha(NATIVE.encode()).hex(), 'reference_cap_ns': CAP_NS,
              'trees': TREES, 'witness_bits': WIDTH, 'field_key_bytes': 16, 'panels': panels,
              'serialized_payment_proof_bytes': None, 'complete_payment_verify_ns': None,
              'scope': 'Experimental SH16 framing on synthetic payments. Timed calls include parsing, challenge derivation, SHA-256 forest authentication, AES-CTR row expansion, subtree reduction, correction, layout conversion and native scratch allocation and cleanup. Output buffers are resident. Oracle, control tests and buffer prefills are outside timing. The historical cap is a comparison point. HMAC constraints, proof soundness, payment authorization and mixed-block IBD remain unverified.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(result, indent=2, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        tmp_name = out.name
        out.write(payload)
    try:
        require(json.loads(Path(tmp_name).read_text(encoding='utf-8')) == result, 'dataset round trip')
        os.replace(tmp_name, DATASET)
    finally:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DATASET.name,
                      'sha256': sha(DATASET.read_bytes()).hex(), 'wire_bytes': panels[0]['wire_bytes'],
                      'panels': [{k: p[k] for k in ('fixture', 'median_thread_cpu_ns',
                                 'reference_cap_minus_median_ns', 'sse2_faster_pairs')} for p in panels]}))


if __name__ == '__main__':
    main()
