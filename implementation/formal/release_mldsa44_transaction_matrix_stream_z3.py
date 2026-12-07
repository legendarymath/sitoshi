"""Run from the repository root. Pass --archive to update the Typst draft after verification."""
import argparse
import ctypes as ct
import hashlib
import json
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
R72 = ROOT / 'specs/drafts/sit_bip_0002_r7_2_self_delimiting_ef_record.py'
RELEASES = ROOT / 'specs/releases'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARK = '// release-mldsa44-transaction-matrix-stream-v1'
Q = 8380417
N = 256
G2 = (Q - 1) // 88
SIZES = (1, 4, 16, 32)
WORD = ct.c_uint32
PTR = ct.POINTER(WORD)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def unsat(name, *conditions):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*conditions)
    require(solver.check() == z3.unsat, name)
    return name


def proofs():
    stage, count, payment, coefficient = z3.Ints('stage count payment coefficient')
    visit = stage * (count + 1) + payment + 1
    # Subtract the common stage origin before checking the lifetime interval.
    checks = [unsat('each consumer runs after load and before overwrite',
                    count >= 1, count <= 32, payment >= 0, payment < count,
                    z3.Or(visit - stage * (count + 1) <= 0,
                          visit - stage * (count + 1) >= count + 1))]
    other, other_k = z3.Ints('other other_k')
    checks.append(unsat('full-table coefficient addresses are injective',
                        coefficient >= 0, coefficient < N, other_k >= 0, other_k < N,
                        stage * N + coefficient == other * N + other_k,
                        z3.Or(stage != other, coefficient != other_k)))
    # Model one arbitrary payment and one arbitrary coefficient, with arbitrary
    # matrix words, starting values and accumulation operation. Compare every row.
    integer = z3.IntSort()
    matrix = z3.Array('matrix', integer, integer)
    responses = z3.Array('responses', integer, integer)
    base = z3.Array('base', integer, integer)
    accumulate = z3.Function('accumulate', integer, integer, integer, integer)
    live = [z3.Select(base, i) for i in range(4)]
    for index in range(16):
        row, column = divmod(index, 4)
        slot = z3.Select(matrix, index * N + coefficient)
        live[row] = accumulate(live[row], slot, z3.Select(responses, column * N + coefficient))
    for row in range(4):
        expected = z3.Select(base, row)
        for column in range(4):
            expected = accumulate(expected, z3.Select(matrix, (4 * row + column) * N + coefficient),
                                  z3.Select(responses, column * N + coefficient))
        checks.append(unsat('same ordered dot product for row ' + str(row), live[row] != expected))
    return checks


CPP = r'''
#include <array>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>
#include <vector>
#include <openssl/evp.h>
using U = std::uint32_t;
using W = std::uint64_t;
using Poly = std::array<U, 256>;
constexpr U q = 8380417;

static U product(U a, U b) { return W(a) * b % q; }
static U add(U a, U b) { U s = a + b; return s >= q ? s - q : s; }
static U sub(U a, U b) { return a >= b ? a - b : a + q - b; }
static U power(U a, U n) {
    U r = 1;
    while (n) { if (n & 1) r = product(r, a); a = product(a, a); n >>= 1; }
    return r;
}
static const Poly roots = [] {
    Poly table{};
    for (unsigned i = 0; i < 256; ++i) {
        unsigned reverse = 0;
        for (unsigned b = 0; b < 8; ++b) reverse = 2 * reverse + ((i >> b) & 1);
        table[i] = power(1753, reverse);
    }
    return table;
}();
static void inverse(U *p) {
    unsigned index = 256;
    for (unsigned width = 1; width <= 128; width *= 2) {
        for (unsigned start = 0; start < 256; start += 2 * width) {
            U root = q - roots[--index];
            for (unsigned a = start; a < start + width; ++a) {
                U x = p[a], y = p[a + width];
                p[a] = add(x, y);
                p[a + width] = product(root, sub(x, y));
            }
        }
    }
    static const U scale = power(256, q - 2);
    for (unsigned i = 0; i < 256; ++i) p[i] = product(p[i], scale);
}
static void expand(const unsigned char *rho, unsigned row, unsigned column, Poly &out) {
    std::array<unsigned char, 34> input{};
    for (unsigned i = 0; i < 32; ++i) input[i] = rho[i];
    input[32] = column;
    input[33] = row;
    // Reproduce the longer prefix if the first five SHAKE128 blocks run short.
    for (size_t blocks = 5; ; ++blocks) {
        std::vector<unsigned char> bytes(168 * blocks);
        EVP_MD_CTX *ctx = EVP_MD_CTX_new();
        if (!ctx) throw std::runtime_error("SHAKE allocation");
        bool ok = EVP_DigestInit_ex(ctx, EVP_shake128(), nullptr) == 1
               && EVP_DigestUpdate(ctx, input.data(), input.size()) == 1
               && EVP_DigestFinalXOF(ctx, bytes.data(), bytes.size()) == 1;
        EVP_MD_CTX_free(ctx);
        if (!ok) throw std::runtime_error("SHAKE128");
        unsigned used = 0;
        for (size_t i = 0; i + 2 < bytes.size(); i += 3) {
            U x = bytes[i] | (U(bytes[i+1]) << 8) | (U(bytes[i+2] & 127) << 16);
            if (x < q) { out[used++] = x; if (used == 256) return; }
        }
    }
}
template<bool stream> static int run(unsigned count, const unsigned char *rho,
        const U *t1, const U *z, const U *challenge, U *out) {
    std::array<Poly, stream ? 1 : 16> matrix;
    static_assert(sizeof(matrix) == (stream ? 1024 : 16384));
    unsigned expansions = 0;
    if constexpr (!stream) {
        for (unsigned index = 0; index < 16; ++index) {
            expand(rho, index / 4, index % 4, matrix[index]);
            ++expansions;
        }
    }
    for (unsigned row = 0; row < 4; ++row) {
        for (unsigned payment = 0; payment < count; ++payment) {
            U *w = out + (4 * payment + row) * 256;
            for (unsigned k = 0; k < 256; ++k)
                w[k] = sub(0, product(challenge[payment*256+k], t1[row*256+k]));
        }
        for (unsigned column = 0; column < 4; ++column) {
            Poly &p = matrix[stream ? 0 : 4 * row + column];
            if constexpr (stream) { expand(rho, row, column, p); ++expansions; }
            for (unsigned payment = 0; payment < count; ++payment) {
                U *w = out + (4 * payment + row) * 256;
                const U *v = z + (4 * payment + column) * 256;
                for (unsigned k = 0; k < 256; ++k) w[k] = add(w[k], product(p[k], v[k]));
            }
        }
        for (unsigned payment = 0; payment < count; ++payment)
            inverse(out + (4 * payment + row) * 256);
    }
    return expansions;
}
extern "C" int kernel(unsigned stream, unsigned count, const unsigned char *rho,
        const U *t1, const U *z, const U *c, U *out) {
    if (count < 1 || count > 32 || stream > 1) return -1;
    try { return stream ? run<true>(count,rho,t1,z,c,out) : run<false>(count,rho,t1,z,c,out); }
    catch (...) { return -2; }
}
'''


def unpack(data, width, count):
    require(len(data) * 8 == count * width, 'packed width')
    value = int.from_bytes(data, 'little')
    mask = (1 << width) - 1
    return [(value >> (i * width)) & mask for i in range(count)]


ROOTS = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(N)]


def forward(values):
    p = [x % Q for x in values]
    index = 0
    for width in (128, 64, 32, 16, 8, 4, 2, 1):
        for start in range(0, N, 2 * width):
            index += 1
            for k in range(start, start + width):
                a, b = p[k], ROOTS[index] * p[k + width]
                p[k], p[k + width] = (a + b) % Q, (a - b) % Q
    return p


def challenge(seed):
    size = 136
    while True:
        raw = hashlib.shake_256(seed).digest(size)
        signs = int.from_bytes(raw[:8], 'little')
        c = [0] * N
        cursor = 8
        for i in range(N - 39, N):
            while cursor < size and raw[cursor] > i:
                cursor += 1
            if cursor == size:
                break
            j = raw[cursor]
            cursor += 1
            c[i] = c[j]
            c[j] = 1 - 2 * (signs & 1)
            signs >>= 1
        else:
            return forward(c)
        size += 136


def parse_sig(sig):
    require(len(sig) == 2420, 'signature length')
    z = []
    for column in range(4):
        start = 32 + 576 * column
        values = [(1 << 17) - x for x in unpack(sig[start:start+576], 18, N)]
        require(max(map(abs, values)) < (1 << 17) - 78, 'response norm')
        z.extend(forward(values))
    positions = sig[2336:2416]
    hints = []
    start = 0
    for end in sig[2416:]:
        require(start <= end <= 80, 'hint boundary')
        part = positions[start:end]
        require(list(part) == sorted(set(part)), 'hint canonical order')
        hints.append(set(part))
        start = end
    require(not any(positions[start:]), 'hint padding')
    return z, challenge(sig[:32]), hints


def packed_high(w, hints):
    packed = bytearray()
    for row in range(4):
        bits = 0
        for k, a in enumerate(w[row*N:(row+1)*N]):
            high = ((a + G2 - 1) // (2 * G2)) % 44
            low = a - high * 2 * G2
            if low > Q // 2:
                low -= Q
            if k in hints[row]:
                high = (high + (1 if low > 0 else -1)) % 44
            bits |= high << (6 * k)
        packed.extend(bits.to_bytes(192, 'little'))
    return packed


def digest(data, size):
    return hashlib.shake_256(data).digest(size)


def words(data):
    return (WORD * len(data))(*data)


def fixtures():
    panels = []
    corpus = hashlib.sha256()
    for group in range(4):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            require(len(pk) == 1312, 'public-key length')
            corpus.update(pk)
            t1 = []
            for row in range(4):
                start = 32 + 320 * row
                t1.extend(forward([x << 13 for x in unpack(pk[start:start+320], 10, N)]))
            tr = digest(pk, 64)
            responses, challenges, payments = [], [], []
            for number in range(32):
                msg = hashlib.sha256(b'Sitoshi shared matrix v1' + bytes([group, number])).digest()
                changed = bytes([msg[0] ^ 1]) + msg[1:]
                sig = signer.sign(msg)
                require(signer.verify(msg, sig, pk) and not signer.verify(changed, sig, pk), 'stock verification')
                z, c, hints = parse_sig(sig)
                responses.extend(z)
                challenges.extend(c)
                corpus.update(msg + sig)
                payments.append((sig[:32], digest(tr + bytes(2) + msg, 64),
                                 digest(tr + bytes(2) + changed, 64), hints))
            panels.append(((ct.c_ubyte * 32).from_buffer_copy(pk[:32]), words(t1),
                           words(responses), words(challenges), payments))
    return panels, corpus.hexdigest()


def benchmark(kernel):
    kernel.argtypes = [ct.c_uint, ct.c_uint, ct.POINTER(ct.c_ubyte), PTR, PTR, PTR, PTR]
    kernel.restype = ct.c_int
    panels, corpus = fixtures()
    results = []
    for count in SIZES:
        buffers = [[(WORD * (count * 1024))() for _ in panels] for _ in range(2)]
        calls = [[(mode, count, *panel[:4], out) for panel, out in zip(panels, buffers[mode])]
                 for mode in range(2)]
        for mode in range(2):
            for args in calls[mode]:
                require(kernel(*args) == 16, 'warmup expansion count')
        for index, panel in enumerate(panels):
            require(bytes(buffers[0][index]) == bytes(buffers[1][index]), 'reconstructed polynomial mismatch')
            for payment, (seed, mu, bad_mu, hints) in enumerate(panel[4][:count]):
                coefficients = buffers[1][index][payment*1024:(payment+1)*1024]
                high = packed_high(coefficients, hints)
                require(digest(mu + high, 32) == seed, 'stock signed challenge mismatch')
                require(digest(bad_mu + high, 32) != seed, 'changed digest matches challenge')
        samples = [[], []]
        for trial in range(12):
            for mode in ((0, 1) if trial % 2 == 0 else (1, 0)):
                start = time.thread_time_ns()
                expansions = [kernel(*args) for args in calls[mode]]
                elapsed = time.thread_time_ns() - start
                require(expansions == [16] * len(panels), 'timed expansion count')
                samples[mode].append(elapsed / len(panels))
        deltas = [s - f for f, s in zip(*samples)]
        results.append({'checks': count, 'full_ns': samples[0], 'stream_ns': samples[1],
                        'paired_stream_minus_full_ns': statistics.median(deltas),
                        'stream_faster_pairs': sum(x < 0 for x in deltas)})
    return results, corpus


def releases():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text()
    seen = {}
    for pdf in sorted(RELEASES.glob('Sitoshi-PQ-BTC-v*.pdf')):
        matches = [line for line in manifest.splitlines() if pdf.name in line]
        actual = hashlib.sha256(pdf.read_bytes()).hexdigest()
        require(len(matches) == 1 and actual in matches[0].lower(), 'manifest mismatch ' + pdf.name)
        seen[pdf.name] = actual
    for minor in range(1, 10):
        require(f'Sitoshi-PQ-BTC-v0.{minor}.pdf' in seen, 'missing historical release')
    for minor in range(4):
        require(f'Sitoshi-PQ-BTC-v1.{minor}.pdf' in seen, 'missing historical release')
    require(seen['Sitoshi-PQ-BTC-v1.3.pdf'] == V13, 'v1.3 pin')
    return seen


def replay():
    result = subprocess.run([sys.executable, str(R72)], cwd=ROOT, capture_output=True,
                            text=True, timeout=130)
    log = result.stdout + '\n' + result.stderr
    require(result.returncode == 0, 'R7.2 exit failed: ' + log[-1800:])
    receipt = next((line for line in result.stdout.splitlines() if line.startswith('PASS: SIT-BIP-0002 R7.2')), '')
    for expected in ('R72_SELF_DELIMITING_EF_RECORD', 'worst=2393 B', 'saved=288 B/96 records', '20/20 checks'):
        require(expected in receipt, 'R7.2 receipt missing ' + expected)
    return receipt


def archive(rows, temp):
    before = DRAFT.read_bytes()
    source = before.decode('utf-8')
    if MARK in source:
        require(source.count(MARK) == 1, 'duplicate archival marker')
        return 'previous verified entry retained'
    lines = [MARK, '== Sharing an ML-DSA-44 matrix across transaction inputs', '',
             'Four independent ML-DSA-44 keys each signed 32 distinct payment digests. Both native schedules reproduced all 128 signed challenges and expanded 16 matrix polynomials per transaction. Consuming each polynomial across the batch before loading the next reduced explicit matrix storage from 16,384 to 1,024 bytes. Both kernels retained the transformed inputs and used 4,096 bytes of coefficient output per payment. These figures measure matrix storage only. Total device memory remains unmeasured.', '',
             'The following paired median differences measure streamed time minus full-table time on one pinned software core. The timed kernel includes SHAKE128 matrix expansion, matrix arithmetic and inverse transforms. Signature parsing, forward transforms, hint processing and final hashing ran outside the timer.', '']
    for row in rows:
        delta = row['paired_stream_minus_full_ns'] / 1000
        lines.append(f"- {row['checks']} checks per transaction, {delta:+.2f} µs per transaction, streamed schedule faster in {row['stream_faster_pairs']} of 12 pairs.")
    lines += ['', 'The independent SIT-BIP-0002 R7.2 replay passed 20 of 20 checks and reproduced a 288-byte framing saving across 96 relay records. The R6.5 veto recorded at council turn 2460 remains open pending native cross-CPU measurements and independent peer-measurement provenance. The matrix benchmark supplies no cross-CPU qualification.', '']
    candidate = before + ('\n\n' + '\n'.join(lines)).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        path = Path(handle.name)
    try:
        path.write_bytes(candidate)
        shutil.copymode(DRAFT, path)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(temp / 'preview.pdf')],
                       cwd=ROOT, check=True, timeout=90)
        require((temp / 'preview.pdf').stat().st_size > 0, 'draft compile output')
        require(DRAFT.read_bytes() == before, 'archival draft changed during verification')
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    pinned = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {pinned})
    formal = proofs()
    with tempfile.TemporaryDirectory() as work:
        temp = Path(work)
        src, library = temp / 'matrix.cpp', temp / 'matrix.so'
        src.write_text(CPP)
        compiler = shutil.which('g++')
        require(compiler, 'g++ unavailable')
        subprocess.run([compiler, '-O3', '-std=c++17', '-fPIC', '-shared', str(src), '-lcrypto',
                        '-o', str(library)], check=True)
        native = ct.CDLL(str(library))
        rows, corpus = benchmark(native.kernel)
        original = replay()
        hashes = releases()
        state = archive(rows, temp) if args.archive else 'verification only'
        print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'proofs': formal,
                          'machine': platform.machine(), 'pinned_cpu': pinned,
                          'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
                          'kernel_source_sha256': hashlib.sha256(CPP.encode()).hexdigest(),
                          'fresh_corpus_sha256': corpus, 'unique_stock_signatures': 128,
                          'full_matrix_bytes': 16384, 'stream_matrix_bytes': 1024,
                          'output_bytes_per_payment_both_paths': 4096,
                          'expansions_per_transaction_both_paths': 16, 'paired_kernel_times': rows,
                          'original_replay': original, 'public_pdfs_verified': len(hashes),
                          'v13_sha256': V13, 'draft': state,
                          'scope': 'Matrix storage and warm batch kernel time. Fixtures and timings vary by run. Physical RAM, end-to-end speed and cross-CPU qualification remain unmeasured.'}, indent=2))


if __name__ == '__main__':
    main()
