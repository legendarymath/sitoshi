import argparse
import ctypes as ct
import hashlib
import json
import math
import os
from pathlib import Path
import random
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
V09 = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}
MARK = '// release-editor: mldsa44-quarter-pascal-v1'


SOURCE = r'''#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>

using Wide = unsigned __int128;
using Rank = std::array<uint64_t, 7>;
using Row = std::array<Rank, 81>;
static_assert(sizeof(Rank) == 56);

static bool less_than(const Rank& a, const Rank& b) {
    for (int i = 6; i >= 0; --i) {
        if (a[i] != b[i]) return a[i] < b[i];
    }
    return false;
}

static void subtract(Rank& a, const Rank& b) {
    uint64_t borrow = 0;
    for (int i = 0; i < 7; ++i) {
        Wide rhs = Wide(b[i]) + borrow;
        borrow = Wide(a[i]) < rhs;
        a[i] -= uint64_t(rhs);
    }
}

template<int Step> static const std::vector<Row>& checkpoints() {
    static const auto table = [] {
        std::vector<Row> rows(1024 / Step + 1);
        Row row{};
        row[0][0] = 1;
        for (int n = 0; n <= 1024; ++n) {
            if (n % Step == 0) rows[n / Step] = row;
            if (n == 1024) break;
            for (int k = std::min(80, n + 1); k > 0; --k) {
                uint64_t carry = 0;
                for (int i = 0; i < 7; ++i) {
                    Wide sum = Wide(row[k][i]) + row[k - 1][i] + carry;
                    row[k][i] = uint64_t(sum);
                    carry = uint64_t(sum >> 64);
                }
            }
        }
        return rows;
    }();
    return table;
}

// C(n+r,k) = sum_j C(r,j) C(n,k-j), for a stored row n and 0 <= r <= 3.
static Rank offset_value(const Row& row, int r, int k) {
    static constexpr unsigned weights[4][4] = {{1}, {1,1}, {1,2,1}, {1,3,3,1}};
    if (r == 0) return row[k];
    Rank result{};
    uint64_t carry = 0;
    for (int i = 0; i < 7; ++i) {
        Wide sum = carry;
        for (int j = 0; j <= std::min(r, k); ++j) {
            sum += Wide(weights[r][j]) * row[k - j][i];
        }
        result[i] = uint64_t(sum);
        carry = uint64_t(sum >> 64);
    }
    return result;
}

template<int Step> static bool restore(const uint8_t* input, uint8_t* tail) {
    const auto& table = checkpoints<Step>();
    int count = input[0];
    if (count > 80) return false;
    Rank rank{};
    for (int i = 0; i < 51; ++i) rank[i / 8] |= uint64_t(input[1 + i]) << (8 * (i % 8));
    if (!less_than(rank, table.back()[count])) return false;
    std::array<unsigned, 80> positions{};
    int ceiling = 1023;
    for (int k = count; k > 0; --k) {
        int lo = 0, hi = ceiling / Step;
        while (lo < hi) {
            int mid = (lo + hi + 1) / 2;
            if (less_than(rank, table[mid][k])) hi = mid - 1;
            else lo = mid;
        }
        int position = lo * Step;
        Rank chosen = table[lo][k];
        if constexpr (Step == 4) {
            int left = 0, right = std::min(3, ceiling - position);
            while (left < right) {
                int mid = (left + right + 1) / 2;
                Rank value = offset_value(table[lo], mid, k);
                if (less_than(rank, value)) right = mid - 1;
                else { left = mid; chosen = value; }
            }
            position += left;
        }
        if (position < k - 1) return false;
        positions[k - 1] = unsigned(position);
        subtract(rank, chosen);
        ceiling = position - 1;
    }
    if (rank != Rank{}) return false;
    std::memset(tail, 0, 84);
    int used = 0;
    for (unsigned poly = 0; poly < 4; ++poly) {
        while (used < count && positions[used] / 256 == poly) {
            tail[used] = uint8_t(positions[used] % 256);
            ++used;
        }
        tail[80 + poly] = uint8_t(used);
    }
    return used == count;
}

extern "C" size_t table_bytes(int step) {
    return (step == 1 ? checkpoints<1>().size() : checkpoints<4>().size()) * sizeof(Row);
}

template<int Step> static int batch(size_t count, const uint8_t* in, uint8_t* out) {
    for (size_t i = 0; i < count; ++i) {
        if (!restore<Step>(in + i * 52, out + i * 84)) return 0;
    }
    return 1;
}
extern "C" int decode(int step, size_t count, const uint8_t* in, uint8_t* out) {
    return step == 1 ? batch<1>(count, in, out) : batch<4>(count, in, out);
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def formal_checks():
    results = {}

    def exclude(name, predicate):
        solver = z3.Solver()
        solver.add(predicate)
        result = solver.check()
        require(result == z3.unsat, f'{name}: {result}')
        results[name] = str(result)

    base = [z3.Int(f'c{i}') for i in range(4)]
    row = base[:]
    for offset in range(4):
        closed = sum(math.comb(offset, j) * base[j] for j in range(offset + 1))
        exclude(f'offset_{offset}_disagrees_with_pascal', row[0] != closed)
        row = [a + b for a, b in zip(row, row[1:])]
    limb, carry = z3.Ints('limb carry')
    total = 8 * limb + carry
    exclude('weighted_limb_or_outgoing_carry_overflow', z3.And(
        limb >= 0, limb < 2**64, carry >= 0, carry <= 7,
        z3.Or(total >= 2**128, total >= 8 * 2**64)))
    # Each individual limb is bounded by limb=max(input limbs). All weights are nonnegative.
    largest = max(math.comb(1024, k) for k in range(81))
    require(largest < 2**408 < 2**448, 'rank or binomial storage too narrow')
    return results


def repository_replays():
    import sys
    proofs = {}
    for name, expected in REPLAYS.items():
        path = FORMAL / name
        require(digest(path.read_bytes()) == expected, f'replay source changed: {name}')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=60)
        require(run.returncode == 0, f'{name} failed: {run.stderr[-1000:]!r}')
        proofs[name] = {'source_sha256': expected, 'stdout_sha256': digest(run.stdout)}
    return proofs


def pack(positions):
    rank = sum(math.comb(x, k) for k, x in enumerate(positions, 1))
    return bytes([len(positions)]) + rank.to_bytes(51, 'little')


def stock_tail(positions):
    ends = [sum(x < 256 * (row + 1) for x in positions) for row in range(4)]
    return bytes(x % 256 for x in positions) + bytes(80 - len(positions)) + bytes(ends)


def corpus():
    ranks, tails, signatures = [], [], []
    with oqs.Signature('ML-DSA-44') as signer:
        for key_index in range(8):
            public = signer.generate_keypair()
            for msg_index in range(8):
                message = f'sitoshi-quarter-pascal/{key_index}/{msg_index}'.encode()
                sig = signer.sign(message)
                require(len(sig) == 2420 and signer.verify(message, sig, public), 'stock signature')
                tail = sig[-84:]
                start, positions = 0, []
                for row, end in enumerate(tail[80:]):
                    require(start <= end <= 80, 'stock hint endpoints')
                    positions.extend(256 * row + x for x in tail[start:end])
                    start = end
                require(positions == sorted(set(positions)) and stock_tail(positions) == tail, 'stock tail parse')
                ranks.append(pack(positions))
                tails.append(tail)
                signatures.append(sig)
    return b''.join(ranks), b''.join(tails), digest(b''.join(signatures))


def native_panel(work):
    cpp, so = work / 'decode.cpp', work / 'decode.so'
    cpp.write_text(SOURCE)
    subprocess.run(['g++', '-std=c++17', '-O3', '-fPIC', '-shared', str(cpp), '-o', str(so)], check=True)
    lib = ct.CDLL(str(so))
    lib.decode.argtypes = [ct.c_int, ct.c_size_t, ct.c_void_p, ct.c_void_p]
    lib.decode.restype = ct.c_int
    lib.table_bytes.argtypes = [ct.c_int]
    lib.table_bytes.restype = ct.c_size_t
    sizes = {step: lib.table_bytes(step) for step in (1, 4)}
    require(sizes[4] * 1025 == sizes[1] * 257, 'unexpected table layout')
    gen = random.Random(1799)
    vectors = []
    for count in range(81):
        vectors.extend([list(range(count)), list(range(1024 - count, 1024)), sorted(gen.sample(range(1024), count))])
    raw = b''.join(pack(v) for v in vectors)
    expected = b''.join(stock_tail(v) for v in vectors)
    out = ct.create_string_buffer(len(expected))
    for step in (1, 4):
        require(lib.decode(step, len(vectors), raw, out) == 1 and out.raw == expected, 'synthetic mismatch')
        for count in range(81):
            invalid = bytes([count]) + math.comb(1024, count).to_bytes(51, 'little')
            require(lib.decode(step, 1, invalid, out) == 0, 'accepted first out-of-range rank')
        require(lib.decode(step, 1, bytes([81]) + bytes(51), out) == 0, 'accepted count 81')
    inputs, expected, sig_hash = corpus()
    src = ct.create_string_buffer(inputs, len(inputs))
    out = ct.create_string_buffer(len(expected))
    samples = {1: [], 4: []}
    for step in (1, 4):
        require(lib.decode(step, 64, src, out) == 1 and out.raw == expected, 'stock mismatch')
    for pair in range(11):
        for step in ((1, 4) if pair % 2 == 0 else (4, 1)):
            start = time.process_time_ns()
            success = lib.decode(step, 64, src, out)
            elapsed = time.process_time_ns() - start
            require(success == 1 and out.raw == expected, 'timed stock mismatch')
            samples[step].append(elapsed / 64)
    ratios = [b / a for a, b in zip(samples[1], samples[4])]
    return {'table_payload_bytes': sizes, 'ns_per_decode': samples,
            'median_ns': {s: statistics.median(v) for s, v in samples.items()},
            'median_paired_quarter_over_full': statistics.median(ratios),
            'verified_stock_signatures': 64, 'synthetic_valid_vectors': len(vectors),
            'invalid_vectors_per_decoder': 82, 'corpus_sha256': sig_hash,
            'native_source_sha256': digest(SOURCE.encode())}


def record(panel, work):
    original = DRAFT.read_bytes()
    if MARK.encode() in original:
        return 'entry already present; first measured panel retained'
    sizes, ns = panel['table_payload_bytes'], panel['median_ns']
    note = f'''\n\n{MARK}
== ML-DSA-44 relay hint restoration and the SR-1H release gate

Both decoders restored the exact 84-byte hint tail of all 64 fresh, stock-verified ML-DSA-44 signatures. Given the hint count and its normalized rank, the full Pascal table used {sizes[1]:,} bytes of entries. Storing every fourth row used {sizes[4]:,} bytes. Across 11 paired one-core batches, median decode CPU time was {ns[1]/1000:.2f} µs with the full table and {ns[4]/1000:.2f} µs with the smaller table. The median paired time ratio was {panel['median_paired_quarter_over_full']:.3f}. These are warm table payloads and decoder timings. Table construction, rank framing and signature verification were outside the timer. The consensus signature remains 2,420 bytes. Turn 1799 measured 59.73 µs with zero rank-table bytes on a separate corpus.

SIT-BIP-0501 remains under review. R9.17 charges each recovery envelope in a transaction. Its arithmetic check leaves the proposed 480,000 WU debit conditional on verifier timing. Turn 1794 measured a 6.465× receiver-prefix slowdown on x86 with the OpenSSL vpaes mask for the earlier 195,590-bit circuit. SR1-F50 remains open. Qualification of the 225,601-bit receiver still requires end-to-end timing on the relevant hardware. Turn 1798 separately confirmed solo admission for a signed 120,193-vB pricing proxy under Core 28's 101,000-vB chain limits. The proposed 23-claim carrier still needs an upgraded-policy replay.
'''
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        candidate = Path(stream.name)
    try:
        candidate.write_bytes(original + note.encode('utf-8'))
        private_pdf = work / 'editorial-check.pdf'
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(private_pdf)], cwd=ROOT, check=True)
        require(private_pdf.read_bytes().startswith(b'%PDF-'), 'private compile output')
        require(digest(PUBLIC.read_bytes()) == V09, 'public v0.9 digest changed')
        require(DRAFT.read_bytes() == original, 'draft changed during private compile')
        shutil.copymode(DRAFT, candidate)
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'recorded after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC.read_bytes()) == V09, 'public v0.9 checksum')
    lemmas = formal_checks()
    replays = repository_replays()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        panel = native_panel(work)
        archive = record(panel, work) if args.record else 'verification only'
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'cpu': cpu,
        'z3_version': z3.get_version_string(), 'z3': lemmas, 'replays': replays,
        'panel': panel, 'archive': archive, 'public_v09_sha256': V09,
        'scope': 'Two new native decoders on one corpus. Both take a known count and normalized rank. Table payload excludes allocator and temporary storage. Process CPU includes one native batch call. No device RAM or end-to-end verifier timing.'}, sort_keys=True))


if __name__ == '__main__':
    main()
