"""Check a one-row signer implementation for the published SIT-BIP-0414 R3 profile.

Run from the repository root. Pass --archive to compile and install the checked
working-draft addition. The public PDF is never a build target of this script.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

import z3

LENGTH = 128
TARGET = 241
DEFICIT = 3 * LENGTH - TARGET
RANKS = 1 << 240
ROOT = Path(__file__).resolve().parents[2]
Word = ct.c_uint32 * 8
Row = Word * (DEFICIT + 1)
Rank = ct.c_ubyte * 30
Digits = ct.c_ubyte * LENGTH

NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef struct { uint32_t limb[8]; } word;
enum { digits = 128, deficit = 143, columns = deficit + 1 };
_Static_assert(sizeof(word) == 32, "coefficient layout");
size_t row_bytes(void) { return columns * sizeof(word); }

static int add(word *a, const word *b) {
    uint64_t carry = 0;
    for (int i = 0; i < 8; ++i) {
        uint64_t v = (uint64_t)a->limb[i] + b->limb[i] + carry;
        a->limb[i] = (uint32_t)v;
        carry = v >> 32;
    }
    return carry == 0;
}

static int subtract(word *a, const word *b) {
    uint64_t borrow = 0;
    for (int i = 0; i < 8; ++i) {
        uint64_t lhs = a->limb[i];
        uint64_t rhs = (uint64_t)b->limb[i] + borrow;
        a->limb[i] = (uint32_t)(lhs - rhs);
        borrow = lhs < rhs;
    }
    return borrow == 0;
}

static int compare(const word *a, const word *b) {
    for (int i = 7; i >= 0; --i) {
        if (a->limb[i] < b->limb[i]) return -1;
        if (a->limb[i] > b->limb[i]) return 1;
    }
    return 0;
}

/* Build the first suffix row in caller-owned storage. Descending order keeps
   smaller indices at the preceding polynomial degree throughout each pass. */
int first_row(word row[columns]) {
    memset(row, 0, row_bytes());
    row[0].limb[0] = 1;
    for (int m = 1; m < digits; ++m) {
        for (int q = deficit; q > 0; --q) {
            for (int j = 1; j <= 3 && j <= q; ++j) {
                if (!add(&row[q], &row[q-j])) return 0;
            }
        }
    }
    return 1;
}

/* Remove one factor (1+x+x^2+x^3). Ascending order makes row[q-4]
   available at the new degree while previous holds the old row[q-1]. */
int descend(word row[columns], int limit) {
    if (limit < 0 || limit > deficit) return 0;
    word previous = {{0}};
    for (int q = 0; q <= limit; ++q) {
        word original = row[q];
        if (q >= 4 && !add(&row[q], &row[q-4])) return 0;
        if (!subtract(&row[q], &previous)) return 0;
        previous = original;
    }
    return 1;
}

/* Little-endian rank at this test API. Public digest truncation is upstream. */
int decode(const uint8_t rank_le[30], uint8_t out[digits], word row[columns]) {
    word rank = {{0}}, zero = {{0}};
    for (int i = 0; i < 30; ++i)
        rank.limb[i/4] |= (uint32_t)rank_le[i] << (8 * (i % 4));
    if (!first_row(row)) return 0;
    int remaining = deficit;
    for (int pos = 0; pos < digits; ++pos) {
        int suffix = digits - pos - 1;
        int digit;
        for (digit = 0; digit < 4; ++digit) {
            int q = remaining - (3 - digit);
            if (q < 0 || q > 3 * suffix) continue;
            if (compare(&rank, &row[q]) < 0) {
                out[pos] = (uint8_t)digit;
                remaining = q;
                break;
            }
            if (!subtract(&rank, &row[q])) return 0;
        }
        if (digit == 4) return 0;
        if (suffix && !descend(row, remaining)) return 0;
    }
    return remaining == 0 && compare(&rank, &zero) == 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def solver_check(label, expression, expected):
    solver = z3.Solver()
    solver.add(expression)
    result = solver.check()
    require(result == expected, f'{label} returned {result}')
    return str(result)


def formal():
    # Five adjacent child counts give two overlapping windows in the parent.
    a, b, c, d, e = z3.Ints('a b c d e')
    current, previous = a+b+c+d, b+c+d+e
    bound = 4 ** (LENGTH - 1)
    domain = z3.And(*(x >= 0 for x in (a, b, c, d, e)), current <= bound, previous <= bound)
    intermediate = current + e
    bad = z3.Or(intermediate >= 2**256, intermediate < previous, intermediate-previous != a)
    # A candidate lies in exactly one of the four half-open child intervals,
    # including when some children have zero completions.
    rank = z3.Int('rank')
    cuts = [0, a, a+b, a+b+c, current]
    hits = z3.Sum([z3.If(z3.And(rank >= lo, rank < hi), 1, 0) for lo, hi in zip(cuts, cuts[1:])])
    return {
        'unsafe_row_update': solver_check('row update', z3.And(domain, bad), z3.unsat),
        'ambiguous_or_missing_digit': solver_check('partition', z3.And(domain, rank >= 0, rank < current, hits != 1), z3.unsat),
        'empty_first_branch_control': solver_check('control', z3.And(domain, a == 0, b > 0, rank == 0, hits == 1), z3.sat),
    }


def full_sum_table():
    # Independent oracle indexed by actual digit SUM. Retain every sum and
    # every row. This deliberately does not use deficits or row division.
    rows = [[1]]
    for m in range(1, LENGTH + 1):
        old = rows[-1]
        new = [0] * (3*m + 1)
        for s, count in enumerate(old):
            for digit in range(4):
                new[s+digit] += count
        require(sum(new) == 4**m, f'oracle mass at {m}')
        rows.append(new)
    require(rows[LENGTH][TARGET] >= RANKS, '240-bit rank space does not fit')
    return rows


def reference(rows, rank, boundaries=None):
    left = TARGET
    base = 0
    out = []
    for m in reversed(range(LENGTH)):
        for digit in range(4):
            s = left - digit
            count = rows[m][s] if 0 <= s < len(rows[m]) else 0
            stop = base + count
            if boundaries is not None and count:
                for r in (base-1, base, stop-1, stop):
                    if 0 <= r < RANKS:
                        boundaries.add(r)
            if rank < stop:
                out.append(digit)
                left = s
                break
            base = stop
        else:
            raise RuntimeError('oracle rank outside layer')
    require(left == 0 and base == rank, 'oracle terminal rank')
    return bytes(out)


def native_check(tmp, rows):
    source = tmp / 'suffix.c'
    library = tmp / 'suffix.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
    lib = ct.CDLL(str(library))
    lib.row_bytes.argtypes = []
    lib.row_bytes.restype = ct.c_size_t
    lib.first_row.argtypes = [ct.POINTER(Word)]
    lib.descend.argtypes = [ct.POINTER(Word), ct.c_int]
    lib.decode.argtypes = [ct.POINTER(ct.c_ubyte), ct.POINTER(ct.c_ubyte), ct.POINTER(Word)]
    row = Row()
    require(lib.row_bytes() == ct.sizeof(row) == 4608, 'native row size')
    require(lib.first_row(row) == 1, 'native initialization')
    entries = 0
    for m in reversed(range(LENGTH)):
        for q, word in enumerate(row):
            value = sum(int(limb) << (32*i) for i, limb in enumerate(word))
            s = 3*m - q
            expected = rows[m][s] if s >= 0 else 0
            require(value == expected, f'coefficient mismatch at m={m}, q={q}')
            entries += 1
        if m:
            require(lib.descend(row, DEFICIT) == 1, f'native row division at {m}')
    require(entries == 18432, 'coefficient coverage')
    ranks = {0, 1, RANKS-2, RANKS-1}
    for anchor in (0, RANKS//2, RANKS-1):
        reference(rows, anchor, ranks)
    random_ranks = [int.from_bytes(hashlib.sha256(f'0414-r3-row-{i}'.encode()).digest()[:30], 'big') for i in range(64)]
    ranks.update(random_ranks)
    transcript = hashlib.sha256()
    output = Digits()
    for r in sorted(ranks):
        rank_bytes = r.to_bytes(30, 'little')
        require(lib.decode(Rank.from_buffer_copy(rank_bytes), output, row) == 1, 'native decode')
        require(bytes(output) == reference(rows, r), f'digit mismatch at rank {r}')
        transcript.update(rank_bytes + bytes(output))
    # Each sample includes first-row construction and the Python-to-C call.
    old_affinity = os.sched_getaffinity(0)
    cpu = min(old_affinity)
    samples = []
    try:
        os.sched_setaffinity(0, {cpu})
        for r in random_ranks:
            argument = Rank.from_buffer_copy(r.to_bytes(30, 'little'))
            start = time.thread_time_ns()
            ok = lib.decode(argument, output, row)
            samples.append(time.thread_time_ns() - start)
            require(ok == 1, 'timed decode')
    finally:
        os.sched_setaffinity(0, old_affinity)
    return {'coefficient_bytes': lib.row_bytes(), 'entries_checked': entries, 'ranks_checked': len(ranks), 'rank_digit_sha256': transcript.hexdigest(), 'timed_ranks': len(samples), 'median_host_call_ns_including_row_build': statistics.median(samples), 'logical_cpu': cpu}


def archive(receipt):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    marker = '= SIT-BIP-0414 R3 signer coefficient storage'
    section = f'''{marker}

Turn 2226 verified the radix-4 profile with 128 digits summing to 241. Its signature item occupies 4,112 bytes. The published R3 verifier performs 143 chain steps and 369 unranking operations, with a charge of 4,864 WU per input.

A signer can recover successive suffix counts by removing one radix-4 polynomial factor at a time. The maximum remaining digit deficit starts at 143 and decreases as digits are selected. The native implementation therefore keeps 144 coefficients of 32 bytes each in one 4,608-byte array. The release check matched all 18,432 entries against a full digit-sum table and matched {receipt['ranks_checked']} decoded ranks against a separate lexicographic decoder. The test begins at the 240-bit rank. Digest binding and signature interoperability require end-to-end tests.

Rebuilding suffix counts adds arithmetic. The published verifier charge applies to the Turn 2226 implementation. The 4,608-byte figure covers the signer’s coefficient array alone. Call frames, temporary words, key material and device memory measurements are outside that figure.

A repeated authorization of the same digest produces the same R3 codeword. A stale wallet can still select a previously used leaf for a different payment. The R3 wallet rule requires a stateless SLH-DSA or ML-DSA recovery leaf. Turn 2221 replayed eight restored authorizations and eight wrong-destination rejections for each of those two schemes.
'''.encode('utf-8')
    if marker.encode() in original:
        require(original.count(marker.encode()) == 1 and section in original, 'existing archival entry differs')
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='release-r3-row-', suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(original + b'\n\n' + section)
        shutil.copymode(draft, candidate)
        with tempfile.TemporaryDirectory() as directory:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(directory) / 'draft.pdf')], cwd=ROOT, check=True)
        require(draft.read_bytes() == original, 'archival draft changed during compile')
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = formal()
    rows = full_sum_table()
    with tempfile.TemporaryDirectory() as directory:
        result = native_check(Path(directory), rows)
    record = {'profile': 'SIT-BIP-0414 R3 radix 4', 'native': result, 'z3': proofs, 'z3_version': z3.get_version_string()}
    if args.archive:
        prior = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
        digest = hashlib.sha256(prior.read_bytes()).hexdigest()
        require(digest == '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8', 'v1.3 archive checksum')
        record['v1.3_sha256'] = digest
        record['draft'] = archive(result)
    print(json.dumps({'status': 'PASS', **record}, sort_keys=True))


if __name__ == '__main__':
    main()
