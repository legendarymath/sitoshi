'''Measure the radix-8, L=100, T=541 fixed-sum decoder from the Turn 2223 profile.

For a suffix of n digits let F_n(s) count assignments with deficit s from
all-sevens. F_n is the coefficient row of (1+x+...+x^7)^n. Recover a
shorter row left-to-right using F_{n-1}(s) = F_n(s) + F_{n-1}(s-8)
- F_n(s-1). After choosing a digit, only the remaining deficit is needed.
The rolling decoder stores an immutable starting row and one writable row.
The table decoder keeps all suffix rows. Both choose digits in ascending
lexicographic order. The independent oracle uses ordinary sums, not deficits.
'''
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

LENGTH = 100
TARGET = 541
CAP = 7
DEFICIT = CAP * LENGTH - TARGET
RANK_BYTES = 40

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

enum { L = 100, D = 159, CAP = 7, LIMBS = 5 };
typedef struct { uint64_t v[LIMBS]; } Num;
typedef struct { Num count[D + 1]; } Row;
_Static_assert(sizeof(Num) == 40, "unexpected number layout");

static Num add(Num a, Num b) {
    uint64_t carry = 0;
    for (int i = 0; i < LIMBS; ++i) {
        uint64_t sum = a.v[i] + b.v[i];
        uint64_t value = sum + carry;
        carry = (sum < a.v[i]) || (value < sum);
        a.v[i] = value;
    }
    return a;
}
static Num sub(Num a, Num b) {
    uint64_t borrow = 0;
    for (int i = 0; i < LIMBS; ++i) {
        uint64_t x = a.v[i], y = b.v[i];
        a.v[i] = x - y - borrow;
        borrow = (x < y) || ((x == y) && borrow);
    }
    return a;
}
static int cmp(Num a, Num b) {
    for (int i = LIMBS - 1; i >= 0; --i) {
        if (a.v[i] != b.v[i]) return a.v[i] < b.v[i] ? -1 : 1;
    }
    return 0;
}
static Num load_rank(const unsigned char *in) {
    Num r = {{0}};
    for (unsigned i = 0; i < sizeof(r); ++i)
        r.v[i / 8] |= ((uint64_t)in[i]) << (8 * (i % 8));
    return r;
}
size_t context_bytes(int full) { return sizeof(Row) * (full ? L + 1 : 1); }
size_t rolling_row_bytes(void) { return sizeof(Row); }
void init_context(Row *rows, int full) {
    memset(rows, 0, context_bytes(full));
    rows[0].count[0].v[0] = 1;
    for (int n = 1; n <= L; ++n) {
        Row *row = rows;
        if (full) { row = rows + n; *row = rows[n - 1]; }
        for (int s = D; s >= 1; --s)
            for (int d = 1; d <= CAP && d <= s; ++d)
                row->count[s] = add(row->count[s], row->count[s - d]);
    }
}
static void remove_digit(Row *row, int limit) {
    Num previous_old = {{0}};
    for (int s = 0; s <= limit; ++s) {
        Num old = row->count[s];
        Num sum = old;
        if (s >= CAP + 1) sum = add(sum, row->count[s - CAP - 1]);
        row->count[s] = sub(sum, previous_old);
        previous_old = old;
    }
}
static int choose(const Row *suffix, Num *rank, int *remaining) {
    for (int d = 0; d <= CAP; ++d) {
        int next = *remaining - (CAP - d);
        if (next < 0) continue;
        Num ways = suffix->count[next];
        if (cmp(*rank, ways) < 0) { *remaining = next; return d; }
        *rank = sub(*rank, ways);
    }
    return -1;
}
static int rolling(const Row *start, Num rank, unsigned char *out) {
    if (cmp(rank, start->count[D]) >= 0) return 0;
    Row row = *start;
    int remaining = D;
    for (int i = 0; i < L; ++i) {
        remove_digit(&row, remaining);
        int d = choose(&row, &rank, &remaining);
        if (d < 0) return 0;
        out[i] = (unsigned char)d;
    }
    return remaining == 0 && cmp(rank, (Num){{0}}) == 0;
}
static int lookup(const Row *rows, Num rank, unsigned char *out) {
    if (cmp(rank, rows[L].count[D]) >= 0) return 0;
    int remaining = D;
    for (int i = 0; i < L; ++i) {
        int d = choose(rows + L - i - 1, &rank, &remaining);
        if (d < 0) return 0;
        out[i] = (unsigned char)d;
    }
    return remaining == 0 && cmp(rank, (Num){{0}}) == 0;
}
int decode(const Row *rows, int full, const unsigned char *ranks,
           size_t count, unsigned char *out) {
    for (size_t i = 0; i < count; ++i) {
        Num r = load_rank(ranks + i * sizeof(Num));
        int ok = full ? lookup(rows, r, out + i * L) : rolling(rows, r, out + i * L);
        if (!ok) return 0;
    }
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def ordinary_sum_rows():
    rows = [[1]]
    for n in range(1, LENGTH + 1):
        prev = rows[-1]
        rows.append([sum(prev[max(0, total - CAP):total + 1])
                     for total in range(CAP * n + 1)])
    return rows


def ways(row, total):
    return row[total] if 0 <= total < len(row) else 0


def rank_word(rows, word):
    require(len(word) == LENGTH and max(word) <= CAP and sum(word) == TARGET,
            'decoded word is outside the layer')
    left = TARGET
    rank = 0
    for i, digit in enumerate(word):
        suffix = rows[LENGTH - i - 1]
        rank += sum(ways(suffix, left - smaller) for smaller in range(digit))
        left -= digit
    return rank


def packed(values):
    return b''.join(v.to_bytes(RANK_BYTES, 'little') for v in values)


def run(lib, compiler):
    ptr = ct.c_void_p
    lib.context_bytes.argtypes = [ct.c_int]
    lib.context_bytes.restype = ct.c_size_t
    lib.rolling_row_bytes.argtypes = []
    lib.rolling_row_bytes.restype = ct.c_size_t
    lib.init_context.argtypes = [ptr, ct.c_int]
    lib.init_context.restype = None
    lib.decode.argtypes = [ptr, ct.c_int, ct.c_char_p, ct.c_size_t, ptr]
    lib.decode.restype = ct.c_int
    contexts = []
    setup_ns = []
    for mode in (0, 1):
        size = lib.context_bytes(mode)
        require(size % 8 == 0, 'misaligned context size')
        ctx = (ct.c_uint64 * (size // 8))()
        before = time.thread_time_ns()
        lib.init_context(ctx, mode)
        setup_ns.append(time.thread_time_ns() - before)
        contexts.append(ctx)

    rows = ordinary_sum_rows()
    capacity = rows[LENGTH][TARGET]
    widths = [b for b in (224, 240, 256) if 1 << b <= capacity]
    require(widths, 'no digest width fits')
    boundary = {0, 1, capacity - 2, capacity - 1}
    prefix = 0
    for digit in range(CAP + 1):
        prefix += ways(rows[LENGTH - 1], TARGET - digit)
        boundary.update(v for v in (prefix - 1, prefix) if 0 <= v < capacity)
    for b in widths:
        boundary.add((1 << b) - 1)
    ranks = sorted(boundary)
    corpus = []
    for b in widths:
        for i in range(256):
            h = hashlib.sha256(b'SIT0414/decoder-bench/v1' + i.to_bytes(4, 'big')).digest()
            corpus.append(int.from_bytes(h, 'big') >> (256 - b))
    ranks += corpus
    raw = packed(ranks)
    outputs = []
    for mode, ctx in enumerate(contexts):
        out = ct.create_string_buffer(LENGTH * len(ranks))
        require(lib.decode(ctx, mode, raw, len(ranks), out) == 1, 'valid rank rejected')
        outputs.append(out.raw)
        for bad in (capacity, capacity + 1, (1 << (8 * RANK_BYTES)) - 1):
            guard = (ct.c_ubyte * LENGTH)(*([165] * LENGTH))
            require(lib.decode(ctx, mode, packed([bad]), 1, guard) == 0 and
                    bytes(guard) == bytes([165]) * LENGTH, 'out-of-layer rank accepted or emitted')
    require(outputs[0] == outputs[1], 'native decoders disagree')
    for i, r in enumerate(ranks):
        word = outputs[0][i * LENGTH:(i + 1) * LENGTH]
        require(rank_word(rows, word) == r, 'independent ordinary-sum rank mismatch')

    raw = packed(corpus)
    out = ct.create_string_buffer(LENGTH * len(corpus))
    samples = [[], []]
    for round_id in range(9):
        for mode in ((0, 1) if round_id % 2 == 0 else (1, 0)):
            before = time.thread_time_ns()
            ok = lib.decode(contexts[mode], mode, raw, len(corpus), out)
            elapsed = time.thread_time_ns() - before
            require(ok == 1, 'timed decoder rejected input')
            if round_id:
                samples[mode].append(elapsed)
    return {'status': 'PASS', 'profile': {'radix': CAP + 1, 'chains': LENGTH,
            'sum': TARGET, 'deficit': DEFICIT, 'layer_size': str(capacity)},
            'digest_widths_tested': widths, 'rank_round_trips': len(ranks),
            'codeword_sha256': hashlib.sha256(outputs[0]).hexdigest(),
            'cpu': next(iter(os.sched_getaffinity(0))), 'compiler': compiler,
            'timed_ranks_per_batch': len(corpus), 'context_setup_thread_ns': setup_ns,
            'decoders': {name: {'read_only_after_init_B': lib.context_bytes(mode),
            'writable_coefficient_row_B': 0 if mode else lib.rolling_row_bytes(),
            'batch_thread_ns': samples[mode], 'median_us_per_rank':
            statistics.median(samples[mode]) / len(corpus) / 1000}
            for mode, name in enumerate(('rolling', 'full_table'))},
            'scope': 'Host lexicographic integer decoding only. Context and row sizes exclude scalar temporaries, buffers and call frames. Timing excludes the key-bound digest, chains and public commitment. No device RAM limit or consensus charge established.'}


def main():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / 'unrank.c'
        so = Path(tmp) / 'unrank.so'
        src.write_text(NATIVE, encoding='ascii')
        subprocess.run(['cc', '-O2', '-std=c11', '-Wall', '-Wextra', '-Werror',
                        '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        compiler = subprocess.check_output(['cc', '--version'], text=True).splitlines()[0]
        print(json.dumps(run(ct.CDLL(str(so)), compiler), sort_keys=True))


if __name__ == '__main__':
    main()
