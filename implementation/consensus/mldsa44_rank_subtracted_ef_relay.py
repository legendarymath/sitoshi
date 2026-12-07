"""Benchmark rank-subtracted Elias–Fano hints beside stock ML-DSA-44.

The unchanged 2,336-byte signature prefix precedes each hint field. Bits in
that field run least significant first. Encounter-order prefixes 0, 10 and
11 encode count 80, count 79 and a following 7-bit count in [0,78]. For
ascending flattened positions x[i], encode y[i] = x[i] - i. Write all low
parts first, then a bitmap with one at (y[i] >> L) + i. Both arrays have
length determined by count alone. Unused final bits must be zero.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import oqs

DATA = Path('benchmarks/mldsa44_rank_subtracted_ef_relay.json')
PREFIX = 2336
SIG = 2420
PK = 1312
ROWS = 96
BATCH = 32
ROUNDS = 9
REPEATS = 16
SEED = 246304
PATTERNS = ('uniform', 'cluster', 'stratified')
U8 = ct.POINTER(ct.c_ubyte)

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

/* RunPod Linux builds on little-endian machines. memcpy supports every
   wire alignment and the zeroed local tail bounds every word load. */
static uint64_t word64(const unsigned char *p) {
    uint64_t word;
    memcpy(&word, p, sizeof word);
    return word;
}

int unpack(const unsigned char *src, size_t available, unsigned char *out) {
    if (!available) return 0;
    unsigned n, header;
    if (!(src[0] & 1)) { n = 80; header = 1; }
    else if (!(src[0] & 2)) { n = 79; header = 2; }
    else {
        if (available < 2) return 0;
        n = (src[0] >> 2) | ((src[1] & 1u) << 6);
        if (n > 78) return 0;
        header = 9;
    }
    /* floor(log2(floor((1025-n)/n))), with an empty-field convention. */
    unsigned width = n ? 31u - (unsigned)__builtin_clz((1025u-n)/n) : 0;
    unsigned high_bits = n ? n + ((1024u-n) >> width) : 0;
    unsigned high_start = header + n * width;
    unsigned bits = high_start + high_bits, bytes = (bits + 7)/8;
    if (bytes > available || bytes > 55) return 0;
    if ((bits & 7) && (src[bytes-1] >> (bits & 7))) return 0;
    unsigned char buf[64] = {0};
    memcpy(buf, src, bytes);
    memset(out, 0, 84);
    unsigned read_bit = header, count = 0;
    unsigned low_mask = (1u << width)-1;
    int last = -1;
    unsigned offset = high_start/8, skip = high_start & 7;
    int base = -(int)skip;
    while (base < (int)high_bits) {
        uint64_t word = word64(buf + offset) & (UINT64_MAX << skip);
        while (word) {
            if (count == n) return 0;
            int position = base + __builtin_ctzll(word);
            unsigned low;
            memcpy(&low, buf + read_bit/8, sizeof low);
            low = (low >> (read_bit & 7)) & low_mask;
            int x = (int)((((unsigned)position-count) << width) + low + count);
            if (x <= last || x >= 1024) return 0;
            out[count++] = (unsigned char)x;
            ++out[80 + (x >> 8)];
            last = x;
            read_bit += width;
            word &= word-1;
        }
        base += 64;
        offset += 8;
        skip = 0;
    }
    if (count != n) return 0;
    for (unsigned r=1; r<4; ++r) out[80+r] += out[79+r];
    return (int)bytes;
}

/* Each call parses consecutive fields with only the stream end supplied. */
int decode_batch(const unsigned char *stream, size_t bytes, unsigned count,
                 unsigned repeats, unsigned char *outputs) {
    for (unsigned k=0; k<repeats; ++k) {
        size_t at = 0;
        for (unsigned i=0; i<count; ++i) {
            int used = unpack(stream + at, bytes-at, outputs + 84*i);
            if (!used) return 0;
            at += (unsigned)used;
        }
        if (at != bytes) return 0;
    }
    return 1;
}

typedef int (*verify_fn)(const void *, const unsigned char *, size_t,
                         const unsigned char *, size_t, const unsigned char *);
int verify_batch(verify_fn verify, const void *ctx, const unsigned char *pk,
                 const unsigned char *msg, const unsigned char *sig, unsigned count) {
    for (unsigned i=0; i<count; ++i)
        if (verify(ctx, msg+32*i, 32, sig+2420*i, 2420, pk+1312*i)) return 0;
    return 1;
}
'''


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def layout(n):
    header = 1 if n == 80 else 2 if n == 79 else 9
    width = ((1025 - n) // n).bit_length() - 1 if n else 0
    high = n + ((1024 - n) >> width) if n else 0
    return header, width, header + width * n + high


def pack(xs):
    n = len(xs)
    header, width, bits = layout(n)
    value = 0 if n == 80 else 1 if n == 79 else 3 | (n << 2)
    for i, x in enumerate(xs):
        y = x - i
        value |= (y & ((1 << width) - 1)) << (header + width*i)
        value |= 1 << (header + width*n + (y >> width) + i)
    return value.to_bytes((bits + 7)//8, 'little')


def stock_hint(xs):
    ends = [sum(x < bound for x in xs) for bound in (256, 512, 768, 1024)]
    return bytes(x % 256 for x in xs) + bytes(80-len(xs)) + bytes(ends)


def positions(hint):
    require(len(hint) == 84, 'stock field length')
    xs = []
    start = 0
    for row, end in enumerate(hint[80:]):
        require(start <= end <= 80, 'stock row endpoints')
        xs.extend(256*row + b for b in hint[start:end])
        start = end
    require(xs == sorted(set(xs)) and stock_hint(xs) == hint, 'stock hint canonicality')
    return xs


def buffer(data):
    return (ct.c_ubyte * max(1, len(data))).from_buffer_copy(data or b'\0')


def native_setup(tmp):
    require(sys.byteorder == 'little' and ct.sizeof(ct.c_uint) == 4, 'native layout')
    compiler = shutil.which('cc') or shutil.which('gcc')
    require(compiler, 'C compiler missing')
    src = Path(tmp) / 'decode.c'
    lib = Path(tmp) / 'decode.so'
    src.write_text(NATIVE)
    flags = ['-O3', '-std=c11', '-fPIC', '-shared', '-fno-lto']
    subprocess.run([compiler, *flags, str(src), '-o', str(lib)], check=True)
    c = ct.CDLL(str(lib))
    c.unpack.argtypes = [U8, ct.c_size_t, U8]
    c.decode_batch.argtypes = [U8, ct.c_size_t, ct.c_uint, ct.c_uint, U8]
    c.verify_batch.argtypes = [ct.c_void_p, ct.c_void_p, U8, U8, U8, ct.c_uint]
    libs = {Path(line.split(None, 5)[5].strip()).resolve() for line in Path('/proc/self/maps').read_text().splitlines() if '/liboqs.so' in line}
    require(len(libs) == 1, 'expected one mapped liboqs shared object')
    oqspath = libs.pop()
    oq = ct.CDLL(str(oqspath))
    oq.OQS_SIG_new.argtypes = [ct.c_char_p]
    oq.OQS_SIG_new.restype = ct.c_void_p
    oq.OQS_SIG_free.argtypes = [ct.c_void_p]
    meta = {'arch': platform.machine(), 'cpu': next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.processor()), 'affinity': sorted(os.sched_getaffinity(0)), 'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0], 'flags': flags, 'liboqs_sha256': digest(oqspath.read_bytes()), 'decoder_source_sha256': digest(NATIVE.encode()), 'clock': 'thread_time_ns'}
    return c, oq, meta


def fixture_rows():
    rows = []
    with oqs.Signature('ML-DSA-44') as signer:
        for i in range(ROWS):
            pk = signer.generate_keypair()
            msg = hashlib.sha256(f'Sitoshi rank EF payment digest fixture {i}'.encode()).digest()
            sig = signer.sign(msg)
            rows.append([pk.hex(), msg.hex(), sig.hex()])
    return rows


def fresh_cases(c, oq, rows):
    require(len(rows) == ROWS, 'fixture count')
    pks, msgs, sigs = [], [], []
    fields, tails = [], []
    records = bytearray()
    for row in rows:
        pk, msg, sig = map(bytes.fromhex, row)
        require((len(pk), len(msg), len(sig)) == (PK, 32, SIG), 'fixture sizes')
        hint = sig[PREFIX:]
        field = pack(positions(hint))
        records.extend(sig[:PREFIX] + field)
        pks.append(pk); msgs.append(msg); sigs.append(sig)
        fields.append(field); tails.append(hint)
    wire = buffer(records)
    at = 0
    rebuilt = []
    for sig in sigs:
        tail = (ct.c_ubyte * 84)()
        ptr = ct.cast(ct.byref(wire, at+PREFIX), U8)
        used = c.unpack(ptr, len(records)-at-PREFIX, tail)
        require(used > 0, 'framed field decode')
        rebuilt.append(bytes(records[at:at+PREFIX]) + bytes(tail))
        require(rebuilt[-1] == sig, 'stock signature round trip')
        at += PREFIX + used
    require(at == len(records), 'framed stream end')
    ctx = oq.OQS_SIG_new(b'ML-DSA-44')
    require(ctx, 'native verifier unavailable')
    args = (ct.cast(oq.OQS_SIG_verify, ct.c_void_p), ctx, buffer(b''.join(pks)), buffer(b''.join(msgs)), buffer(b''.join(rebuilt)), ROWS)
    try:
        require(c.verify_batch(*args) == 1, 'rebuilt signature verification')
        for i in range(ROWS):
            wrong = bytes([msgs[i][0] ^ 1]) + msgs[i][1:]
            require(c.verify_batch(args[0], ctx, buffer(pks[i]), buffer(wrong), buffer(rebuilt[i]), 1) == 0, 'wrong digest accepted')
    except BaseException:
        oq.OQS_SIG_free(ctx)
        raise
    return args, fields, tails, digest(records)


def samples(rng, n, pattern):
    if pattern == 'uniform':
        return sorted(rng.sample(range(1024), n))
    if pattern == 'cluster':
        offset = rng.randrange(1024)
        return sorted((offset + i) % 1024 for i in rng.sample(range(min(1024, n+32)), n))
    return [rng.randrange(i*1024//n, (i+1)*1024//n) for i in range(n)]


def make_batch(c, fields, tails):
    raw = b''.join(fields)
    out = (ct.c_ubyte * (84*len(fields)))()
    args = (buffer(raw), len(raw), len(fields), REPEATS, out)
    require(c.decode_batch(*args[:3], 1, out) == 1 and bytes(out) == b''.join(tails), 'native batch oracle')
    return args


def make_cases(c, fields, tails):
    cases = {'signed': make_batch(c, fields, tails)}
    rng = random.Random(SEED)
    out = (ct.c_ubyte * 84)()
    for n in range(81):
        for pattern in PATTERNS:
            sets = [samples(rng, n, pattern) for _ in range(BATCH)]
            encoded = [pack(xs) for xs in sets]
            cases[f'{pattern}/{n}'] = make_batch(c, encoded, [stock_hint(xs) for xs in sets])
        for xs in (list(range(n)), list(range(1024-n, 1024))):
            f = pack(xs)
            require(c.unpack(buffer(f), len(f), out) == len(f) and bytes(out) == stock_hint(xs), 'boundary round trip')
            require(all(c.unpack(buffer(f), cut, out) == 0 for cut in range(len(f))), 'truncation accepted')
            if layout(n)[2] % 8:
                dirty = f[:-1] + bytes([f[-1] | 128])
                require(c.unpack(buffer(dirty), len(dirty), out) == 0, 'dirty padding accepted')
    # A legal field must be the unique encoding of the stock hint it returns.
    # Mutations cover header aliases, bitmap populations and low-part ordering.
    for _ in range(4096):
        xs = samples(rng, rng.randrange(81), 'uniform')
        dirty = bytearray(pack(xs))
        bit = rng.randrange(8*len(dirty)); dirty[bit//8] ^= 1 << (bit % 8)
        used = c.unpack(buffer(dirty), len(dirty), out)
        if used:
            require(pack(positions(bytes(out))) == dirty[:used], 'accepted noncanonical prefix')
    return cases


def bench(c, args, cases):
    raw = {name: [] for name in cases}
    stock = []
    rng = random.Random(SEED+1)
    for _ in range(ROUNDS):
        order = list(cases) + ['stock']
        rng.shuffle(order)
        for name in order:
            if name == 'stock':
                start = time.thread_time_ns(); ok = c.verify_batch(*args); ns = time.thread_time_ns()-start
                stock.append(ns)
            else:
                case = cases[name]
                start = time.thread_time_ns(); ok = c.decode_batch(*case); ns = time.thread_time_ns()-start
                raw[name].append(ns)
            require(ok == 1 and ns > 0, 'timed operation failed')
    return {'decode_batch_ns': raw, 'verify_batch_ns': stock}


def summarize(timing, fields, cases):
    raw, stock = timing['decode_batch_ns'], timing['verify_batch_ns']
    require(set(raw) == set(cases), 'timing grid')
    for series in [stock, *raw.values()]:
        require(len(series) == ROUNDS and all(type(t) is int and t > 0 for t in series), 'timing samples')
    med = {k: statistics.median(v)/(cases[k][2]*REPEATS) for k,v in raw.items()}
    slow = max(med, key=med.get)
    verify_ns = statistics.median(stock)/ROWS
    bounds = [(layout(n)[2]+7)//8 for n in range(81)]
    require(max(bounds) == 55, 'claimed field ceiling')
    return {'max_field_bytes': max(bounds), 'max_record_bytes': PREFIX+max(bounds), 'counts_reaching_max_bytes': [n for n,b in enumerate(bounds) if b == max(bounds)], 'bytes_saved_vs_archived_r72_ceiling': 2393-PREFIX-max(bounds), 'signed_stream_bytes': PREFIX*ROWS+sum(map(len, fields)), 'slowest_tested_shape': slow, 'worst_median_decode_ns': med[slow], 'signed_median_decode_ns': med['signed'], 'stock_median_verify_ns': verify_ns, 'worst_tested_decode_share': med[slow]/verify_ns, 'within_tested_five_percent_budget': med[slow] <= 0.05*verify_ns}


def main():
    cli = argparse.ArgumentParser(); cli.add_argument('--replay', action='store_true'); cli.add_argument('--dataset', type=Path, default=DATA); opt = cli.parse_args()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    prior = json.loads(opt.dataset.read_text()) if opt.replay else None
    rows = prior['public_fixtures_pk_digest_sig_hex'] if opt.replay else fixture_rows()
    with tempfile.TemporaryDirectory() as tmp:
        c, oq, meta = native_setup(tmp)
        args, fields, tails, corpus = fresh_cases(c, oq, rows)
        try:
            cases = make_cases(c, fields, tails)
            timing = prior['timing'] if opt.replay else bench(c, args, cases)
            summary = summarize(timing, fields, cases)
        finally:
            oq.OQS_SIG_free(args[1])
    config = {'rounds': ROUNDS, 'synthetic_batch': BATCH, 'signed_batch': ROWS, 'decode_repeats': REPEATS, 'shape_seed': SEED}
    if opt.replay:
        require(prior['format'] == 1 and prior['config'] == config and prior['signed_stream_sha256'] == corpus and prior['summary'] == summary, 'saved receipt mismatch')
        require(prior['measurement_host']['decoder_source_sha256'] == meta['decoder_source_sha256'], 'decoder changed')
    else:
        receipt = {'format': 1, 'config': config, 'measurement_host': meta, 'public_fixtures_pk_digest_sig_hex': rows, 'signed_stream_sha256': corpus, 'timing': timing, 'summary': summary, 'scope': 'Relay-only candidate. Decode includes field framing, canonical checks and stock hint output. Stock verification uses 96 independent keys and synthetic signed digests. Timings cover one pinned host.'}
        opt.dataset.write_text(json.dumps(receipt, indent=2, allow_nan=False)+'\n')
    print(json.dumps({'status': 'PASS', 'replay': opt.replay, 'summary': summary}, allow_nan=False))


if __name__ == '__main__':
    main()
