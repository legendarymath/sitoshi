"""Compare table-free interpolative and Rice hint coding on the same stock ML-DSA-44 signatures.

Run with --archive to preview and append the first passing measurement to the council draft.
The codec is selected once per homogeneous relay stream. Every signature has a CompactSize frame.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import os
from contextlib import ExitStack
from pathlib import Path
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARKER = '// receipt: mldsa44-centered-interpolative-relay-v1'
ALG = 'ML-DSA-44'
N = 1024
KEYS = 16
PREFIX = 2336
NAMES = ('stock', 'rice_k3', 'interpolative')


def formal_checks():
    def exclude(label, premises, violation):
        solver = z3.Solver()
        solver.add(*premises, violation)
        result = solver.check()
        if result != z3.unsat:
            raise AssertionError((label, str(result)))

    w, d = z3.Ints('alphabet_size original_offset')
    for b in range(11):
        base = 1 << b
        cut = 2 * base - w
        start = (w - cut) / 2
        rotated = z3.If(d >= start, d - start, d - start + w)
        short = rotated < cut
        code = z3.If(short, rotated, rotated + cut)
        prefix = z3.If(short, code, code / 2)
        decoded = z3.If(prefix < cut, prefix, 2 * prefix + code % 2 - cut)
        recovered = z3.If(decoded + start >= w, decoded + start - w, decoded + start)
        exclude('bounded code width ' + str(b), [base <= w, w < 2 * base, w <= 1024, 0 <= d, d < w],
                z3.Or(prefix < 0, prefix >= base, short != (prefix < cut), recovered != d))
    lo, hi, count, pivot = z3.Ints('lo hi count pivot')
    left = count / 2
    right = count - 1 - left
    domain = [0 <= lo, hi <= 1023, count >= 1, count <= 80, count <= hi - lo + 1]
    exclude('nonempty pivot interval', domain, lo + left > hi - right)
    exclude('child capacity and termination', domain + [lo + left <= pivot, pivot <= hi - right],
            z3.Or(left > pivot - lo, right > hi - pivot, left >= count, right >= count, right < 0))
    return 13


def stock_positions(sig):
    assert len(sig) == 2420
    hint = sig[PREFIX:]
    positions = []
    first = 0
    for poly, end in enumerate(hint[80:]):
        assert first <= end <= 80
        part = list(hint[first:end])
        assert all(a < b for a, b in zip(part, part[1:]))
        positions.extend(256 * poly + v for v in part)
        first = end
    assert not any(hint[first:80])
    return positions


def stock_hint(positions):
    assert len(positions) <= 80 and positions == sorted(set(positions))
    assert all(0 <= p < 1024 for p in positions)
    tail = bytes(sum(p < bound for p in positions) for bound in (256, 512, 768, 1024))
    return bytes(p % 256 for p in positions).ljust(80, b'\0') + tail


def encode_positions(positions, codec):
    pieces = []

    def emit(value, size):
        assert 0 <= value < (1 << size)
        if size:
            pieces.append(format(value, '0' + str(size) + 'b'))

    def walk(first, count, lo, hi):
        if not count:
            return
        left = count // 2
        right = count - left - 1
        pivot = positions[first + left]
        minimum = lo + left
        width = hi - right - minimum + 1
        bits = width.bit_length() - 1
        cut = (2 << bits) - width
        value = (pivot - minimum - (width - cut) // 2) % width
        if value < cut:
            emit(value, bits)
        else:
            emit(value + cut, bits + 1)
        walk(first, left, lo, pivot - 1)
        walk(first + left + 1, right, pivot + 1, hi)

    if codec == 1:
        previous = -1
        for p in positions:
            gap = p - previous - 1
            pieces.append('1' * (gap >> 3) + '0')
            emit(gap & 7, 3)
            previous = p
    elif codec == 2:
        walk(0, len(positions), 0, 1023)
    else:
        raise ValueError(codec)
    bits = ''.join(pieces)
    padded = bits + '0' * (-len(bits) % 8)
    return bytes([len(positions)]) + bytes(int(padded[i:i+8], 2) for i in range(0, len(padded), 8))


NATIVE = r'''
#include <oqs/oqs.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { PREFIX = 2336, SIG = 2420, PK = 1312, KEYS = 16 };
typedef struct { const uint8_t *data; size_t size, bit; } Reader;

static int take(Reader *r, unsigned count) {
    if (r->bit + count > 8 * r->size) return -1;
    int v = 0;
    while (count--) {
        v = 2*v + ((r->data[r->bit/8] >> (7-r->bit%8)) & 1);
        ++r->bit;
    }
    return v;
}

static int midpoint(Reader *r, uint16_t *positions, int n, int lo, int hi) {
    if (!n) return 1;
    int left = n/2, right = n-left-1;
    int minimum = lo+left, width = hi-right-minimum+1;
    if (width <= 0) return 0;
    unsigned bits = 0;
    for (unsigned t = (unsigned)width; t > 1; t >>= 1) ++bits;
    int cut = (2 << bits)-width;
    int v = take(r, bits);
    if (v < 0) return 0;
    if (v >= cut) {
        int bit = take(r, 1);
        if (bit < 0) return 0;
        v = 2*v+bit-cut;
    }
    v += (width-cut)/2;
    if (v >= width) v -= width;
    int p = minimum+v;
    positions[left] = (uint16_t)p;
    return midpoint(r, positions, left, lo, p-1) &&
           midpoint(r, positions+left+1, right, p+1, hi);
}

int restore(int codec, const uint8_t *body, size_t len, uint8_t *out) {
    if (len <= PREFIX || len > 65535 || body[PREFIX] > 80) return 0;
    int n = body[PREFIX];
    Reader r = {body+PREFIX+1, len-PREFIX-1, 0};
    uint16_t positions[80];
    if (codec == 2) {
        if (!midpoint(&r, positions, n, 0, 1023)) return 0;
    } else if (codec == 1) {
        int previous = -1;
        for (int i = 0; i < n; ++i) {
            int q = 0, bit;
            while ((bit = take(&r, 1)) == 1) if (++q > 127) return 0;
            if (bit < 0) return 0;
            int rem = take(&r, 3);
            if (rem < 0) return 0;
            previous += 1+8*q+rem;
            if (previous > 1023) return 0;
            positions[i] = (uint16_t)previous;
        }
    } else return 0;
    if ((r.bit+7)/8 != r.size) return 0;
    unsigned padding = (unsigned)((8-r.bit%8)%8);
    if (padding && (r.data[r.size-1] & ((1u << padding)-1))) return 0;
    memcpy(out, body, PREFIX);
    memset(out+PREFIX, 0, 84);
    int i = 0;
    for (int poly = 0; poly < 4; ++poly) {
        while (i < n && positions[i] < 256*(poly+1)) {
            out[PREFIX+i] = (uint8_t)positions[i];
            ++i;
        }
        out[PREFIX+80+poly] = (uint8_t)i;
    }
    return i == n;
}

void *open_ml(void) {
    OQS_SIG *s = OQS_SIG_new("ML-DSA-44");
    if (s && (s->length_public_key != PK || s->length_signature != SIG)) {
        OQS_SIG_free(s);
        return NULL;
    }
    return s;
}
void close_ml(void *alg) { OQS_SIG_free((OQS_SIG *)alg); }

int verify_stream(void *alg, int codec, const uint8_t *stream, size_t bytes,
                  const uint8_t *keys, const uint8_t *messages, size_t count,
                  const uint8_t *expected) {
    uint8_t recovered[SIG];
    size_t at = 0;
    for (size_t i = 0; i < count; ++i) {
        if (bytes-at < 3 || stream[at] != 253) return 0;
        size_t len = (size_t)stream[at+1]+256u*stream[at+2];
        at += 3;
        if (len < 253 || len > bytes-at) return 0;
        const uint8_t *sig = stream+at;
        if (codec) {
            if (!restore(codec, sig, len, recovered)) return 0;
            sig = recovered;
        } else if (len != SIG) return 0;
        if (expected && memcmp(expected+i*SIG, sig, SIG)) return 0;
        if (OQS_SIG_verify((OQS_SIG *)alg, messages+32*i, 32, sig, SIG, keys+PK*(i%KEYS)) != OQS_SUCCESS) return 0;
        at += len;
    }
    return at == bytes;
}
'''


def build_native(tmp):
    src = tmp / 'decoder.c'
    lib = tmp / 'decoder.so'
    src.write_text(NATIVE, encoding='utf-8')
    flags = ['-loqs']
    if shutil.which('pkg-config'):
        probe = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if probe.returncode == 0:
            flags = shlex.split(probe.stdout)
    subprocess.run(['cc', '-O3', '-std=c11', '-fPIC', '-shared', str(src), '-o', str(lib), *flags, '-pthread'], check=True)
    dll = ct.CDLL(str(lib))
    ptr, buf, size = ct.c_void_p, ct.c_char_p, ct.c_size_t
    dll.open_ml.argtypes = []
    dll.open_ml.restype = ptr
    dll.close_ml.argtypes = [ptr]
    dll.close_ml.restype = None
    dll.restore.argtypes = [ct.c_int, buf, size, ptr]
    dll.restore.restype = ct.c_int
    dll.verify_stream.argtypes = [ptr, ct.c_int, buf, size, buf, buf, size, buf]
    dll.verify_stream.restype = ct.c_int
    return dll


def boundary_checks(dll):
    out = ct.create_string_buffer(2420)
    prefix = bytes(PREFIX)
    checked = 0
    for n in range(81):
        patterns = (list(range(n)), list(range(1024-n, 1024)), [i*1024//n for i in range(n)])
        for p in patterns:
            for codec in (1, 2):
                body = prefix + encode_positions(p, codec)
                assert dll.restore(codec, body, len(body), out) and out.raw == prefix + stock_hint(p)
                assert not dll.restore(codec, body + b'\0', len(body)+1, out)
                assert not dll.restore(codec, body, len(body)-1, out)
                checked += 1
    for codec in (1, 2):
        bad_count = prefix + bytes([81])
        assert not dll.restore(codec, bad_count, len(bad_count), out)
        one = prefix + encode_positions([512], codec)
        assert not dll.restore(codec, one[:-1] + bytes([one[-1] | 1]), len(one), out)
    return checked


def frame(body):
    assert 253 <= len(body) <= 65535
    return b'\xfd' + len(body).to_bytes(2, 'little') + body


def measure(dll):
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    assert os.sched_getaffinity(0) == {cpu}
    messages = [hashlib.sha256(b'Sitoshi/ML44/interpolative/v1' + i.to_bytes(4, 'big')).digest() for i in range(N)]
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(ALG)) for _ in range(KEYS)]
        keys = [s.generate_keypair() for s in signers]
        assert all(len(k) == 1312 for k in keys) and len(set(keys)) == KEYS
        sigs = [signers[i % KEYS].sign(msg) for i, msg in enumerate(messages)]
    frames = [[], [], []]
    for sig in sigs:
        p = stock_positions(sig)
        assert sig[PREFIX:] == stock_hint(p)
        frames[0].append(frame(sig))
        for codec in (1, 2):
            frames[codec].append(frame(sig[:PREFIX] + encode_positions(p, codec)))
    streams = [b''.join(batch) for batch in frames]
    public, msgs, expected = b''.join(keys), b''.join(messages), b''.join(sigs)
    alg = dll.open_ml()
    if not alg:
        raise RuntimeError('ML-DSA-44 stock C verifier unavailable')
    def check(codec, comparison=None, digests=msgs):
        data = streams[codec]
        return dll.verify_stream(alg, codec, data, len(data), public, digests, N, comparison)
    rounds = []
    try:
        changed = bytes([msgs[0] ^ 1]) + msgs[1:]
        for codec in range(3):
            assert check(codec, expected) == 1 and check(codec, digests=changed) == 0
        for order in itertools.permutations(range(3)):
            row = {}
            for codec in order:
                start = time.process_time_ns()
                ok = check(codec)
                elapsed = time.process_time_ns() - start
                assert ok == 1 and elapsed > 0
                row[NAMES[codec]] = elapsed
            rounds.append(row)
    finally:
        dll.close_ml(alg)
    sizes = [{name: sum(map(len, batch[:n])) for name, batch in zip(NAMES, frames)} | {'payments': n} for n in (16, 64, 256, N)]
    ratios = {name: statistics.median(row[name] / row['stock'] for row in rounds) for name in NAMES[1:]}
    return {'pinned_cpu': cpu, 'fixture_sha256': hashlib.sha256(public + msgs + expected).hexdigest(),
            'unique_stock_signatures_checked': N, 'keys': KEYS, 'framed_bytes': sizes,
            'paired_cpu_ratio_to_stock': ratios, 'rounds_process_cpu_ns': rounds}


def manifest():
    directory = ROOT / 'specs/releases'
    entries = {}
    for line in (directory / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        digest, name = line.split(maxsplit=1)
        name = Path(name.lstrip('*')).name
        assert name not in entries and name.endswith('.pdf')
        assert hashlib.sha256((directory / name).read_bytes()).hexdigest() == digest.lower()
        entries[name] = digest.lower()
    assert 'Sitoshi-PQ-BTC-v1.3.pdf' in entries
    assert set(entries) == {p.name for p in directory.glob('*.pdf')}
    return len(entries)


def archive(receipt):
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        return 'first passing receipt already archived'
    row = receipt['framed_bytes'][-1]
    ratios = receipt['paired_cpu_ratio_to_stock']
    prose = [
        'Turn 2641 used 2,439,405 colex relay bytes for 1,024 signatures with a 4,317,300-byte table and a paired CPU ratio of 1.43885. Turn 2642 used 2,438,305 rank relay bytes with a 4,653,992-byte table and a paired CPU ratio of 1.35899. Each ratio uses the stock verifier from its own run.',
        f"On the new matched panel of {N:,} signatures from {KEYS} keys, stock framing used {row['stock']:,} bytes, Rice coding used {row['rice_k3']:,} bytes and midpoint coding used {row['interpolative']:,} bytes. Both decoders reconstructed every stock signature byte for byte. Each frame includes its three-byte CompactSize length. The receiver knows the stream codec in advance.",
        f"Across six timing orders, the median paired receive-and-verify CPU ratios were {ratios['rice_k3']:.6f} for Rice and {ratios['interpolative']:.6f} for midpoint coding. Both decoders use a fixed array of 80 positions and ordinary integer arithmetic. The timings cover warm native decoding and stock liboqs verification on one pinned Core pod CPU. Total process memory and physical-device performance remain unmeasured.",
        'The formal checks cover midpoint interval capacity, decreasing subtree size and the inverse of the bounded code for every alphabet width from 1 through 1,024. This experiment concerns negotiated relay. The R6.5 veto still requires accepted-workload timing against the designated honest block and frozen-row results from physical Linux arm64, Apple M and riscv64.'
    ]
    section = '\n\n' + MARKER + '\n== Table-free relay of ML-DSA-44 hint positions\n\n' + '\n\n'.join('#text(' + json.dumps(p, ensure_ascii=False) + ')' for p in prose) + '\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as src:
        candidate = Path(src.name)
    try:
        candidate.write_bytes(original + section.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            preview = Path(tmp) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True)
            assert preview.read_bytes().startswith(b'%PDF-')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('archival draft changed during preview; rerun against the current draft')
        shutil.copymode(DRAFT, candidate)
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'preview compiled and first passing receipt archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('run with Python assertions enabled')
    receipt = {'z3_unsat_obligations': formal_checks(), 'manifest_pdfs_verified': manifest()}
    with tempfile.TemporaryDirectory() as tmp:
        dll = build_native(Path(tmp))
        receipt['synthetic_roundtrips'] = boundary_checks(dll)
        receipt.update(measure(dll))
    if args.archive:
        receipt['archive'] = archive(receipt)
    receipt['scope'] = 'Fresh randomized signatures. Known homogeneous codec. Per-signature CompactSize framing. Warm single-core native receive and stock verification. Physical signer RAM, block validation time and consensus charges require separate evidence.'
    receipt['status'] = 'passed'
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
