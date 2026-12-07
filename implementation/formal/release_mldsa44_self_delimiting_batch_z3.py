import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARKER = '// release-mldsa44-self-delimiting-batch-v1'
PREFIX = 2336
STOCK = 2420
DIRECTORIES = math.comb(84, 4)
WIDTHS = (16, 64, 256, 1024)
T2650_STOCK_FRAMED = (38768, 155072, 620288, 2481152)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def prove_bounds():
    proved = []

    def excludes(name, assumptions, violation):
        solver = z3.Solver()
        solver.add(*assumptions, violation)
        require(solver.check() == z3.unsat, name)
        proved.append(name)

    # Within one polynomial, consumed is the last position plus one. A gap
    # counts unused positions before the next hint, including an initial gap.
    used, count, quotients, gap = z3.Ints('used count quotients gap')
    excludes('first_empty_prefix', [], z3.IntVal(0) < 8 * 0 + 0)
    excludes('rice_prefix_induction', [used >= 8 * quotients + count, gap >= 0],
             used + gap + 1 < 8 * (quotients + gap / 8) + count + 1)
    counts = z3.IntVector('hints', 4)
    qs = z3.IntVector('quotients', 4)
    valid = [z3.Sum(counts) <= 80]
    for n, q in zip(counts, qs):
        valid.extend([n >= 0, q >= 0, 8 * q + n <= 256])
    bits = 4 * z3.Sum(counts) + z3.Sum(qs)
    excludes('four_polynomial_bit_bound', valid, bits > 438)
    excludes('stock_minus_packed_record', valid, STOCK - (PREFIX + 3 + (bits + 7) / 8) < 26)
    k, total, row = z3.Ints('batch_count packed_bytes next_record_bytes')
    excludes('batch_saving_induction', [k >= 0, total <= 5 + k * (STOCK - 26), row <= STOCK - 26],
             total + row > 5 + (k + 1) * (STOCK - 26))
    return proved


# The directory ranks the strictly increasing tuple end[i]+i. Endpoints
# include empty polynomials, so repeated cumulative endpoints are legal.
BINOM = [[math.comb(x, j) if x >= j else 0 for x in range(84)] for j in range(5)]


def directory(ends):
    return sum(BINOM[j][end + j - 1] for j, end in enumerate(ends, 1))


def endpoints(rank):
    require(0 <= rank < DIRECTORIES, 'directory outside alphabet')
    upper = 83
    result = [0] * 4
    for j in range(4, 0, -1):
        low, high = j - 1, upper
        while low < high:
            mid = (low + high + 1) // 2
            if BINOM[j][mid] <= rank:
                low = mid
            else:
                high = mid - 1
        result[j - 1] = low - j + 1
        rank -= BINOM[j][low]
        upper = low - 1
    require(rank == 0, 'rank residual')
    return result


def check_directory():
    seen = 0
    for d in range(3, 84):
        for c in range(2, d):
            for b in range(1, c):
                for a in range(b):
                    ends = [a, b - 1, c - 2, d - 3]
                    require(directory(ends) == seen and endpoints(seen) == ends, 'directory bijection')
                    seen += 1
    require(seen == DIRECTORIES, 'directory coverage')
    return seen


def encode(sig):
    require(len(sig) == STOCK, 'stock signature length')
    positions = sig[PREFIX:PREFIX + 80]
    ends = list(sig[-4:])
    start = value = bit_count = 0
    for stop in ends:
        require(start <= stop <= 80, 'stock endpoint')
        prev = -1
        for pos in positions[start:stop]:
            gap = pos - prev - 1
            require(gap >= 0, 'stock hint order')
            width = 4 + gap // 8
            value = (value << width) | 8 | (gap % 8)
            bit_count += width
            prev = pos
        start = stop
    require(not any(positions[start:]), 'stock padding')
    require(bit_count <= 438, 'encoder bound')
    padded = value << (-bit_count % 8)
    return sig[:PREFIX] + directory(ends).to_bytes(3, 'little') + padded.to_bytes((bit_count + 7) // 8, 'big')


def decode_one(data, offset):
    directory_at = offset + PREFIX
    start = directory_at + 3
    require(start <= len(data), 'partial fixed fields')
    ends = endpoints(int.from_bytes(data[directory_at:start], 'little'))
    bit = 0

    def read_bit():
        nonlocal bit
        require(bit < 438 and start + bit // 8 < len(data), 'partial or overlong hint code')
        result = (data[start + bit // 8] >> (7 - bit % 8)) & 1
        bit += 1
        return result

    positions = bytearray()
    for stop in ends:
        prev = -1
        while len(positions) < stop:
            q = 0
            while read_bit() == 0:
                q += 1
                require(q <= 31, 'hint quotient outside polynomial')
            rem = (read_bit() << 2) | (read_bit() << 1) | read_bit()
            prev += 1 + 8 * q + rem
            require(prev < 256, 'hint position outside polynomial')
            positions.append(prev)
    finish = start + (bit + 7) // 8
    if bit % 8:
        require((data[finish - 1] & ((1 << (-bit % 8)) - 1)) == 0, 'nonzero final padding')
    stock = data[offset:directory_at] + positions.ljust(80, b'\0') + bytes(ends)
    return stock, finish


def header(tag, count):
    require(1 <= count <= 1024, 'batch count')
    return tag + count.to_bytes(2, 'little')


def unpack(data, expected_count):
    require(data[:5] == header(b'MR1', expected_count), 'batch header or payment count')
    require(5 + expected_count * (PREFIX + 3) <= len(data) <= 5 + expected_count * (STOCK - 26), 'batch length')
    offset = 5
    records = []
    for _ in range(expected_count):
        sig, offset = decode_one(data, offset)
        records.append(sig)
    require(offset == len(data), 'trailing data')
    return records


def must_reject(call, *args):
    try:
        call(*args)
    except ValueError:
        return
    raise AssertionError('invalid input accepted')


def check_edges():
    prefix = bytes(PREFIX)
    empty = prefix + bytes(84)
    # Putting each contiguous run at the end of its polynomial makes the
    # sum of unary quotients maximal and leaves exactly two pad bits.
    tail = b''.join(bytes(range(256 - n, 256)) for n in (16, 16, 24, 24))
    extreme = prefix + tail + bytes([16, 32, 56, 80])
    short, long = encode(empty), encode(extreme)
    require((len(short), len(long)) == (2339, 2394), 'extremal lengths')
    pair = header(b'MR1', 2) + short + long
    require(unpack(pair, 2) == [empty, extreme], 'mixed boundary round trip')
    must_reject(unpack, pair[:-1], 2)
    must_reject(unpack, pair + b'\0', 2)
    must_reject(unpack, pair[:-1] + bytes([pair[-1] | 1]), 2)
    must_reject(unpack, pair, 1)
    must_reject(decode_one, prefix + DIRECTORIES.to_bytes(3, 'little'), 0)
    must_reject(encode, prefix + b'\x01' + bytes(83))
    must_reject(encode, prefix + bytes(80) + bytes([2, 2, 2, 2]))
    return [len(short), len(long)]


def signed_batches():
    messages = [hashlib.sha256(b'Sitoshi ML-DSA relay batch v1\0' + i.to_bytes(4, 'little')).digest() for i in range(1024)]
    stock = [None] * len(messages)
    keys = []
    for j in range(16):
        with oqs.Signature('ML-DSA-44') as signer:
            keys.append(signer.generate_keypair())
            for i in range(j, len(messages), 16):
                stock[i] = signer.sign(messages[i])
    packed = [encode(s) for s in stock]
    rows = []
    with oqs.Signature('ML-DSA-44') as verifier:
        for n, archived_control in zip(WIDTHS, T2650_STOCK_FRAMED):
            raw = header(b'MS1', n) + b''.join(stock[:n])
            batch = header(b'MR1', n) + b''.join(packed[:n])
            recovered = unpack(batch, n)
            require(raw[5:] == b''.join(recovered) and recovered == stock[:n], 'stock identity')
            require(len(raw) - 5 + 3 * n == archived_control, 'T2650 fixed stock framing control')
            require(len(raw) - len(batch) >= 26 * n, 'batch guarantee')
            if n == 1024:
                for i, sig in enumerate(recovered):
                    require(verifier.verify(messages[i], sig, keys[i % 16]), 'stock signature verification')
            rows.append(dict(signatures=n, stock_batch_B=len(raw), packed_batch_B=len(batch), saved_B=len(raw)-len(batch)))
    return rows, hashlib.sha256(raw).hexdigest()


def check_manifest():
    folder = ROOT / 'specs/releases'
    paths = set()
    for line in (folder / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, name = line.split(maxsplit=1)
        name = Path(name.lstrip('*')).name
        require(name not in paths and name.endswith('.pdf'), 'manifest name')
        require(hashlib.sha256((folder / name).read_bytes()).hexdigest() == digest.lower(), 'manifest digest ' + name)
        paths.add(name)
    require('Sitoshi-PQ-BTC-v1.3.pdf' in paths, 'v1.3 manifest entry')
    require(paths == {p.name for p in folder.glob('*.pdf')}, 'manifest coverage')
    return len(paths)


def archive(rows, fixture):
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        return 'first passing receipt already archived'
    lines = [MARKER, '== Length-free ML-DSA-44 relay batches',
             'A negotiated batch carries a three-byte format tag and a two-byte count. Each record carries the stock 2,336-byte prefix, a three-byte rank for four cumulative hint counts, and a Rice-coded stream of sorted positions. The counts tell the receiver where the next record begins. The peer must already know the ordered payment digests and public keys.',
             'The four polynomials use at most 438 code bits in total. The longest record occupies 2,394 bytes. A synthetic legal hint layout attains this size. The 26-byte minimum saving compares each record with a fixed-width 2,420-byte stock signature. Both batches pay the same five header bytes.',
             'On the Core pod, all 1,024 decoded signatures matched the originals byte for byte and passed stock verification. The table gives serialized application bytes for the first passing fixture.',
             '#table(columns: 4, [Signatures], [Stock batch (B)], [Packed batch (B)], [Saved (B)],']
    for r in rows:
        lines.append('[{signatures}], [{stock_batch_B}], [{packed_batch_B}], [{saved_B}],'.format(**r))
    lines.extend([')', 'Stock batch SHA-256: `' + fixture + '`.',
                  'Turn 2650 separately measured 2,481,152 stock bytes and 2,440,993 Rice-coded bytes with per-signature framing on its own fixture. The present run reproduces its fixed stock byte counts at all four widths. CPU cost for this directory decoder remains unmeasured. The result concerns peer transport. R6.5 remains under review pending the T-005 timing evidence and physical verifier receipts.'])
    addition = ('\n\n' + '\n\n'.join(lines[:5]) + '\n' + '\n'.join(lines[5:]) + '\n').encode()
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as work:
        # Keep the preview source beside the canonical draft for relative includes.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
        try:
            candidate.write_bytes(original + addition)
            shutil.copymode(DRAFT, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(work) / 'preview.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'draft changed during preview; retry against current copy')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'preview compiled and first passing fixture archived'


if __name__ == '__main__':
    claims = prove_bounds()
    directories = check_directory()
    edges = check_edges()
    rows, fixture = signed_batches()
    pdfs = check_manifest()
    draft = archive(rows, fixture)
    print(json.dumps(dict(status='passed', z3_unsat=claims, directories_roundtripped=directories,
                          synthetic_record_extrema_B=edges, independently_verified=1024, batch_bytes=rows,
                          stock_fixture_sha256=fixture, T2650_stock_controls_reproduced=len(WIDTHS),
                          manifest_pdfs_checked=pdfs, draft=draft,
                          scope='Negotiated homogeneous transport. Exact stock witness reconstruction. Synthetic extrema describe the hint grammar. CPU time, physical links and consensus work pricing remain unmeasured.')))
