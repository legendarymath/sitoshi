"""Check a self-delimiting ML-DSA-44 hint codec. Run with --archive to update Typst."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
GATE = ROOT / 'specs/drafts/sit_bip_0002_r6_5_z3_z1d_equivalence_report_schema_freeze.py'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARKER = '// release-mldsa44-self-delimiting-hint-rank-v1'
POSITIONS, LIMIT, PREFIX = 1024, 80, 2336
COUNTS = [math.comb(POSITIONS, k) for k in range(LIMIT + 1)]


def make_layout():
    # The first byte selects both the weight and the high digit of the rank.
    by_weight, by_tag = [], []
    for k, count in enumerate(COUNTS):
        width = min(50, ((count - 1).bit_length() + 7) // 8)
        base = 256 ** width
        tags = (count + base - 1) // base
        by_weight.append((len(by_tag), width, base))
        by_tag.extend((k, high, width, base) for high in range(tags))
    assert len(by_tag) <= 256
    return by_weight, by_tag


BY_WEIGHT, BY_TAG = make_layout()


def positions(field):
    if len(field) != 84:
        raise ValueError('hint length')
    out, start = [], 0
    for row, end in enumerate(field[80:]):
        if not start <= end <= LIMIT:
            raise ValueError('row endpoint')
        entries = field[start:end]
        if any(a >= b for a, b in zip(entries, entries[1:])):
            raise ValueError('row ordering')
        out.extend(256 * row + value for value in entries)
        start = end
    if any(field[start:80]):
        raise ValueError('unused hint slots')
    return out


def native_field(points):
    entries, ends = bytearray(), bytearray()
    for row in range(4):
        entries.extend(p % 256 for p in points if p // 256 == row)
        ends.append(len(entries))
    return bytes(entries).ljust(80, b'\x00') + ends


def encode(field):
    points = positions(field)
    rank = sum(math.comb(point, j) for j, point in enumerate(points, 1))
    first, width, base = BY_WEIGHT[len(points)]
    high, low = divmod(rank, base)
    return bytes([first + high]) + low.to_bytes(width, 'big')


def decode(record):
    if not record or record[0] >= len(BY_TAG):
        raise ValueError('unknown hint tag')
    k, high, width, base = BY_TAG[record[0]]
    if len(record) != 1 + width:
        raise ValueError('hint record length')
    remaining = high * base + int.from_bytes(record[1:], 'big')
    if remaining >= COUNTS[k]:
        raise ValueError('unused rank')
    points = [0] * k
    upper = POSITIONS - 1
    for j in range(k, 0, -1):
        lo, hi = j - 1, upper
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if math.comb(mid, j) <= remaining:
                lo = mid
            else:
                hi = mid - 1
        points[j - 1] = lo
        remaining -= math.comb(lo, j)
        upper = lo - 1
    assert remaining == 0
    return native_field(points)


def excluded(*conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    result = solver.check()
    if result != z3.unsat:
        raise AssertionError(str(result))
    return str(result)


def formal():
    # For k-subsets in [0,n), the highest element n-1 splits ranks into
    # two consecutive intervals. The upper interval starts at C(n-1,k).
    for n in range(1, POSITIONS + 1):
        for k in range(1, min(n, LIMIT) + 1):
            assert math.comb(n, k) == math.comb(n-1, k) + math.comb(n-1, k-1)
    left, right, rank = z3.Ints('left right rank')
    without = z3.And(rank >= 0, rank < left)
    with_highest = z3.And(rank - left >= 0, rank - left < right)
    assigned = z3.Xor(without, with_highest)
    total = sum(COUNTS)
    slots = z3.Int('depth_50_slots')
    # Every leaf of a prefix-free byte code of maximum depth 50 consumes
    # at least one distinct slot after extending its prefix to depth 50.
    proofs = {
        'pascal_partition_gap_or_overlap': excluded(left >= 0, right >= 0, assigned != z3.And(rank >= 0, rank < left + right)),
        'prefix_tree_of_depth_50_covers_all_hints': excluded(slots >= total, slots <= 256 ** 50),
    }
    # For every legal rank the tag identifies its weight and its high part.
    for k, count in enumerate(COUNTS):
        first, width, base = BY_WEIGHT[k]
        last = first + (count - 1) // base
        assert 1 + width <= 51
        assert all(BY_TAG[tag] == (k, tag-first, width, base) for tag in range(first, last+1))
        excluded(rank >= 0, rank < count, z3.Or(first + rank / base > last, (rank / base)*base + rank % base != rank))
    assert max(1 + w for _, w, _ in BY_WEIGHT) == 51
    return {'legal_structural_hints': str(total), 'assigned_tags': len(BY_TAG), 'weight_bounds_checked': len(COUNTS), 'proofs': proofs}


def must_reject(function, value):
    try:
        function(value)
    except ValueError:
        return
    raise AssertionError('malformed input accepted')


def boundary_panel():
    exercised, unused = 0, 0
    for tag, (k, high, width, base) in enumerate(BY_TAG):
        last_low = min(base, COUNTS[k] - high * base) - 1
        for low in sorted({0, last_low}):
            code = bytes([tag]) + low.to_bytes(width, 'big')
            field = decode(code)
            assert len(positions(field)) == k and encode(field) == code
            must_reject(decode, code[:-1])
            must_reject(decode, code + b'\x00')
            exercised += 1
        if last_low + 1 < base:
            must_reject(decode, bytes([tag]) + (last_low+1).to_bytes(width, 'big'))
            unused += 1
    for tag in range(len(BY_TAG), 256):
        must_reject(decode, bytes([tag]))
    for k in range(LIMIT + 1):
        for points in (range(k), range(POSITIONS-k, POSITIONS)):
            field = native_field(points)
            assert decode(encode(field)) == field
    must_reject(encode, bytes(80) + bytes([1, 0, 0, 0]))
    must_reject(encode, bytes(80) + bytes([81]*4))
    must_reject(encode, bytes(80) + bytes([2]*4))
    must_reject(encode, bytes([1]) + bytes(83))
    return {'valid_tag_edges': exercised, 'unused_rank_edges': unused, 'unused_tags': 256-len(BY_TAG)}


def signed_panel():
    total, trimmed, largest = 0, 0, 0
    with oqs.Signature('ML-DSA-44') as verifier:
        for i in range(96):
            message = hashlib.sha256(b'Sitoshi hint rank payment v1' + i.to_bytes(4, 'big')).digest()
            with oqs.Signature('ML-DSA-44') as signer:
                public_key = signer.generate_keypair()
                signature = signer.sign(message)
            assert len(signature) == 2420
            field = signature[PREFIX:]
            body = signature[:PREFIX] + encode(field)
            restored = body[:PREFIX] + decode(body[PREFIX:])
            assert restored == signature and verifier.verify(message, restored, public_key)
            if i == 0:
                assert not verifier.verify(message + b'!', restored, public_key)
            assert len(body) <= 2387
            largest = max(largest, len(body))
            total += len(body)
            trimmed += PREFIX + field[-1] + 4
    return {'stock_verifications': 96, 'native_bytes': 96*2420, 'trimmed_bytes': trimmed, 'rank_bytes': total, 'saved_vs_native': 96*2420-total, 'saved_vs_trimmed': trimmed-total, 'sample_max_bytes': largest}


def replay_original():
    run = subprocess.run([sys.executable, str(GATE)], cwd=ROOT, capture_output=True, text=True, timeout=240)
    if run.returncode:
        raise RuntimeError((run.stdout + run.stderr)[-4000:])
    lines = [s for s in run.stdout.splitlines() if s.startswith('PASS: SIT-BIP-0002 R6.5-Z3')]
    assert len(lines) == 1 and 'epochs=2400 mismatches=0' in lines[0]
    assert re.search(r'"checks_passed"\s*:\s*17\b', run.stdout)
    assert re.search(r'"checks_total"\s*:\s*17\b', run.stdout)
    return lines[0]


def public_hashes():
    directory = ROOT / 'specs/releases'
    names = set()
    for line in (directory / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, raw_name = line.split(maxsplit=1)
        name = Path(raw_name.lstrip('*')).name
        assert name not in names and name.endswith('.pdf')
        assert hashlib.sha256((directory/name).read_bytes()).hexdigest() == digest.lower()
        if name == 'Sitoshi-PQ-BTC-v1.3.pdf':
            assert digest.lower() == V13
        names.add(name)
    assert names == {p.name for p in directory.glob('*.pdf')}
    assert 'Sitoshi-PQ-BTC-v1.3.pdf' in names
    return len(names)


def archive(panel):
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        return 'already archived'
    section = f'''\n\n{MARKER}
== Encoding ML-DSA-44 hint positions for relay

The four hint polynomials give 1,024 labeled positions. A structurally valid field selects at most 80. For each hint count, the encoder orders the subsets by their largest differing position. The leading byte identifies the count, the high part of the subset rank and the number of bytes to read. The decoder restores the original 84-byte field before stock signature verification.

Every hint field fits in 51 bytes. A self-delimiting byte code with maximum length 50 has at most 256 to the power of 50 distinct leaves. The sum of the binomial coefficients for choosing zero through 80 of 1,024 positions exceeds that capacity. This bound covers all structurally legal fields for an independently decodable record with no shared payment data. It makes no assumption about how often a signer produces any particular field.

With the other 2,336 signature bytes copied verbatim, the largest record body is 2,387 bytes. Turn 2426 reported a structural maximum of 2,393 bytes for its Elias–Fano layout. In the first archived rank-code run, stock liboqs verified {panel['stock_verifications']} reconstructed signatures. Their record bodies occupied {panel['rank_bytes']:,} bytes in total, compared with {panel['native_bytes']:,} native bytes and {panel['trimmed_bytes']:,} bytes with unused hint slots removed. These figures exclude transaction framing. Consensus continues to verify the full 2,420-byte signature. Decoder latency remains unmeasured for the rank codec.

The SIT-BIP-0002 R6.5-Z3 report gate also replayed 2,400 epochs with zero mismatches and passed all 17 checks. Qualifying cross-CPU measurements for the seven enabled rows remain outstanding. The Red-Team veto remains open.
'''
    candidate = original + section.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.hint-rank-', suffix='.typ', delete=False) as handle:
        source = Path(handle.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(scratch)/'draft.pdf')], cwd=ROOT, check=True, timeout=240)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('archival draft changed during compilation')
        shutil.copymode(DRAFT, source)
        os.replace(source, DRAFT)
    finally:
        source.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('verification requires Python assertions')
    proof = formal()
    edges = boundary_panel()
    panel = signed_panel()
    original = replay_original()
    releases = public_hashes()
    draft = archive(panel) if args.archive else 'read only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'capacity': proof, 'boundaries': edges, 'signed_panel': panel, 'worst_hint_bytes': 51, 'worst_record_bytes': 2387, 'original_replay': original, 'verified_public_pdfs': releases, 'public_v13_sha256': V13, 'draft': draft}, indent=2))


if __name__ == '__main__':
    main()
