import argparse
import hashlib
import json
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
from bisect import bisect_right
from collections import Counter
from math import comb
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PREFIX = 2336
POSITIONS = 1024
MAX_HINTS = 80
START = [0]
for weight in range(MAX_HINTS + 1):
    START.append(START[-1] + comb(POSITIONS, weight))
LIMIT = START[-1]
FIXED = ((LIMIT - 1).bit_length() + 7) // 8
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
MARKER = '// release-mldsa44-framed-hint-length-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def stock_positions(tail):
    if len(tail) != 84:
        raise ValueError('stock hint field length')
    positions = []
    start = 0
    for poly, end in enumerate(tail[80:]):
        if not start <= end <= MAX_HINTS:
            raise ValueError('polynomial endpoint')
        indices = tail[start:end]
        if any(a >= b for a, b in zip(indices, indices[1:])):
            raise ValueError('coefficient order')
        positions.extend(256 * poly + i for i in indices)
        start = end
    if any(tail[start:80]):
        raise ValueError('nonzero stock padding')
    return positions


def stock_tail(positions):
    indices = bytearray()
    ends = bytearray()
    for poly in range(4):
        indices.extend(p % 256 for p in positions if p // 256 == poly)
        ends.append(len(indices))
    return bytes(indices).ljust(80, b'\x00') + bytes(ends)


def rank_set(positions):
    return START[len(positions)] + sum(comb(p, j) for j, p in enumerate(positions, 1))


def unrank(value):
    if not 0 <= value < LIMIT:
        raise ValueError('rank outside the legal alphabet')
    weight = bisect_right(START, value) - 1
    remainder = value - START[weight]
    result = [0] * weight
    ceiling = POSITIONS - 1
    for j in range(weight, 0, -1):
        lo, hi = j - 1, ceiling
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if comb(mid, j) <= remainder:
                lo = mid
            else:
                hi = mid - 1
        result[j - 1] = lo
        remainder -= comb(lo, j)
        ceiling = lo - 1
    require(remainder == 0, 'unranking left a remainder')
    return result


def encode_rank(value):
    if not 0 <= value < LIMIT:
        raise ValueError('rank outside the legal alphabet')
    return value.to_bytes((value.bit_length() + 7) // 8, 'little')


def decode_tail(wire):
    if len(wire) > FIXED or (wire and wire[-1] == 0):
        raise ValueError('nonminimal or oversized rank')
    return stock_tail(unrank(int.from_bytes(wire, 'little')))


def must_reject(wire):
    try:
        decode_tail(wire)
    except ValueError:
        return
    raise RuntimeError('decoder accepted an invalid tail')


def check_boundaries():
    require(FIXED == 51 and (LIMIT - 1).bit_length() == 401, 'fixed-width baseline changed')
    cases = {0, LIMIT - 1, 1, 255, 256}
    for low, high in zip(START, START[1:]):
        cases.update((low, high - 1, (low + high - 1) // 2))
    for length in range(FIXED):
        threshold = 256 ** length
        cases.update(v for v in (threshold - 1, threshold, threshold + 1) if v < LIMIT)
    for value in sorted(cases):
        wire = encode_rank(value)
        positions = stock_positions(decode_tail(wire))
        require(rank_set(positions) == value, 'rank boundary round trip')
        must_reject(wire + bytes(1))
    for weight in range(MAX_HINTS + 1):
        first = list(range(weight))
        last = list(range(POSITIONS - weight, POSITIONS))
        require(unrank(START[weight]) == first, 'first subset of weight')
        require(unrank(START[weight + 1] - 1) == last, 'last subset of weight')
    must_reject(LIMIT.to_bytes(FIXED, 'little'))
    must_reject(bytes([255]) * FIXED)
    must_reject(bytes([1]) * (FIXED + 1))
    return len(cases)


def prove(name, clauses):
    solver = z3.Solver()
    solver.add(*clauses)
    outcome = solver.check()
    require(outcome == z3.unsat, name + ' returned ' + str(outcome))
    return str(outcome)


def formal_checks():
    a, b, x, y, rank = z3.Ints('a b x y rank')
    proofs = {}
    proofs['different_base256_digits_same_value'] = prove('byte decomposition', [a >= 0, a < 256, b >= 0, b < 256, x >= 0, y >= 0, a + 256*x == b + 256*y, z3.Or(a != b, x != y)])
    classes = [rank == 0] + [z3.And(rank >= 256 ** (k - 1), rank < 256 ** k) for k in range(1, FIXED + 1)]
    proofs['legal_rank_without_unique_length'] = prove('unique canonical length', [rank >= 0, rank < LIMIT, z3.Sum([z3.If(c, 1, 0) for c in classes]) != 1])
    k = z3.Int('tail_length')
    proofs['compactsize_header_width_changes'] = prove('framing', [k >= 0, k <= FIXED, z3.Or(PREFIX + k < 253, PREFIX + k > 65535)])
    return proofs


def run_panel():
    hist = Counter()
    corpus = hashlib.sha256()
    for key_number in range(8):
        with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
            pk = signer.generate_keypair()
            corpus.update(pk)
            for payment in range(8):
                message = b'Sitoshi ML-DSA relay length fixture v1' + bytes([key_number, payment])
                signature = signer.sign(message)
                require(len(signature) == 2420, 'unexpected stock signature length')
                value = rank_set(stock_positions(signature[PREFIX:]))
                wire = signature[:PREFIX] + encode_rank(value)
                restored = wire[:PREFIX] + decode_tail(wire[PREFIX:])
                require(signature == restored, 'stock byte mismatch')
                require(verifier.verify(message, restored, pk), 'restored signature failed verification')
                require(not verifier.verify(message + b'x', restored, pk), 'message binding control failed')
                hist[len(wire) - PREFIX] += 1
                corpus.update(message)
                corpus.update(signature)
    lengths = sorted(hist.elements())
    savings = [FIXED - k for k in lengths]
    require(len(lengths) == 64 and min(savings) >= 0, 'paired size bound')
    return {'verified_signatures': len(lengths), 'tail_length_histogram': dict(sorted(hist.items())), 'strict_savings_count': sum(x > 0 for x in savings), 'total_extra_bytes_saved': sum(savings), 'extra_saving_range': [min(savings), max(savings)], 'median_extra_saving': statistics.median(savings), 'relay_signature_range': [PREFIX + min(lengths), PREFIX + max(lengths)], 'public_fixture_digest': corpus.hexdigest()}


def replay():
    results = {}
    for name in ('release_mldsa44_hint_reference_crossover_z3.py', 'release_sr1h_scalar_range_prefix_deficits_z3.py'):
        path = HERE / name
        proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        require(proc.returncode == 0, name + ' failed: ' + proc.stdout[-1800:].decode(errors='replace'))
        results[name] = {'exit_code': proc.returncode, 'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'stdout_sha256': hashlib.sha256(proc.stdout).hexdigest()}
    return results


def verify_public():
    releases = ROOT / 'specs/releases'
    pdf = releases / 'Sitoshi-PQ-BTC-v0.9.pdf'
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'public v0.9 digest mismatch')
    rows = (releases / 'SHA256SUMS.txt').read_text().splitlines()
    require(any(len(parts) == 2 and parts[0].lower() == digest and Path(parts[1].lstrip('*')).name == pdf.name for parts in (row.split() for row in rows)), 'v0.9 manifest entry mismatch')
    return digest


def update_archive(panel):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    if MARKER.encode() in before:
        return 'previous verified panel already recorded'
    low, high = panel['relay_signature_range']
    paragraph = f'''\n\n{MARKER}
== ML-DSA-44 relay hint lengths

Turn 1778 restored and verified 64 stock signatures. Its fixed 51-byte hint field reduced the relay signature from 2,420 to 2,387 bytes. A second RunPod panel signed eight messages under each of eight fresh keys. A length-delimited little-endian rank produced relay signatures of {low} to {high} bytes. Across the 64 paired comparisons it saved {panel['total_extra_bytes_saved']} additional bytes in total. The median additional saving was {panel['median_extra_saving']} bytes. All 64 decoded signatures matched the original bytes and passed independent liboqs verification.

The codec orders hint sets by weight, then by combinatorial rank within each weight. Rank zero has an empty tail. Every positive rank ends in a nonzero most significant byte. The signature item already supplies its length, and its CompactSize prefix occupies three bytes throughout the measured and legal size ranges. These savings assume a negotiated relay format with that item boundary. Consensus verification still consumes the stock 2,420-byte signature. Device memory and relay deployment remain open.
'''
    with tempfile.TemporaryDirectory(dir=draft.parent) as scratch:
        directory = Path(scratch)
        with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='release_hint_', suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(before + paragraph.encode('utf-8'))
            output = directory / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(output)], cwd=ROOT, check=True, timeout=180)
            require(output.stat().st_size > 0 and output.read_bytes().startswith(b'%PDF-'), 'private compile missing PDF')
            verify_public()
            require(draft.read_bytes() == before, 'archival draft changed during compilation')
            shutil.copymode(draft, candidate)
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'verified panel appended after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = verify_public()
    boundaries = check_boundaries()
    proofs = formal_checks()
    panel = run_panel()
    replays = replay()
    archive = update_archive(panel) if args.archive else 'check only'
    print(json.dumps({'status': 'PASS', 'stock_signature_bytes': 2420, 'fixed_relay_signature_bytes': PREFIX + FIXED, 'legal_hint_sets': LIMIT, 'boundary_ranks_checked': boundaries, 'z3_version': z3.get_version_string(), 'z3': proofs, 'paired_panel': panel, 'repository_replays': replays, 'archive': archive, 'public_v09_sha256': public, 'vote': 'WORKING', 'scope': 'One framed signature per item. Length statistics come from freshly randomized stock signatures and may vary on replay. The formal width and framing checks are deterministic. No CPU, network negotiation or whole-device RAM measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
