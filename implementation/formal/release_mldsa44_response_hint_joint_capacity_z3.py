"""Check the structural capacity of a lossless ML-DSA-44 relay codec.

Run from the repository root. Only the explicit --archive flag updates the draft.
The cardinality argument covers the public coefficient and hint restrictions.
It does not assume every structural record is a valid signature for a given key.
"""
import argparse
import hashlib
import json
import os
import statistics
import subprocess
import sys
import tempfile
from bisect import bisect_right
from math import comb
from pathlib import Path
from time import thread_time_ns

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
PREVIOUS = ROOT / 'implementation/formal/release_mldsa44_hint_rank_capacity_z3.py'
N = 1024
OMEGA = 80
GAMMA1 = 1 << 17
BETA = 78
# The packed coefficient is gamma1 - z, where abs(z) < gamma1 - beta.
LOW = BETA + 1
HIGH = 2 * GAMMA1 - BETA - 1
BASE = HIGH - LOW + 1
MASK = (1 << 18) - 1
Z_STATES = BASE ** N
OFF = [0]
for weight in range(OMEGA + 1):
    OFF.append(OFF[-1] + comb(N, weight))
STATES = OFF[-1] * Z_STATES
WIDTH = ((STATES - 1).bit_length() + 7) // 8
UNIT = 256 ** (WIDTH - 1)
LAST_FULL_TAG = (STATES - 1) // UNIT


def require(condition, message):
    if not condition:
        raise ValueError(message)


def frame(x):
    """High ranks use the leading byte directly. Spare tags describe short ranks."""
    require(0 <= x < STATES, 'rank outside alphabet')
    if x >= UNIT:
        return x.to_bytes(WIDTH, 'big')
    width = (x.bit_length() + 7) // 8
    tag = LAST_FULL_TAG + WIDTH - width
    digits = x.to_bytes(width, 'big')
    if tag <= 255:
        return bytes([tag]) + digits
    return b'\x00' + width.to_bytes(2, 'big') + digits


def unframe(buf):
    require(0 < len(buf) <= WIDTH, 'frame length')
    tag = buf[0]
    if tag == 0:
        require(len(buf) >= 3, 'short escape')
        width = int.from_bytes(buf[1:3], 'big')
        require(len(buf) == 3 + width, 'escaped width')
        digits = buf[3:]
    elif tag <= LAST_FULL_TAG:
        require(len(buf) == WIDTH, 'full width')
        digits = buf
    else:
        width = LAST_FULL_TAG + WIDTH - tag
        require(len(buf) == 1 + width, 'short width')
        digits = buf[1:]
    x = int.from_bytes(digits, 'big')
    require(x < STATES and frame(x) == buf, 'unused or noncanonical rank')
    return x


def read_hints(field):
    require(len(field) == 84, 'hint width')
    start = 0
    positions = []
    for group, end in enumerate(field[80:]):
        require(start <= end <= OMEGA, 'hint endpoint')
        part = field[start:end]
        require(all(a < b for a, b in zip(part, part[1:])), 'hint order')
        positions.extend(256 * group + p for p in part)
        start = end
    require(not any(field[start:80]), 'nonzero hint padding')
    return OFF[len(positions)] + sum(comb(p, j) for j, p in enumerate(positions, 1))


def write_hints(ordinal):
    require(0 <= ordinal < OFF[-1], 'hint ordinal')
    weight = bisect_right(OFF, ordinal) - 1
    rank = ordinal - OFF[weight]
    positions = [0] * weight
    ceiling = N - 1
    for j in range(weight, 0, -1):
        lo, hi = j - 1, ceiling
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if comb(mid, j) <= rank:
                lo = mid
            else:
                hi = mid - 1
        positions[j - 1] = lo
        rank -= comb(lo, j)
        ceiling = lo - 1
    require(rank == 0, 'residual subset rank')
    cuts = bytes(sum(p < end for p in positions) for end in (256, 512, 768, 1024))
    return bytes(p % 256 for p in positions) + bytes(OMEGA - weight) + cuts


def encode(signature):
    require(len(signature) == 2420, 'native signature width')
    packed = int.from_bytes(signature[32:2336], 'little')
    response = 0
    for _ in range(N):
        coefficient = packed & MASK
        require(LOW <= coefficient <= HIGH, 'ML-DSA response norm')
        response = response * BASE + coefficient - LOW
        packed >>= 18
    hint = read_hints(signature[2336:])
    return signature[:32] + frame(hint * Z_STATES + response)


def decode(record):
    require(32 < len(record) <= 32 + WIDTH, 'relay record length')
    hint, response = divmod(unframe(record[32:]), Z_STATES)
    packed = 0
    for _ in range(N):
        response, digit = divmod(response, BASE)
        packed = (packed << 18) | (digit + LOW)
    require(response == 0, 'response overflow')
    return record[:32] + packed.to_bytes(2304, 'little') + write_hints(hint)


def unsat(*terms):
    solver = z3.Solver()
    solver.add(*terms)
    answer = solver.check()
    require(answer == z3.unsat, f'proof obligation returned {answer}')
    return str(answer)


def prove_bounds():
    require((BASE, WIDTH) == (261987, 2354), 'unexpected structural capacity')
    require(1 <= LAST_FULL_TAG <= 253, 'insufficient prefix space')
    # A prefix code with maximum length L has at most 256**L leaves.
    # Count the independent 32-byte challenge once for the full structural class.
    require(256 ** 2385 < (STATES << 256) <= 256 ** 2386, 'full-alphabet bound')
    z, q, digit, width = z3.Ints('z q digit width')
    tag = LAST_FULL_TAG + WIDTH - width
    return {
        'native_norm_equals_digit_interval': unsat(z3.Xor(z3.Abs(z) < GAMMA1 - BETA, z3.And(GAMMA1-z >= LOW, GAMMA1-z <= HIGH))),
        'response_radix_step_inverts': unsat(q >= 0, digit >= 0, digit < BASE, z3.Or((q*BASE+digit)/BASE != q, (q*BASE+digit)%BASE != digit)),
        'short_tag_cannot_alias_full_tag': unsat(width >= 0, width < WIDTH, tag <= LAST_FULL_TAG),
        'escaped_width_cannot_exceed_ceiling': unsat(width >= 0, width < WIDTH, tag > 255, width + 3 > WIDTH),
    }


def must_reject(function, data):
    try:
        function(data)
    except ValueError:
        return
    raise AssertionError('accepted negative control')


def boundary_checks():
    edges = {0, UNIT, STATES - 1}
    for width in range(WIDTH):
        power = 1 << (8 * width)
        edges.update((power - 1, power))
    for x in edges:
        wire = frame(x)
        require(len(wire) <= WIDTH and unframe(wire) == x, 'rank boundary')
    for k in range(81):
        for x in (OFF[k], OFF[k + 1] - 1):
            require(read_hints(write_hints(x)) == x, 'hint class endpoint')
    for x in (0, UNIT - 1, UNIT, STATES - 1):
        wire = frame(x)
        must_reject(unframe, wire[:-1])
        must_reject(unframe, wire + b'\x00')
    must_reject(unframe, b'\x00\x00\x01\x00')
    # Use the last full tag and the first unused payload within it, if present.
    if STATES % UNIT:
        must_reject(unframe, STATES.to_bytes(WIDTH, 'big'))
    sample = decode(bytes(32) + frame(STATES - 1))
    require(len(encode(sample)) == 2386 and decode(encode(sample)) == sample, 'structural maximum')
    for bad in (LOW - 1, HIGH + 1):
        packed = int.from_bytes(sample[32:2336], 'little')
        invalid = sample[:32] + ((packed & ~MASK) | bad).to_bytes(2304, 'little') + sample[2336:]
        must_reject(encode, invalid)
    return len(edges)


def signed_panel():
    sizes, encode_ns, decode_ns = [], [], []
    trimmed = 0
    for i in range(96):
        message = hashlib.sha256(b'Sitoshi joint response and hint panel' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature('ML-DSA-44') as signer:
            key = signer.generate_keypair()
            signature = bytes(signer.sign(message))
            start = thread_time_ns()
            record = encode(signature)
            middle = thread_time_ns()
            rebuilt = decode(record)
            end = thread_time_ns()
            require(rebuilt == signature and signer.verify(message, rebuilt, key), 'stock verification')
            require(not signer.verify(message + b'x', rebuilt, key), 'wrong message accepted')
        sizes.append(len(record))
        trimmed += 2336 + 4 + signature[-1]
        encode_ns.append(middle - start)
        decode_ns.append(end - middle)
    return {'independent_keys': len(sizes), 'native_bytes': 2420 * len(sizes), 'trimmed_bytes': trimmed,
            'joint_bytes': sum(sizes), 'min_record_bytes': min(sizes), 'max_record_bytes': max(sizes),
            'python_median_encode_thread_ns': statistics.median(encode_ns),
            'python_median_decode_thread_ns': statistics.median(decode_ns)}


def replay_baseline():
    run = subprocess.run([sys.executable, str(PREVIOUS)], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True, timeout=360)
    decoder = json.JSONDecoder()
    for line in run.stdout.splitlines(keepends=True):
        if not line.startswith('{'):
            continue
        # Parse at a line boundary because liboqs can also print a banner.
        start = run.stdout.find(line)
        try:
            obj, _ = decoder.raw_decode(run.stdout[start:])
        except ValueError:
            continue
        if obj.get('status') == 'PASS' and obj.get('worst_record_bytes') == 2387:
            require(obj['signed_panel']['stock_verifications'] == 96, 'previous signed panel')
            original = obj['original_replay']
            require('epochs=2400' in original and 'mismatches=0' in original and '17/17' in original, 'SIT-BIP-0002 replay')
            return original
    raise RuntimeError('T2431 receipt missing from stdout: ' + run.stdout[-600:])


def verify_archive():
    files = {p.name: p for p in RELEASES.glob('*.pdf')}
    entries = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if line.strip():
            digest, filename = line.split(maxsplit=1)
            name = Path(filename.lstrip('*')).name
            require(name not in entries, 'duplicate manifest entry')
            entries[name] = digest.lower()
    require(set(entries) == set(files), 'manifest coverage')
    for name, pdf in files.items():
        require(hashlib.sha256(pdf.read_bytes()).hexdigest() == entries[name], 'PDF checksum ' + name)
    require(entries['Sitoshi-PQ-BTC-v1.3.pdf'] == V13, 'v1.3 digest')
    return len(files)


def archive():
    marker = '// release-mldsa44-joint-response-hint-capacity'
    section = '''

// release-mldsa44-joint-response-hint-capacity
== ML-DSA-44 relay capacity with a bounded response

Turn 2431 encoded the hints separately and bounded the complete relay record at 2,387 bytes. The joint codec retains the 32-byte challenge and ranks the response together with the hints. Each of the 1,024 packed response coefficients has 261,987 permitted values. A full record fits in 2,386 bytes, including its framing. Covering every structural record with a self-delimiting code requires at least this many bytes in the worst case. The count includes combinations that may never occur for a particular signing key.

The RunPod check reconstructed all 96 fresh signatures byte for byte. Stock liboqs verified each payment and rejected each changed message. The consensus signature remains 2,420 bytes. The Python codec measures the cost of converting the full response to and from a large integer. A native decoder and end-to-end relay timing remain open.

RT-Q3D.20 passed 41 of 41 checks at Turn 2429. Its proposed 395,281 WU ceiling covers one OV-Ip first spend with a P2TR payment and one change output of at most 43 serialized bytes through Taproot depth 128. The earlier 395,453 WU ceiling covers the single-output case. The report-schema replay covers 2,400 modeled epochs. The council still needs qualifying cross-CPU measurements for seven enabled rows.

At Turn 2430 the complete SLH-DSA verifier took median thread times of 72,276.21875 ns per payment with the single-stream SHA implementation, 79,831 ns with paired SHA, and 431,165.8125 ns with stock liboqs on the tested core. Pairing lost to the single-stream implementation in all 12 paired rounds. These are single-host measurements.
'''
    initial = DRAFT.read_bytes()
    if marker.encode() in initial:
        require(section.strip().encode() in initial, 'archive section differs from verified text')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(initial + section.encode())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(directory) / 'proof.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == initial, 'draft changed during compilation')
            os.chmod(candidate, DRAFT.stat().st_mode)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = prove_bounds()
    edges = boundary_checks()
    panel = signed_panel()
    original = replay_baseline()
    count = verify_archive()
    draft = archive() if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'worst_record_bytes': WIDTH + 32,
                      'baseline_worst_record_bytes': 2387, 'coefficient_alphabet': BASE, 'rank_boundaries': edges,
                      'proofs': proofs, 'signed_panel': panel, 'original_replay': original,
                      'public_pdfs_verified': count, 'v13_sha256': V13, 'draft': draft,
                      'scope': 'Structural worst case and fresh software signatures. Sample totals and Python CPU times vary by run. No consensus or cross-CPU price change.'}, indent=2))


if __name__ == '__main__':
    main()
