"""Verify a prefix-free ML-DSA-44 relay stream and replay the SIT-BIP-0002 Z4 gate.

Run without arguments for verification. --archive also compiles and installs the
verified Typst addition. The transport has no effect on Bitcoin witness encoding.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
import json
from math import comb
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
Z4 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_z4_z2df_fee_envelope_freeze.py'
CHALLENGE = 32
RESPONSE = 2304
DIGITS = 1024
MIN_PACKED = 79
RADIX = 261987
MASK = (1 << 18) - 1
SUFFIX = 2354
CUTOFF = 256 ** 49
OFFSETS = [0]
for weight in range(81):
    OFFSETS.append(OFFSETS[-1] + comb(1024, weight))
HIGH_HINTS = OFFSETS[-1] - CUTOFF
RESPONSES = RADIX ** DIGITS
UNIT = 256 ** (SUFFIX - 1)
FULL = 256 * UNIT
HIGH_STATES = HIGH_HINTS * RESPONSES
# Reserve complete first-byte subtrees for short records. Among these tags,
# zero carries an additional length byte and each other tag gives a length.
TAGS = min(50, (FULL - HIGH_STATES) // UNIT)
FIRST_DIRECT = 51 - TAGS
BASE = TAGS * UNIT


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def width(number):
    return (number.bit_length() + 7) // 8


def hint_rank(field):
    require(len(field) == 84, 'hint field length')
    positions = []
    start = 0
    for poly, end in enumerate(field[80:]):
        require(start <= end <= 80, 'hint endpoints')
        row = field[start:end]
        require(all(a < b for a, b in zip(row, row[1:])), 'hint order')
        positions.extend(256 * poly + j for j in row)
        start = end
    require(not any(field[start:80]), 'hint padding')
    return OFFSETS[start] + sum(comb(p, k) for k, p in enumerate(positions, 1))


def hint_bytes(ordinal):
    require(0 <= ordinal < OFFSETS[-1], 'hint ordinal')
    weight = bisect_right(OFFSETS, ordinal) - 1
    remainder = ordinal - OFFSETS[weight]
    positions = [0] * weight
    ceiling = 1023
    for k in range(weight, 0, -1):
        lo, hi = k - 1, ceiling
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if comb(mid, k) <= remainder:
                lo = mid
            else:
                hi = mid - 1
        positions[k - 1] = lo
        remainder -= comb(lo, k)
        ceiling = lo - 1
    require(remainder == 0, 'unranking remainder')
    endpoints = bytes(bisect_right(positions, 256 * i + 255) for i in range(4))
    return bytes(p % 256 for p in positions).ljust(80, b'\0') + endpoints


def digits(raw):
    require(len(raw) == RESPONSE, 'response size')
    packed = int.from_bytes(raw, 'little')
    for _ in range(DIGITS):
        digit = (packed & MASK) - MIN_PACKED
        require(0 <= digit < RADIX, 'response norm')
        yield digit
        packed >>= 18


def response_rank(raw):
    value = 0
    for digit in digits(raw):
        value = value * RADIX + digit
    return value


def restore_response(value):
    require(0 <= value < RESPONSES, 'response ordinal')
    packed = 0
    for _ in range(DIGITS):
        value, digit = divmod(value, RADIX)
        packed = (packed << 18) | (digit + MIN_PACKED)
    return packed.to_bytes(RESPONSE, 'little')


def validate_response(raw):
    for _ in digits(raw):
        pass


def encode(signature):
    require(len(signature) == 2420, 'ML-DSA-44 signature size')
    challenge, raw = signature[:CHALLENGE], signature[CHALLENGE:-84]
    hint = hint_rank(signature[-84:])
    if hint >= CUTOFF:
        value = BASE + response_rank(raw) * HIGH_HINTS + hint - CUTOFF
        return challenge + value.to_bytes(SUFFIX, 'big')
    validate_response(raw)
    n = width(hint)
    header = bytes([0, n]) if n < FIRST_DIRECT else bytes([1 + n - FIRST_DIRECT])
    return challenge + header + raw + hint.to_bytes(n, 'big')


def decode(stream, pos):
    require(0 <= pos <= len(stream), 'stream position')
    def take(size):
        nonlocal pos
        end = pos + size
        require(end <= len(stream), 'truncated record')
        value = stream[pos:end]
        pos = end
        return value
    challenge = take(CHALLENGE)
    tag = take(1)[0]
    if tag >= TAGS:
        suffix = bytes([tag]) + take(SUFFIX - 1)
        joint = int.from_bytes(suffix, 'big') - BASE
        require(0 <= joint < HIGH_STATES, 'unassigned joint code')
        response, rank = divmod(joint, HIGH_HINTS)
        raw = restore_response(response)
        hint = rank + CUTOFF
    else:
        if tag == 0:
            n = take(1)[0]
            require(n < FIRST_DIRECT, 'noncanonical nested length')
        else:
            n = FIRST_DIRECT + tag - 1
        raw = take(RESPONSE)
        validate_response(raw)
        hint = int.from_bytes(take(n), 'big')
        require(width(hint) == n, 'nonminimal hint')
    return challenge + raw + hint_bytes(hint), pos


def proofs():
    # The largest constant is about 19,000 bits. Permit its trusted decimal
    # rendering for z3py without changing limits on received input.
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(10000)
    require(2 <= TAGS <= 50 and HIGH_HINTS > 0, 'prefix allocation')
    answers = {}
    def exclude(name, *conditions):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*conditions)
        result = solver.check()
        require(result == z3.unsat, f'{name} returned {result}')
        answers[name] = str(result)
    r, h, n, t, r2, h2 = z3.Ints('r h n t r2 h2')
    joint = BASE + r * HIGH_HINTS + h
    exclude('high_record_outside_assigned_space', r >= 0, r < RESPONSES,
            h >= 0, h < HIGH_HINTS, z3.Or(joint < BASE, joint >= FULL))
    exclude('joint_pair_collision', h >= 0, h < HIGH_HINTS, h2 >= 0, h2 < HIGH_HINTS,
            r * HIGH_HINTS + h == r2 * HIGH_HINTS + h2, z3.Or(r != r2, h != h2))
    exclude('direct_tag_overlaps_other_branch', n >= FIRST_DIRECT, n <= 49,
            t == 1 + n - FIRST_DIRECT, z3.Or(t <= 0, t >= TAGS))
    exclude('short_record_exceeds_ceiling', n >= 0, n <= 49,
            CHALLENGE + RESPONSE + n + z3.If(n < FIRST_DIRECT, 2, 1) > 2386)
    # With a fixed challenge, every depth-(SUFFIX-1) byte prefix tree has
    # at most UNIT leaves, including trees with leaves at shorter depths.
    exclude('structural_alphabet_fits_one_byte_less_with_fixed_challenge',
            z3.IntVal(OFFSETS[-1]) * RESPONSES <= UNIT)
    return answers


def rejected(data):
    try:
        decode(data, 0)
    except ValueError:
        return
    raise AssertionError('invalid record accepted')


def structural_panel():
    edges = {0, CUTOFF - 1, CUTOFF, OFFSETS[-1] - 1}
    for start, end in zip(OFFSETS, OFFSETS[1:]):
        edges.update((start, end - 1))
    for n in range(51):
        edges.update(v for v in (256 ** n - 1, 256 ** n) if v < OFFSETS[-1])
    digest = sha256()
    branches = set()
    # Construct the two extreme native response words independently of the
    # relay radix conversion. Include a nonconstant response to test ordering.
    def native(fn):
        packed = sum((MIN_PACKED + fn(i)) << (18 * i) for i in range(DIGITS))
        return packed.to_bytes(RESPONSE, 'little')
    controls = [native(lambda i: 0), native(lambda i: RADIX - 1), native(lambda i: (7919 * i) % RADIX)]
    maximum = 0
    for index, hint in enumerate(sorted(edges)):
        field = hint_bytes(hint)
        require(hint_rank(field) == hint, 'hint boundary mismatch')
        raw = controls[index % 3]
        sig = bytes(CHALLENGE) + raw + field
        record = encode(sig)
        got, end = decode(record, 0)
        require(got == sig and end == len(record), 'boundary round trip')
        tag = record[CHALLENGE]
        branches.add('joint' if tag >= TAGS else 'nested' if tag == 0 else 'direct')
        digest.update(len(record).to_bytes(2, 'big') + record)
        maximum = max(maximum, end)
    require(maximum == 2386 and len(branches) == 3, 'coverage of branches or maximum')
    last = bytes(CHALLENGE) + controls[1] + hint_bytes(OFFSETS[-1] - 1)
    require(int.from_bytes(encode(last)[CHALLENGE:], 'big') == BASE + HIGH_STATES - 1, 'last joint code')
    rejected(encode(last)[:-1])
    rejected(bytes(CHALLENGE) + bytes([0, FIRST_DIRECT]))
    rejected(bytes(CHALLENGE) + bytes([0, 1]) + controls[0] + b'\0')
    if BASE + HIGH_STATES < FULL:
        rejected(bytes(CHALLENGE) + (BASE + HIGH_STATES).to_bytes(SUFFIX, 'big'))
    return {'distinct_boundary_ranks': len(edges), 'branches': sorted(branches),
            'max_record_bytes': maximum, 'corpus_sha256': digest.hexdigest()}


def signed_panel():
    inputs, records = [], []
    paths = Counter()
    for i in range(96):
        message = sha256(b'Sitoshi ML-DSA stream v1' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature('ML-DSA-44') as signer:
            key = signer.generate_keypair()
            sig = signer.sign(message)
        record = encode(sig)
        require(len(record) <= 2386, 'signed record ceiling')
        tag = record[CHALLENGE]
        paths['joint' if tag >= TAGS else 'nested' if tag == 0 else 'direct'] += 1
        inputs.append((key, message, sig))
        records.append(record)
    stream = b''.join(records)
    pos = 0
    with oqs.Signature('ML-DSA-44') as verifier:
        for key, message, native in inputs:
            recovered, pos = decode(stream, pos)
            require(recovered == native and verifier.verify(message, recovered, key), 'signed stream replay')
        require(pos == len(stream), 'stream did not end on record boundary')
    return {'stock_verified': len(inputs), 'stream_bytes': pos, 'paths': dict(paths),
            'native_compactsize_framed_bytes': sum(3 + len(s) for _, _, s in inputs),
            'min_record_bytes': min(map(len, records)), 'max_record_bytes': max(map(len, records)),
            'stream_sha256': sha256(stream).hexdigest()}


def replay_original():
    run = subprocess.run([sys.executable, str(Z4)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, check=True, timeout=180)
    line = next((s for s in reversed(run.stdout.splitlines()) if s.startswith('PASS:')), '')
    for item in ('Z4_Z2DF_FEE_ENVELOPE_R65_FROZEN', 'cap=395009', 'mismatches=0',
                 'freeze_sha16=535d800c00b75bd4', '35/35 checks'):
        require(item in line, 'Z4 replay missing ' + item)
    return line


def verify_public_archive():
    hashes = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        expected, name = line.split(maxsplit=1)
        name = Path(name.strip().lstrip('*')).name
        require(name not in hashes, 'duplicate manifest entry')
        digest = sha256((RELEASES / name).read_bytes()).hexdigest()
        require(digest == expected.lower(), 'PDF checksum ' + name)
        hashes[name] = digest
    require(set(hashes) == {p.name for p in RELEASES.glob('*.pdf')}, 'PDF manifest coverage')
    require(hashes.get('Sitoshi-PQ-BTC-v1.3.pdf') == V13, 'public v1.3 digest')
    return len(hashes)


def archive(panel, boundary):
    marker = '// release-mldsa44-self-delimiting-stream-v1'
    original = DRAFT.read_bytes()
    if marker.encode() in original:
        return 'already archived'
    section = f'''\n\n{marker}
== Reading consecutive ML-DSA-44 signatures from a relay stream

Turn 2439 verified a maximum of 2,386 bytes for a relay body whose length the receiver already knows. A Bitcoin CompactSize prefix for a body of that size adds three bytes. The experimental stream below includes the information needed to locate the next signature within the same 2,386-byte maximum. Bitcoin consensus continues to use the native 2,420-byte signature.

After the 32-byte challenge, the first byte selects the decoding rule. There are {TAGS} short-form tags. These preserve the native response and encode the hint positions by rank. The other tags select a fixed-width suffix containing the joint response and hint rank. Exact counting covers all 81 hint counts and all 1,024 response coefficients inside the verification norm. With the challenge transmitted verbatim, a prefix code one byte shorter lacks sufficient leaves for this structural alphabet. The count concerns structural combinations. It does not estimate how often a signer produces a particular combination.

A deterministic replay reached {boundary['max_record_bytes']:,} bytes and exercised all three decoding branches. On 96 fresh independent keys the receiver consumed {panel['stream_bytes']:,} bytes, recovered every native signature byte for byte and verified each message with liboqs. This measures transport size. Decoder CPU and peer interoperability require separate measurements.

SIT-BIP-0002 R6.5-Z4 reproduced the Architect's 35 checks and matched the Red-Team rule across 2,400 modeled epochs. The 395,009 WU ceiling covers the enumerated payment, change and fee-input shapes. The seven enabled rows still require qualifying cross-CPU reports. Public v1.3 remains the release of record for this receipt.
'''
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.stream-', suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(original + section.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'check.pdf')],
                           cwd=ROOT, check=True, timeout=180)
            require(DRAFT.read_bytes() == original, 'draft changed during archival compile')
            os.chmod(candidate, DRAFT.stat().st_mode & 0o777)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    lemmas = proofs()
    boundary = structural_panel()
    panel = signed_panel()
    replay = replay_original()
    public = verify_public_archive()
    draft = archive(panel, boundary) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'lemmas': lemmas,
                      'short_form_tags': TAGS, 'first_direct_length': FIRST_DIRECT,
                      'structural': boundary, 'signed': panel, 'original_replay': replay,
                      'public_pdfs_verified': public, 'public_v13_sha256': V13, 'draft': draft,
                      'scope': 'Experimental relay stream. Outer message headers excluded. Fresh signed totals vary. No CPU pricing or cross-CPU qualification.'}, indent=2))


if __name__ == '__main__':
    main()
