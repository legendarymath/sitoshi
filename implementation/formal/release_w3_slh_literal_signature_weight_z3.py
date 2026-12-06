"""Reconcile Turn 1872 trial 7 with literal SLH signature witness fields."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import struct
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
# Published native timings, in ML-DSA, Falcon, SLH-DSA order. No clock is sampled here.
REFERENCES = {'before': (16667091, 87095754, 214175734),
              'after': (16605448, 89183546, 213198770)}
BATCH_NS = 6942123
COUNT = 16
FLOOR_PER_CHECK = 6721
BLOCK_WU = 4000000
ALGORITHM = 'SLH_DSA_PURE_SHA2_128S'
HEADING = '== W3 accounting for sixteen literal SLH-DSA signatures'


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def replay_sources():
    evidence = {}
    for name, (source_hash, output_hash) in REPLAYS.items():
        source = Path(__file__).with_name(name)
        require(sha256(source.read_bytes()) == source_hash, f'Source drift in {name}')
        run = subprocess.run([sys.executable, str(source)], cwd=ROOT, check=True,
                             stdout=subprocess.PIPE, timeout=45)
        actual = sha256(run.stdout)
        require(actual == output_hash, f'Output drift in {name}: {actual}')
        evidence[name] = {'source_sha256': source_hash, 'stdout_sha256': actual}
    return evidence


def stock_fields():
    # Each record is one witness element, excluding the stack count and transaction.
    # At this parameter set CompactSize uses FD followed by a little-endian uint16.
    signatures = set()
    payload_bytes = 0
    field_bytes = 0
    with oqs.Signature(ALGORITHM) as signer, oqs.Signature(ALGORITHM) as verifier:
        public_key = signer.generate_keypair()
        for index in range(COUNT):
            message = hashlib.sha256(b'Sitoshi/W3/literal-SLH/v1' + bytes([index])).digest()
            sig = bytes(signer.sign(message))
            require(len(sig) == 7856, 'Stock signature length changed')
            field = b'\xfd' + struct.pack('<H', len(sig)) + sig
            require(field[:3] == bytes.fromhex('fdb01e'), 'Unexpected CompactSize prefix')
            length = int.from_bytes(field[1:3], 'little')
            decoded = field[3:3 + length]
            require(3 + length == len(field) and decoded == sig, 'Field framing mismatch')
            require(verifier.verify(message, decoded, public_key), 'Stock signature failed')
            signatures.add(decoded)
            payload_bytes += length
            field_bytes += len(field)
    require(len(signatures) == COUNT, 'Fixture repeated a signature')
    return payload_bytes, field_bytes


def z3_check(label, condition, expected):
    solver = z3.Solver()
    solver.add(condition)
    result = solver.check()
    require(result == expected, f'{label}: got {result}, expected {expected}')
    return str(result)


def thresholds(payload, framed):
    floor = COUNT * FLOOR_PER_CHECK
    allocations = {'floor': floor, 'signature_bytes': payload, 'framed_fields': framed}
    numerator = 5 * BLOCK_WU * BATCH_NS
    require((numerator + 6 * floor - 1) // (6 * floor) == 215187566,
            'Published minimum reference time did not reproduce')
    weight = z3.Int('attributed_pq_weight')
    rows = {}
    for label, panel in REFERENCES.items():
        reference = max(panel)
        scale = 6 * reference
        minimum = (numerator + scale - 1) // scale
        proof = z3_check(label, z3.And(weight >= 0,
                         (scale * weight >= numerator) != (weight >= minimum)), z3.unsat)
        require(scale * (minimum - 1) < numerator <= scale * minimum, 'Boundary mismatch')
        passes = {name: scale * value >= numerator for name, value in allocations.items()}
        require(passes == {'floor': False, 'signature_bytes': True, 'framed_fields': True},
                f'Unexpected trial classification under {label}')
        rows[label] = {'reference_ns': reference, 'minimum_pq_wu': minimum,
                       'wu_above_floor_needed': minimum - floor,
                       'passes_by_allocation': passes, 'threshold_disagreement': proof}
    # Total paid weight and the PQ share are distinct variables. A model which only
    # constrains the former still admits the original floor-only allocation.
    paid = z3.Int('total_paid_weight')
    distinction = z3_check('attribution', z3.And(paid >= framed, paid <= BLOCK_WU,
                           weight == floor, weight <= paid,
                           6 * max(REFERENCES['after']) * weight < numerator), z3.sat)
    return {'allocations_wu': allocations, 'reference_panels': rows,
            'floor_only_share_with_fully_paid_fields': distinction}


def archive_text(result):
    rows = result['reference_panels']
    sizes = result['allocations_wu']
    before = rows['before']['minimum_pq_wu']
    after = rows['after']['minimum_pq_wu']
    return f'''{HEADING}

Turn 1872, trial 7, recorded 6,942,123 ns for sixteen warm SLH-DSA checks on one server core. The largest of the three reference blocks took 214,175,734 ns before the batch and 213,198,770 ns afterward. Applying the W3 PQ-share inequality gives minimum integer allocations of {before:,} WU and {after:,} WU respectively. Z3 verified both rounding boundaries. The published floor-only allocation of {sizes['floor']:,} WU misses both.

An independent wire replay signed sixteen distinct messages with stock SLH-DSA-SHA2-128s and verified each decoded signature. Sixteen literal witness elements contain {sizes['signature_bytes']:,} signature bytes, or {sizes['framed_fields']:,} bytes including their three-byte CompactSize prefixes. At one WU per witness byte, assigning the signature bytes once to these checks clears both recorded thresholds, even before counting the prefixes. This comparison uses the published trial timing. The wire replay measures sizes only.

W3-b budgets the share attributed to PQ items. Total serialized weight alone leaves that share unspecified. Applying this result to a payment requires a rule that attributes each distinct literal field once. Repeated checks of a shared field require separate accounting. The replay excludes other transaction work, and supplies no host qualification or release vote.
'''


def update_draft(section):
    addition = section.encode('utf-8')
    old = DRAFT.read_bytes()
    marker = HEADING.encode('utf-8')
    if marker in old:
        require(old.count(marker) == 1 and addition in old, 'Existing archival section differs')
        candidate = old
    else:
        candidate = old.rstrip(b'\r\n') + b'\n\n' + addition
    # Keep relative Typst includes rooted at the same directory as the real draft.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        temporary = Path(out.name)
    try:
        temporary.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as work:
            pdf = Path(work) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temporary), str(pdf)],
                           cwd=ROOT, check=True, timeout=90)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Missing draft PDF')
        require(sha256(PUBLIC.read_bytes()) == PUBLIC_HASH, 'Public PDF checksum changed')
        require(DRAFT.read_bytes() == old, 'Concurrent draft edit; retry with current draft')
        if old == candidate:
            return 'already present and compiled'
        temporary.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(temporary, DRAFT)
        return 'added after successful draft compilation'
    finally:
        temporary.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(sha256(PUBLIC.read_bytes()) == PUBLIC_HASH, 'Public v0.9 checksum mismatch')
    replays = replay_sources()
    payload, framed = stock_fields()
    result = thresholds(payload, framed)
    draft = update_draft(archive_text(result)) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'stock_verified': COUNT,
                      'timing_source': 'Turn 1872, trial 7', 'batch_ns': BATCH_NS,
                      'result': result, 'replays': replays, 'draft': draft,
                      'public_v09_sha256': PUBLIC_HASH, 'z3_version': z3.get_version_string()},
                     sort_keys=True))


if __name__ == '__main__':
    main()
