"""Verify independent-payment capacity under two separate 50 kB accounting limits."""
import argparse
import ast
import hashlib
import itertools
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
E4 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
WIRE_BASE = 1861
LIMIT = 50000
COUNT = 208
MAYO = 'MAYO-2'
Q127 = 'QRUOV-1q127L3-aes'
Q31 = 'QRUOV-1q31L3-aes'
SQI = 'SQIsign-p324-3'
MARK = '// Release evidence: independent-payment-two-loss-capacity-v1'


def compact_size(value):
    if value < 253:
        return bytes([value])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * width):
            return bytes([tag]) + value.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def e4_names():
    for stmt in ast.parse(E4.read_bytes()).body:
        if isinstance(stmt, (ast.Assign, ast.AnnAssign)):
            targets = stmt.targets if isinstance(stmt, ast.Assign) else [stmt.target]
            if any(isinstance(t, ast.Name) and t.id == 'FROZEN_REF' for t in targets):
                names = sorted(ast.literal_eval(stmt.value))
                assert len(names) == 10 and Q127 in names and Q31 not in names
                return names
    raise ValueError('E4 FROZEN_REF table missing')


def profile(name):
    with oqs.Signature(name) as signer:
        return signer.details['length_public_key'], signer.details['length_signature']


def archived_controls(sizes):
    result = {}
    for name, expected in ((Q31, (48966, 3971555)), (Q127, (55373, 4069597))):
        counts = [(149, name), (107, MAYO)]
        sig = sum(n * sizes[s][1] for n, s in counts)
        wu = sum(n * (sum(sizes[s]) + 339) for n, s in counts)
        assert (sig, wu) == expected
        result[name] = {'signature_payload_B': sig, 'modeled_payment_WU': wu}
    # A per-item floor independently reproduces the T2311 empty composition set.
    smallest = min(sizes[s][1] + len(compact_size(sizes[s][1])) for s in (SQI, Q127, MAYO))
    framed_floor = len(compact_size(256)) + 256 * smallest
    assert framed_floor == 51459 and framed_floor > LIMIT
    result['T2311_framed_floor_B'] = framed_floor
    return result


def capacity_proof(names, sizes):
    counts = {s: z3.Int('profile_' + str(i)) for i, s in enumerate(names)}
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(*[n >= 0 for n in counts.values()])
    total = z3.Sum(list(counts.values()))
    # One byte is a lower bound for the vector count at every cardinality.
    # The controls below use counts for which that lower bound is exact.
    framed = 1 + z3.Sum([counts[s] * (sizes[s][1] + len(compact_size(sizes[s][1]))) for s in names])
    for a, b in itertools.combinations_with_replacement(names, 2):
        if WIRE_BASE + sum(sizes[a]) + sum(sizes[b]) > LIMIT:
            if a == b:
                solver.add(counts[a] <= 1)
            else:
                solver.add(z3.Or(counts[a] == 0, counts[b] == 0))

    checks = {}
    def check(label, constraints, expected):
        solver.push()
        try:
            solver.add(*constraints)
            outcome = solver.check()
            if outcome != expected:
                raise RuntimeError(f'{label}: expected {expected}, got {outcome}')
            checks[label] = str(outcome)
        finally:
            solver.pop()

    check('at_least_209_under_both_limits', [total >= 209, framed <= LIMIT], z3.unsat)
    check('208_independent_mayo', [total == 208, counts[MAYO] == 208, framed == 49921], z3.sat)
    check('209_strictly_below_framed_floor', [total == 209, framed < 50122], z3.unsat)
    check('209_floor_in_pair_allowance_model', [total == 209, counts[Q127] == 1, counts[MAYO] == 208, framed == 50122], z3.sat)
    return checks


def multiply(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        if a & 256:
            a ^= 0x11d
        b >>= 1
    return product


def parity_sums(records, table):
    plain = weighted = 0
    for i, record in enumerate(records):
        if record is not None:
            plain ^= int.from_bytes(record, 'little')
            weighted ^= int.from_bytes(record.translate(table[i + 1]), 'little')
    return plain, weighted


def frame_records(records, table):
    width = len(records[0])
    assert len(records) <= 255 and all(len(r) == width for r in records)
    plain, weighted = parity_sums(records, table)
    header = struct.pack('<4sHH', b'SRP1', len(records), width)
    return header + plain.to_bytes(width, 'little') + weighted.to_bytes(width, 'little')


def recover_two(frame, partial, table, inverse):
    magic, count, width = struct.unpack_from('<4sHH', frame)
    assert magic == b'SRP1' and count == len(partial) and len(frame) == 8 + 2 * width
    assert all(r is None or len(r) == width for r in partial)
    i, j = [k for k, record in enumerate(partial) if record is None]
    have_plain, have_weighted = parity_sums(partial, table)
    plain = int.from_bytes(frame[8:8 + width], 'little') ^ have_plain
    weighted = int.from_bytes(frame[8 + width:], 'little') ^ have_weighted
    ai, aj = i + 1, j + 1
    aj_plain = plain.to_bytes(width, 'little').translate(table[aj])
    rhs = weighted ^ int.from_bytes(aj_plain, 'little')
    first = rhs.to_bytes(width, 'little').translate(table[inverse[ai ^ aj]])
    second = (plain ^ int.from_bytes(first, 'little')).to_bytes(width, 'little')
    return {i: first, j: second}


def signed_witness(sizes):
    pk_len, sig_len = sizes[MAYO]
    records, signatures, digests = [], [], []
    with oqs.Signature(MAYO) as verifier:
        for i in range(COUNT):
            digest = hashlib.sha256(b'Sitoshi independent-payment fixture v1\x00' + struct.pack('<I', i)).digest()
            with oqs.Signature(MAYO) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(digest)
            assert (len(pk), len(sig)) == (pk_len, sig_len)
            assert verifier.verify(digest, sig, pk)
            records.append(pk + sig)
            signatures.append(sig)
            digests.append(digest)
        assert len({r[:pk_len] for r in records}) == COUNT
        assert not verifier.verify(digests[1], signatures[0], records[0][:pk_len])
        vector = compact_size(COUNT) + b''.join(compact_size(len(sig)) + sig for sig in signatures)
        table = [bytes(multiply(a, b) for b in range(256)) for a in range(256)]
        inverse = [0] + [row.index(1) for row in table[1:]]
        pairs = 0
        for a, b in itertools.combinations(range(1, COUNT + 1), 2):
            determinant = a ^ b
            assert determinant and table[determinant][inverse[determinant]] == 1
            pairs += 1
        frame = frame_records(records, table)
        samples = ((0, 1), (0, COUNT - 1), (63, 128), (COUNT - 2, COUNT - 1))
        for i, j in samples:
            partial = records.copy()
            partial[i] = partial[j] = None
            for k, restored in recover_two(frame, partial, table, inverse).items():
                assert restored == records[k]
                assert verifier.verify(digests[k], restored[pk_len:], restored[:pk_len])
    weight = COUNT * (pk_len + sig_len + 339)
    assert weight + 12076 <= 4000000
    assert len(vector) == 49921 and len(frame) == 6342 and WIRE_BASE + len(frame) <= LIMIT
    assert pairs == 21528
    return {'distinct_keys': COUNT, 'framed_signature_B': len(vector), 'serialized_repair_B': len(frame), 'repair_plus_reserved_base_B': WIRE_BASE + len(frame), 'modeled_payment_WU': weight, 'invertible_position_pairs': pairs, 'decoded_and_reverified_pairs': len(samples)}


def archive(witness):
    original = DRAFT.read_bytes()
    prose = f'''{MARK}
= Independent payments with two missing records

A batch of {COUNT} distinct MAYO-2 keys produced {witness['framed_signature_B']:,} bytes of framed signatures. Each key signed a separate synthetic payment digest. A second wire budget covers repair for a receiver that has the ordered positions, digest and suite for each payment. The serialized parity frame occupied {witness['serialized_repair_B']:,} bytes. Reserving the 1,861-byte base exchange measured on Turn 2303 brings the repair account to {witness['repair_plus_reserved_base_B']:,} bytes. These are separate budgets. The 208-payment exchange has yet to be measured on Bitcoin Core.

The capacity proof covers the ten named E4 candidates plus Falcon-padded-512 and ML-DSA-44. Every payment discloses its full raw public key and signature. The repair model reserves room for the two largest missing raw records plus the fixed base exchange. At 209 payments the framed signature vector needs at least 50,122 bytes under that allowance. Z3 also excluded every higher count at the 50,000-byte limit. The signed 208-payment fixture used {witness['modeled_payment_WU']:,} modeled payment WU under the archived first-disclosure template. Consensus work pricing and block inclusion require separate evidence.

The two parity rows had invertible coefficients at all {witness['invertible_position_pairs']:,} pairs of positions. The decoder reconstructed four selected missing pairs from serialized parity and surviving records. All eight recovered authorizations verified against their original digests.

Turn 2309 measured a median paired ratio of 1.1301 for key hashing plus verification relative to verification alone on its q31-AES and MAYO-2 panel. Turn 2310 found zero cap crossings for its ten E2 candidates on one host and reported that q31 needs a separate price. Turn 2312 passed 21 of 21 E5 checks using frozen E4 reference prices and live E2 first-disclosure inputs. The Red-Team veto remains open in the Turn 2313 council record.
'''
    addition = prose.encode('utf-8')
    if MARK.encode() in original:
        if addition not in original:
            raise RuntimeError('Existing archival section differs from this verified text')
        return 'already present'
    candidate = original.rstrip(b'\r\n') + b'\n\n' + addition
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        # Keep source beside the real draft so relative Typst imports resolve identically.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            staged = Path(out.name)
        try:
            staged.write_bytes(candidate)
            pdf = Path(tmp) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], cwd=ROOT, check=True)
            assert pdf.read_bytes().startswith(b'%PDF-')
            if DRAFT.read_bytes() != original:
                raise RuntimeError('Archival draft changed during verification')
            os.chmod(staged, DRAFT.stat().st_mode & 0o777)
            os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run without Python optimization so verification assertions execute')
    public_hash = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    assert public_hash == PUBLIC_HASH
    names = e4_names() + ['Falcon-padded-512', 'ML-DSA-44']
    sizes = {s: profile(s) for s in names + [SQI, Q31]}
    controls = archived_controls(sizes)
    proofs = capacity_proof(names, sizes)
    witness = signed_witness(sizes)
    draft = archive(witness) if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'archived_controls': controls, 'proofs': proofs, 'witness': witness, 'profile_sizes_pk_sig_B': sizes, 'reserved_base_B': WIRE_BASE, 'z3': z3.get_version_string(), 'public_v13_sha256': public_hash, 'draft': draft, 'scope': 'Independent fixed-length raw records, known ordered metadata, separate signature and repair budgets. Payment weight is modeled. This fixture does not measure a Core exchange or enable a profile.'}, sort_keys=True))


if __name__ == '__main__':
    main()
