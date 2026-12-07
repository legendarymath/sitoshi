"""Check one-byte repair for descriptor-assisted SLH-DSA-SHA2-128s backups.

The record is made while the original 16-byte SK.seed is intact. The wallet
also needs an independently authenticated copy of its enrolled public key.
The two parity bytes are secret-bearing backup material, not authentication.
This research codec uses ordinary Python arithmetic on secret data.
"""
import argparse
import hashlib
import itertools
import json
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
R72 = ROOT / 'specs/drafts/sit_bip_0002_r7_2_self_delimiting_ef_record.py'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
DATA = 16
WIDTH = DATA + 2
MARKER = '// release-editor: slh128s-single-byte-backup-repair-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def multiply(coefficient, value):
    # Public coefficient and GF(256) modulus x^8+x^4+x^3+x+1.
    product = 0
    while coefficient:
        if coefficient & 1:
            product ^= value
        value = ((value << 1) & 255) ^ (0x1b if value & 128 else 0)
        coefficient >>= 1
    return product


def parity(data):
    first = second = 0
    for coordinate, value in enumerate(data, 1):
        first ^= value
        second ^= multiply(coordinate, value)
    return bytes((first, second))


def encode(seed):
    if len(seed) != DATA:
        raise ValueError('Expected a 16-byte SK.seed')
    return seed + parity(seed)


def repair(record):
    if len(record) != WIDTH:
        raise ValueError('Expected an 18-byte record')
    p, q = parity(record[:DATA])
    delta, weighted = p ^ record[DATA], q ^ record[DATA + 1]
    if delta == 0 and weighted == 0:
        return bytes(record)
    if delta == 0:
        index, error = DATA + 1, weighted
    elif weighted == 0:
        index, error = DATA, delta
    else:
        index = next((i for i in range(DATA) if multiply(i + 1, delta) == weighted), None)
        if index is None:
            raise ValueError('Syndrome has no single-byte repair')
        error = delta
    fixed = bytearray(record)
    fixed[index] ^= error
    require(encode(bytes(fixed[:DATA])) == fixed, 'Repair failed parity recheck')
    return bytes(fixed)


def bv_multiply(coefficient, value):
    product = z3.BitVecVal(0, 8)
    while coefficient:
        if coefficient & 1:
            product = product ^ value
        carry = z3.Extract(7, 7, value) == 1
        value = (value << 1) ^ z3.If(carry, z3.BitVecVal(27, 8), z3.BitVecVal(0, 8))
        coefficient >>= 1
    return product


def column(position, magnitude):
    zero = z3.BitVecVal(0, 8)
    if position == DATA + 1:
        return zero, magnitude
    if position == DATA:
        return magnitude, zero
    return magnitude, bv_multiply(position + 1, magnitude)


def exclude(label, conditions):
    solver = z3.Solver()
    solver.set(timeout=60000)
    solver.add(*conditions)
    result = solver.check()
    require(result == z3.unsat, f'{label}: {result}')


def formal_checks():
    x, y = z3.BitVecs('x y', 8)
    exclude('linearity of every data column', [z3.Or(*[
        bv_multiply(k, x ^ y) != (bv_multiply(k, x) ^ bv_multiply(k, y))
        for k in range(1, DATA + 1)])])
    left = [column(i, x) for i in range(WIDTH)]
    right = [column(i, y) for i in range(WIDTH)]
    collisions = []
    for i, (a, b) in enumerate(left):
        for j in range(i, WIDTH):
            c, d = right[j]
            collisions.append(z3.And(a == c, b == d, z3.Or(i != j, x != y)))
    exclude('two distinct one-byte substitutions share a syndrome',
            [x != 0, y != 0, z3.Or(*collisions)])
    exclude('a one-byte substitution has zero syndrome',
            [x != 0, z3.Or(*[z3.And(a == 0, b == 0) for a, b in left])])
    # A uniquely correctable 17-byte code needs disjoint radius-one balls.
    # Padding any shorter fixed-width code to 17 bytes preserves distance.
    messages = 256 ** DATA
    ball = 1 + 17 * 255
    require(messages * ball > 256 ** 17, '17-byte sphere-packing bound failed')
    return {'z3_counterexample_queries_unsat': 3, 'radius_one_ball_at_17_bytes': ball,
            'minimum_fixed_width_bytes': WIDTH,
            'lower_bound_scope': 'Arbitrary 16-byte payload, byte errors, decoder uses record alone.'}


def check_every_error(record):
    require(repair(record) == record, 'Intact record changed')
    checked = 0
    for pos in range(WIDTH):
        for error in range(1, 256):
            damaged = bytearray(record)
            damaged[pos] ^= error
            require(repair(damaged) == record, f'Failed at position {pos}, delta {error}')
            checked += 1
    return checked


def suite_name():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for name in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SLH_DSA_SHA2_128S'):
        if name in enabled:
            return name
    raise RuntimeError('Required stock pure SHA2-128s suite unavailable')


def stock_receipt():
    suite = suite_name()
    results = []
    for trial in range(2):
        with oqs.Signature(suite) as enrolled:
            pk = bytes(enrolled.generate_keypair())
            sk = bytes(enrolled.export_secret_key())
        require(len(pk) == 32 and len(sk) == 64 and sk[32:] == pk, 'Unexpected key layout')
        record = encode(sk[:DATA])
        checked = check_every_error(record)
        damaged = bytearray(record)
        damaged[trial * 11] ^= 0xa7
        recovered = repair(damaged)[:DATA]
        del sk
        # A wallet receives pk from authenticated enrollment. Before using a
        # candidate seed for a payment, check it on a local, fresh challenge.
        challenge = b'Sitoshi/SLH/restore-check/v1\x00' + os.urandom(32)
        payment_digest = os.urandom(32)
        changed = bytes([payment_digest[0] ^ 1]) + payment_digest[1:]
        with oqs.Signature(suite) as verifier:
            with oqs.Signature(suite, secret_key=recovered + os.urandom(16) + pk) as restored:
                require(verifier.verify(challenge, restored.sign(challenge), pk), 'Enrollment check failed')
                sig = restored.sign(payment_digest)
                require(len(sig) == 7856 and verifier.verify(payment_digest, sig, pk), 'Digest check failed')
                require(not verifier.verify(changed, sig, pk), 'Changed digest accepted')
            # Outside the one-error channel, intact parity can authenticate an
            # entirely different seed just as poorly as an ordinary checksum.
            other_seed = bytes([recovered[0] ^ 1]) + recovered[1:]
            other = repair(encode(other_seed))[:DATA]
            with oqs.Signature(suite, secret_key=other + os.urandom(16) + pk) as wrong:
                require(not verifier.verify(challenge, wrong.sign(challenge), pk), 'Wrong seed passed enrollment')
        results.append({'substitutions_repaired': checked, 'enrollment_check': True,
                        'fresh_digest_verified': True, 'changed_digest_rejected': True,
                        'different_valid_codeword_rejected_by_enrolled_key': True})
    return {'suite': suite, 'enrollments': results}


def original_replay():
    result = subprocess.run([sys.executable, str(R72)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    lines = [line for line in result.stdout.splitlines() if 'PASS: SIT-BIP-0002 R7.2' in line]
    require(result.returncode == 0 and any(all(token in line for token in
            ('worst=2393 B', 'saved=288 B/96 records', '20/20 checks')) for line in lines),
            'R7.2 replay failed: ' + result.stdout[-1600:])
    return lines[-1]


def verify_manifest():
    entries = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, name = line.split(None, 1)
        leaf = Path(name.lstrip('*').strip()).name
        require(leaf not in entries, 'Duplicate manifest name')
        entries[leaf] = digest.lower()
    require(set(entries) == {p.name for p in RELEASES.glob('*.pdf')}, 'Manifest coverage differs')
    require(entries.get('Sitoshi-PQ-BTC-v1.3.pdf') == V13, 'v1.3 anchor differs')
    for name, expected in entries.items():
        require(hashlib.sha256((RELEASES / name).read_bytes()).hexdigest() == expected, name)
    return len(entries)


SECTION = '''
== Repairing a compact SLH-DSA wallet backup

Turn 2473 recovered authority under two existing SLH-DSA-SHA2-128s public keys using the original 16-byte secret seed, the enrolled 32-byte public key and a fresh message-randomization key. A wallet can add two parity bytes while the seed is intact. The resulting 18-byte secret-bearing record repairs any single changed byte. The wallet must keep an authenticated copy of the enrolled public key separately. These sizes exclude framing and encryption.

The RunPod verifier repaired all 4,590 possible single-byte substitutions for each of two enrolled keys. Z3 excluded collisions among the single-error syndromes. An optimality bound applies to a decoder given only the record and an arbitrary 16-byte payload. At length 17, each codeword needs 4,336 distinct received strings for the intact record and its single-byte neighbors. The space provides only 256 strings per payload on average. Length 18 suffices.

After repair, each signer passed a local challenge under its original public key and signed a fresh 32-byte test digest. Stock verification rejected each changed digest. A different seed with valid parity failed the enrollment check for each key. The one-byte guarantee covers substitutions in a fixed-length record. Loss of the public descriptor, errors in multiple positions, device leakage and the security of repeated replacement of the message-randomization key remain outside the result.

=== Related release evidence

The SIT-BIP-0002 R7.2 replay reproduced its 2,393-byte ceiling and 288 bytes saved across 96 records. Turn 2474 separately measured a 2,389-byte two-Rice candidate. Its slowest tested median decode was 353.87 ns against 16,111.35 ns for stock ML-DSA-44 verification on the same core. R7.2 remains the reference.

RT-TMS.1 counted 300,032 bytes of live polynomial buffers for 32 streamed checks and 29,696 bytes for sequential verification. The 1,024-byte figure from Turn 2464 covers the matrix buffer alone. For R6.5, Turn 2471 passed 21 of 23 Z6 checks. The veto remains open pending the intake-rule resolution, physical cross-CPU reports with within-class spread, and V2 records binding peer measurements to the matching draw.
'''


def update_draft():
    before = DRAFT.read_bytes()
    addition = (MARKER + '\n' + SECTION).encode('utf-8')
    if addition in before:
        return 'already present'
    require(MARKER.encode() not in before, 'Existing section requires editorial review')
    candidate = before + b'\n\n' + addition
    with tempfile.TemporaryDirectory() as tmp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            path = Path(handle.name)
        try:
            path.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path),
                            str(Path(tmp) / 'draft-check.pdf')], cwd=ROOT, check=True, timeout=180)
            require(DRAFT.read_bytes() == before, 'Draft changed during verification')
            os.chmod(path, DRAFT.stat().st_mode & 0o777)
            os.replace(path, DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    proof = formal_checks()
    stock = stock_receipt()
    replay = original_replay()
    archives = verify_manifest()
    draft = update_draft() if args.update_draft else 'check only'
    print(json.dumps({'status': 'PASS', 'proof': proof, 'stock': stock,
                      'original_replay': replay, 'public_pdfs_verified': archives,
                      'v13_sha256': V13, 'draft': draft}, sort_keys=True))


if __name__ == '__main__':
    main()
