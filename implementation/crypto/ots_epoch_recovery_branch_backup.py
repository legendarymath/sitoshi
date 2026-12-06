"""SIT-BIP-0413 R8.4 wallet experiment. Run this file with Python and liboqs.

Test the data needed to reconstruct a two-leaf BIP341 commitment after signer loss.
The leaf scripts are deliberately unspendable fixtures. The experiment tests a
control block and possession of the restored ML-DSA key, not consensus execution.
The account backup explicitly contains the stateless secret and public key. This
is not a BIP39 seed-only restoration experiment. Public branch records are indexed
by receive slot. The caller supplies the original locking scripts and slot mapping.
"""
import hashlib
import hmac
import json
import os
import struct
import subprocess
import sys


P = 2**256 - 2**32 - 977
N = int('fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141', 16)
G = (int('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798', 16),
     int('483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8', 16))
INTERNAL = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
MAGIC = b'S4B1'
COUNT = 16
ALG = 'ML-DSA-44'


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def lift(x_bytes):
    x = int.from_bytes(x_bytes, 'big')
    if x >= P:
        raise ValueError('x out of field')
    rhs = (x**3 + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    if y * y % P != rhs:
        raise ValueError('invalid internal key')
    return x, P - y if y & 1 else y


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    if a == b:
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    nx = (slope * slope - x - u) % P
    return nx, (slope * (x - nx) - y) % P


def multiply(k, point):
    result = None
    while k:
        if k & 1:
            result = add(result, point)
        point = add(point, point)
        k >>= 1
    return result


def tweaked(internal, root):
    k = int.from_bytes(tagged('TapTweak', internal + root), 'big')
    if k >= N:
        raise ValueError('invalid tweak')
    point = add(lift(internal), multiply(k, G))
    if point is None:
        raise ValueError('point at infinity')
    x, y = point
    return b'\x51\x20' + x.to_bytes(32, 'big'), y & 1


def fixture_script(role, data):
    # OP_RETURN PUSH32 makes accidental use as a payment script fail closed.
    return b'\x6a\x20' + tagged(role, data)


def leaf(script, version=0xc0):
    if len(script) >= 253:
        raise ValueError('fixture requires one-byte CompactSize')
    return tagged('TapLeaf', bytes([version, len(script)]) + script)


def branch(a, b):
    return tagged('TapBranch', min(a, b) + max(a, b))


def ots_sibling(epoch, slot):
    # Commit a Lamport public key produced by this signer epoch for this slot.
    # No one-time signing operation is needed to issue an address or run the test.
    slot_key = hmac.digest(epoch, b'S4/slot' + struct.pack('>I', slot), 'sha256')
    public = hashlib.sha256()
    for j in range(512):
        secret = hmac.digest(slot_key, struct.pack('>H', j), 'sha256')
        public.update(sha(secret))
    return leaf(fixture_script('S4/LamportFixture', public.digest()))


def encode(records):
    if any(len(r) != 32 for r in records):
        raise ValueError('invalid sibling width')
    return MAGIC + struct.pack('>I', len(records)) + b''.join(records)


def decode(raw):
    if len(raw) < 8 or raw[:4] != MAGIC:
        raise ValueError('invalid branch backup header')
    count = int.from_bytes(raw[4:8], 'big')
    if len(raw) != 8 + count * 32:
        raise ValueError('invalid branch backup length')
    return [raw[i:i + 32] for i in range(8, len(raw), 32)]


def opens(locking_script, script, control):
    if len(control) != 65 or control[0] & 0xfe != 0xc0:
        return False
    root = branch(leaf(script, control[0] & 0xfe), control[33:])
    expected, parity = tweaked(control[1:33], root)
    return expected == locking_script and parity == (control[0] & 1)


def restore(job):
    import oqs

    outputs = [bytes.fromhex(s) for s in job['outputs']]
    pk = bytes.fromhex(job['recovery_pk'])
    script = fixture_script('S4/RecoveryFixture', pk)
    result = dict(opened_slots=[], missing_slots=[], mismatch_slots=[],
                  format_rejected=False, signatures_verified=0)
    try:
        records = decode(bytes.fromhex(job['public_backup']))
    except ValueError:
        result['format_rejected'] = True
        return result
    with oqs.Signature(ALG, secret_key=bytes.fromhex(job['recovery_sk'])) as signer:
        for slot, locking_script in enumerate(outputs):
            if slot >= len(records):
                result['missing_slots'].append(slot)
                continue
            sibling = records[slot]
            candidate, parity = tweaked(INTERNAL, branch(leaf(script), sibling))
            if candidate != locking_script:
                result['mismatch_slots'].append(slot)
                continue
            control = bytes([0xc0 | parity]) + INTERNAL + sibling
            assert opens(locking_script, script, control)
            assert not opens(locking_script, script, bytes([control[0] ^ 1]) + control[1:])
            # A domain-separated key-possession challenge, not a Bitcoin sighash.
            challenge = tagged('S4/RestoreTest', struct.pack('>I', slot) + locking_script + control)
            signature = signer.sign(challenge)
            assert signer.verify(challenge, signature, pk)
            assert not signer.verify(sha(challenge), signature, pk)
            result['opened_slots'].append(slot)
            result['signatures_verified'] += 1
    return result


def run_experiment():
    import oqs

    assert multiply(N, G) is None and lift(INTERNAL)[0].to_bytes(32, 'big') == INTERNAL
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
    recovery = leaf(fixture_script('S4/RecoveryFixture', pk))
    old_epoch = os.urandom(32)
    original = [ots_sibling(old_epoch, i) for i in range(COUNT)]
    # Serialize the complete public receive range before building any output.
    full_backup = encode(original)
    assert decode(full_backup) == original
    outputs = [tweaked(INTERNAL, branch(recovery, r))[0].hex() for r in original]
    assert len(set(outputs)) == COUNT
    del old_epoch
    new_epoch = os.urandom(32)
    fresh = [ots_sibling(new_epoch, i) for i in range(COUNT)]
    swapped = original.copy()
    swapped[0], swapped[1] = swapped[1], swapped[0]
    damaged = original.copy()
    damaged[0] = bytes([damaged[0][0] ^ 1]) + damaged[0][1:]
    all_slots = list(range(COUNT))
    # Each child gets only its selected public backup, the account backup and the
    # indexed locking scripts. No old OTS epoch or alternative backup is passed.
    cases = [
        ('complete', full_backup, all_slots, [], [], False),
        ('older_prefix', encode(original[:4]), all_slots[:4], all_slots[4:], [], False),
        ('account_only', encode([]), [], all_slots, [], False),
        ('replacement_epoch', encode(fresh), [], [], all_slots, False),
        ('swapped', encode(swapped), all_slots[2:], [], [0, 1], False),
        ('one_bit_changed', encode(damaged), all_slots[1:], [], [0], False),
        ('truncated', full_backup[:-1], [], [], [], True),
    ]
    reports = {}
    for name, raw, opened, missing, mismatch, malformed in cases:
        job = dict(outputs=outputs, recovery_pk=pk.hex(), recovery_sk=sk.hex(), public_backup=raw.hex())
        child = subprocess.run([sys.executable, __file__, '--restore'], input=json.dumps(job),
                               text=True, stdout=subprocess.PIPE, check=True, timeout=90)
        report = json.loads(child.stdout)
        assert report['opened_slots'] == opened, (name, report)
        assert report['missing_slots'] == missing, (name, report)
        assert report['mismatch_slots'] == mismatch, (name, report)
        assert report['format_rejected'] == malformed, (name, report)
        assert report['signatures_verified'] == len(opened), (name, report)
        reports[name] = dict(public_backup_bytes=len(raw), **report)
    return dict(status='PASS', algorithm=ALG, liboqs=oqs.oqs_version(),
                scope='BIP341 branch reconstruction and separate ML-DSA key possession',
                output_count=len(outputs), recovery_pk_bytes=len(pk), recovery_sk_bytes=len(sk),
                control_bytes=65, indexed_outputs_supplied=True, consensus_spend_tested=False,
                full_backup_sha256=sha(full_backup).hex(), cases=reports)


def main():
    # Reserve the original stdout for JSON before either mode imports oqs.
    # Keep fd 1 on stderr through shutdown so buffered library output goes there too.
    with os.fdopen(os.dup(1), 'w', encoding='utf-8') as report_stream:
        os.dup2(2, 1)
        if sys.argv[1:] == ['--restore']:
            report = restore(json.load(sys.stdin))
        else:
            report = run_experiment()
        print(json.dumps(report, sort_keys=True), file=report_stream)


if __name__ == '__main__':
    main()
