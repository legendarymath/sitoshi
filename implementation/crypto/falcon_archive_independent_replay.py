"""Recover native Falcon-512 wallet records using only Python's standard library.

Run without arguments for the live liboqs comparison. To retain the exact
randomized records, use --emit-fixture and pass its JSON to --replay on stdin.
Each record supplies the enrolled public key, exact message and encoding.
This is a public-data research verifier for the two named Falcon profiles.
"""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

N = 512
Q = 12289
NORM_BOUND = 34034726
VARIABLE = 'Falcon-512'
PADDED = 'Falcon-padded-512'
VERIFY_CMD = 'python3 implementation/crypto/falcon_archive_independent_replay.py'


class Bits:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, width):
        if self.pos + width > len(self.data) * 8:
            raise ValueError('incomplete coefficient')
        value = 0
        for _ in range(width):
            byte = self.data[self.pos // 8]
            value = (value << 1) | ((byte >> (7 - self.pos % 8)) & 1)
            self.pos += 1
        return value


def public_polynomial(key):
    if len(key) != 897 or key[0] != 0x09:
        raise ValueError('public key header or width')
    bits = Bits(key[1:])
    coefficients = [bits.take(14) for _ in range(N)]
    if max(coefficients) >= Q:
        raise ValueError('public coefficient outside field')
    return coefficients


def signature_polynomial(profile, sig):
    if profile == PADDED:
        width_ok = len(sig) == 666
    elif profile == VARIABLE:
        width_ok = 41 < len(sig) <= 752
    else:
        raise ValueError('unknown archive profile')
    if not width_ok or sig[0] != 0x39:
        raise ValueError('signature header or width')
    bits = Bits(sig[41:])
    coefficients = []
    for _ in range(N):
        negative = bits.take(1)
        magnitude = bits.take(7)
        while bits.take(1) == 0:
            magnitude += 128
            if magnitude > 2047:
                raise ValueError('signature coefficient too large')
        if negative and magnitude == 0:
            raise ValueError('negative zero')
        coefficients.append(-magnitude if negative else magnitude)
    unused_bits = (-bits.pos) % 8
    if bits.take(unused_bits):
        raise ValueError('nonzero unused bits')
    tail = bits.data[bits.pos // 8:]
    if (profile == VARIABLE and tail) or any(tail):
        raise ValueError('unexpected trailing data')
    return coefficients


def hash_to_point(nonce, message):
    shake = hashlib.shake_256(nonce + message)
    points = []
    start = 0
    size = 2 * N
    while len(points) < N:
        block = shake.digest(size)
        for offset in range(start, size, 2):
            word = (block[offset] << 8) | block[offset + 1]
            if word < 5 * Q:
                points.append(word % Q)
                if len(points) == N:
                    break
        start = size
        size *= 2
    return points


def verify(record):
    try:
        key = bytes.fromhex(record['public_key'])
        message = bytes.fromhex(record['message'])
        sig = bytes.fromhex(record['signature'])
        h = public_polynomial(key)
        s2 = signature_polynomial(record['profile'], sig)
    except (KeyError, TypeError, ValueError):
        return False
    challenge = hash_to_point(sig[1:41], message)
    # Multiply in Z[X], then fold the upper coefficients using X^512 = -1.
    product = [0] * (2 * N)
    for j, coefficient in enumerate(s2):
        for k, public in enumerate(h):
            product[j + k] += coefficient * public
    norm = sum(value * value for value in s2)
    for i, point in enumerate(challenge):
        s1 = (point - product[i] + product[i + N]) % Q
        if s1 > Q // 2:
            s1 -= Q
        norm += s1 * s1
    return norm <= NORM_BOUND


def make_fixture():
    import oqs

    records = []
    messages = (b'', b'wallet recovery', bytes(range(256)), b'\x00archive\xff' * 512)
    for profile in (VARIABLE, PADDED):
        with oqs.Signature(profile) as signer, oqs.Signature(profile) as alternate:
            key = signer.generate_keypair()
            other_key = alternate.generate_keypair()
            for index, message in enumerate(messages):
                sig = signer.sign(message)
                if not signer.verify(message, sig, key):
                    raise RuntimeError(f'{profile} failed native positive control')
                if signer.verify(message + b'!', sig, key) or signer.verify(message, sig, other_key):
                    raise RuntimeError(f'{profile} failed native identity control')
                base = dict(profile=profile, public_key=key.hex(), message=message.hex(), signature=sig.hex())
                cases = [('original', base),
                         ('different_message', dict(base, message=(message + b'!').hex())),
                         ('different_enrollment', dict(base, public_key=other_key.hex())),
                         ('missing_header', dict(base, signature=sig[1:].hex())),
                         ('extra_archive_byte', dict(base, signature=(sig + b'\x00').hex()))]
                for label, candidate in cases:
                    records.append(dict(candidate, case=label, sample=index))
    return records


def main():
    if sys.argv[1:] == ['--replay']:
        print(json.dumps([verify(row) for row in json.load(sys.stdin)]))
        return
    if sys.argv[1:] not in ([], ['--emit-fixture']):
        raise SystemExit('usage: falcon_archive_independent_replay.py [--emit-fixture | --replay]')
    records = make_fixture()
    payload = json.dumps(records, sort_keys=True).encode('ascii')
    if sys.argv[1:] == ['--emit-fixture']:
        sys.stdout.buffer.write(payload)
        return
    child = subprocess.run([sys.executable, '-I', '-S', str(Path(__file__).resolve()), '--replay'],
                           input=payload, capture_output=True, check=True)
    observed = json.loads(child.stdout)
    expected = [row['case'] == 'original' for row in records]
    if len(observed) != len(expected):
        raise RuntimeError('replay returned an incomplete result set')
    for row, actual, wanted in zip(records, observed, expected):
        if actual is not wanted:
            raise RuntimeError(f"{row['profile']} sample {row['sample']} {row['case']}: expected {wanted}, got {actual}")
    positives = [row for row in records if row['case'] == 'original']
    widths = {profile: [len(bytes.fromhex(row['signature'])) for row in positives if row['profile'] == profile]
              for profile in (VARIABLE, PADDED)}
    print(json.dumps(dict(result='PASS', verified_originals=sum(expected), rejected_controls=expected.count(False),
                          signature_bytes=widths, fixture_sha256=hashlib.sha256(payload).hexdigest(),
                          replay_python_flags=['-I', '-S'], verify_cmd=VERIFY_CMD,
                          scope='Fresh native Falcon outputs and enrolled public keys. Strict archive encoding. Hardware signing and FN-DSA conformance require separate evidence.'), sort_keys=True))


if __name__ == '__main__':
    main()
