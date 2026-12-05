"""Recover a Falcon-padded-512 public key from a software signing-key backup.

Run with disposable keys generated here. Python polynomial arithmetic is variable
 time and serves as an independent reference for this exact liboqs encoding.
"""

import json
import secrets
from time import process_time_ns

import oqs


ALGORITHM = 'Falcon-padded-512'
N = 512
Q = 12289
SECRET_BYTES = 1281
PUBLIC_BYTES = 897
SIGNATURE_BYTES = 666
VERIFY_CMD = 'python3 implementation/crypto/falcon_padded512_backup_public_key.py'


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def unpack_signed(data, width):
    if len(data) * 8 != N * width:
        raise ValueError('incorrect polynomial length')
    packed = int.from_bytes(data, 'big')
    modulus = 1 << width
    sign_bit = modulus >> 1
    result = []
    for index in range(N):
        shift = (N - 1 - index) * width
        value = (packed >> shift) & (modulus - 1)
        if value == sign_bit:
            raise ValueError('reserved coefficient encoding')
        result.append(value - modulus if value & sign_bit else value)
    return result


def evaluate(coefficients, point):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * point + coefficient) % Q
    return value


def root_of_order_2n():
    for candidate in range(2, Q):
        root = pow(candidate, (Q - 1) // (2 * N), Q)
        if pow(root, N, Q) == Q - 1:
            return root
    raise ArithmeticError('missing negacyclic evaluation root')


def recover_public(backup):
    if len(backup) != SECRET_BYTES or backup[0] != 0x59:
        raise ValueError('wrong Falcon-512 signing-key length or header')
    small_bytes = N * 6 // 8
    middle = 1 + small_bytes
    tail = middle + small_bytes
    f = unpack_signed(backup[1:middle], 6)
    g = unpack_signed(backup[middle:tail], 6)
    # The third polynomial belongs to the signing key. Check its encoding.
    # The public quotient h = g/f does not establish its correctness.
    unpack_signed(backup[tail:], 8)

    root = root_of_order_2n()
    omega = root * root % Q
    point = root
    samples = []
    for _ in range(N):
        denominator = evaluate(f, point)
        if denominator == 0:
            raise ValueError('noninvertible f')
        samples.append(evaluate(g, point) * pow(denominator, -1, Q) % Q)
        point = point * omega % Q

    # Invert the transform at root * omega**j, then pack h in coefficient order.
    inverse_omega = pow(omega, -1, Q)
    inverse_root = pow(root, -1, Q)
    scale = pow(N, -1, Q)
    point = 1
    packed = 0
    for _ in range(N):
        coefficient = scale * evaluate(samples, point) % Q
        packed = (packed << 14) | coefficient
        point = point * inverse_omega % Q
        scale = scale * inverse_root % Q
    return bytes([0x09]) + packed.to_bytes(N * 14 // 8, 'big')


def check_enrollment(backup, enrolled_public):
    public = recover_public(backup)
    if public != enrolled_public:
        raise ValueError('backup belongs to a different enrollment')
    return public


def new_enrollment():
    with oqs.Signature(ALGORITHM) as signer:
        public = bytes(signer.generate_keypair())
        backup = bytes(signer.export_secret_key())
    require(len(public) == PUBLIC_BYTES, 'unexpected public key encoding')
    return public, backup


def expect_rejection(backup, public, reason):
    try:
        check_enrollment(backup, public)
    except ValueError as error:
        require(str(error) == reason, f'wrong rejection reason: {error}')
        return
    raise AssertionError(f'accepted invalid backup: {reason}')


def main():
    enrollments = [new_enrollment(), new_enrollment()]
    require(enrollments[0][0] != enrollments[1][0], 'enrollments coincide')
    rows = []
    with oqs.Signature(ALGORITHM) as verifier:
        for index, (enrolled, backup) in enumerate(enrollments):
            start = process_time_ns()
            recovered = check_enrollment(backup, enrolled)
            recovery_ns = process_time_ns() - start
            other_public = enrollments[1 - index][0]
            expect_rejection(backup, other_public, 'backup belongs to a different enrollment')
            malformed = [backup[:-1], backup + b'\x00', b'\x00' + backup[1:]]
            for candidate in malformed:
                expect_rejection(candidate, enrolled, 'wrong Falcon-512 signing-key length or header')

            challenge = b'Sitoshi/Falcon-backup-recovery/v1\x00' + enrolled + secrets.token_bytes(32)
            with oqs.Signature(ALGORITHM, secret_key=backup) as restored_signer:
                start = process_time_ns()
                signature = restored_signer.sign(challenge)
                sign_ns = process_time_ns() - start
            require(len(signature) == SIGNATURE_BYTES, 'unexpected padded signature length')
            require(verifier.verify(challenge, signature, recovered), 'restored signer failed challenge')
            require(not verifier.verify(challenge, signature, other_public), 'wrong enrollment verified')
            require(not verifier.verify(challenge + b'\x00', signature, recovered), 'changed challenge verified')
            rows.append({'enrollment': index + 1, 'backup_bytes': len(backup),
                         'recovered_public_bytes': len(recovered), 'signature_bytes': len(signature),
                         'public_matches_enrollment': True, 'fresh_challenge_verified': True,
                         'swapped_enrollment_rejected': True, 'malformed_backups_rejected': len(malformed),
                         'host_public_reconstruction_cpu_ns': recovery_ns, 'host_sign_cpu_ns': sign_ns})
    print(json.dumps({'result': 'PASS', 'algorithm': ALGORITHM, 'rows': rows,
                      'scope': 'Software signing-key backup with an independently retained enrollment pin. Each timing is one host observation. Seed derivation and physical-device behavior remain untested.',
                      'verify_cmd': VERIFY_CMD}, sort_keys=True))


if __name__ == '__main__':
    main()
