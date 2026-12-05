"""Generate and replay public Falcon-padded-512 interoperability vectors.

Record with --record PATH. Replay the exact saved bytes with --replay PATH.
The Python verifier follows the Falcon submission format. It calls no liboqs
function. The only secret-key operation in this fixture is the liboqs signer.
"""

import argparse
import hashlib
import json
import os
import platform
import tempfile
from pathlib import Path

import oqs


MECHANISM = 'Falcon-padded-512'
LOGN = 9
N = 1 << LOGN
Q = 12289
NORM_BOUND = 34034726
PK_BYTES = 1 + N * 14 // 8
SIG_BYTES = 666
NONCE_BYTES = 40
KEY_COUNT = 2
MESSAGES_PER_KEY = 4


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unpack_bits(data):
    return ''.join(format(byte, '08b') for byte in data)


def decode_key(public_key):
    require(len(public_key) == PK_BYTES and public_key[0] == LOGN,
            'invalid Falcon public-key length or header')
    bits = unpack_bits(public_key[1:])
    coeffs = [int(bits[i:i + 14], 2) for i in range(0, len(bits), 14)]
    require(all(x < Q for x in coeffs), 'public-key coefficient outside field')
    return coeffs


def decode_signature(signature):
    require(len(signature) == SIG_BYTES and signature[0] == 0x30 + LOGN,
            'invalid padded signature length or header')
    start = 1 + NONCE_BYTES
    bits = unpack_bits(signature[start:])
    coeffs = []
    pos = 0
    for _ in range(N):
        require(pos + 8 <= len(bits), 'truncated compressed coefficient')
        octet = int(bits[pos:pos + 8], 2)
        pos += 8
        stop = bits.find('1', pos, pos + 16)
        require(stop >= pos, 'unterminated or oversized compressed coefficient')
        magnitude = (octet & 127) + ((stop - pos) << 7)
        require(magnitude != 0 or octet < 128, 'negative zero')
        coeffs.append(-magnitude if octet >= 128 else magnitude)
        pos = stop + 1
    require('1' not in bits[pos:], 'nonzero trailing bits')
    prefix_bytes = start + (pos + 7) // 8
    return signature[1:start], coeffs, prefix_bytes


def hash_to_point(nonce, message):
    stream = hashlib.shake_256(nonce + message)
    length = 2 * N
    offset = 0
    point = []
    while len(point) < N:
        data = stream.digest(length)
        for i in range(offset, length, 2):
            word = (data[i] << 8) | data[i + 1]
            if word < (65536 // Q) * Q:
                point.append(word % Q)
                if len(point) == N:
                    break
        offset = length
        length *= 2
    return point


def inspect_signature(public_key, message, signature):
    h = decode_key(public_key)
    nonce, s2, prefix_bytes = decode_signature(signature)
    target = hash_to_point(nonce, message)
    product = [0] * (2 * N)
    for i, scalar in enumerate(s2):
        for j, coefficient in enumerate(h):
            product[i + j] += scalar * coefficient
    # Recover s1 = target - s2*h in Z_q[x]/(x^N + 1).
    norm = sum(x * x for x in s2)
    for i, challenge in enumerate(target):
        centered = (challenge - product[i] + product[i + N]) % Q
        if centered > Q // 2:
            centered -= Q
        norm += centered * centered
    return norm, prefix_bytes


def python_accepts(public_key, message, signature):
    try:
        norm, _ = inspect_signature(public_key, message, signature)
    except ValueError:
        return False
    return norm <= NORM_BOUND


def fixture_digest(key_index, message_index):
    label = f'Sitoshi Falcon padded interop v1/{key_index}/{message_index}'
    return hashlib.sha256(label.encode('ascii')).digest()


def generate():
    keys = []
    vectors = []
    for key_index in range(KEY_COUNT):
        with oqs.Signature(MECHANISM) as signer:
            public_key = signer.generate_keypair()
            keys.append(public_key.hex())
            for message_index in range(MESSAGES_PER_KEY):
                message = fixture_digest(key_index, message_index)
                signature = signer.sign(message)
                vectors.append({'key_index': key_index, 'message_index': message_index,
                                'message_hex': message.hex(), 'signature_hex': signature.hex()})
    return {'schema_version': 1, 'mechanism': MECHANISM,
            'liboqs_version_at_signing': oqs.oqs_version(),
            'python_version_at_signing': platform.python_version(),
            'message_scope': 'Deterministic fixture digests. Bitcoin sighash construction is outside this test.',
            'public_keys_hex': keys, 'vectors': vectors}


def check(report):
    require(report['schema_version'] == 1 and report['mechanism'] == MECHANISM,
            'unexpected dataset format or mechanism')
    keys = [bytes.fromhex(value) for value in report['public_keys_hex']]
    require(len(keys) == KEY_COUNT and len(set(keys)) == KEY_COUNT, 'expected distinct fixture keys')
    seen = set()
    rows = []
    with oqs.Signature(MECHANISM) as verifier:
        for vector in report['vectors']:
            k, m = vector['key_index'], vector['message_index']
            require(type(k) is int and 0 <= k < KEY_COUNT, 'invalid key index')
            require(type(m) is int and 0 <= m < MESSAGES_PER_KEY, 'invalid message index')
            require((k, m) not in seen, 'duplicate vector')
            seen.add((k, m))
            key = keys[k]
            message = bytes.fromhex(vector['message_hex'])
            signature = bytes.fromhex(vector['signature_hex'])
            require(message == fixture_digest(k, m), 'unexpected message digest')
            require(verifier.verify(message, signature, key), 'liboqs rejected original')
            norm, prefix = inspect_signature(key, message, signature)
            require(norm <= NORM_BOUND, 'Python verifier rejected original')
            changed = bytes([message[0] ^ 1]) + message[1:]
            other_key = keys[(k + 1) % len(keys)]
            for label, test_key, test_message in [('changed digest', key, changed),
                                                   ('swapped key', other_key, message)]:
                require(not verifier.verify(test_message, signature, test_key), 'liboqs accepted ' + label)
                require(not python_accepts(test_key, test_message, signature), 'Python accepted ' + label)
            require(not python_accepts(key, message, signature[:-1]), 'Python accepted a short signature')
            require(not python_accepts(key, message, bytes([0]) + signature[1:]),
                    'Python accepted a wrong header')
            if prefix < len(signature):
                require(not python_accepts(key, message, signature[:-1] + bytes([1])),
                        'Python accepted nonzero padding')
            rows.append({'key_index': k, 'message_index': m, 'public_key_bytes': len(key),
                         'signature_bytes': len(signature), 'encoded_prefix_bytes': prefix,
                         'whole_padding_bytes': len(signature) - prefix, 'squared_norm': norm})
    require(len(seen) == KEY_COUNT * MESSAGES_PER_KEY, 'missing vectors')
    return {'vectors_accepted_by_both': len(rows), 'changed_digests_rejected_by_both': len(rows),
            'swapped_keys_rejected_by_both': len(rows),
            'short_signatures_rejected_by_python': len(rows), 'wrong_headers_rejected_by_python': len(rows),
            'nonzero_padding_cases_rejected_by_python': sum(r['whole_padding_bytes'] > 0 for r in rows),
            'wire_measurements': rows}


def replay(path):
    report = json.loads(path.read_text(encoding='utf-8'))
    observed = check(report)
    require(report['results'] == observed, 'stored measurements differ from replay')
    return observed


def record(path):
    report = generate()
    report['results'] = check(report)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as handle:
        pending = Path(handle.name)
    try:
        pending.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        observed = replay(pending)
        os.replace(pending, path)
    finally:
        if pending.exists():
            pending.unlink()
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--record', type=Path)
    mode.add_argument('--replay', type=Path)
    args = parser.parse_args()
    require(MECHANISM in oqs.get_enabled_sig_mechanisms(), 'padded Falcon unavailable in this liboqs build')
    results = record(args.record) if args.record is not None else replay(args.replay)
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
