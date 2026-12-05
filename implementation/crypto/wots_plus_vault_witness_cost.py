"""Measure signature transport for a proposed WOTS+ vault and three native providers.

The WOTS+ chain and checksum use the RFC 8391 SHA2, n=32, w=16 construction.
Public test seeds generate repeatable chain starts. Verification uses the full
array of public endpoints. No XMSS authentication path or Bitcoin vault script
is supplied. Each fixture has its own one-time key and signs one digest.
"""

import hashlib
import json
from contextlib import redirect_stdout
from io import StringIO


N = 32
W = 16
MESSAGE_DIGITS = 64
CHECKSUM_DIGITS = 3
CHAINS = MESSAGE_DIGITS + CHECKSUM_DIGITS
PROVIDERS = ('ML-DSA-44', 'Falcon-padded-512', 'SLH_DSA_PURE_SHA2_128S')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact_size(value):
    if 0 <= value < 253:
        return bytes([value])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if 0 <= value < 1 << (8 * width):
            return bytes([marker]) + value.to_bytes(width, 'little')
    raise ValueError('CompactSize out of range')


def witness(items):
    return compact_size(len(items)) + b''.join(compact_size(len(item)) + item for item in items)


def transport(items):
    payload = sum(map(len, items))
    wire = witness(items)
    return {'items': len(items), 'signature_payload_bytes': payload,
            'item_length_prefix_bytes': len(wire) - len(compact_size(len(items))) - payload,
            'item_count_bytes': len(compact_size(len(items))), 'vector_bytes': len(wire),
            'largest_item_bytes': max(map(len, items)),
            'all_items_at_most_520_bytes': all(len(item) <= 520 for item in items)}


def digits(digest):
    require(len(digest) == N, 'WOTS+ requires a 32-byte message digest')
    message = [digit for byte in digest for digit in (byte >> 4, byte & 15)]
    checksum = sum(W - 1 - digit for digit in message)
    tail = [(checksum >> shift) & 15 for shift in (8, 4, 0)]
    return message + tail


def chain(value, index, start, stop, public_seed):
    require(0 <= start <= stop < W, 'chain step out of range')
    # The layer, tree, address type and OTS address are zero for this fixture.
    prefix = bytes(20) + index.to_bytes(4, 'big')
    prf_prefix = (3).to_bytes(N, 'big') + public_seed
    for step in range(start, stop):
        address = prefix + step.to_bytes(4, 'big')
        key = sha(prf_prefix + address + bytes(4))
        mask = sha(prf_prefix + address + (1).to_bytes(4, 'big'))
        masked = bytes(a ^ b for a, b in zip(value, mask))
        value = sha(bytes(N) + key + masked)
    return value


def verify_wots(signature, digest, public_seed, endpoints):
    if len(signature) != CHAINS or any(len(value) != N for value in signature):
        return False
    recovered = [chain(value, i, digit, W - 1, public_seed)
                 for i, (value, digit) in enumerate(zip(signature, digits(digest)))]
    return recovered == endpoints


def wots_fixture(label, digest):
    public_seed = sha(b'Sitoshi public WOTS+ fixture seed/' + label)
    starts = [sha(b'Sitoshi public WOTS+ fixture start/' + label + i.to_bytes(4, 'big'))
              for i in range(CHAINS)]
    endpoints = [chain(value, i, 0, W - 1, public_seed) for i, value in enumerate(starts)]
    steps = digits(digest)
    signature = [chain(value, i, 0, steps[i], public_seed) for i, value in enumerate(starts)]
    require(verify_wots(signature, digest, public_seed, endpoints), 'WOTS+ verification failed')
    other = bytes([digest[0] ^ 128]) + digest[1:]
    require(not verify_wots(signature, other, public_seed, endpoints), 'digest binding failed')
    require(not verify_wots(signature[:-1], digest, public_seed, endpoints), 'short vector accepted')
    changed = signature.copy()
    changed[0] = bytes([changed[0][0] ^ 1]) + changed[0][1:]
    require(not verify_wots(changed, digest, public_seed, endpoints), 'altered chain value accepted')
    sign_steps = sum(steps)
    verify_steps = sum(W - 1 - digit for digit in steps)
    require(sign_steps + verify_steps == CHAINS * (W - 1), 'chain accounting failed')
    return {'fixture': label.decode(), 'transport': transport(signature),
            'sign_chain_steps': sign_steps, 'verify_chain_steps': verify_steps,
            'sha256_calls_per_chain_step': 3,
            'public_endpoint_bytes_off_wire': sum(map(len, endpoints))}


def provider_row(oqs, name, digest):
    with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
        public_key = signer.generate_keypair()
        signature = signer.sign(digest)
        require(verifier.verify(digest, signature, public_key), name + ' verification failed')
        require(not verifier.verify(digest + b'!', signature, public_key), name + ' accepted a different message')
    return {'provider': name, 'public_key_bytes_off_wire': len(public_key),
            'transport': transport([signature])}


def main():
    require(compact_size(252) == b'\xfc' and compact_size(253) == b'\xfd\xfd\x00', 'CompactSize boundary')
    require(witness([b'a', b'bc']) == b'\x02\x01a\x02bc', 'witness framing')
    require(digits(bytes(N))[-3:] == [3, 12, 0], 'zero-message checksum')
    require(digits(bytes([255]) * N)[-3:] == [0, 0, 0], 'maximum-message checksum')
    digest = sha(b'Sitoshi vault transport comparison')
    fixtures = [wots_fixture(b'comparison', digest), wots_fixture(b'zero', bytes(N)),
                wots_fixture(b'ones', bytes([255]) * N)]
    require(all(row['transport'] == fixtures[0]['transport'] for row in fixtures), 'width drift')
    with redirect_stdout(StringIO()):
        import oqs
    providers = [provider_row(oqs, name, digest) for name in PROVIDERS]
    print(json.dumps({'result': 'PASS', 'liboqs': oqs.oqs_version(), 'wots_plus': fixtures,
                      'native_signatures': providers,
                      'scope': 'Signature-only witness vectors including the item count. Public keys, authentication paths, spending scripts and control blocks are excluded. No Core or physical-wallet execution.',
                      'verify_cmd': 'python3 implementation/crypto/wots_plus_vault_witness_cost.py'}, sort_keys=True))


if __name__ == '__main__':
    main()
