"""Wallet-side mask generation experiment for SIT-BIP-0501 R7.

The verifier never receives the private attempt randomness. The wallet starts
one attempt per newly constructed proof, including retries of the same spend.
An interrupted attempt can be discarded. A surviving in-memory attempt can
recompute any chunk. No persistent counter or spent-nonce journal is required.

The distribution calculation assumes independent uniform XOF bytes. It bounds
only reduction bias. It says nothing about hiding in the complete FRI transcript,
QROM security of the proof, or physical-device leakage in this Python code.
"""

import hashlib
import hmac
import json
import secrets
import statistics
import time
from fractions import Fraction


P = (1 << 64) - (1 << 32) + 1
HEIGHT = 2048
WIDTH = 36
CHUNK = 32
VERSION = b'Sitoshi/SR1/wallet-mask/v1\x00'
ROOT_TAG = VERSION + b'root\x00'
ATTEMPT_TAG = VERSION + b'attempt\x00'
EXPAND_TAG = VERSION + b'coefficients\x00'


def fixed(name, value, length):
    if not isinstance(value, bytes) or len(value) != length:
        raise ValueError(f'{name} must be exactly {length} bytes')
    return value


def derive_attempt(seed, statement, spend, profile, randomness):
    """Internal deterministic primitive. The public wallet entry draws randomness."""
    root = hmac.digest(fixed('wallet seed', seed, 64), ROOT_TAG, 'sha512')
    fields = (('profile digest', profile), ('statement digest', statement),
              ('Bitcoin spend digest', spend), ('private attempt randomness', randomness))
    message = ATTEMPT_TAG + b''.join(fixed(name, value, 32) for name, value in fields)
    return hmac.digest(root, message, 'sha512')


def begin_attempt(seed, statement, spend, profile):
    # The caller supplies the canonical circuit/profile and validated spend digests.
    # The host does not supply the wallet's private randomness. RNG errors propagate.
    return derive_attempt(seed, statement, spend, profile, secrets.token_bytes(32))


def mask_chunk(attempt, index):
    if type(index) is not int or not 0 <= index < HEIGHT // CHUNK:
        raise ValueError('chunk index outside the mask')
    key = fixed('attempt key', attempt, 64)
    block = hashlib.shake_256(EXPAND_TAG + key + index.to_bytes(4, 'big')).digest(CHUNK * WIDTH)
    return tuple(int.from_bytes(block[i:i + WIDTH], 'big') % P for i in range(0, len(block), WIDTH))


def coefficients(attempt):
    for index in range(HEIGHT // CHUNK):
        yield from mask_chunk(attempt, index)


def bias_bound(width):
    # Among 2^(8w) strings, r residues have one additional preimage. Summing
    # the positive differences from 1/P gives r*(P-r)/(P*2^(8w)).
    population = 1 << (8 * width)
    remainder = population % P
    one = Fraction(remainder * (P - remainder), P * population)
    return min(Fraction(1), HEIGHT * one)


def check_sampling():
    target = Fraction(1, 1 << 224)
    first = next(w for w in range(1, 65) if bias_bound(w) < target)
    assert first == WIDTH
    assert (1 << (8 * WIDTH)) % P == P - 1
    assert bias_bound(WIDTH) < Fraction(1, 1 << 277)
    # Exhaustive independent check of the single-draw formula on small fields.
    for prime in (3, 5, 7, 11, 17):
        for bits in range(1, 10):
            pop = 1 << bits
            counts = [0] * prime
            for raw in range(pop):
                counts[raw % prime] += 1
            measured = sum(abs(Fraction(c, pop) - Fraction(1, prime)) for c in counts) / 2
            r = pop % prime
            assert measured == Fraction(r * (prime - r), pop * prime)
    return {'first_whole_byte_width_passing_product_bound': first,
            'coefficient_count': HEIGHT, 'xof_bytes_per_coefficient': WIDTH,
            'joint_reduction_bias_bound_strictly_below_2_pow': -277}


def fixture(label):
    return hashlib.sha256(b'SR1 public wallet test fixture\x00' + label).digest()


def wallet_checks():
    seed = hashlib.sha512(b'SR1 public test seed').digest()
    statement, spend, profile, entropy = map(fixture, (b'statement', b'spend', b'profile', b'attempt zero'))
    original = (seed, statement, spend, profile, entropy)
    key = derive_attempt(*original)
    reference = tuple(coefficients(key))
    assert len(reference) == HEIGHT and all(0 <= v < P for v in reference)

    # Independently frame and decode the public fixture. Compare every field
    # element, including chunk boundaries and the last coefficient.
    root = hmac.new(seed, ROOT_TAG, hashlib.sha512).digest()
    mac = hmac.new(root, digestmod=hashlib.sha512)
    for part in (ATTEMPT_TAG, profile, statement, spend, entropy):
        mac.update(part)
    assert mac.digest() == key
    for i, value in enumerate(reference):
        group, offset = divmod(i, CHUNK)
        digest = hashlib.shake_256()
        for part in (EXPAND_TAG, mac.digest(), group.to_bytes(4, 'big')):
            digest.update(part)
        raw = digest.digest((offset + 1) * WIDTH)[-WIDTH:]
        residue = 0
        for octet in raw:
            residue = (256 * residue + octet) % P
        assert residue == value

    edits = {'seed_restore_wrong_seed': (0, hashlib.sha512(b'other wallet seed').digest()),
             'changed_statement_same_rng': (1, fixture(b'other statement')),
             'fee_bump_same_rng': (2, fixture(b'updated spend digest')),
             'profile_change_same_rng': (3, fixture(b'updated circuit/profile')),
             'same_payment_fresh_rng': (4, fixture(b'attempt one'))}
    for index, replacement in edits.values():
        changed = list(original)
        changed[index] = replacement
        assert tuple(coefficients(derive_attempt(*changed))) != reference

    # A clone with identical secret, context AND randomness reproduces the
    # mask. The wallet needs fresh entropy for a newly constructed proof in
    # that case. The comparison makes the rollback assumption observable.
    restored = bytes.fromhex(seed.hex())
    clone = derive_attempt(restored, statement, spend, profile, entropy)
    assert tuple(coefficients(clone)) == reference
    for index in reversed(range(HEIGHT // CHUNK)):
        start = index * CHUNK
        assert mask_chunk(key, index) == reference[start:start + CHUNK]
    assert begin_attempt(restored, statement, spend, profile) != begin_attempt(seed, statement, spend, profile)
    for index in (-1, HEIGHT // CHUNK):
        try:
            mask_chunk(key, index)
        except ValueError:
            continue
        raise AssertionError('out-of-range chunk accepted')
    return key, {'distinct_mask_fixture_cases': sorted(edits),
                 'cloned_context_and_rng_reproduced_mask': True,
                 'random_access_chunks_checked': HEIGHT // CHUNK,
                 'independently_decoded_coefficients': HEIGHT}


def main():
    sampling = check_sampling()
    key, checks = wallet_checks()
    durations = []
    for _ in range(11):
        start = time.thread_time_ns()
        produced = sum(1 for _ in coefficients(key))
        durations.append(time.thread_time_ns() - start)
        assert produced == HEIGHT
    print(json.dumps({'status': 'PASS', 'sampling': sampling, 'wallet': checks,
                      'host_generation_thread_cpu_ns': {'median': statistics.median(durations),
                                                        'samples': durations},
                      'scope': 'Wallet component only. End-to-end FRI privacy and physical-device behavior remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
