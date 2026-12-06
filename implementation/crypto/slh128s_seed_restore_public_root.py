"""RunPod wallet recovery experiment using disposable SLH-DSA-SHA2-128s keys.

The recovery input is the native key's three seed fields. The expected public
key is an independent record of the funded key. Payment intents are synthetic
messages, and Python reconstruction timings describe this host only.
"""

import hashlib
import json
import multiprocessing
import struct
from concurrent.futures import ProcessPoolExecutor
from time import perf_counter_ns

import oqs


ALGORITHM = 'SLH_DSA_PURE_SHA2_128S'
N = 16
TOP_LAYER = 6
TREE_HEIGHT = 9
WOTS_LEN = 35
CHAIN_STEPS = 15
FIELD_NAMES = ('SK.seed', 'SK.prf', 'PK.seed')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def public_root(sk_seed, pk_seed):
    """Build the top XMSS tree from leaves in index order using SHA-256."""
    require(len(sk_seed) == N and len(pk_seed) == N, 'seed field width')
    prefix = hashlib.sha256(pk_seed + bytes(64 - N))
    # Compressed address starts with the layer and an eight-byte tree index.
    top_tree = bytes([TOP_LAYER]) + bytes(8)

    def digest(kind, word1, word2, word3, payload):
        state = prefix.copy()
        state.update(top_tree + struct.pack('>BIII', kind, word1, word2, word3))
        state.update(payload)
        return state.digest()[:N]

    stack = []
    for leaf in range(1 << TREE_HEIGHT):
        endpoints = bytearray()
        for chain in range(WOTS_LEN):
            value = digest(5, leaf, chain, 0, sk_seed)
            for step in range(CHAIN_STEPS):
                value = digest(0, leaf, chain, step, value)
            endpoints.extend(value)
        node = digest(1, leaf, 0, 0, endpoints)
        height = 0
        index = leaf
        while index & 1:
            left_height, left = stack.pop()
            require(left_height == height, 'XMSS traversal height mismatch')
            height += 1
            index >>= 1
            node = digest(2, 0, height, index, left + node)
        stack.append((height, node))
    require(len(stack) == 1 and stack[0][0] == TREE_HEIGHT, 'XMSS root incomplete')
    return stack[0][1]


def recover_and_sign(seed_fields, expected_pk, intent):
    require(len(seed_fields) == 3 * N and len(expected_pk) == 2 * N, 'recovery input width')
    sk_seed = seed_fields[:N]
    pk_seed = seed_fields[2 * N:]
    start = perf_counter_ns()
    root = public_root(sk_seed, pk_seed)
    root_ns = perf_counter_ns() - start
    rebuilt_pk = pk_seed + root
    if rebuilt_pk != expected_pk:
        return {'matched': False, 'root_ns': root_ns, 'signature': None}
    with oqs.Signature(ALGORITHM, secret_key=seed_fields + root) as signer:
        start = perf_counter_ns()
        signature = signer.sign(intent)
        sign_ns = perf_counter_ns() - start
    return {'matched': True, 'root_ns': root_ns, 'sign_ns': sign_ns, 'signature': signature}


def payment_intent(wallet, payment, amount):
    data = b'Sitoshi/SLH-restore/fixture/v1\x00' + struct.pack('>IIQ', wallet, payment, amount)
    return hashlib.sha256(data).digest()


def change_field(fields, field):
    changed = bytearray(fields)
    changed[field * N] ^= 1
    return bytes(changed)


def main():
    fixtures = []
    for wallet in range(3):
        prior_intent = payment_intent(wallet, 0, 50000)
        with oqs.Signature(ALGORITHM) as signer:
            public_key = signer.generate_keypair()
            native_secret = signer.export_secret_key()
            require(len(native_secret) == 4 * N and len(public_key) == 2 * N, 'unexpected key format')
            require(native_secret[2 * N:] == public_key, 'public half differs from native secret layout')
            prior_signature = signer.sign(prior_intent)
            require(signer.verify(prior_intent, prior_signature, public_key), 'original spend fixture failed')
            fixtures.append((public_key, native_secret[:3 * N]))
        del native_secret
    require(len({pk for pk, _ in fixtures}) == len(fixtures), 'duplicate fixture key')

    rows = []
    context = multiprocessing.get_context('spawn')
    # A child handles one request and exits. A restored signer inherits no
    # native signer object, previous signature, or signing counter.
    with ProcessPoolExecutor(max_workers=1, mp_context=context, max_tasks_per_child=1) as workers:
        with oqs.Signature(ALGORITHM) as verifier:
            for wallet, (public_key, fields) in enumerate(fixtures):
                other_pk = fixtures[(wallet + 1) % len(fixtures)][0]
                cases = [('original', fields, public_key, True)]
                for i, name in enumerate(FIELD_NAMES):
                    cases.append((name + ' changed', change_field(fields, i), public_key, i == 1))
                cases.append(('wrong saved public key', fields, other_pk, False))
                for case_index, (label, candidate, expected, should_match) in enumerate(cases):
                    payment = case_index + 1
                    intent = payment_intent(wallet, payment, 45000)
                    reply = workers.submit(recover_and_sign, candidate, expected, intent).result(timeout=45)
                    require(reply['matched'] == should_match, 'unexpected public-key comparison in ' + label)
                    signature = reply['signature']
                    row = {'wallet': wallet, 'case': label, 'public_key_matches': reply['matched'],
                           'python_root_ms': round(reply['root_ns'] / 1e6, 3)}
                    if should_match:
                        require(len(signature) == 7856, 'unexpected signature width')
                        require(verifier.verify(intent, signature, public_key), 'recovered signature failed')
                        altered = payment_intent(wallet, payment, 45001)
                        require(not verifier.verify(altered, signature, public_key), 'altered amount accepted')
                        require(not verifier.verify(intent, signature, other_pk), 'other wallet accepted signature')
                        row.update(signature_B=len(signature), native_sign_ms=round(reply['sign_ns'] / 1e6, 3))
                    else:
                        require(signature is None, 'signed after recovery identity mismatch')
                    rows.append(row)
    print(json.dumps({'status': 'PASS', 'algorithm': ALGORITHM, 'wallets': len(fixtures),
                      'seed_fields_B': len(fixtures[0][1]), 'rows': rows,
                      'scope': 'Disposable native keys and an independently retained public key. A public-key match checks spending identity. Backup authentication, HD derivation, board RAM and Bitcoin sighash integration require separate evidence.'}, sort_keys=True))


if __name__ == '__main__':
    main()
