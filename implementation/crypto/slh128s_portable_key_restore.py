import hashlib
import json
import platform
import struct
from time import perf_counter_ns

import oqs


N = 16
TREE_HEIGHT = 9
TOP_LAYER = 6
WOTS_CHAINS = 35
CHAIN_STEPS = 15
WOTS_HASH, WOTS_PK, TREE, WOTS_PRF = 0, 1, 2, 5
COMPRESSED_ADDRESS = struct.Struct('>BQBIII')
MESSAGE = b'Sitoshi / SLH-DSA wallet recovery / enrollment check'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def address(kind, keypair=0, field_a=0, field_b=0):
    # The top XMSS tree has tree address zero. Its last two address fields
    # identify a WOTS chain and step, or an internal node's height and index.
    return COMPRESSED_ADDRESS.pack(TOP_LAYER, 0, kind, keypair, field_a, field_b)


def reconstruct(backup):
    require(len(backup) == 3 * N, 'Expected SK.seed, SK.prf and PK.seed')
    sk_seed = backup[:N]
    pk_seed = backup[2 * N:]
    prefix = hashlib.sha256(pk_seed + bytes(64 - N))

    def hash_at(addr, payload):
        state = prefix.copy()
        state.update(addr)
        state.update(payload)
        return state.digest()[:N]

    def leaf(index):
        endpoints = bytearray()
        for chain in range(WOTS_CHAINS):
            value = hash_at(address(WOTS_PRF, index, chain), sk_seed)
            for step in range(CHAIN_STEPS):
                value = hash_at(address(WOTS_HASH, index, chain, step), value)
            endpoints.extend(value)
        return hash_at(address(WOTS_PK, index), endpoints)

    stack = []
    for leaf_index in range(1 << TREE_HEIGHT):
        node = leaf(leaf_index)
        height = 0
        index = leaf_index
        while stack and stack[-1][0] == height:
            _, left = stack.pop()
            height += 1
            index >>= 1
            node = hash_at(address(TREE, 0, height, index), left + node)
        stack.append((height, node))
    require(len(stack) == 1 and stack[0][0] == TREE_HEIGHT, 'Incomplete XMSS root')
    root = stack[0][1]
    return pk_seed + root, backup + root


def sign_and_check(mechanism, secret, enrolled_public, message):
    with oqs.Signature(mechanism, secret_key=secret) as signer:
        signature = signer.sign(message)
    with oqs.Signature(mechanism) as verifier:
        require(verifier.verify(message, signature, enrolled_public), 'Enrolled key refused signature')
        require(not verifier.verify(message + b'!', signature, enrolled_public), 'Changed message accepted')
    require(len(signature) == 7856, 'Unexpected signature profile')
    return len(signature)


def main():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    names = ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')
    mechanism = next((name for name in names if name in enabled), None)
    require(mechanism is not None, 'Pure SLH-DSA-SHA2-128s backend required')
    with oqs.Signature(mechanism) as wallet:
        enrolled = bytes(wallet.generate_keypair())
        exported = bytes(wallet.export_secret_key())
    require((len(enrolled), len(exported)) == (32, 64), 'Unexpected enrollment widths')
    backup = exported[:3 * N]
    start = perf_counter_ns()
    public, secret = reconstruct(backup)
    restore_ns = perf_counter_ns() - start
    require(public == enrolled, 'Independent root differs from liboqs enrollment')
    require(secret == exported, 'Expanded signing key differs from liboqs export')
    signature_bytes = sign_and_check(mechanism, secret, enrolled, MESSAGE)

    field_checks = {}
    for field_index, name in enumerate(('SK.seed', 'SK.prf', 'PK.seed')):
        changed = bytearray(backup)
        changed[field_index * N] ^= 1
        other_public, other_secret = reconstruct(bytes(changed))
        same_public = other_public == enrolled
        require(other_secret != exported, 'Changed backup reproduced the original secret')
        require(same_public == (name == 'SK.prf'), 'Unexpected enrollment comparison for ' + name)
        row = {'matches_enrolled_public_key': same_public, 'matches_exported_secret': False}
        if same_public:
            row['fresh_signature_verified_B'] = sign_and_check(mechanism, other_secret, enrolled, MESSAGE + b'/changed-prf')
        field_checks[name] = row

    # A public, fixed fixture gives other implementations a reproducible target.
    # The randomly enrolled wallet above supplies the independent root comparison.
    fixture_backup = bytes(range(3 * N))
    fixture_public, fixture_secret = reconstruct(fixture_backup)
    sign_and_check(mechanism, fixture_secret, fixture_public, MESSAGE + b'/public-fixture')
    print(json.dumps({
        'mechanism': mechanism,
        'liboqs_version': oqs.oqs_version() if callable(getattr(oqs, 'oqs_version', None)) else None,
        'python': platform.python_version(),
        'backup_B': len(backup),
        'expanded_secret_B': len(secret),
        'enrolled_public_B': len(public),
        'public_and_expanded_secret_match_enrollment': True,
        'signature_verified_against_enrollment_B': signature_bytes,
        'single_host_reconstruction_ms': round(restore_ns / 1000000, 3),
        'single_field_changes': field_checks,
        'public_fixture_backup_hex': fixture_backup.hex(),
        'public_fixture_pk_hex': fixture_public.hex(),
        'scope': 'Host reconstruction from ordered secret fields. Backup authentication, device latency and recovery from a wallet mnemonic require separate evidence.'
    }, indent=2))
    print('PASS independent SLH-DSA root reconstruction, exact secret restore and backup-field controls')


if __name__ == '__main__':
    main()
