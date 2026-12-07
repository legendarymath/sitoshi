"""Test recovery of existing SLH-DSA-SHA2-128s spending authority.

The descriptor-assisted case assumes the wallet retained the original public
key in an authenticated descriptor. A commitment to that key alone does not
supply its public seed. The standalone case reconstructs the public key before
comparing it with enrollment. Both compact cases replace SK.prf with fresh OS
randomness at restore. The 48-byte control preserves SK.prf and must reproduce
the complete stock secret key. All enrollment keys are disposable. This is a
software interoperability experiment, not a wallet backup specification.
"""

import hashlib
import hmac
import json
import os
import platform
import struct
import time

import oqs


N = 16
TOP_LAYER = 6
TOP_HEIGHT = 9
WOTS_CHAINS = 35
WOTS_HASH = 0
WOTS_PK = 1
TREE = 2
WOTS_PRF = 5


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def select_method():
    names = {'SLHDSASHA2128S', 'SLHDSAPURESHA2128S'}
    for method in oqs.get_enabled_sig_mechanisms():
        if ''.join(c for c in method.upper() if c.isalnum()) in names:
            return method
    raise RuntimeError('Pure SLH-DSA-SHA2-128s is unavailable')


def address(kind, keypair, chain_or_height, step_or_index):
    # Compressed SHA2 address. The tree index of the top tree is zero.
    return struct.pack('>BQBIII', TOP_LAYER, 0, kind, keypair,
                       chain_or_height, step_or_index)


def public_key_from_seeds(secret_seed, public_seed):
    require(len(secret_seed) == len(public_seed) == N, 'invalid seed length')
    prefix = hashlib.sha256(public_seed + bytes(64 - N))

    def node(addr, payload):
        state = prefix.copy()
        state.update(addr)
        state.update(payload)
        return state.digest()[:N]

    # Hold one unfinished node per height while constructing the top XMSS tree.
    pending = {}
    for leaf in range(1 << TOP_HEIGHT):
        endpoints = bytearray()
        for chain in range(WOTS_CHAINS):
            value = node(address(WOTS_PRF, leaf, chain, 0), secret_seed)
            for step in range(15):
                value = node(address(WOTS_HASH, leaf, chain, step), value)
            endpoints.extend(value)
        value = node(address(WOTS_PK, leaf, 0, 0), endpoints)
        index = leaf
        height = 0
        while index & 1:
            index >>= 1
            left = pending.pop(height)
            height += 1
            value = node(address(TREE, 0, height, index), left + value)
        pending[height] = value
    require(set(pending) == {TOP_HEIGHT}, 'incomplete top tree')
    return public_seed + pending[TOP_HEIGHT]


class DescriptorMismatch(ValueError):
    pass


def checked_descriptor_key(secret_seed, descriptor):
    require(len(descriptor) == 2 * N, 'invalid public descriptor length')
    rebuilt = public_key_from_seeds(secret_seed, descriptor[:N])
    if not hmac.compare_digest(rebuilt, descriptor):
        raise DescriptorMismatch('reconstructed public key differs from enrollment')
    return rebuilt


def changed(data, index):
    return data[:index] + bytes([data[index] ^ 1]) + data[index + 1:]


def timed(function, *args):
    start = time.thread_time_ns()
    result = function(*args)
    return result, time.thread_time_ns() - start


def require_mismatch(secret_seed, descriptor):
    try:
        checked_descriptor_key(secret_seed, descriptor)
    except DescriptorMismatch:
        return
    raise RuntimeError('damaged descriptor or secret passed the restore check')


def enroll(method):
    with oqs.Signature(method) as signer:
        public = bytes(signer.generate_keypair())
        secret = bytes(signer.export_secret_key())
    require(len(public) == 2 * N and len(secret) == 4 * N, 'unexpected stock sizes')
    require(secret[2 * N:] == public, 'stock secret layout differs')
    return public, secret


def payment_trial(method, label, fixture, restored_secret, enrolled_public):
    message = hashlib.sha256(f'Sitoshi disposable SLH payment/{fixture}/{label}'.encode()).digest()
    with oqs.Signature(method, secret_key=restored_secret) as signer:
        signature, sign_ns = timed(signer.sign, message)
    with oqs.Signature(method) as verifier:
        require(verifier.verify(message, signature, enrolled_public), label + ' payment rejected')
        require(not verifier.verify(changed(message, 0), signature, enrolled_public),
                label + ' accepted a different payment')
    return {'signature_bytes': len(signature), 'sign_thread_ns': sign_ns,
            'enrollment_key_verified': True, 'changed_payment_rejected': True}


def fixture_trial(method, fixture):
    public, original = enroll(method)
    descriptor_secret = original[:N]
    standalone = original[:N] + public[:N]
    exact = original[:3 * N]

    pk_descriptor, descriptor_ns = timed(checked_descriptor_key, descriptor_secret, public)
    # Enrollment data enters this branch only after public-key reconstruction.
    pk_standalone, standalone_ns = timed(public_key_from_seeds, standalone[:N], standalone[N:])
    require(pk_standalone == public, 'standalone backup reconstructed another key')
    pk_exact, exact_ns = timed(public_key_from_seeds, exact[:N], exact[2 * N:])
    exact_secret = exact[:2 * N] + pk_exact
    require(exact_secret == original, '48-byte control failed byte-exact recovery')

    descriptor_prf, standalone_prf = os.urandom(N), os.urandom(N)
    require(len({descriptor_prf, standalone_prf, original[N:2 * N]}) == 3,
            'trial failed to exercise distinct randomization keys')
    recovered = {
        'descriptor_assisted': descriptor_secret + descriptor_prf + pk_descriptor,
        'standalone': standalone[:N] + standalone_prf + pk_standalone,
        'exact_key_control': exact_secret,
    }
    payments = {label: payment_trial(method, label, fixture, sk, public)
                for label, sk in recovered.items()}
    require_mismatch(changed(descriptor_secret, 0), public)
    require_mismatch(descriptor_secret, changed(public, 0))
    require_mismatch(descriptor_secret, changed(public, N))
    return {'fixture': fixture, 'enrolled_public_sha256': hashlib.sha256(public).hexdigest(),
            'backup_bytes': {'descriptor_assisted_secret': len(descriptor_secret),
                             'required_public_descriptor': len(public),
                             'standalone': len(standalone), 'exact_control': len(exact)},
            'root_rebuild_thread_ns': {'descriptor_assisted': descriptor_ns,
                                       'standalone': standalone_ns, 'exact_control': exact_ns},
            'payments': payments, 'exact_secret_match': True,
            'damaged_fields_rejected': ['secret_seed', 'descriptor_public_seed', 'descriptor_root']}


def main():
    method = select_method()
    rows = [fixture_trial(method, i) for i in range(2)]
    require(rows[0]['enrolled_public_sha256'] != rows[1]['enrolled_public_sha256'],
            'stock enrollments repeated a public key')
    print(json.dumps({'status': 'PASS', 'method': method, 'machine': platform.machine(),
                      'liboqs': oqs.oqs_version(), 'rows': rows,
                      'scope': 'Backup payload bytes exclude framing and authentication. The 16-byte case requires the full enrolled public key. Compact restores use fresh OS entropy. Thread CPU times cover this host. These checks establish interoperability for the tested keys. They do not establish a security reduction for repeated SK.prf replacement, FIPS validation of the backup procedure, device leakage bounds or Bitcoin transaction acceptance.'}, sort_keys=True))


if __name__ == '__main__':
    main()
