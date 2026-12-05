"""Check a restricted P2MR receiving policy before a wallet displays an address.

Target: BIP 360 v0.12.1 and the council's proposed 0xc2 leaf version. The
wallet has already enrolled the digest of an exact, audited leaf. Activation
state and the enrolled digest are trusted local inputs. The coordinator supplies
only the proposed scriptPubKey. This module checks tree construction. Script
execution, chain deployment detection and the transaction sighash belong to
other components. The liboqs samples below measure serialization only.

The public test constants come from bitcoin/bips, file
bip-0360/ref-impl/common/tests/data/p2mr_construction.json, vectors
p2mr_single_leaf_script_tree and p2mr_different_version_leaves.
"""

import hashlib
import hmac
import json
import struct
from dataclasses import dataclass

import oqs


P2MR_PREFIX = bytes.fromhex('5220')
TAPSCRIPT = 0xc0
SITOSHI_LEAF = 0xc2
OP_RETURN = bytes.fromhex('6a')


def compact_size(n):
    if not 0 <= n <= 0xffffffffffffffff:
        raise ValueError('CompactSize out of range')
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def field(data):
    return compact_size(len(data)) + data


def tagged(tag, data):
    prefix = hashlib.sha256(tag.encode('ascii')).digest()
    return hashlib.sha256(prefix + prefix + data).digest()


def leaf(version, script):
    if not 0 <= version <= 254 or version & 1:
        raise ValueError('expected an even leaf version')
    return tagged('TapLeaf', bytes([version]) + field(script))


def branch(left, right):
    if len(left) != 32 or len(right) != 32:
        raise ValueError('expected two node hashes')
    return tagged('TapBranch', min(left, right) + max(left, right))


def opening_root(script, control):
    # Inclusion only. A matching root says nothing about script execution.
    if not control or not control[0] & 1:
        raise ValueError('invalid P2MR control byte')
    path = control[1:]
    if len(path) % 32 or len(path) > 128 * 32:
        raise ValueError('invalid P2MR path length')
    node = leaf(control[0] & 0xfe, script)
    for start in range(0, len(path), 32):
        node = branch(node, path[start:start + 32])
    return node


DISABLED_SIBLING = leaf(TAPSCRIPT, OP_RETURN)
ACTIVE_CONTROL = bytes([SITOSHI_LEAF | 1]) + DISABLED_SIBLING


@dataclass(frozen=True)
class ReceivePolicy:
    # Provision this from the wallet's approved script compiler. Enrolling a
    # digest supplied by the transaction coordinator defeats the policy.
    enrolled_leaf_hash: bytes

    def __post_init__(self):
        if type(self.enrolled_leaf_hash) is not bytes or len(self.enrolled_leaf_hash) != 32:
            raise ValueError('expected an enrolled leaf digest')

    def program(self):
        return P2MR_PREFIX + branch(self.enrolled_leaf_hash, DISABLED_SIBLING)

    def accepts_deposit(self, script_pubkey, *, p2mr_active, sitoshi_leaf_active):
        if not (p2mr_active and sitoshi_leaf_active):
            return False
        return hmac.compare_digest(script_pubkey, self.program())

    def matches_active_opening(self, script, control):
        return (control == ACTIVE_CONTROL and
                hmac.compare_digest(leaf(SITOSHI_LEAF, script), self.enrolled_leaf_hash))


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def upstream_controls():
    # Expected output roots and sibling bytes are independent public constants.
    decode = bytes.fromhex
    single = decode('20b617298552a72ade070667e86ca63b8f5789a9fe8731ef91202a91c9f3459007ac')
    single_root = decode('c525714a7f49c28aedbbba78c005931a81c234b2f6c99a73e4d06082adc8bf2b')
    check(opening_root(single, b'\xc1') == single_root, 'upstream depth zero')
    mixed_root = decode('6c2dc106ab816b73f9d07e3cd1ef2c8c1256f519748e0813e4edd2405d277bef')
    left = decode('20387671353e273264c495656e27e39ba899ea8fee3bb69fb2a680e22093447d48ac')
    right = decode('06424950333431')
    left_path = decode('c1f224a923cd0021ab202ab139cc56802ddb92dcfc172b9212261a539df79a112a')
    right_path = decode('fb8ad69ec7cf41c2a4001fd1f738bf1e505ce2277acdcaa63fe4765192497f47a7')
    check(opening_root(left, left_path) == mixed_root, 'upstream left opening')
    check(opening_root(right, right_path) == mixed_root, 'upstream right opening')
    for malformed in (b'', b'\xc0' + bytes(32), b'\xc1\x00', b'\xc1' + bytes(129 * 32)):
        try:
            opening_root(left, malformed)
        except ValueError:
            continue
        raise AssertionError('accepted malformed control')
    return ['p2mr_single_leaf_script_tree', 'p2mr_different_version_leaves']


def policy_controls():
    # Opaque construction fixture, deliberately outside the consensus script
    # interpreter. No claim that these fixture bytes authorize a spend.
    script = b'Sitoshi receive-policy test leaf'
    enrolled = leaf(SITOSHI_LEAF, script)
    policy = ReceivePolicy(enrolled)
    program = policy.program()
    enabled = dict(p2mr_active=True, sitoshi_leaf_active=True)
    check(policy.accepts_deposit(program, **enabled), 'intended deposit')
    for p2mr, extension in ((False, False), (True, False), (False, True)):
        check(not policy.accepts_deposit(program, p2mr_active=p2mr, sitoshi_leaf_active=extension), 'activation gate')
    other_programs = {
        'depth_zero': P2MR_PREFIX + enrolled,
        'different_active_leaf': ReceivePolicy(leaf(SITOSHI_LEAF, script + b'!')).program(),
        'different_leaf_version': P2MR_PREFIX + branch(leaf(TAPSCRIPT, script), DISABLED_SIBLING),
        'unapproved_sibling': P2MR_PREFIX + branch(enrolled, leaf(TAPSCRIPT, b'\x51')),
        'different_witness_version': b'\x51' + program[1:],
        'trailing_byte': program + b'\x00',
    }
    for name, candidate in other_programs.items():
        check(not policy.accepts_deposit(candidate, **enabled), name)
    disabled_control = bytes([TAPSCRIPT | 1]) + enrolled
    check(P2MR_PREFIX + opening_root(script, ACTIVE_CONTROL) == program, 'active opening')
    check(P2MR_PREFIX + opening_root(OP_RETURN, disabled_control) == program, 'disabled sibling opening')
    check(policy.matches_active_opening(script, ACTIVE_CONTROL), 'approved active opening')
    check(not policy.matches_active_opening(OP_RETURN, disabled_control), 'disabled leaf used as active')
    check(not policy.matches_active_opening(script, bytes([SITOSHI_LEAF | 1])), 'missing sibling')
    check(not policy.matches_active_opening(script + b'!', ACTIVE_CONTROL), 'substituted active script')
    return {'test_script_hex': script.hex(), 'enrolled_leaf_hash': enrolled.hex(),
            'scriptPubKey': program.hex(), 'active_control_hex': ACTIVE_CONTROL.hex(),
            'rejected_deposit_variants': list(other_programs),
            'serialized_txout_B': len(struct.pack('<Q', 100000) + field(program))}


def framed_samples():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    profiles = [('ML-DSA-44',), ('Falcon-padded-512',),
                ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')]
    rows = []
    for aliases in profiles:
        name = next((alias for alias in aliases if alias in enabled), None)
        if name is None:
            raise RuntimeError(f'required profile missing: {aliases}')
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            message = tagged('Sitoshi/FramingSample', name.encode('ascii'))
            sig = signer.sign(message)
            check(signer.verify(message, sig, pk), name + ' signature')
        # Individually length-prefixed fields. Excludes item count, script,
        # Schnorr fields, and the rest of the transaction. No sighash flag.
        operands = field(pk) + field(sig)
        depth_one = operands + field(ACTIVE_CONTROL)
        depth_zero = operands + field(ACTIVE_CONTROL[:1])
        delta = len(depth_one) - len(depth_zero)
        check(delta == len(DISABLED_SIBLING), name + ' path framing')
        rows.append({'liboqs_profile': name, 'pk_B': len(pk), 'signature_B': len(sig),
                     'framed_pk_and_signature_B': len(operands),
                     'framed_depth_one_control_B': len(field(ACTIVE_CONTROL)),
                     'extra_witness_B_vs_depth_zero': delta})
    return rows


if __name__ == '__main__':
    report = {'upstream_vectors': upstream_controls(), 'receive_policy': policy_controls(),
              'wire_samples': framed_samples(),
              'scope': 'Wallet funding policy and serialized fields. Activation flags are fixture inputs. No chain spend, hardware signing or consensus interpreter is exercised.'}
    print(json.dumps(report, indent=2))
    print('PASS P2MR construction, receive policy and liboqs framing')
