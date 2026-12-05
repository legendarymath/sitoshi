"""Test a prefunded stateless recovery branch for a wallet using SIT-BIP-0413.

Council evidence relevant to wallet selection

* BIP-360/P2MR supplies a script-tree commitment. Turn 735 distinguishes a
  branch backup from the signing material needed to satisfy that branch.
* ML-DSA-44 and SLH-DSA-SHA2-128s are the council's adopted stateless
  candidates. They give the recovery branch module-lattice and hash-based
  assumptions respectively. Turn 945 bounds the tested ML-DSA hint codec.
  Turn 966 demonstrates streamed SLH verification. Neither measures signing
  on the wallet that would hold this backup.
* Falcon-padded-512 has a compact witness. Turn 1006 measures transport and
  verification on x86_64. Signing leakage, device RAM and FN-DSA conformance
  remain open. It is excluded from this recovery-key comparison.
* XMSS/LMS and their one-time signing components require leaf-use discipline.
  Restoring an old signing counter is an unsafe recovery procedure. This test
  exports and restores a stateless secret key and never calls an OTS signer.
* The tested two-input HORS STARK produced 578,212 proof bytes. It aggregates
  authorization evidence and supplies no recovery credential for a lost branch.
* Two-phase commit/reveal relies on a timely prior commitment. Hourglass limits
  exposed-key outflow. Neither establishes which of two holders of a raw
  exposed P2PK secret is the historical owner. The separate branch below must
  already be in the funded output and cannot retrofit an existing coin.
* A Schnorr-plus-PQ hybrid requires both credentials under an AND policy.
  This experiment uses an OR policy. Compromise of either spend branch is
  sufficient to spend, so recovery-key storage matters from funding onward.
* For OP_CAT vaults the supplied matrix has no standalone adoption verdict.
  The Turn 966 SLH streaming calculation does not demonstrate an executable
  vault, its full witness, or a hardware signing budget. No verdict is inferred.

Experiment boundary

The primary branch is an opaque commitment. Turn 1004 supplies the observed
stranding case. This module takes the resulting UTXO state as input. It tests
key restoration, membership and independent authorization with real liboqs.
The statement and leaf descriptors use local fixture domains. No Bitcoin
interpreter, BIP-360 sighash, R6 validator or consensus opcode is simulated.
The byte report counts only the named components, excluding transaction bytes,
script bytes and control headers. The added sibling is relative to funding the
same primary leaf alone. Fresh random key material stays in process memory.
"""

import hashlib
import json
import os
import platform
import statistics
import struct
import time
from dataclasses import dataclass, replace
from pathlib import Path

import oqs


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def compact_size(n):
    if n < 0:
        raise ValueError('negative size')
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def item(data):
    return compact_size(len(data)) + data


def branch(left, right):
    if len(left) != 32 or len(right) != 32:
        raise ValueError('branch requires two hash words')
    return tagged('TapBranch', b''.join(sorted((left, right))))


PRIMARY = tagged('Sitoshi/fixture/primary', b'opaque enrolled OTS policy')
OWNER = sha(b'owner funding fixture') + struct.pack('<I', 0)
ANCHOR = sha(b'anchor funding fixture') + struct.pack('<I', 1)
DESTINATION = b'\x00\x20' + sha(b'payment destination fixture')


@dataclass(frozen=True)
class Payment:
    outpoint: bytes
    value: int
    destination: bytes
    sequence: int = 0xfffffffd
    locktime: int = 0


def recovery_leaf(profile_id, public_key):
    return tagged('Sitoshi/fixture/recovery', item(profile_id.encode('ascii')) + sha(public_key))


def message(payment, prev_value, root):
    # Exactly one input and one output. Input amount and enrolled root come
    # from the verifier's UTXO view. The backup signer chooses a fresh fee.
    if len(payment.outpoint) != 36 or not 0 < payment.value <= prev_value:
        raise ValueError('invalid fixture payment')
    body = (struct.pack('<I', 2) + payment.outpoint + struct.pack('<Q', prev_value)
            + root + struct.pack('<IIQ', payment.sequence, payment.locktime, payment.value)
            + item(payment.destination))
    return tagged('Sitoshi/fixture/recovery-payment/v1', body)


def accepts(verifier, coins, payment, profile_id, public_key, sibling, signature):
    coin = coins.get(payment.outpoint)
    if coin is None or len(sibling) != 32:
        return False
    prev_value, enrolled_root = coin
    if branch(recovery_leaf(profile_id, public_key), sibling) != enrolled_root:
        return False
    digest = message(payment, prev_value, enrolled_root)
    return bool(verifier.verify(digest, signature, public_key))


def require(ok, explanation):
    if not ok:
        raise AssertionError(explanation)


def mechanism(profile_id):
    aliases = {
        'ML-DSA-44': ('mldsa44',),
        'SLH-DSA-SHA2-128s': ('slhdsapuresha2128s', 'slhdsasha2128s'),
    }
    enabled = {''.join(c for c in name.lower() if c.isalnum()): name
               for name in oqs.get_enabled_sig_mechanisms()}
    for alias in aliases[profile_id]:
        if alias in enabled:
            return enabled[alias]
    raise RuntimeError(f'required profile unavailable: {profile_id}')


def exercise(profile_id):
    alg = mechanism(profile_id)
    with oqs.Signature(alg) as original:
        public_key = original.generate_keypair()
        backup = bytes(original.export_secret_key())
    leaf = recovery_leaf(profile_id, public_key)
    root = branch(PRIMARY, leaf)
    amount = 100_000
    owner_coin = (amount, root)
    before = {OWNER: owner_coin, ANCHOR: (20_000, sha(b'anchor policy'))}
    after = dict(before)
    del after[ANCHOR]
    payment = Payment(OWNER, 98_000, DESTINATION)
    digest = message(payment, amount, root)
    sign_samples = []
    verify_samples = []

    with oqs.Signature(alg, secret_key=backup) as restored, oqs.Signature(alg) as verifier:
        for _ in range(5):
            start = time.thread_time_ns()
            signature = restored.sign(digest)
            sign_samples.append(time.thread_time_ns() - start)
            start = time.thread_time_ns()
            accepted = accepts(verifier, after, payment, profile_id, public_key, PRIMARY, signature)
            verify_samples.append(time.thread_time_ns() - start)
            require(accepted, 'restored key must authorize the surviving owner coin')

        def check(view=after, pay=payment, scheme=profile_id, pk=public_key,
                  sibling=PRIMARY, sig=signature):
            return accepts(verifier, view, pay, scheme, pk, sibling, sig)

        require(check(view=before), 'unrelated anchor presence changed authorization')
        other_outpoint = sha(b'another funding fixture') + struct.pack('<I', 0)
        changed_fee = replace(payment, value=payment.value - 500)
        with oqs.Signature(alg) as another_wallet:
            another_pk = another_wallet.generate_keypair()
            wrong_signature = another_wallet.sign(digest)
        controls = {
            'owner_already_spent': check(view={}),
            'old_primary_only_enrollment': check(view={OWNER: (amount, PRIMARY)}),
            'other_coin_with_identical_policy': check(view={other_outpoint: owner_coin},
                                                       pay=replace(payment, outpoint=other_outpoint)),
            'changed_fee_with_old_signature': check(pay=changed_fee),
            'changed_recipient': check(pay=replace(payment, destination=b'\x51')),
            'changed_sequence': check(pay=replace(payment, sequence=0xffffffff)),
            'changed_locktime': check(pay=replace(payment, locktime=1)),
            'wrong_spent_amount': check(view={OWNER: (amount + 1, root)}),
            'wrong_sibling': check(sibling=sha(b'other primary')),
            'missing_sibling': check(sibling=b''),
            'wrong_profile_descriptor': check(scheme='other'),
            'substituted_public_key': check(pk=another_pk),
            'different_backup_signs_for_enrolled_key': check(sig=wrong_signature),
        }
        for label, accepted in controls.items():
            require(not accepted, 'unexpected acceptance: ' + label)
        new_signature = restored.sign(message(changed_fee, amount, root))
        require(check(pay=changed_fee, sig=new_signature), 'restored wallet could not change fee')

    require(len(public_key) == {'ML-DSA-44': 1312, 'SLH-DSA-SHA2-128s': 32}[profile_id],
            'unexpected public key profile')
    require(len(signature) == {'ML-DSA-44': 2420, 'SLH-DSA-SHA2-128s': 7856}[profile_id],
            'unexpected signature profile')
    return {
        'profile': profile_id, 'oqs_mechanism': alg, 'public_enrollment_root': root.hex(),
        'original_signer_closed_before_recovery': True, 'anchor_absent_at_recovery': ANCHOR not in after,
        'fresh_fee_payment_verified': True, 'negative_controls_rejected': sorted(controls),
        'signature_bytes': len(signature), 'public_key_bytes': len(public_key),
        'compactsize_framed_public_key_and_signature_bytes': len(item(public_key)) + len(item(signature)),
        'extra_primary_membership_payload_bytes': len(leaf), 'recovery_sibling_payload_bytes': len(PRIMARY),
        'restored_secret_key_bytes_excluding_backup_envelope': len(backup),
        'sign_thread_ns': sign_samples, 'membership_and_verify_thread_ns': verify_samples,
        'median_sign_thread_ns': statistics.median(sign_samples),
        'median_membership_and_verify_thread_ns': statistics.median(verify_samples),
    }


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    results = [exercise(name) for name in ('ML-DSA-44', 'SLH-DSA-SHA2-128s')]
    print(json.dumps({'status': 'PASS', 'profiles': results, 'cpu': core,
                      'machine': platform.machine(), 'liboqs': oqs.oqs_version(),
                      'source_sha256': sha(Path(__file__).read_bytes()).hex(),
                      'scope': 'Prefunded two-leaf policy fixture and restored liboqs key. Host thread timings include Python. A distinct stateless secret and branch backup must survive. Physical device, full transaction weight, Core acceptance and independent R6 veto review remain open.'},
                     sort_keys=True))


if __name__ == '__main__':
    main()
