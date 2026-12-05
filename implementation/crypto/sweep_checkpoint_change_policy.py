"""Test the change-script policy a restored S8/S9/S10 signer authenticates.

Use an independently retained enrollment pin and one ML-DSA key shared by all
fixture profiles. A checkpoint carries the total remaining allowance. The
reviewer obtains output scripts and amounts from the stripped parent. All
fixture allocations divide exactly, isolating script recognition from rounding.
"""

import hashlib
import itertools
import json
import statistics
import struct
import time
from dataclasses import dataclass, replace

import oqs


ALG = 'ML-DSA-44'
MAX_MONEY = 21_000_000 * 100_000_000
POLICY_TAG = b'Sitoshi/research/change-policy/v1'
RECEIPT_TAG = b'Sitoshi/research/change-checkpoint/v1'


class Refused(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Refused(reason)


def digest(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = digest(tag)
    return digest(prefix + prefix + data)


def small_count(n):
    require(0 <= n < 253, 'fixture count')
    return bytes([n])


def field(data):
    return struct.pack('<I', len(data)) + data


def money(n):
    require(type(n) is int and 0 <= n <= MAX_MONEY, 'money range')
    return struct.pack('<Q', n)


def script(label):
    return b'\x00\x20' + digest(label)


@dataclass(frozen=True)
class Tx:
    inputs: tuple
    outputs: tuple

    def stripped(self):
        require(bool(self.inputs) and bool(self.outputs), 'empty transaction')
        parts = [struct.pack('<I', 2), small_count(len(self.inputs))]
        for prevout in self.inputs:
            require(len(prevout) == 36, 'outpoint width')
            parts.extend((prevout, b'\x00', b'\xfd\xff\xff\xff'))
        parts.append(small_count(len(self.outputs)))
        for amount, output_script in self.outputs:
            parts.extend((money(amount), small_count(len(output_script)), output_script))
        require(sum(amount for amount, _ in self.outputs) <= MAX_MONEY, 'output total')
        parts.append(bytes(4))
        return b''.join(parts)

    def txid_wire(self):
        return digest(digest(self.stripped()))

    def outpoint(self, index):
        require(0 <= index < len(self.outputs), 'output index')
        return self.txid_wire() + struct.pack('<I', index)


@dataclass(frozen=True)
class Enrollment:
    chain: bytes
    profile: bytes
    root: bytes
    root_amount: int
    fee_cap: int
    pubkey: bytes
    change_scripts: tuple

    def pin(self):
        require(len(self.root) == 36 and len(self.chain) == 32, 'enrollment identity')
        ordered = sorted(self.change_scripts)
        require(ordered and len(set(ordered)) == len(ordered), 'change inventory')
        require(all(0 < len(s) < 253 for s in ordered), 'script width')
        body = (self.chain + field(self.profile) + self.root + money(self.root_amount)
                + money(self.fee_cap) + field(self.pubkey) + small_count(len(ordered))
                + b''.join(field(s) for s in ordered))
        return tagged(POLICY_TAG, body)


class Reviewer:
    def __init__(self, enrollment, retained_pin):
        require(enrollment.pin() == retained_pin, 'enrollment pin')
        self.enrollment = enrollment
        self.pin = retained_pin

    def message(self, parent, encoded_total):
        return tagged(RECEIPT_TAG, self.pin + parent.txid_wire() + encoded_total)

    def root_total(self, parent):
        e = self.enrollment
        require(parent.inputs == (e.root,), 'funding outpoint')
        parent.stripped()
        fee = e.root_amount - sum(value for value, _ in parent.outputs)
        require(0 <= fee <= e.fee_cap, 'parent fee')
        return e.fee_cap - fee

    def issue(self, parent, signer):
        encoded = money(self.root_total(parent))
        signature = signer.sign(self.message(parent, encoded))
        require(signer.verify(self.message(parent, encoded), signature, self.enrollment.pubkey), 'issuer key')
        return encoded + signature

    def open(self, parent, receipt, verifier):
        require(len(receipt) == 8 + verifier.details['length_signature'], 'receipt width')
        encoded = receipt[:8]
        require(verifier.verify(self.message(parent, encoded), receipt[8:], self.enrollment.pubkey), 'checkpoint signature')
        total = int.from_bytes(encoded, 'little')
        require(total <= self.enrollment.fee_cap, 'checkpoint range')
        return total

    def fee(self, parent, child, total):
        child.stripped()
        eligible = [(i, value) for i, (value, spk) in enumerate(parent.outputs)
                    if spk in self.enrollment.change_scripts]
        denominator = sum(value for _, value in eligible)
        require(denominator > 0, 'no positive change')
        available = {}
        for index, value in eligible:
            share, remainder = divmod(total * value, denominator)
            require(remainder == 0, 'outside exact-division fixture')
            available[parent.outpoint(index)] = (value, share)
        require(len(set(child.inputs)) == len(child.inputs), 'duplicate input')
        require(all(p in available for p in child.inputs), 'ineligible input')
        input_value = sum(available[p][0] for p in child.inputs)
        budget = sum(available[p][1] for p in child.inputs)
        fee = input_value - sum(value for value, _ in child.outputs)
        require(0 <= fee <= budget, 'child fee')
        return fee


def must_refuse(label, reason, operation, controls):
    try:
        operation()
    except Refused as exc:
        if str(exc) != reason:
            raise AssertionError((label, reason, str(exc))) from exc
        controls.append(label)
        return
    raise AssertionError('unexpected acceptance: ' + label)


def payment(parent, indices, fee):
    inputs = tuple(parent.outpoint(i) for i in indices)
    value = sum(parent.outputs[i][0] for i in indices) - fee
    return Tx(inputs, ((value, script(b'child destination')),))


def main():
    a, b, recipient = (script(x) for x in (b'change A', b'change B', b'parent recipient'))
    funding = Tx((digest(b'fixture funding input') + bytes(4),), ((102_000, script(b'funding')),))
    parent = Tx((funding.outpoint(0),), ((15_000, a), (10_000, recipient), (60_000, b), (15_000, a)))
    controls = []
    rows = []
    with oqs.Signature(ALG) as issuer, oqs.Signature(ALG) as verifier:
        pk = issuer.generate_keypair()
        enrolled = Enrollment(digest(b'fixture chain'), b'exact-division sweep fixture', funding.outpoint(0),
                              102_000, 10_280, pk, (a, b))
        retained_pin = enrolled.pin()
        original = Reviewer(enrolled, retained_pin)
        restored = Reviewer(replace(enrolled, change_scripts=(b, a)), retained_pin)
        full_history = restored.root_total(parent)
        receipt = original.issue(parent, issuer)
        total = restored.open(parent, receipt, verifier)
        assert full_history == total == 8_280

        # Identical Bitcoin parent, provider key and residual. Only the set of
        # recognized change scripts differs between these two genuine receipts.
        subset = replace(enrolled, change_scripts=(a,))
        separate_enrollment = Reviewer(subset, subset.pin())
        other_receipt = separate_enrollment.issue(parent, issuer)
        assert separate_enrollment.open(parent, other_receipt, verifier) == total
        assert other_receipt[:8] == receipt[:8]
        must_refuse('same key, different change set', 'checkpoint signature',
                    lambda: restored.open(parent, other_receipt, verifier), controls)
        must_refuse('same key, opposite replay direction', 'checkpoint signature',
                    lambda: separate_enrollment.open(parent, receipt, verifier), controls)
        must_refuse('host substitutes enrollment on restore', 'enrollment pin',
                    lambda: Reviewer(subset, retained_pin), controls)
        must_refuse('duplicate script in enrollment', 'change inventory',
                    lambda: Reviewer(replace(enrolled, change_scripts=(a, b, a)), retained_pin), controls)
        reordered = Tx(parent.inputs, parent.outputs[::-1])
        assert reordered.txid_wire() != parent.txid_wire()
        must_refuse('reordered parent outputs', 'checkpoint signature',
                    lambda: restored.open(reordered, receipt, verifier), controls)
        must_refuse('modified total', 'checkpoint signature',
                    lambda: restored.open(parent, money(total + 1) + receipt[8:], verifier), controls)
        must_refuse('truncated receipt', 'receipt width', lambda: restored.open(parent, receipt[:-1], verifier), controls)
        foreign = replace(parent, inputs=(digest(b'other funding') + bytes(4),))
        must_refuse('issuer given unrelated funding', 'funding outpoint', lambda: original.issue(foreign, issuer), controls)

        # Values at vouts 0 and 3 are distinct coins paid to the same script.
        entitlement = {0: 1_380, 2: 5_520, 3: 1_380}
        for count in range(1, len(entitlement) + 1):
            for selected in itertools.combinations(entitlement, count):
                cap = sum(entitlement[i] for i in selected)
                child = payment(parent, selected, cap)
                assert restored.fee(parent, child, total) == original.fee(parent, child, full_history) == cap
                too_high = payment(parent, selected, cap + 1)
                must_refuse('one sat above ' + str(selected), 'child fee',
                            lambda: restored.fee(parent, too_high, total), controls)
                rows.append({'vouts': selected, 'accepted_fee_sat': cap})
        must_refuse('recipient counted as change', 'ineligible input',
                    lambda: restored.fee(parent, payment(parent, (1,), 0), total), controls)
        must_refuse('same outpoint twice', 'duplicate input',
                    lambda: restored.fee(parent, payment(parent, (0, 0), 0), total), controls)
        joint = payment(parent, tuple(entitlement), total)
        times = []
        for _ in range(101):
            start = time.thread_time_ns()
            recovered = restored.open(parent, receipt, verifier)
            reviewed = restored.fee(parent, joint, recovered)
            times.append(time.thread_time_ns() - start)
            assert reviewed == total

    print(json.dumps({'schema': 'sitoshi/sweep-checkpoint-change-policy/1', 'algorithm': ALG,
                      'parent_bytes': len(parent.stripped()), 'pin_bytes': len(retained_pin),
                      'receipt_bytes': len(receipt), 'receipt_total_sat': total, 'fee_boundaries': rows,
                      'negative_controls': controls, 'review_samples': len(times),
                      'median_restored_join_review_thread_ns': statistics.median(times),
                      'scope': 'Host liboqs, one pinned funding outpoint and an explicit finite script set. The enrollment pin must survive restoration independently of the host. Receipt verification and fee review use structured fixture transactions. Descriptor derivation, nonintegral allocation, production spend signing, chain membership and physical custody are outside this run.'}, sort_keys=True))


if __name__ == '__main__':
    main()
