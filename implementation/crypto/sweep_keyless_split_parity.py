"""Wallet-only equal-share recovery fixture for SIT-BIP-0102/0103.

The enrolled input amount, available allowance and wallet change scripts are
trusted inputs. Recovery additionally requires the settled parent's txid from
an authenticated chain view. The ML-DSA message identifies this experiment.
"""
import hashlib
import json
import struct
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

import oqs


MAX_MONEY = 21_000_000 * 100_000_000
DOMAIN = b'Sitoshi/survey/keyless-split-test/v1\x00'
VERSION = struct.pack('<i', 2)
SEQUENCE = bytes.fromhex('fdffffff')
LOCKTIME = bytes(4)


def sha(data):
    return hashlib.sha256(data).digest()


def txid(raw):
    return sha(sha(raw))  # Internal byte order, as serialized in the next input.


CHANGE = tuple(b'\x51\x20' + sha(label) for label in (b'change A', b'change B'))
ROOT = sha(b'synthetic enrolled funding transaction') + struct.pack('<I', 3)


class Refusal(ValueError):
    pass


@dataclass(frozen=True)
class Credit:
    outpoint: bytes
    amount: int
    allowance: int


def stripped(parent, outputs):
    items = [struct.pack('<Q', value) + bytes([len(script)]) + script for value, script in outputs]
    return VERSION + b'\x01' + parent.outpoint + b'\x00' + SEQUENCE + bytes([len(items)]) + b''.join(items) + LOCKTIME


def decode(raw, parent):
    # Fixed native-input template. Each output contains a 34-byte witness program.
    header = VERSION + b'\x01' + parent.outpoint + b'\x00' + SEQUENCE + b'\x02'
    if len(parent.outpoint) != 36 or not 0 <= parent.allowance <= parent.amount <= MAX_MONEY:
        raise Refusal('enrollment')
    if len(raw) != len(header) + 86 + 4 or not raw.startswith(header) or raw[-4:] != LOCKTIME:
        raise Refusal('transaction template or prevout')
    values = []
    for offset in (len(header), len(header) + 43):
        value = struct.unpack_from('<Q', raw, offset)[0]
        script = raw[offset + 9:offset + 43]
        if raw[offset + 8] != 34 or script not in CHANGE:
            raise Refusal('change script')
        if not 0 < value <= MAX_MONEY:
            raise Refusal('output amount')
        values.append(value)
    return tuple(values)


def review(raw, parent):
    left, right = decode(raw, parent)
    fee = parent.amount - left - right
    if not 0 <= fee <= parent.allowance:
        raise Refusal('fee')
    if left != right:
        raise Refusal('unequal change')
    share, remainder = divmod(parent.allowance - fee, 2)
    if remainder:
        raise Refusal('indivisible allowance')
    return fee, (share, share)


def recover(raw, settled_id, parent):
    # Derive both child records again using only recovery inputs.
    if txid(raw) != settled_id:
        raise Refusal('settled parent identity')
    values = decode(raw, parent)
    paid = parent.amount - sum(values)
    if paid < 0 or paid > parent.allowance:
        raise Refusal('fee')
    if values[0] != values[1]:
        raise Refusal('unequal change')
    remaining = parent.allowance - paid
    per_child = remaining // 2
    if 2 * per_child != remaining:
        raise Refusal('indivisible allowance')
    return tuple(Credit(settled_id + struct.pack('<I', index), amount, per_child) for index, amount in enumerate(values))


def before_release(raw, parent, sign):
    fee, shares = review(raw, parent)
    return fee, shares, sign(DOMAIN + raw)


def decision(fn, *args):
    try:
        return 'accepted', fn(*args)
    except Refusal as exc:
        return str(exc), None


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def outputs(left, right):
    return ((left, CHANGE[0]), (right, CHANGE[1]))


def differential():
    counts = Counter()
    cells = Counter()
    for left in (1, 2, 99, 100):
        for delta in (-1, 0, 1, 2):
            right = left + delta
            if right < 1:
                continue
            for fee in range(-1, 12):
                for cap in range(min(16, left + right + fee) + 1):
                    parent = Credit(ROOT, left + right + fee, cap)
                    raw = stripped(parent, outputs(left, right))
                    identity = txid(raw)
                    signing, allocation = decision(review, raw, parent)
                    restoration, children = decision(recover, raw, identity, parent)
                    # Oracle enumerates feasible equal integer allocations.
                    solutions = [n for n in range(cap + 1) if fee >= 0 and left == right and n + n + fee == cap]
                    check((signing == 'accepted') == bool(solutions), 'review disagrees with allocation oracle')
                    check(restoration == signing, 'restore and review disagree')
                    counts[signing] += 1
                    if 0 <= fee <= cap:
                        cells[f'{"equal" if left == right else "unequal"}_{"odd" if (cap - fee) % 2 else "even"}'] += 1
                    if solutions:
                        check(allocation == (fee, (solutions[0], solutions[0])), 'wrong reviewed shares')
                        check(tuple(c.allowance for c in children) == allocation[1], 'wrong restored shares')
                        check(children[0].outpoint != children[1].outpoint, 'child identity collision')
    check(len(cells) == 4, 'missing parity combination')
    return dict(counts), dict(cells)


def provider_trial():
    calls = 0
    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
        public = signer.generate_keypair()

        def sign(message):
            nonlocal calls
            calls += 1
            return signer.sign(message)

        parent = Credit(ROOT, 100_000, 10_280)
        raw = stripped(parent, outputs(49_999, 49_999))
        fee, shares, signature = before_release(raw, parent, sign)
        check(verifier.verify(DOMAIN + raw, signature, public), 'parent signature')
        children = recover(raw, txid(raw), parent)
        check(tuple(c.allowance for c in children) == shares, 'signed split recovery')
        fees = [fee]
        residual = 0
        for child in children:
            # Spend this branch's complete share. The two grandchildren retain zero.
            value, rem = divmod(child.amount - child.allowance, 2)
            check(rem == 0, 'invalid branch fixture')
            branch = stripped(child, outputs(value, value))
            paid, _, sig = before_release(branch, child, sign)
            check(verifier.verify(DOMAIN + branch, sig, public), 'branch signature')
            fees.append(paid)
            residual += sum(c.allowance for c in recover(branch, txid(branch), child))
        check(sum(fees) + residual == parent.allowance, 'branch conservation')

        odd = Credit(ROOT, parent.amount, parent.allowance - 1)
        retained_calls = calls
        controls = [
            ('odd allowance only', raw, odd, 'indivisible allowance'),
            ('unequal outputs only', stripped(parent, outputs(49_998, 50_000)), parent, 'unequal change'),
            ('over cap', stripped(parent, outputs(40_000, 40_000)), parent, 'fee'),
            ('unrecognized change', stripped(parent, ((49_999, CHANGE[0]), (49_999, b'\x51\x20' + sha(b'other')))), parent, 'change script'),
            ('wrong enrolled index', raw, Credit(ROOT[:32] + bytes(4), parent.amount, parent.allowance), 'transaction template or prevout'),
            ('extra wire byte', raw + b'\x00', parent, 'transaction template or prevout'),
        ]
        for label, candidate, credit, reason in controls:
            check(decision(before_release, candidate, credit, sign)[0] == reason, label)
            check(decision(recover, candidate, txid(candidate), credit)[0] == reason, label + ' at restore')
        check(calls == retained_calls, 'provider called after refusal')
        check(decision(recover, raw, bytes(32), parent)[0] == 'settled parent identity', 'wrong settled txid')
        # An equal-value sibling change can use the same enrolled address.
        repeated = stripped(parent, ((49_999, CHANGE[0]), (49_999, CHANGE[0])))
        siblings = recover(repeated, txid(repeated), parent)
        check(siblings[0].outpoint != siblings[1].outpoint, 'repeated address merged siblings')
        limit = Credit(ROOT, MAX_MONEY, MAX_MONEY)
        largest = stripped(limit, outputs(MAX_MONEY // 2, MAX_MONEY // 2))
        check(review(largest, limit)[1] == tuple(c.allowance for c in recover(largest, txid(largest), limit)), 'money boundary')
        return {'fees_sat': fees, 'final_allowance_sat': residual, 'signature_bytes': len(signature), 'verified_signatures': retained_calls, 'refused_provider_calls': calls - retained_calls, 'refused_before_provider': [row[0] for row in controls]}


if __name__ == '__main__':
    counts, cells = differential()
    result = {'schema': 'sitoshi/keyless-split-parity/1', 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'decisions': counts, 'valid_fee_cases_by_shape': cells, 'provider_trial': provider_trial(), 'scope': 'Independent wallet fixture for one authenticated input and two enrolled change outputs. The provider signs a test-domain message. R6 integration, chain authentication, device-authorized rollover and physical signer qualification remain open.'}
    print(json.dumps(result, sort_keys=True))
