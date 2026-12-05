"""Fixed-cohort fee preflight for restored 0102 and 0103 signers.

Each signer needs the same independently authenticated enrollment hash. The
owner verifies the outpoints, scripts, values and total cap before pinning it.
The host may supply the manifest after recovery. A seed alone cannot recover
which manifest the owner approved. Concurrent enrollments are outside scope.

For any simultaneously confirmable set, input sets are pairwise disjoint.
Summing fee(tx) <= allowance(inputs(tx)) therefore gives total fees <= cap.
This profile admits only the original cohort. It assigns no credit to change.
The ML-DSA signatures below are detached fee-review receipts over synthetic
transactions. Spend authorization and the frozen consensus fixtures are separate.
"""
import hashlib
import json
import struct
from dataclasses import dataclass

import oqs


ALG = 'ML-DSA-44'
FORMATS = (b'0102', b'0103')
MAX_MONEY = 21_000_000 * 100_000_000
CAP = 10_280
MANIFEST = b'Sitoshi/regtest/fixed-cohort/enrollment/v1\x00'
RECEIPT = b'Sitoshi/regtest/fixed-cohort/fee-receipt/v1\x00'


def digest(data):
    return hashlib.sha256(data).digest()


def u64(n):
    return struct.pack('<Q', n)


def money(n):
    return type(n) is int and 0 <= n <= MAX_MONEY


@dataclass(frozen=True)
class Deposit:
    outpoint: bytes
    value: int
    script: bytes


@dataclass(frozen=True)
class Sweep:
    family: bytes
    inputs: tuple
    payment: int
    destination: bytes


class Refused(ValueError):
    pass


def enrollment(deposits, cap):
    rows = sorted(deposits, key=lambda row: row.outpoint)
    if not money(cap) or not 1 <= len(rows) <= 65535:
        raise Refused('manifest bounds')
    coins = {}
    wire = bytearray(MANIFEST + u64(cap) + struct.pack('<H', len(rows)))
    base, extra = divmod(cap, len(rows))
    for index, row in enumerate(rows):
        if len(row.outpoint) != 36 or row.outpoint in coins:
            raise Refused('manifest outpoint')
        share = base + int(index < extra)
        if not money(row.value) or row.value < share or not 1 <= len(row.script) <= 10000:
            raise Refused('manifest deposit')
        wire.extend(row.outpoint + u64(row.value) + struct.pack('<H', len(row.script)) + row.script)
        coins[row.outpoint] = (row.value, share)
    if sum(value for value, _ in coins.values()) > MAX_MONEY:
        raise Refused('manifest value sum')
    return bytes(wire), coins


def review(pin, deposits, cap, sweep):
    wire, coins = enrollment(deposits, cap)
    if digest(wire) != pin:
        raise Refused('enrollment pin')
    if sweep.family not in FORMATS or not 1 <= len(sweep.inputs) <= len(coins):
        raise Refused('request shape')
    if len(set(sweep.inputs)) != len(sweep.inputs):
        raise Refused('duplicate spend input')
    if any(op not in coins for op in sweep.inputs):
        raise Refused('outside cohort')
    if not money(sweep.payment) or len(sweep.destination) != 34:
        raise Refused('payment')
    fee = sum(coins[op][0] for op in sweep.inputs) - sweep.payment
    if not 0 <= fee <= sum(coins[op][1] for op in sweep.inputs):
        raise Refused('fee allowance')
    # One-output test envelope. The count and all input, amount and script
    # bytes are signed. No API accepts a host-supplied fee or signing digest.
    body = (RECEIPT + pin + sweep.family + struct.pack('<H', len(sweep.inputs))
            + b''.join(sweep.inputs) + u64(sweep.payment) + sweep.destination)
    return fee, body


def largest_compatible_total(candidates, order):
    # For each used-outpoint mask retain its largest attainable fee total.
    positions = {op: i for i, op in enumerate(order)}
    totals = {0: 0}
    for sweep, fee in candidates:
        mask = sum(1 << positions[op] for op in sweep.inputs)
        for used, total in tuple(totals.items()):
            if not used & mask:
                merged = used | mask
                totals[merged] = max(totals.get(merged, 0), total + fee)
    return max(totals.values())


def main():
    from dataclasses import replace

    destination = b'\x51\x20' + digest(b'payment')
    reused_script = b'\x51\x20' + digest(b'reused receive script')
    deposits = tuple(Deposit(digest(bytes([i])) + struct.pack('<I', 0), 100_000 + i, reused_script)
                     for i in range(12))
    wire, coins = enrollment(deposits, CAP)
    pin = digest(wire)
    order = tuple(sorted(coins))
    assert enrollment(deposits[::-1], CAP)[0] == wire
    shares = [coins[op][1] for op in order]
    assert shares == [857] * 8 + [856] * 4 and sum(shares) == CAP
    with oqs.Signature(ALG) as source:
        public = source.generate_keypair()
        secret = source.export_secret_key()

    def request(ops, family, fee):
        return Sweep(family, tuple(ops), sum(coins[op][0] for op in ops) - fee, destination)

    refusals = {}

    def require_refusal(label, expected, sweep, manifest=deposits, cap=CAP, trusted=pin):
        try:
            review(trusted, manifest, cap, sweep)
        except Refused as exc:
            assert str(exc) == expected, (label, str(exc))
            refusals[label] = expected
            return
        raise AssertionError('unexpected admission: ' + label)

    cases = []
    for i, op in enumerate(order):
        cases.append((i % 3, request((op,), FORMATS[i % 2], shares[i])))
    for width in (2, 3, 6, 12):
        for start in range(0, len(order), width):
            ops = order[start:start + width]
            share = sum(coins[op][1] for op in ops)
            for j, family in enumerate(FORMATS):
                cases.append(((start + j) % 3, request(ops, family, share - j)))
    signed = []
    counts = []
    with oqs.Signature(ALG) as verifier:
        for device in range(3):
            count = 0
            # Each restored provider gets the same wallet secret and trusted
            # pin. No device receives another device's signing history.
            with oqs.Signature(ALG, secret_key=secret) as signer:
                for index, (target, sweep) in enumerate(cases):
                    if target != device:
                        continue
                    fee, message = review(pin, deposits[::-1], CAP, sweep)
                    signature = signer.sign(message)
                    assert verifier.verify(message, signature, public)
                    family = FORMATS[1] if sweep.family == FORMATS[0] else FORMATS[0]
                    changed = replace(sweep, family=family)
                    assert not verifier.verify(review(pin, deposits, CAP, changed)[1], signature, public)
                    changed = replace(sweep, destination=b'\x51\x20' + digest(b'other payee'))
                    assert not verifier.verify(review(pin, deposits, CAP, changed)[1], signature, public)
                    changed = replace(sweep, payment=sweep.payment + 1)
                    assert not verifier.verify(review(pin, deposits, CAP, changed)[1], signature, public)
                    if len(sweep.inputs) > 1:
                        changed = replace(sweep, inputs=sweep.inputs[::-1])
                        assert not verifier.verify(review(pin, deposits, CAP, changed)[1], signature, public)
                    ceiling = sum(coins[op][1] for op in sweep.inputs)
                    require_refusal(f'one_over_{index}', 'fee allowance', request(sweep.inputs, sweep.family, ceiling + 1))
                    signed.append((sweep, fee))
                    count += 1
            counts.append(count)
    assert all(counts) and len(signed) == len(cases)
    # An independently computed fee total for the compatible singleton set
    # witnesses tightness using all three signers and both review formats.
    singles = [s for s, _ in signed if len(s.inputs) == 1]
    assert sorted(s.inputs[0] for s in singles) == list(order)
    assert sum(row.value for row in deposits) - sum(s.payment for s in singles) == CAP
    peak = largest_compatible_total(signed, order)
    assert peak == CAP
    control = singles[0]
    require_refusal('duplicate_input', 'duplicate spend input', replace(control, inputs=control.inputs * 2))
    require_refusal('unlisted_change', 'outside cohort', replace(control, inputs=(digest(b'change') + bytes(4),)))
    require_refusal('restored_without_pin', 'enrollment pin', control, trusted=None)
    require_refusal('host_changes_cap', 'enrollment pin', control, cap=CAP + 1)
    require_refusal('host_drops_deposit', 'enrollment pin', control, manifest=deposits[:-1])
    require_refusal('host_revalues', 'enrollment pin', control, manifest=(replace(deposits[0], value=101_000),) + deposits[1:])
    require_refusal('host_relabels_script', 'enrollment pin', control, manifest=(replace(deposits[0], script=destination),) + deposits[1:])
    require_refusal('host_duplicates_deposit', 'manifest outpoint', control, manifest=deposits + deposits[:1])
    print(json.dumps({'schema': 'sitoshi/fixed-cohort-fee-review/1', 'budget_sat': CAP,
                      'compatible_peak_sat': peak, 'attained_by_mixed_format_singletons': True,
                      'signatures_per_restored_provider': counts, 'deposits': len(deposits),
                      'manifest_bytes': len(wire), 'pin_bytes': len(pin), 'pin_hex': pin.hex(),
                      'one_sat_over_refusals': len(cases), 'other_refusals': {k: v for k, v in refusals.items() if not k.startswith('one_over_')},
                      'scope': 'Fixed authenticated outpoint cohort, one-output fee-review receipts, host liboqs. Pin provisioning, rolling enrollment, change spending, hardware and on-chain enforcement are outside the trial.'}, sort_keys=True))


if __name__ == '__main__':
    main()
