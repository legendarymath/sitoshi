"""Compare two offline transports for the same fee review. Run with liboqs-python.

The trusted enrollment and review public key are provisioned independently on
all replicas. The dedicated receipt key is confined to the reviewed issuance
path by assumption. This experiment uses stripped native-v2 transaction bytes,
synthetic funding, and host signing. It does not invoke a production spend key.
"""
import hashlib
import json
import statistics
import struct
import time
from dataclasses import dataclass
from io import BytesIO

import oqs


ALG = 'ML-DSA-44'
CHANGE = bytes.fromhex('512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
PAYEE = bytes.fromhex('5120c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5')
ROOT = (hashlib.sha256(b'sitoshi/synthetic-funding/crossover/1').digest(), 0)
VALUE = 200000
CAP = 10280
MAX_MONEY = 21000000 * 100000000
SEQ = bytes.fromhex('fdffffff')
SIG_BYTES = 2420


class Refused(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Refused(reason)


def u64(n):
    return struct.pack('<Q', n)


def txid(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()


def enrollment(pk):
    fields = ROOT[0] + struct.pack('<I', ROOT[1]) + u64(VALUE) + u64(CAP) + CHANGE + PAYEE + pk
    return hashlib.sha256(b'Sitoshi/regtest/fee-review-enrollment/v1\0' + fields).digest()


def message(pin, parent_id, residual_bytes):
    return b'Sitoshi/wallet-only/parent-allowance/v1\0' + pin + parent_id + residual_bytes


@dataclass(frozen=True)
class Tx:
    inputs: tuple
    outputs: tuple

    def encode(self):
        parts = [struct.pack('<iB', 2, len(self.inputs))]
        for h, index in self.inputs:
            parts.extend((h, struct.pack('<I', index), b'\x00', SEQ))
        parts.append(bytes([len(self.outputs)]))
        for value, script in self.outputs:
            parts.extend((u64(value), bytes([len(script)]), script))
        return b''.join(parts) + bytes(4)


def decode(raw):
    require(len(raw) <= 4096, 'transaction size')
    f = BytesIO(raw)

    def take(n):
        data = f.read(n)
        require(len(data) == n, 'truncated transaction')
        return data

    def count():
        n = take(1)[0]
        require(1 <= n <= 32, 'fixture vector size')
        return n

    require(take(4) == struct.pack('<i', 2), 'version')
    inputs = []
    for _ in range(count()):
        inputs.append((take(32), int.from_bytes(take(4), 'little')))
        require(take(1) == b'\x00' and take(4) == SEQ, 'input framing')
    require(len(set(inputs)) == len(inputs), 'duplicate input')
    outputs = []
    for _ in range(count()):
        value = int.from_bytes(take(8), 'little')
        require(take(1) == bytes([34]), 'script length')
        script = take(34)
        require(value <= MAX_MONEY and script in (PAYEE, CHANGE), 'output policy')
        outputs.append((value, script))
    require(take(4) == bytes(4) and not f.read(1), 'transaction end')
    return Tx(tuple(inputs), tuple(outputs))


def change_shares(tx, residual):
    # Output-index order makes shares independent of the host's input ordering.
    # Differences of cumulative floors conserve the integer residual exactly.
    total = sum(v for v, script in tx.outputs if script == CHANGE)
    require(0 <= residual <= min(total, CAP), 'residual range')
    shares = {}
    prefix = previous = 0
    for i, (value, script) in enumerate(tx.outputs):
        if script == CHANGE:
            prefix += value
            boundary = residual * prefix // total if total else 0
            shares[i] = (value, boundary - previous)
            previous = boundary
    require(previous == residual, 'allocation')
    return shares


def review(tx, load_parent):
    value_in = allowance = 0
    for op in tx.inputs:
        if op == ROOT:
            value, share = VALUE, CAP
        else:
            shares = load_parent(op[0])
            require(op[1] in shares, 'ineligible output')
            value, share = shares[op[1]]
        value_in += value
        allowance += share
    require(value_in <= MAX_MONEY and allowance <= CAP, 'input range')
    fee = value_in - sum(v for v, _ in tx.outputs)
    require(0 <= fee <= allowance, 'fee outside allowance')
    change_value = sum(v for v, s in tx.outputs if s == CHANGE)
    return fee, min(allowance - fee, change_value)


def source(table, h):
    require(h in table, 'missing parent')
    return table[h]


def from_history(raw, history):
    cache = {}
    visited = set()

    def load(h):
        if h not in cache:
            require(h not in visited and len(visited) < 128, 'history bound')
            visited.add(h)
            parent = source(history, h)
            require(txid(parent) == h, 'parent txid')
            tx = decode(parent)
            _, residual = review(tx, load)
            cache[h] = change_shares(tx, residual)
        return cache[h]

    result = review(decode(raw), load)
    return result, sum(len(history[h]) for h in visited)


def from_receipts(raw, packets, pk, pin, verifier):
    require(enrollment(pk) == pin, 'enrollment')
    cache = {}
    transferred = 0

    def load(h):
        nonlocal transferred
        if h not in cache:
            parent, cert = source(packets, h)
            require(txid(parent) == h, 'parent txid')
            require(len(cert) == 8 + SIG_BYTES, 'receipt length')
            require(verifier.verify(message(pin, h, cert[:8]), cert[8:], pk), 'receipt signature')
            cache[h] = change_shares(decode(parent), int.from_bytes(cert[:8], 'little'))
            transferred += len(parent) + len(cert)
        return cache[h]

    result = review(decode(raw), load)
    return result, transferred, len(cache)


def issue(raw, packets, pk, pin, sk):
    # A replica has the trusted enrollment and the same dedicated receipt key.
    # No previous ledger, transaction history, or caller-supplied allowance.
    with oqs.Signature(ALG) as verifier:
        (fee, residual), _, _ = from_receipts(raw, packets, pk, pin, verifier)
    body = u64(residual)
    msg = message(pin, txid(raw), body)
    with oqs.Signature(ALG, secret_key=sk) as signer:
        sig = signer.sign(msg)
    require(len(sig) == SIG_BYTES, 'provider signature length')
    with oqs.Signature(ALG) as verifier:
        require(verifier.verify(msg, sig, pk), 'issued receipt')
    return (raw, body + sig), fee


def payment(op, value, fee):
    return Tx((op,), ((value - fee, PAYEE),)).encode()


def median_ms(fn):
    fn()
    samples = []
    for _ in range(21):
        start = time.perf_counter_ns()
        fn()
        samples.append(time.perf_counter_ns() - start)
    return round(statistics.median(samples) / 1000000, 4)


def refusal(fn, reason):
    try:
        fn()
    except Refused as err:
        assert str(err) == reason, (err, reason)
        return reason
    raise AssertionError('accepted case requiring refusal: ' + reason)


def main():
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
    pin = enrollment(pk)
    op, value = ROOT, VALUE
    packets, history = {}, {}
    crossover = None
    rows = []
    with oqs.Signature(ALG) as verifier:
        for depth in range(1, 65):
            value -= 101
            raw = Tx((op,), ((100, PAYEE), (value, CHANGE))).encode()
            packet, paid = issue(raw, packets, pk, pin, sk)
            assert paid == 1
            h = txid(raw)
            history[h] = raw
            packets = {h: packet}
            op = (h, 1)
            child = payment(op, value, CAP - depth)
            full = lambda: from_history(child, history)
            short = lambda: from_receipts(child, packets, pk, pin, verifier)
            (fee, remaining), full_bytes = full()
            result, receipt_bytes, checks = short()
            assert result == (fee, remaining) == (CAP - depth, 0) and checks == 1
            if crossover is None and receipt_bytes < full_bytes:
                crossover = depth
            if depth in (1, 8, 16, 32, 64) or depth == crossover:
                rows.append(dict(depth=depth, history_bytes=full_bytes, receipt_bytes=receipt_bytes,
                                 history_median_ms=median_ms(full), receipt_median_ms=median_ms(short)))

        split_fee = 13
        left = value // 3
        right = value - left - split_fee
        split = Tx((op,), ((left, CHANGE), (right, CHANGE))).encode()
        split_packet, paid = issue(split, packets, pk, pin, sk)
        assert paid == split_fee
        h = txid(split)
        history[h] = split
        sibling_packets = {h: split_packet}
        available = CAP - 64 - split_fee
        left_budget = available * left // (left + right)
        right_budget = available - left_budget
        branches = []
        checks = {}
        for index, (amount, budget) in enumerate(((left, left_budget), (right, right_budget))):
            raw = payment((h, index), amount, budget)
            assert from_history(raw, history)[0] == (budget, 0)
            _, fee = issue(raw, sibling_packets, pk, pin, sk)
            branches.append(fee)
            over = payment((h, index), amount, budget + 1)
            checks['branch_' + str(index) + '_over'] = refusal(
                lambda: issue(over, sibling_packets, pk, pin, sk), 'fee outside allowance')
        assert sum(branches) + split_fee + 64 == CAP
        joined = Tx(((h, 1), (h, 0)), ((left + right - available, PAYEE),)).encode()
        joined_result, joined_bytes, joined_checks = from_receipts(joined, sibling_packets, pk, pin, verifier)
        assert joined_checks == 1 and joined_result == from_history(joined, history)[0] == (available, 0)
        assert joined_bytes == len(split_packet[0]) + len(split_packet[1])
        joined_over = Tx(((h, 0), (h, 1)), ((left + right - available - 1, PAYEE),)).encode()
        checks['joined_over'] = refusal(lambda: issue(joined_over, sibling_packets, pk, pin, sk), 'fee outside allowance')
        parent, cert = split_packet
        changed = u64(available + 1) + cert[8:]
        checks['changed_allowance'] = refusal(lambda: issue(joined, {h: (parent, changed)}, pk, pin, sk), 'receipt signature')
        checks['swapped_receipt'] = refusal(lambda: issue(joined, {h: (parent, packet[1])}, pk, pin, sk), 'receipt signature')
        checks['changed_parent'] = refusal(lambda: issue(joined, {h: (parent[:-1], cert)}, pk, pin, sk), 'parent txid')
        checks['missing_parent'] = refusal(lambda: issue(joined, {}, pk, pin, sk), 'missing parent')
        checks['wrong_enrollment'] = refusal(lambda: issue(joined, sibling_packets, pk, bytes(32), sk), 'enrollment')
        checks['duplicate_input'] = refusal(lambda: issue(Tx(((h, 0), (h, 0)), ((1, PAYEE),)).encode(), sibling_packets, pk, pin, sk), 'duplicate input')
    assert crossover is not None
    print(json.dumps(dict(schema='sitoshi/sweep-ancestry-receipt-crossover/1', liboqs=oqs.oqs_version(),
                          source_sha256=hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
                          first_smaller_depth=crossover, rows=rows, signed_receipt_bytes=len(cert),
                          split_branch_fees_sat=branches, compatible_fees_sat=64 + split_fee + sum(branches),
                          joined_alternative_fee_sat=joined_result[0], joined_parent_checks=joined_checks,
                          joined_parent_and_receipt_bytes=joined_bytes, refusals=checks,
                          scope='Incremental evidence payload only. Both transports exclude the child, common trusted enrollment and transport framing. Warm host timings include parsing and review. The receipt path trusts every replica holding the dedicated key to enforce the same issuance rule. Synthetic stripped transactions, one immutable funding root, no physical board or integrated spend signer.'), sort_keys=True))


if __name__ == '__main__':
    main()
