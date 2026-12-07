"""Measure funding-transaction transport for an offline signer. Run with Python 3 and liboqs-python."""
import hashlib
import json
import struct
from collections import Counter

import oqs


MAX_MONEY = 21_000_000 * 100_000_000
MAX_PARENT = 1_000_000
SEQUENCE = bytes.fromhex('fdffffff')
VERSION = struct.pack('<I', 2)
LOCKTIME = bytes(4)
GENERATOR_X = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
TAPROOT = b'\x51\x20' + GENERATOR_X


def check(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + u32(n)
    return b'\xff' + u64(n)


def serialized_script(script):
    return compact(len(script)) + script


def payment_output(amount, script):
    return u64(amount) + serialized_script(script)


class Feed:
    """Host transport fixture. Exposes only forward reads, including short reads."""
    def __init__(self, packets):
        self.packets = iter(packets)
        self.current = memoryview(b'')
        self.count = 0

    def read(self, n):
        while not self.current:
            packet = next(self.packets, None)
            if packet is None:
                return b''
            self.current = memoryview(packet)
        size = min(n, len(self.current), 97)
        data = self.current[:size].tobytes()
        self.current = self.current[size:]
        self.count += size
        return data


class ParentReader:
    def __init__(self, feed):
        self.feed = feed
        self.first_hash = hashlib.sha256()
        self.size = 0

    def take(self, n):
        check(0 <= n <= 256 and self.size + n <= MAX_PARENT, 'parent read bound')
        result = bytearray()
        while len(result) < n:
            data = self.feed.read(n - len(result))
            check(data, 'truncated parent')
            result.extend(data)
        self.first_hash.update(result)
        self.size += n
        return bytes(result)

    def integer(self):
        prefix = self.take(1)[0]
        if prefix < 253:
            return prefix
        width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 1 << 32)}[prefix]
        value = int.from_bytes(self.take(width), 'little')
        check(value >= minimum, 'noncanonical CompactSize')
        return value

    def script(self, destination=None):
        length = self.integer()
        check(length <= MAX_PARENT - self.size, 'script exceeds parent bound')
        if destination is not None:
            destination.update(compact(length))
        while length:
            chunk = self.take(min(256, length))
            if destination is not None:
                destination.update(chunk)
            length -= len(chunk)


def input_runs(refs, shared):
    runs = []
    for ref in refs:
        if shared and runs and runs[-1][-1][0] == ref[0] and runs[-1][-1][1] < ref[1]:
            runs[-1].append(ref)
        else:
            runs.append([ref])
    return runs


def read_parent(feed, run, amounts, scripts):
    reader = ParentReader(feed)
    reader.take(4)
    inputs = reader.integer()
    check(0 < inputs <= MAX_PARENT // 41, 'expected stripped funding transaction')
    for _ in range(inputs):
        reader.take(36)
        reader.script()
        reader.take(4)
    outputs = reader.integer()
    check(0 < outputs <= MAX_PARENT // 9, 'funding output count')
    selected = subtotal = parent_total = 0
    for index in range(outputs):
        encoded = reader.take(8)
        value = int.from_bytes(encoded, 'little')
        parent_total += value
        check(parent_total <= MAX_MONEY, 'funding amount exceeds MoneyRange')
        if selected < len(run) and index == run[selected][1]:
            amounts.update(encoded)
            reader.script(scripts)
            subtotal += value
            selected += 1
        else:
            reader.script()
    reader.take(4)
    check(selected == len(run), 'referenced vout absent')
    check(sha(reader.first_hash.digest()) == run[0][0], 'funding txid mismatch')
    return subtotal


def tap_digest(parts, output, index):
    tag = sha(b'TapSighash')
    # BIP341 epoch, SIGHASH_DEFAULT, version, locktime, four input commitments,
    # sha_outputs, key-path spend_type without annex, input index.
    return sha(tag + tag + b'\x00\x00' + VERSION + LOCKTIME + b''.join(parts)
               + sha(output) + b'\x00' + u32(index))


def authenticate(refs, shared, packets, paid, recipient):
    check(refs and len(set(refs)) == len(refs), 'duplicate or empty input list')
    prevouts, amounts, scripts, sequences = [hashlib.sha256() for _ in range(4)]
    feed = Feed(packets)
    total = 0
    runs = input_runs(refs, shared)
    for run in runs:
        for txid, index in run:
            prevouts.update(txid + u32(index))
            sequences.update(SEQUENCE)
        total += read_parent(feed, run, amounts, scripts)
        check(total <= MAX_MONEY, 'input total exceeds MoneyRange')
    check(feed.read(1) == b'', 'trailing funding bytes')
    check(0 <= paid <= total, 'spend exceeds authenticated input total')
    # All provisional hashes are local. Nothing reaches the signer until every parent passes.
    parts = tuple(h.digest() for h in (prevouts, amounts, scripts, sequences))
    output = payment_output(paid, recipient)
    return parts, tap_digest(parts, output, len(refs) - 1), total - paid, len(runs), feed.count


def fixtures(per_parent):
    bank, truth, groups = {}, {}, []
    for parent in range(64 // per_parent):
        label = b'sitoshi/funding-stream/' + u32(per_parent) + u32(parent)
        source = sha(label) + u32(0) + serialized_script(b'') + SEQUENCE
        # Every other output is selected. An unrelated long script tests streaming skips.
        outputs = [(17, b'\x6a' + bytes(252))]
        for j in range(per_parent):
            outputs.extend([(200_000 + 1000 * parent + j, TAPROOT),
                            (100, b'\x00\x20' + sha(label + u32(j)))])
        raw = VERSION + compact(1) + source + compact(len(outputs))
        raw += b''.join(payment_output(v, s) for v, s in outputs) + LOCKTIME
        txid = sha(sha(raw))  # Digest order as serialized in a spending outpoint.
        bank[txid] = raw
        group = [(txid, 1 + 2 * j) for j in range(per_parent)]
        for ref in group:
            truth[ref] = outputs[ref[1]]
        groups.append(group)
    return bank, truth, groups


def oracle(refs, truth, output):
    # Full-vector construction, independent of the funding parser and run selection.
    streams = [b''.join(txid + u32(vout) for txid, vout in refs),
               b''.join(u64(truth[r][0]) for r in refs),
               b''.join(serialized_script(truth[r][1]) for r in refs), SEQUENCE * len(refs)]
    parts = tuple(map(sha, streams))
    tag = sha(b'TapSighash')
    payload = bytes.fromhex('00000200000000000000') + b''.join(parts)
    payload += sha(output) + bytes(1) + u32(len(refs) - 1)
    return parts, sha(tag * 2 + payload)


def rejected(fn, reason):
    try:
        fn()
    except ValueError as error:
        check(str(error) == reason, 'unexpected rejection: ' + str(error))
        return
    raise AssertionError('accepted case: ' + reason)


def controls(bank, groups):
    ref = groups[0][0]
    raw = bank[ref[0]]
    def test(refs, packets, reason):
        rejected(lambda: authenticate(refs, True, packets, 1, TAPROOT), reason)
    # These edits retain the caller's original outpoint. The first two edit the selected output.
    script_offset = raw.index(TAPROOT)
    for offset in (script_offset - 9, script_offset + 7, len(raw) - 1):
        altered = bytearray(raw)
        altered[offset] ^= 1
        test([ref], [altered], 'funding txid mismatch')
    test([ref], [raw[:-1]], 'truncated parent')
    test([ref], [raw + b'\x00'], 'trailing funding bytes')
    test([ref], [raw[:4] + b'\xfd\x01\x00' + raw[5:]], 'noncanonical CompactSize')
    test([ref], [raw[:4] + b'\x00\x01' + raw[4:]], 'expected stripped funding transaction')
    test([(ref[0], 0xffffffff)], [raw], 'referenced vout absent')
    test([ref, ref], [raw], 'duplicate or empty input list')
    test([ref], [bank[groups[1][0][0]]], 'funding txid mismatch')


def sign_checks(digest, changed):
    results = {}
    for scheme in ('Falcon-padded-512', 'ML-DSA-44', 'SLH_DSA_PURE_SHA2_128S'):
        with oqs.Signature(scheme) as signer:
            pk = signer.generate_keypair()
            signature = signer.sign(digest)
            check(signer.verify(digest, signature, pk), 'valid digest rejected: ' + scheme)
            check(not signer.verify(changed, signature, pk), 'changed recipient accepted: ' + scheme)
            results[scheme] = {'public_key_B': len(pk), 'signature_B': len(signature)}
    return results


def benchmark():
    rows = []
    for per_parent in (1, 8, 32):
        bank, truth, groups = fixtures(per_parent)
        controls(bank, groups)
        layouts = {'grouped': [r for group in groups for r in group]}
        if per_parent > 1:
            layouts['interleaved'] = [r for column in zip(*groups) for r in column]
            layouts['descending'] = [r for group in groups for r in reversed(group)]
        for layout, refs in layouts.items():
            paid = sum(truth[r][0] for r in refs) - 2500
            recipient = b'\x00\x20' + sha(b'approved recipient')
            other = b'\x00\x20' + sha(b'changed recipient')
            expected = oracle(refs, truth, payment_output(paid, recipient))
            baseline = sum(len(bank[txid]) * count for txid, count in Counter(r[0] for r in refs).items())
            expected_shared = sum(map(len, bank.values())) if layout == 'grouped' else baseline
            receipts = []
            for shared in (False, True):
                runs = input_runs(refs, shared)
                packets = (bank[run[0][0]] for run in runs)
                parts, digest, fee, parents, size = authenticate(refs, shared, packets, paid, recipient)
                check((parts, digest) == expected and fee == 2500, 'oracle or fee mismatch')
                check(size == (expected_shared if shared else baseline), 'wire accounting mismatch')
                expected_parents = len(bank) if shared and layout == 'grouped' else len(refs)
                check(parents == expected_parents, 'parent count mismatch')
                receipts.append({'funding_transactions_read': parents, 'funding_payload_B': size})
            changed = oracle(refs, truth, payment_output(paid, other))[1]
            rows.append({'inputs': len(refs), 'selected_outputs_per_parent': per_parent, 'order': layout,
                         'per_input': receipts[0], 'shared': receipts[1], 'saved_B': baseline - expected_shared,
                         'digest_hex': digest.hex(), 'fee_sat': fee, 'signature_checks': sign_checks(digest, changed)})
    print(json.dumps({'status': 'PASS', 'rows': rows, 'scope': 'Synthetic stripped funding transactions. Amount and script authentication is relative to the supplied outpoints. The signer still needs independent recipient and change approval. This receipt measures parent payload only. It supplies no chain inclusion, unspentness, device RAM, or consensus timing evidence. PQ signatures exercise wallet digest binding outside Bitcoin script execution.'}, separators=(',', ':')))


if __name__ == '__main__':
    benchmark()
