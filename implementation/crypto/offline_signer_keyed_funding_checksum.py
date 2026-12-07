"""Compare two offline funding checks on the same forward-only wallet transcript.

The payment pass enumerates slots. The funding pass enumerates strictly ordered
parent txids and outputs, so a funded outpoint can contribute at most once.
Each selected output names its payment slot. Both passes authenticate the tuple
(slot, outpoint, amount, script), with canonical field boundaries.

The checksum arm XORs a full HMAC for each tuple in both passes. Payment tuples
are distinct because their slots are distinct. With exactly n funding tuples,
formal XOR cancellation requires every payment tuple to occur at least once on
the funding side, hence exactly once. For unequal transcripts a nonempty set of
odd-multiplicity terms remains. Under an ideal secret random function its XOR is
uniform for a fixed transcript. The operational assumption is a fresh private
key per attempt, no intermediate tags or checksum disclosures, and one terminal
decision. This is an online wallet check, not a public commitment or a consensus
rule. Python timings do not establish side-channel resistance or key erasure.
"""
import hashlib
import hmac
import io
import itertools
import json
import os
import secrets
import statistics
import struct
import time

import oqs


DOMAIN = b'Sitoshi/offline-funding-tuple/v1\x00'
VERSION = struct.pack('<I', 2)
LOCK = bytes(4)
SEQUENCE = bytes.fromhex('fdffffff')
MODES = ('table', 'checksum')
SCHEMES = ('Falcon-padded-512', 'ML-DSA-44', 'SLH_DSA_PURE_SHA2_128S')


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def h(data):
    return hashlib.sha256(data).digest()


def u32(value):
    return struct.pack('<I', value)


def u64(value):
    return struct.pack('<Q', value)


def cs(value):
    if 0 <= value < 253:
        return bytes([value])
    if 253 <= value <= 65535:
        return b'\xfd' + struct.pack('<H', value)
    raise ValueError('outside fixture CompactSize range')


def script(tag):
    return b'\x51\x20' + h(tag)


def txout(amount, spk):
    return u64(amount) + cs(len(spk)) + spk


class Reader:
    def __init__(self, read):
        self.read = read

    def take(self, size):
        data = self.read(size)
        require(len(data) == size, 'truncated transcript')
        return data

    def number(self, cap):
        first = self.take(1)[0]
        if first < 253:
            value = first
        else:
            require(first == 253, 'oversized CompactSize')
            value = int.from_bytes(self.take(2), 'little')
            require(value >= 253, 'nonminimal CompactSize')
        require(value <= cap, 'field exceeds bound')
        return value

    def output(self):
        amount = self.take(8)
        size = self.number(80)
        return amount + cs(size) + self.take(size)


class Table:
    def __init__(self, count):
        self.tags = bytearray(32 * count)
        self.seen = bytearray((count + 7) // 8)

    def claim(self, slot, record):
        self.tags[32 * slot:32 * (slot + 1)] = h(record)

    def fund(self, slot, record):
        pos, bit = divmod(slot, 8)
        require(not self.seen[pos] & (1 << bit), 'duplicate slot')
        require(self.tags[32 * slot:32 * (slot + 1)] == h(record), 'funding mismatch')
        self.seen[pos] |= 1 << bit

    def finish(self):
        return len(self.tags) + len(self.seen)


class Checksum:
    def __init__(self):
        self.key = secrets.token_bytes(32)
        self.acc = bytearray(32)

    def mix(self, slot, record):
        tag = hmac.digest(self.key, record, 'sha256')
        for i, byte in enumerate(tag):
            self.acc[i] ^= byte

    claim = mix
    fund = mix

    def finish(self):
        require(hmac.compare_digest(self.acc, bytes(32)), 'funding mismatch')
        return len(self.key) + len(self.acc)


def record(slot, point, output):
    return DOMAIN + u32(slot) + point + output


def receive(read, approved_output, mode):
    r = Reader(read)
    n = r.number(1024)
    require(n > 0 and mode in MODES, 'invalid session')
    check = Table(n) if mode == 'table' else Checksum()
    points, amounts, scripts, sequences = [hashlib.sha256() for _ in range(4)]
    total = 0
    for slot in range(n):
        point = r.take(36)
        out = r.output()
        seq = r.take(4)
        check.claim(slot, record(slot, point, out))
        points.update(point)
        amounts.update(out[:8])
        scripts.update(out[8:])
        sequences.update(seq)
        total += int.from_bytes(out[:8], 'little')

    last = None
    selected = 0
    groups = r.number(n)
    for _ in range(groups):
        txid = r.take(32)
        require(last is None or last < txid, 'repeated or unordered parent')
        last = txid
        # Fixture parents have one stripped input with an empty scriptSig.
        header = r.take(46)
        require(header[4] == 1 and header[41] == 0, 'unsupported parent input layout')
        parent = hashlib.sha256(header)
        count = r.number(1024)
        parent.update(cs(count))
        used = 0
        for vout in range(count):
            out = r.output()
            parent.update(out)
            label = r.number(n)
            if label:
                slot = label - 1
                point = txid + u32(vout)
                check.fund(slot, record(slot, point, out))
                used += 1
        require(used > 0, 'unused parent')
        selected += used
        parent.update(r.take(4))
        require(h(parent.digest()) == txid, 'funding txid mismatch')
    require(selected == n and not r.read(1), 'coverage or framing')
    storage = check.finish()
    # BIP341 DEFAULT, key-path message, input index zero, no annex, one output.
    # PQ signatures below exercise binding to these bytes outside script execution.
    preimage = b'\x00\x00' + VERSION + LOCK
    preimage += b''.join(ctx.digest() for ctx in (points, amounts, scripts, sequences))
    preimage += h(approved_output) + b'\x00' + u32(0)
    tap = h(b'TapSighash')
    return h(tap + tap + preimage), total, storage


def fixture(n, interleaved):
    parents = []
    for g in range(n // 32):
        head = VERSION + b'\x01' + h(b'previous' + u32(g)) + u32(0) + b'\x00' + SEQUENCE
        outs = [txout(50000 + 32 * g + j, script(u32(g) + u32(j))) for j in range(33)]
        txid = h(h(head + cs(len(outs)) + b''.join(outs) + LOCK))
        parents.append((txid, head, outs))
    parents.sort()
    pairs = [(p, j) for p in range(len(parents)) for j in range(32)]
    if interleaved:
        pairs.sort(key=lambda pair: (pair[1], pair[0]))
    claims = []
    labels = {}
    for slot, (p, j) in enumerate(pairs):
        txid, _, outs = parents[p]
        claims.append((txid + u32(j), outs[j], SEQUENCE))
        labels[txid, j] = slot + 1
    return parents, claims, labels


def encode(parents, claims, labels):
    wire = bytearray(cs(len(claims)))
    for point, out, seq in claims:
        wire.extend(point + out + seq)
    wire.extend(cs(len(parents)))
    for txid, head, outs in parents:
        wire.extend(txid + head + cs(len(outs)))
        for j, out in enumerate(outs):
            wire.extend(out + cs(labels.get((txid, j), 0)))
        wire.extend(LOCK)
    return bytes(wire)


def reference(claims, approved_output):
    # One-shot serialization from the wallet's ordered fixture, independent of
    # the funding parser, slot checker and streaming hash contexts.
    cols = [b''.join(row[0] for row in claims), b''.join(row[1][:8] for row in claims),
            b''.join(row[1][8:] for row in claims), b''.join(row[2] for row in claims)]
    sigmsg = b'\x00' + VERSION + LOCK + b''.join(h(col) for col in cols)
    sigmsg += h(approved_output) + bytes(5)
    return h(h(b'TapSighash') * 2 + b'\x00' + sigmsg)


def verify_wire(wire, output, mode):
    return receive(io.BytesIO(wire).read, output, mode)


def controls(parents, claims, labels, output):
    txid = parents[0][0]
    first, second = (txid, 0), (txid, 1)
    cases = {}
    for name in ('missing', 'duplicate', 'swapped', 'out_of_range'):
        altered = labels.copy()
        if name == 'missing':
            altered[first] = 0
        elif name == 'duplicate':
            altered[first] = altered[second]
        elif name == 'swapped':
            altered[first], altered[second] = altered[second], altered[first]
        else:
            altered[first] = len(claims) + 1
        cases[name] = encode(parents, claims, altered)
    point, out, seq = claims[0]
    for name, row in [('amount', (point, bytes([out[0] ^ 1]) + out[1:], seq)),
                      ('script', (point, out[:-1] + bytes([out[-1] ^ 1]), seq)),
                      ('duplicate_outpoint', claims[1])]:
        cases[name] = encode(parents, [row] + claims[1:], labels)
    original = encode(parents, claims, labels)
    cases['truncated'] = original[:-1]
    cases['trailing'] = original + b'\x00'
    cases['wrong_parent_locktime'] = original[:-1] + b'\x01'
    cases['repeated_parent'] = encode(parents + [parents[-1]], claims, labels)
    if len(claims) < 253:
        cases['nonminimal_count'] = b'\xfd' + struct.pack('<H', len(claims)) + original[1:]
    for name, wire in cases.items():
        for mode in MODES:
            try:
                verify_wire(wire, output, mode)
            except ValueError:
                continue
            raise AssertionError((name, mode, 'accepted'))
    return sorted(cases)


def parity_check():
    # Abstract tuple identities, including one outside the payment set.
    tested = 0
    for n in range(1, 6):
        for funding in itertools.product(range(n + 1), repeat=n):
            odd = set(range(n))
            for item in funding:
                odd.symmetric_difference_update([item])
            require((not odd) == (sorted(funding) == list(range(n))), 'parity lemma')
            tested += 1
    return tested


def panel(n, interleaved):
    parents, claims, labels = fixture(n, interleaved)
    total = sum(int.from_bytes(out[:8], 'little') for _, out, _ in claims)
    recipient = script(b'independently approved recipient')
    output = txout(total - 2500, recipient)
    intended = reference(claims, output)
    changed = reference(claims, txout(total - 2501, recipient))
    wire = encode(parents, claims, labels)
    samples = {mode: [] for mode in MODES}
    sizes = {}
    for turn in range(6):
        for mode in (MODES if turn % 2 == 0 else MODES[::-1]):
            start = time.thread_time_ns()
            digest, received_total, sizes[mode] = verify_wire(wire, output, mode)
            samples[mode].append(time.thread_time_ns() - start)
            require((digest, received_total) == (intended, total), 'reference mismatch')
    require(sizes == {'table': 32*n + (n+7)//8, 'checksum': 64}, 'retained payload')
    rejected = controls(parents, claims, labels, output)
    signatures = {}
    for scheme in SCHEMES:
        with oqs.Signature(scheme) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(digest)
            require(signer.verify(intended, sig, pk), 'payment signature')
            require(not signer.verify(changed, sig, pk), 'changed payment signature')
            signatures[scheme] = len(sig)
    return {'inputs': n, 'order': 'interleaved' if interleaved else 'grouped',
            'wire_B_both': len(wire), 'wire_sha256': h(wire).hex(), 'payment_digest': intended.hex(),
            'funding_parents': len(parents), 'retained_auth_payload_B': sizes,
            'raw_receive_thread_ns': samples,
            'median_paired_checksum_minus_table_ns': statistics.median(
                b-a for a, b in zip(samples['table'], samples['checksum'])),
            'rejected_controls_both': rejected, 'signature_B': signatures}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    cases = parity_check()
    panels = [panel(n, mixed) for n in (64, 256, 1024) for mixed in (False, True)]
    print(json.dumps({'cpu': cpu, 'abstract_parity_cases': cases, 'panels': panels,
                      'scope': 'Synthetic stripped parents with one empty-scriptSig input. Outpoint-relative funding authentication. Same complete funding transcript within each pair. Retained bytes count authentication payload across inputs. Timings include fresh checksum keys, parsing and hashing in CPython. Host transcript, common contexts, transient HMAC state, allocator, stack, physical device RAM and chain inclusion are outside this measurement.'}))


if __name__ == '__main__':
    main()
