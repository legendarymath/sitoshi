"""Authenticate funding outputs in parent order while retaining the requested spend order.

The device first commits to each claimed input and builds provisional BIP341 hashes.
The second stream supplies distinct stripped parents in ascending raw txid order.
Each funding output carries a CompactSize label outside the transaction serialization.
Zero skips that output. A positive label identifies a one-based spending input slot.
Only the final successful return releases a digest to the caller for signing.
"""
import hashlib
import io
import json
import struct

import oqs


MAX_INPUTS = 1024
MAX_PARENT_ITEMS = 4096
MAX_SCRIPT = 10000
VERSION = struct.pack('<I', 2)
LOCK = bytes(4)
SEQ = bytes.fromhex('fdffffff')
DOMAIN = b'Sitoshi/offline-funding-slot/v1\x00'


class Invalid(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Invalid(message)


def u32(n):
    return struct.pack('<I', n)


def sha(b):
    return hashlib.sha256(b).digest()


def tagged(tag, payload):
    t = sha(tag)
    return sha(t + t + payload)


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + u32(n)


def read(stream, n):
    result = stream.read(n)
    require(len(result) == n, 'truncated transfer')
    return result


def count(take, limit):
    head = take(1)[0]
    if head < 253:
        n = head
    else:
        width = {253: 2, 254: 4, 255: 8}[head]
        n = int.from_bytes(take(width), 'little')
        require(n >= {2: 253, 4: 65536, 8: 1 << 32}[width], 'noncanonical count')
    require(n <= limit, 'profile limit')
    return n


def txout(value, script):
    return struct.pack('<Q', value) + cs(len(script)) + script


def read_output(take):
    amount = take(8)
    size = count(take, MAX_SCRIPT)
    return amount, cs(size) + take(size)


def slot_hash(outpoint, amount, script_field):
    return sha(DOMAIN + outpoint + amount + script_field)


def scan_parent(stream, visit=None):
    # Labels are transport metadata and must never enter the Bitcoin txid hash.
    h = hashlib.sha256()

    def take(n):
        part = read(stream, n)
        h.update(part)
        return part

    take(4)
    ni = count(take, MAX_PARENT_ITEMS)
    require(ni > 0, 'expected stripped funding transaction')
    for _ in range(ni):
        take(36)
        take(count(take, MAX_SCRIPT))
        take(4)
    no = count(take, MAX_PARENT_ITEMS)
    require(no > 0, 'empty funding transaction')
    for vout in range(no):
        amount, script = read_output(take)
        if visit is not None:
            visit(vout, amount, script)
    take(4)
    return sha(h.digest())


def authorize(stream, recipient):
    take = lambda size: read(stream, size)
    n = count(take, MAX_INPUTS)
    require(n > 0, 'empty payment')
    slots = bytearray(32 * n)
    used = bytearray((n + 7) // 8)
    points, amounts, scripts, sequences = [hashlib.sha256() for _ in range(4)]
    total = 0
    for i in range(n):
        point = take(36)
        sequence = take(4)
        value, script = read_output(take)
        points.update(point)
        sequences.update(sequence)
        amounts.update(value)
        scripts.update(script)
        slots[32*i:32*i+32] = slot_hash(point, value, script)
        total += int.from_bytes(value, 'little')

    previous = None
    checked = 0
    groups = count(take, n)
    for _ in range(groups):
        claimed = take(32)
        require(previous is None or previous < claimed, 'repeated or unsorted parent')
        previous = claimed
        before = checked

        def visit(vout, value, script):
            nonlocal checked
            label = count(take, n)
            if label == 0:
                return
            i = label - 1
            bit = 1 << (i % 8)
            require(not (used[i // 8] & bit), 'input slot used twice')
            actual = slot_hash(claimed + u32(vout), value, script)
            require(actual == slots[32*i:32*i+32], 'funding output differs from claim')
            used[i // 8] |= bit
            checked += 1

        require(scan_parent(stream, visit) == claimed, 'stripped parent txid mismatch')
        require(checked > before, 'unused parent')
    require(checked == n, 'missing input slot')
    require(stream.read(1) == b'', 'trailing transfer bytes')
    # BIP341 SIGHASH_DEFAULT key-path message for input zero, no annex.
    # PQ primitives sign these bytes as ordinary messages outside Script.
    body = b'\x00' + VERSION + LOCK
    body += b''.join(x.digest() for x in (points, amounts, scripts, sequences))
    body += sha(recipient) + b'\x00' + u32(0)
    return tagged(b'TapSighash', b'\x00' + body), total, len(slots) + len(used)


def fixture(n, per_parent):
    parents = {}
    groups = []
    for g in range(n // per_parent):
        source = sha(b'funding-input' + u32(g)) + u32(0)
        head = VERSION + cs(1) + source + cs(0) + SEQ
        outputs = []
        for j in range(per_parent * 2):
            script = b'\x51\x20' + sha(b'script' + u32(g) + u32(j))
            outputs.append(txout(100000 + g + j, script))
        head += cs(len(outputs))
        raw = head + b''.join(outputs) + LOCK
        ident = sha(sha(raw))
        require(scan_parent(io.BytesIO(raw)) == ident, 'fixture txid disagreement')
        parents[ident] = (head, outputs, raw)
        groups.append([(ident, j) for j in range(0, len(outputs), 2)])
    return parents, groups


def transfers(parents, order):
    # The control sends skeleton outpoints and sequences, then one stripped parent
    # per consecutive run of identical txids. It gets free run framing and may
    # retain a whole parent to handle descending vouts. Both arms omit the same
    # payment header, locktime and independently approved recipient output.
    n = len(order)
    control = bytearray(cs(n))
    indexed = bytearray(cs(n))
    runs = []
    labels = {}
    row_offsets = []
    for i, (ident, j) in enumerate(order):
        point = ident + u32(j)
        skeleton = point + SEQ
        control.extend(skeleton)
        row_offsets.append(len(indexed))
        indexed.extend(skeleton + parents[ident][1][j])
        labels[(ident, j)] = i + 1
        if not runs or runs[-1] != ident:
            runs.append(ident)
    for ident in runs:
        control.extend(parents[ident][2])
    indexed.extend(cs(len(parents)))
    label_offsets = {}
    parent_locks = []
    for ident in sorted(parents):
        head, outputs, _ = parents[ident]
        indexed.extend(ident + head)
        for j, output in enumerate(outputs):
            indexed.extend(output)
            label_offsets[(ident, j)] = len(indexed)
            indexed.extend(cs(labels.get((ident, j), 0)))
        parent_locks.append(len(indexed))
        indexed.extend(LOCK)
    return bytes(control), bytes(indexed), runs, row_offsets, label_offsets, parent_locks


def oracle(parents, order, recipient):
    outs = [parents[p][1][j] for p, j in order]
    prev = b''.join(p + u32(j) for p, j in order)
    a = sha(b''.join(o[:8] for o in outs))
    s = sha(b''.join(o[8:] for o in outs))
    total = sum(int.from_bytes(o[:8], 'little') for o in outs)
    preimage = (b'\x00\x00' + VERSION + LOCK + sha(prev) + a + s
                + sha(SEQ * len(order)) + sha(recipient) + bytes(5))
    return tagged(b'TapSighash', preimage), total


def controls(wire, recipient, order, offsets, labels, locks):
    def edit(pos, value=None):
        data = bytearray(wire)
        data[pos] = (data[pos] ^ 1) if value is None else value
        return bytes(data)

    p0, p1 = labels[order[0]], labels[order[1]]
    swapped = bytearray(wire)
    swapped[p0], swapped[p1] = swapped[p1], swapped[p0]
    duplicate = bytearray(wire)
    duplicate[offsets[1]:offsets[2]] = wire[offsets[0]:offsets[1]]
    cases = {'amount': edit(offsets[0]+40), 'script': edit(offsets[0]+49),
             'vout': edit(offsets[0]+32), 'txid': edit(offsets[0]),
             'missing_slot': edit(p0, 0), 'duplicate_label': edit(p1, 1),
             'swapped_labels': bytes(swapped), 'duplicate_outpoint': bytes(duplicate),
             'changed_parent_locktime': edit(locks[-1]), 'truncated': wire[:-1],
             'trailing': wire+b'\x00', 'nonminimal_label': wire[:p0]+b'\xfd\x01\x00'+wire[p0+1:]}
    for name, data in cases.items():
        try:
            authorize(io.BytesIO(data), recipient)
        except Invalid:
            continue
        raise RuntimeError('accepted control ' + name)
    return list(cases)


def main():
    schemes = ('Falcon-padded-512', 'ML-DSA-44', 'SLH_DSA_PURE_SHA2_128S')
    rows = []
    for n in (64, 256, 1024):
        for per_parent in (8, 32):
            parents, groups = fixture(n, per_parent)
            orders = {'grouped': [x for g in groups for x in g],
                      'interleaved': [x for stripe in zip(*groups) for x in stripe],
                      'descending': [x for g in reversed(groups) for x in reversed(g)]}
            for name, order in orders.items():
                funds = sum(int.from_bytes(parents[p][1][j][:8], 'little') for p, j in order)
                recipient = txout(funds - 2500, b'\x51\x20' + sha(b'approved recipient'))
                old, wire, runs, offsets, labels, locks = transfers(parents, order)
                digest, total, table_size = authorize(io.BytesIO(wire), recipient)
                reference, expected_total = oracle(parents, order, recipient)
                require((digest, total) == (reference, expected_total), 'payment mismatch')
                require(total - int.from_bytes(recipient[:8], 'little') == 2500, 'fee mismatch')
                checks = controls(wire, recipient, order, offsets, labels, locks)
                changed, _ = oracle(parents, order, recipient[:-1] + bytes([recipient[-1] ^ 1]))
                verified = {}
                for scheme in schemes:
                    with oqs.Signature(scheme) as signer:
                        pk = signer.generate_keypair()
                        sig = signer.sign(digest)
                        require(signer.verify(reference, sig, pk), 'reference signature failed')
                        require(not signer.verify(changed, sig, pk), 'changed recipient accepted')
                        verified[scheme] = {'pk_B': len(pk), 'sig_B': len(sig)}
                rows.append({'inputs': n, 'selected_per_parent': per_parent, 'order': name,
                             'control_parent_copies': len(runs), 'indexed_parent_copies': len(parents),
                             'control_wire_B': len(old), 'indexed_wire_B': len(wire),
                             'net_saved_B': len(old)-len(wire), 'slot_table_and_bitmap_B': table_size,
                             'wire_sha256': sha(wire).hex(), 'digest': digest.hex(), 'fee_sat': 2500,
                             'rejected_controls': checks, 'signature_checks': verified})
    print(json.dumps({'status': 'PASS', 'rows': rows, 'scope':
          'New synthetic fixtures. Table and bitmap bytes measure input-indexed device storage only. '
          'Parser buffers, hash contexts, interpreter, signing RAM and physical-device latency are excluded. '
          'The byte control groups consecutive equal parents even for descending vouts. Both wire totals '
          'exclude identical recipient and payment-header fields. Funding checks authenticate amounts and '
          'scripts relative to outpoints. Chain inclusion, unspentness and script execution are outside the test.'},
          separators=(',', ':')))


if __name__ == '__main__':
    main()
