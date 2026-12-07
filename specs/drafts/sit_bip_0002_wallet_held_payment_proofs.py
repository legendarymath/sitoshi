"""Wallet-held payment inclusion proofs. Experimental wallet transport for SIT-BIP-0002.

The wallet supplies an independently trusted header for a valid block, the requested
positions and the exact signed transactions at those positions. Position discovery
is outside the protocol. The result authenticates inclusion of the signed bytes.
Bitcoin's header does not independently authenticate the reported transaction count.

All counts and lengths use minimal Bitcoin CompactSize. Hashes use internal byte
order. The request is block_hash || number_selected || BIP152 differential indexes.
The response is block_hash || tx_count || coinbase_length || serialized_coinbase
|| txid_siblings || witness_frontier. The request fixes one response profile.
The reported byte counts are application payloads in both directions.

The txid proof follows leaf zero from the bottom up. Supply a sibling hash only
when it cannot be derived from locally held leaves. Duplicate an odd final node
locally. For the witness tree, start with the zero coinbase leaf and the selected
wtxids. Visit levels bottom up and touched parents in ascending index order.
For each parent supply its missing real child, if any. The decoder determines all
hash counts from the request and tree shape and requires exact end of response.

Two controls share this framing. The full-path control transmits every real
coinbase-path sibling. The self-contained control uses the full path and places
one length-prefixed signed transaction per requested position after the coinbase.
No P2P command assignment, activation or consensus charge is proposed here.
"""
import base64
import hashlib
import json
import struct
from pathlib import Path


ARCHIVE = Path('benchmarks/pq_compact_block_serving_depth.json')
LIMIT = 4_000_000
ZERO = bytes(32)
COMMIT = bytes.fromhex('6a24aa21a9ed')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        end = self.pos + n
        require(0 <= n and end <= len(self.data), 'truncated record')
        value = self.data[self.pos:end]
        self.pos = end
        return value

    def count(self, limit=LIMIT):
        tag = self.take(1)[0]
        if tag < 253:
            value = tag
        else:
            raw = self.take({253: 2, 254: 4, 255: 8}[tag])
            value = int.from_bytes(raw, 'little')
            require(cs(value) == bytes([tag]) + raw, 'nonminimal CompactSize')
        require(value <= limit, 'count exceeds profile bound')
        return value

    def blob(self):
        return self.take(self.count())

    def finish(self):
        require(self.pos == len(self.data), 'trailing bytes')


def blob(data):
    return cs(len(data)) + data


def transaction(r):
    start = r.pos
    version = r.take(4)
    witness = r.data[r.pos:r.pos + 2] == b'\x00\x01'
    if witness:
        r.take(2)
    middle = r.pos
    inputs = r.count(100000)
    require(inputs > 0, 'empty inputs')
    prev = None
    for i in range(inputs):
        outpoint = r.take(36)
        if i == 0:
            prev = outpoint
        r.blob()
        r.take(4)
    outputs = []
    for _ in range(r.count(100000)):
        r.take(8)
        outputs.append(r.blob())
    middle_end = r.pos
    stacks = []
    if witness:
        for _ in range(inputs):
            stacks.append([r.blob() for _ in range(r.count(100000))])
        require(any(stacks), 'empty witness serialization')
    lock = r.take(4)
    wire = r.data[start:r.pos]
    stripped = version + r.data[middle:middle_end] + lock
    coinbase = inputs == 1 and prev == ZERO + b'\xff' * 4
    return wire, digest(stripped), digest(wire), coinbase, outputs, stacks


def exact_tx(raw):
    r = Reader(raw)
    tx = transaction(r)
    r.finish()
    return tx


def levels(leaves):
    result = [leaves]
    while len(leaves) > 1:
        leaves = [digest(leaves[i] + leaves[min(i + 1, len(leaves) - 1)]) for i in range(0, len(leaves), 2)]
        result.append(leaves)
    return result


def commitment(tx):
    require(tx[3] and len(tx[5]) == 1 and len(tx[5][0]) == 1 and len(tx[5][0][0]) == 32, 'coinbase reserved value')
    matches = [s[6:38] for s in tx[4] if len(s) >= 38 and s.startswith(COMMIT)]
    require(matches, 'missing witness commitment')
    return matches[-1], tx[5][0][0]


def strings(obj):
    if isinstance(obj, str):
        yield obj
    elif isinstance(obj, list):
        for item in obj:
            yield from strings(item)
    elif isinstance(obj, dict):
        for item in obj.values():
            yield from strings(item)


def fixture():
    records = json.loads(ARCHIVE.read_text())
    # The archived full block may appear more than once at different request depths.
    seen = set()
    for s in strings(records):
        if not 44000 < len(s) < 120000:
            continue
        try:
            raw = bytes.fromhex(s)
        except ValueError:
            try:
                raw = base64.b64decode(s, validate=True)
            except ValueError:
                continue
        if raw[4:16] == b'block' + bytes(7):
            size = int.from_bytes(raw[16:20], 'little')
            require(size == len(raw) - 24 and digest(raw[24:])[:4] == raw[20:24], 'bad archive envelope')
            raw = raw[24:]
        if len(raw) < 81 or raw[80] != 17 or raw in seen:
            continue
        seen.add(raw)
        try:
            r = Reader(raw)
            header = r.take(80)
            txs = [transaction(r) for _ in range(r.count(17))]
            r.finish()
            tx_tree = levels([tx[1] for tx in txs])
            wit_tree = levels([ZERO] + [tx[2] for tx in txs[1:]])
            expected, reserved = commitment(txs[0])
            require(tx_tree[-1][0] == header[36:68], 'archive txid root')
            require(digest(wit_tree[-1][0] + reserved) == expected, 'archive witness root')
            require(all(not tx[3] and tx[1] != tx[2] for tx in txs[1:]), 'expected witness payments')
        except ValueError:
            continue
        return header, txs, tx_tree, wit_tree
    raise ValueError(f'authenticated 17-transaction full block missing from {ARCHIVE}')


def indexes(positions, n):
    require(positions and list(positions) == sorted(set(positions)), 'positions must strictly increase')
    require(positions[0] > 0 and positions[-1] < n, 'position outside payments')
    previous = -1
    out = bytearray(cs(len(positions)))
    for pos in positions:
        out.extend(cs(pos - previous - 1))
        previous = pos
    return bytes(out)


def roots(n, coinbase_id, ids, wids, compact_path, sibling):
    known = {0: coinbase_id}
    if compact_path:
        known.update(ids)
    width = n
    level = 0
    while width > 1:
        if 1 not in known:
            known[1] = sibling(0, level, 1)
        parents = {}
        for left in sorted(i for i in known if i % 2 == 0):
            right = min(left + 1, width - 1)
            if right in known:
                parents[left // 2] = digest(known[left] + known[right])
        known = parents
        width = (width + 1) // 2
        level += 1
    txroot = known[0]
    known = {0: ZERO, **wids}
    width = n
    level = 0
    while width > 1:
        parents = {}
        for p in sorted({i // 2 for i in known}):
            left = 2 * p
            right = min(left + 1, width - 1)
            a = known[left] if left in known else sibling(1, level, left)
            b = a if left == right else known[right] if right in known else sibling(1, level, right)
            parents[p] = digest(a + b)
        known = parents
        width = (width + 1) // 2
        level += 1
    return txroot, known[0]


def encode(header, txs, trees, pos, mode):
    out = bytearray(digest(header) + cs(len(txs)) + blob(txs[0][0]))
    if mode == 'self':
        for i in pos:
            out.extend(blob(txs[i][0]))
    counts = [0, 0]

    def supply(tree, level, index):
        h = trees[tree][level][index]
        out.extend(h)
        counts[tree] += 1
        return h

    roots(len(txs), txs[0][1], {i: txs[i][1] for i in pos}, {i: txs[i][2] for i in pos}, mode == 'held', supply)
    return bytes(out), counts


def verify(header, pos, local, raw, mode):
    require(len(header) == 80 and len(raw) <= 2 * LIMIT, 'profile length')
    r = Reader(raw)
    require(r.take(32) == digest(header), 'wrong block')
    n = r.count(100000)
    indexes(pos, n)
    cb = exact_tx(r.blob())
    expected, reserved = commitment(cb)
    payments = {i: exact_tx(r.blob() if mode == 'self' else local[i]) for i in pos}
    ids = {i: tx[1] for i, tx in payments.items()}
    wids = {i: tx[2] for i, tx in payments.items()}
    a, b = roots(n, cb[1], ids, wids, mode == 'held', lambda *_: r.take(32))
    r.finish()
    require(a == header[36:68], 'wrong txid root')
    require(digest(b + reserved) == expected, 'wrong witness commitment')
    return wids


def rejects(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError('invalid proof accepted')


def main():
    header, txs, tx_tree, wit_tree = fixture()
    local = {i: tx[0] for i, tx in enumerate(txs) if i}
    rows = []
    for k in (1, 2, 4, 8, 16):
        adjacent = tuple(range(1, k + 1))
        dispersed = tuple(16 if k == 1 else 1 + 15 * j // (k - 1) for j in range(k))
        for pos in dict.fromkeys((adjacent, dispersed)):
            request = digest(header) + indexes(pos, len(txs))
            row = {'positions': pos, 'request_B': len(request)}
            sizes = {}
            paths = {}
            for mode in ('self', 'held_full_path', 'held'):
                reply, hashes = encode(header, txs, (tx_tree, wit_tree), pos, mode)
                recovered = verify(header, pos, local if mode != 'self' else {}, reply, mode)
                require(recovered == {i: txs[i][2] for i in pos}, 'wrong authenticated leaves')
                sizes[mode] = len(request) + len(reply)
                paths[mode] = hashes
            payment_bytes = sum(len(blob(local[i])) for i in pos)
            require(sizes['self'] - sizes['held_full_path'] == payment_bytes, 'payment accounting')
            path_saving = 32 * (paths['held_full_path'][0] - paths['held'][0])
            require(sizes['held_full_path'] - sizes['held'] == path_saving, 'path accounting')
            require(paths['held_full_path'][1] == paths['held'][1], 'changed witness frontier')
            if k == 16:
                require(paths['held'] == [0, 0], 'fully local trees still request hashes')
            rejects(lambda: verify(header, pos, local, reply + b'\x00', 'held'))
            rejects(lambda: verify(header, pos, local, reply[:-1], 'held'))
            changed = dict(local)
            i = pos[0]
            changed[i] = local[i][:-5] + bytes([local[i][-5] ^ 1]) + local[i][-4:]
            altered = exact_tx(changed[i])
            require(altered[1] == txs[i][1] and altered[2] != txs[i][2], 'wrong witness control')
            rejects(lambda: verify(header, pos, changed, reply, 'held'))
            if sum(paths['held']):
                edited = reply[:-1] + bytes([reply[-1] ^ 1])
                rejects(lambda: verify(header, pos, local, edited, 'held'))
            row.update(two_way_payload_B=sizes, framed_payment_B_removed=payment_bytes,
                       additional_txid_path_B_removed=path_saving, held_sibling_counts=paths['held'])
            rows.append(row)
    print(json.dumps({'status': 'passed', 'block_hash': digest(header)[::-1].hex(), 'archive': str(ARCHIVE),
                      'rows': rows, 'scope': 'offline wallet transport, pre-known positions and trusted valid-block header'}))


if __name__ == '__main__':
    main()
