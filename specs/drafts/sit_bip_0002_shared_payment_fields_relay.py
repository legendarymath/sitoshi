"""Experimental SIT-BIP-0002 transport appendix. Bitcoin v1 P2P framing.

On a bilaterally configured test link, getsitbtx1 has the BIP152 getblocktxn
payload. The receiver may answer with ordinary blocktxn. For a witness-aware
request it may instead answer with sitblocktx1. Both commands use the usual
24-byte envelope. Capability discovery and any setup traffic are outside this
per-exchange experiment. No service bit is assigned.

sitblocktx1 payload, in order:
  block hash [32], canonical CompactSize N, common nVersion [4], common
  nSequence [4], common nLockTime [4], then N bodies in requested index order.
  A body is the original outpoint [36], the complete serialized output vector,
  and the complete witness stack for the sole input. All integers and hashes
  retain their Bitcoin wire byte order. Each vector carries its original count
  and each variable-length item carries its original length.

Expand each body as version || 00 01 || 01 || outpoint || 00 || sequence ||
outputs || witness || locktime. Require at least one output and one witness
item per body. Empty individual witness items are permitted. All CompactSize
fields must be minimal. Require the outstanding request's hash and index count,
exact exhaustion, and at most 4,000,000 bytes in each experimental payload and
its expanded blocktxn payload. A sender uses ordinary blocktxn for ineligible
replies. An invalid experimental reply fails reconstruction. Apply the normal
BIP152 reconstruction and full block validation before accepting a block.

Keys, signatures, scripts and sighash bytes are opaque to the codec. The
experiment measures archived Bitcoin v1 traffic on an already configured link.
"""
import base64
import hashlib
import json
from pathlib import Path

LIMIT = 4_000_000
ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks/pq_compact_block_serving_depth.json'


class WireError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise WireError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little')
    raise WireError('CompactSize overflow')


class Reader:
    def __init__(self, data):
        require(len(data) <= LIMIT, 'payload limit')
        self.data = data
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        require(end <= len(self.data), 'truncated field')
        result = self.data[self.pos:end]
        self.pos = end
        return result

    def count(self):
        tag = self.take(1)[0]
        if tag < 253:
            return tag
        width = {253: 2, 254: 4, 255: 8}[tag]
        n = int.from_bytes(self.take(width), 'little')
        require(n >= {2: 253, 4: 65536, 8: 2**32}[width], 'nonminimal CompactSize')
        return n

    def vector(self, min_item_size):
        n = self.count()
        require(n <= (len(self.data) - self.pos) // min_item_size, 'vector exceeds payload')
        return n

    def item(self):
        return self.take(self.count())

    def finish(self):
        require(self.pos == len(self.data), 'trailing bytes')


def outputs(r):
    count = r.vector(9)
    require(count > 0, 'no outputs')
    for _ in range(count):
        r.take(8)
        r.item()


def witness(r):
    count = r.vector(1)
    for _ in range(count):
        r.item()
    return count


def transaction(r):
    version = r.take(4)
    has_witness = r.data[r.pos:r.pos + 2] == b'\x00\x01'
    if has_witness:
        r.take(2)
    inputs = r.vector(41)
    require(inputs > 0, 'no inputs')
    for _ in range(inputs):
        outpoint = r.take(36)
        script = r.item()
        sequence = r.take(4)
    body_start = r.pos
    outputs(r)
    if has_witness:
        items = sum(witness(r) for _ in range(inputs))
        require(items > 0, 'superfluous witness serialization')
    body_end = r.pos
    locktime = r.take(4)
    if has_witness and inputs == 1 and not script:
        return version + sequence + locktime, outpoint + r.data[body_start:body_end]
    return None


def pack(raw):
    r = Reader(raw)
    r.take(32)
    n = r.vector(60)
    require(n > 0, 'empty batch')
    prefix = raw[:r.pos]
    common = None
    eligible = True
    bodies = bytearray()
    for _ in range(n):
        parts = transaction(r)
        if parts is None:
            eligible = False
        else:
            header, body = parts
            if common is None:
                common = header
            eligible = eligible and common == header
            if eligible:
                bodies.extend(body)
    r.finish()
    if eligible:
        return prefix + common + bodies
    return None


def unpack(payload, requested_hash, requested_count):
    r = Reader(payload)
    require(r.take(32) == requested_hash, 'wrong block')
    n = r.count()
    require(0 < n == requested_count, 'wrong request count')
    require(n <= (len(payload) - r.pos - 12) // 48, 'body count exceeds payload')
    size = len(payload) - 12 + 16 * n
    require(size <= LIMIT, 'expanded payload limit')
    result = bytearray(payload[:r.pos])
    version, sequence, locktime = r.take(4), r.take(4), r.take(4)
    for _ in range(n):
        outpoint = r.take(36)
        start = r.pos
        outputs(r)
        require(witness(r) > 0, 'missing witness')
        result.extend(version + b'\x00\x01\x01' + outpoint + b'\x00' + sequence)
        result.extend(payload[start:r.pos])
        result.extend(locktime)
    r.finish()
    require(len(result) == size, 'expansion size')
    return bytes(result)


def digest(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def self_test():
    block_hash = bytes(range(32))
    version = (2).to_bytes(4, 'little')
    sequence = bytes.fromhex('fdffffff')
    locktime = bytes(4)
    outpoint = bytes(range(36))
    out = b'\x01' + bytes(8) + b'\x00'
    txs = []
    for size in (0, 1, 252, 253, 65535, 65536):
        stack = b'\x01' + compact(size) + bytes(size)
        txs.append(version + b'\x00\x01\x01' + outpoint + b'\x00' + sequence + out + stack + locktime)
    for n in range(1, len(txs) + 1):
        raw = block_hash + compact(n) + b''.join(txs[:n])
        encoded = pack(raw)
        require(encoded is not None and len(raw) - len(encoded) == 16*n - 12, 'size identity')
        require(unpack(encoded, block_hash, n) == raw, 'round trip')
    raw_pair = block_hash + b'\x02' + txs[0] + txs[0]
    for offset in (0, 44, len(txs[0]) - 1):
        changed = bytearray(raw_pair)
        changed[33 + offset] ^= 1
        require(pack(bytes(changed)) is None, 'heterogeneous header must fall back')
    one = pack(block_hash + b'\x01' + txs[0])
    cases = [(one[:-1], block_hash, 1), (one+b'\x00', block_hash, 1),
             (one, bytes(32), 1), (one, block_hash, 2),
             (one[:32]+b'\xfd\x01\x00'+one[33:], block_hash, 1),
             (one[:-2]+b'\x00', block_hash, 1)]
    for data, h, count in cases:
        try:
            unpack(data, h, count)
        except WireError:
            continue
        raise WireError('invalid reply accepted')


def strings(node):
    if isinstance(node, dict):
        for value in node.values():
            yield from strings(value)
    elif isinstance(node, list):
        for value in node:
            yield from strings(value)
    elif isinstance(node, str):
        yield node


def archived_replies(receipt):
    # T2572 includes both the all-missing reply and a direct full-block control.
    # Recognize complete envelopes or bare payloads, in hex or base64.
    lengths = {44697, 44721, 44925, 44949}
    for value in strings(receipt):
        if len(value) in {2*n for n in lengths}:
            try:
                blob = bytes.fromhex(value)
            except ValueError:
                continue
        elif len(value) in {4*((n+2)//3) for n in lengths}:
            try:
                blob = base64.b64decode(value, validate=True)
            except ValueError:
                continue
        else:
            continue
        if len(blob) in (44721, 44949):
            cmd = b'blocktxn' if len(blob) == 44721 else b'block'
            require(blob[:4] == bytes.fromhex('fabfb5da') and blob[4:16] == cmd.ljust(12, b'\x00'), 'regtest envelope')
            require(int.from_bytes(blob[16:20], 'little') == len(blob)-24 and digest(blob[24:])[:4] == blob[20:24], 'frame integrity')
            blob = blob[24:]
        if len(blob) == 44697 and blob[32] == 16:
            yield 'blocktxn', blob
        elif len(blob) == 44925 and blob[80] == 17:
            r = Reader(blob)
            header = r.take(80)
            require(r.count() == 17, 'archived block count')
            transaction(r)
            yield 'full_block', digest(header) + b'\x10' + blob[r.pos:]


def main():
    self_test()
    receipt = json.loads(RECEIPT.read_text())
    sources = set()
    raw = None
    for source, candidate in archived_replies(receipt):
        require(len(candidate) == 44697 and (raw is None or candidate == raw), 'archive controls disagree')
        sources.add(source)
        raw = candidate
    require(raw is not None, 'T2572 exact wire fixture unavailable')
    encoded = pack(raw)
    chosen = raw if encoded is None else encoded
    if encoded is not None:
        require(unpack(encoded, raw[:32], 16) == raw, 'archived byte identity')
        require(len(raw)-len(encoded) == 244, 'archived saving')
    # T2572 request and announcement frame sizes. Each reply gets one v1 header.
    ordinary = 61 + 391 + 73 + 24 + len(raw)
    direct = 61 + 44949
    experiment = 61 + 391 + 73 + 24 + len(chosen)
    require((ordinary, direct) == (45246, 45010), 'T2572 baseline')
    print(json.dumps({'receipt': RECEIPT.name, 'source_forms': sorted(sources),
        'original_reply_payload_sha256': hashlib.sha256(raw).hexdigest(),
        'payments': 16, 'command': 'blocktxn' if encoded is None else 'sitblocktx1',
        'ordinary_exchange_B': ordinary, 'experimental_exchange_B': experiment,
        'direct_exchange_B': direct, 'bytes_below_direct': direct-experiment,
        'setup_traffic_included': False, 'scope': 'offline wire replay'}, sort_keys=True))


if __name__ == '__main__':
    main()
