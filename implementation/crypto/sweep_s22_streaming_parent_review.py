"""Measure incremental signer memory for the parent-output check in S22.

The caller supplies a txid in Bitcoin wire order and ALL referenced vouts for
that parent, grouped from the already authenticated funding transaction. The
ownership set is trusted wallet input. This function has no enrollment side
 effects and returns only after checking the entire stripped body and its txid.
"""

import hashlib
import io
import json
import platform
import statistics
import tempfile
import time
import tracemalloc
from pathlib import Path


CHUNK = 4096
PARENT_BUDGET = 1_000_000
OWN = b'\x51\x20' + hashlib.sha256(b'wallet fixture').digest()
EXTERNAL = b'\x51\x20' + hashlib.sha256(b'external fixture').digest()


def txid(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()


class ParentReader:
    def __init__(self, source):
        self.source = source
        self.sha = hashlib.sha256()
        self.consumed = 0
        self.largest_read = 0

    def consume(self, length, keep=False):
        if length > PARENT_BUDGET - self.consumed:
            raise ValueError('parent byte budget')
        result = bytearray() if keep else None
        while length:
            request = min(length, CHUNK)
            self.largest_read = max(self.largest_read, request)
            piece = self.source.read(request)
            if not piece:
                raise ValueError('truncated parent')
            self.sha.update(piece)
            self.consumed += len(piece)
            length -= len(piece)
            if keep:
                result.extend(piece)
        if keep:
            return bytes(result)

    def compact(self):
        tag = self.consume(1, keep=True)[0]
        if tag < 253:
            return tag
        width = {253: 2, 254: 4, 255: 8}[tag]
        value = int.from_bytes(self.consume(width, keep=True), 'little')
        if value < {2: 253, 4: 65536, 8: 1 << 32}[width]:
            raise ValueError('nonminimal count or length')
        return value


def review_parent(source, expected_txid, referenced, owned):
    if len(expected_txid) != 32 or not referenced or min(referenced) < 0:
        raise ValueError('invalid parent request')
    owned_lengths = {len(script) for script in owned}
    reader = ParentReader(source)
    reader.consume(4)
    inputs = reader.compact()
    if inputs == 0:
        raise ValueError('stripped inputs required')
    for _ in range(inputs):
        reader.consume(36)
        reader.consume(reader.compact())
        reader.consume(4)
    outputs = reader.compact()
    if max(referenced) >= outputs:
        raise ValueError('referenced output missing')
    wallet_inputs = 0
    for index in range(outputs):
        reader.consume(8)
        size = reader.compact()
        if index in referenced and size in owned_lengths:
            wallet_inputs += int(reader.consume(size, keep=True) in owned)
        else:
            reader.consume(size)
    reader.consume(4)
    if source.read(1):
        raise ValueError('trailing bytes')
    if hashlib.sha256(reader.sha.digest()).digest() != expected_txid:
        raise ValueError('parent txid mismatch')
    return wallet_inputs, reader.consumed, reader.largest_read


def compact(value):
    if value < 253:
        return bytes([value])
    if value <= 65535:
        return b'\xfd' + value.to_bytes(2, 'little')
    return b'\xfe' + value.to_bytes(4, 'little')


def fixture(count, wallet_on_last):
    # Every referenced output except the last is external. Output zero is
    # wallet-owned but is never referenced. A large unselected script exercises
    # bounded reads even in the smallest parent.
    refs = frozenset(range(count - 16, count))
    scripts = [EXTERNAL] * count
    scripts[0] = OWN
    scripts[1] = b'\x61' * 9000
    if wallet_on_last:
        scripts[-1] = OWN
    raw = bytearray(bytes.fromhex('0200000001') + b'\x13' * 32)
    raw.extend(bytes.fromhex('0000000000ffffffff'))
    raw.extend(compact(count))
    for script in scripts:
        raw.extend((1000).to_bytes(8, 'little') + compact(len(script)) + script)
    raw.extend(bytes(4))
    return bytes(raw), refs


def genesis_control():
    # Bitcoin's genesis transaction pins the hash byte order and script indexing
    # against a txid independent of the synthetic transaction serializer.
    message = b'The Times 03/Jan/2009 Chancellor on brink of second bailout for banks'
    key_script = bytes.fromhex('4104678afdb0fe5548271967f1a67130b7105cd6a828e03909a67962e0ea1f61deb649f6bc3f4cef38c4f35504e51ec112de5c384df7ba0b8d578a4c702b6bf11d5fac')
    raw = (bytes.fromhex('0100000001') + bytes(32) + bytes.fromhex('ffffffff4d04ffff001d010445')
           + message + bytes.fromhex('ffffffff0100f2052a0100000043') + key_script + bytes(4))
    expected = bytes.fromhex('4a5e1e4baab89f3a32518a88c31bc87f618f76673e2cc77ab2127b7afdeda33b')[::-1]
    found, consumed, _ = review_parent(io.BytesIO(raw), expected, {0}, {key_script})
    assert (found, consumed) == (1, len(raw))
    return expected[::-1].hex()


class ShortReads(io.BytesIO):
    def read(self, count):
        return super().read(min(count, 7))


def controls():
    raw, refs = fixture(64, True)
    digest = txid(raw)
    assert review_parent(ShortReads(raw), digest, refs, {OWN})[:2] == (1, len(raw))
    checks = [
        ('changed locktime', raw[:-1] + b'\x01', digest, refs, 'parent txid mismatch'),
        ('missing locktime byte', raw[:-1], digest, refs, 'truncated parent'),
        ('extra byte', raw + b'\x00', digest, refs, 'trailing bytes'),
        ('missing vout', raw, digest, {64}, 'referenced output missing'),
        ('nonminimal vin count', raw[:4] + b'\xfd\x01\x00' + raw[5:], digest, refs, 'nonminimal count or length'),
    ]
    passed = []
    for name, body, expected, indices, reason in checks:
        try:
            review_parent(io.BytesIO(body), expected, indices, {OWN})
        except ValueError as error:
            assert str(error) == reason, (name, str(error))
            passed.append(name)
        else:
            raise AssertionError(name)
    return passed


def measure(count, wallet_on_last):
    raw, refs = fixture(count, wallet_on_last)
    expected = txid(raw)
    length = len(raw)
    owned = frozenset([OWN])
    with tempfile.TemporaryFile(buffering=CHUNK) as file:
        file.write(raw)
        file.flush()
        del raw

        def run(mode):
            file.seek(0)
            if mode == 'buffered':
                with io.BytesIO(file.read()) as memory:
                    answer = review_parent(memory, expected, refs, owned)
            else:
                answer = review_parent(file, expected, refs, owned)
            assert answer == (int(wallet_on_last), length, CHUNK), answer

        rows = {}
        for mode in ('streamed', 'buffered'):
            run(mode)
            tracemalloc.start()
            try:
                run(mode)
                peak = tracemalloc.get_traced_memory()[1]
            finally:
                tracemalloc.stop()
            rows[mode] = {'peak_traced_python_bytes': peak, 'thread_ns': []}
        for order in [('streamed', 'buffered'), ('buffered', 'streamed')] * 3:
            for mode in order:
                start = time.thread_time_ns()
                run(mode)
                elapsed = time.thread_time_ns() - start
                rows[mode]['thread_ns'].append(elapsed)
        for row in rows.values():
            row['median_thread_ns'] = statistics.median(row['thread_ns'])
    return {'outputs': count, 'parent_bytes': length, 'referenced_vouts': len(refs),
            'wallet_owned_referenced_outputs': int(wallet_on_last), 'measurements': rows}


def main():
    genesis = genesis_control()
    rejected = controls()
    trials = [measure(count, own_last) for count in (64, 1024, 16384) for own_last in (False, True)]
    print(json.dumps({'schema': 'sitoshi/s22-streaming-parent-review/1',
                      'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'machine': platform.machine(), 'python': platform.python_version(),
                      'genesis_txid': genesis, 'short_reads_passed': True, 'controls_refused': rejected,
                      'max_stream_read_bytes': CHUNK, 'trials': trials,
                      'scope': 'One stripped parent per call. The caller must authenticate the funding transaction, group every referenced vout, and supply a complete seed-derived ownership set. Peak Python heap excludes pre-existing wallet data, reference indexes, file buffers, native allocations and OS page cache. CPU samples use warmed host files. Chain inclusion, full enrollment, physical device RAM and physical latency are outside this trial.'}, sort_keys=True))


if __name__ == '__main__':
    main()
