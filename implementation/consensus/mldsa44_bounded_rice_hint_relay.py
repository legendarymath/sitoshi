"""Measure lossless transport of the FIPS 204 ML-DSA-44 hint field.

Run from the repository root. --replay checks the published public hint corpus,
all serialized packet sizes and all timing summaries without generating keys.
The live run additionally verifies the complete public-key/signature fixtures.
"""
import argparse
import base64
import hashlib
import json
import os
import platform
import statistics
import sys
import tempfile
import time
import zlib
from pathlib import Path


SCHEME = 'ML-DSA-44'
OMEGA = 80
POLYS = 4
HINT = OMEGA + POLYS
SIG = 2420
BODY = SIG - HINT
PK = 1312
SIZES = (16, 64, 256, 1024)
MODES = ('raw', 'trim', 'deflate', 'rice4')
MAGIC = b'MHR1'
HEADER = 7
ROUND_ORDER = (0, 1, 3, 2)
OUTPUT = Path('benchmarks/mldsa44_bounded_rice_hint_relay.json')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def positions(hint):
    require(len(hint) == HINT, 'hint length')
    start = 0
    result = []
    for poly, stop in enumerate(hint[OMEGA:]):
        require(start <= stop <= OMEGA, 'polynomial boundary')
        local = hint[start:stop]
        require(all(a < b for a, b in zip(local, local[1:])), 'position order')
        result.extend(256 * poly + x for x in local)
        start = stop
    require(not any(hint[start:OMEGA]), 'nonzero hint padding')
    return result


def make_hint(points):
    require(len(points) <= OMEGA, 'weight')
    indices = bytearray(OMEGA)
    counts = [0] * POLYS
    previous = -1
    for i, p in enumerate(points):
        require(previous < p < 1024, 'global position')
        poly, indices[i] = divmod(p, 256)
        counts[poly] += 1
        previous = p
    end = 0
    for count in counts:
        end += count
        indices.append(end)
    return bytes(indices)


def rice_encode(hint):
    points = positions(hint)
    previous = -1
    bits = 0
    length = 0
    for p in points:
        quotient, remainder = divmod(p - previous - 1, 16)
        width = quotient + 5
        bits = (bits << width) | (16 + remainder)
        length += width
        previous = p
    pad = (-length) % 8
    return bytes([len(points)]) + (bits << pad).to_bytes((length + pad) // 8, 'big')


def rice_decode(data, offset):
    require(offset < len(data), 'missing Rice weight')
    weight = data[offset]
    require(weight <= OMEGA, 'Rice weight')
    bit = 8 * (offset + 1)
    limit = 8 * len(data)
    previous = -1
    points = []
    for _ in range(weight):
        p = previous + 1
        while True:
            require(bit < limit, 'short quotient')
            marker = (data[bit // 8] >> (7 - bit % 8)) & 1
            bit += 1
            if marker:
                break
            p += 16
            require(p < 1024, 'quotient outside hint')
        require(bit + 4 <= limit, 'short remainder')
        remainder = 0
        for _ in range(4):
            remainder = (remainder << 1) | ((data[bit // 8] >> (7 - bit % 8)) & 1)
            bit += 1
        previous = p + remainder
        require(previous < 1024, 'remainder outside hint')
        points.append(previous)
    pad = (-bit) % 8
    if pad:
        require(data[bit // 8] & ((1 << pad) - 1) == 0, 'nonzero Rice padding')
    return make_hint(points), (bit + pad) // 8


def encode_hints(hints, mode):
    if mode == 'raw':
        return b''.join(hints)
    if mode == 'deflate':
        return zlib.compress(b''.join(hints), 9)
    if mode == 'trim':
        # Keep the four original cumulative offsets, then the occupied indices.
        return b''.join(h[OMEGA:] + h[:h[-1]] for h in hints)
    require(mode == 'rice4', 'unknown mode')
    return b''.join(rice_encode(h) for h in hints)


def decode_hints(data, count, mode):
    if mode == 'deflate':
        stream = zlib.decompressobj()
        data = stream.decompress(data, count * HINT + 1)
        require(stream.eof and not stream.unused_data and not stream.unconsumed_tail, 'DEFLATE boundary')
    if mode in ('deflate', 'raw'):
        require(len(data) == count * HINT, 'raw hint count')
        return [data[i:i + HINT] for i in range(0, len(data), HINT)]
    offset = 0
    hints = []
    for _ in range(count):
        if mode == 'rice4':
            hint, offset = rice_decode(data, offset)
        else:
            require(mode == 'trim' and offset + POLYS <= len(data), 'trim header')
            ends = data[offset:offset + POLYS]
            offset += POLYS
            occupied = ends[-1]
            require(occupied <= OMEGA and offset + occupied <= len(data), 'trim length')
            hint = data[offset:offset + occupied] + bytes(OMEGA - occupied) + ends
            positions(hint)
            offset += occupied
        hints.append(hint)
    require(offset == len(data), 'extra hint bytes')
    return hints


def packet(signatures, mode):
    count = len(signatures)
    require(1 <= count <= max(SIZES) and all(len(s) == SIG for s in signatures), 'frame input')
    header = MAGIC + bytes([MODES.index(mode)]) + count.to_bytes(2, 'big')
    return header + b''.join(s[:BODY] for s in signatures) + encode_hints([s[BODY:] for s in signatures], mode)


def unpack(frame):
    require(len(frame) >= HEADER and frame[:4] == MAGIC and frame[4] < len(MODES), 'frame header')
    count = int.from_bytes(frame[5:HEADER], 'big')
    cut = HEADER + count * BODY
    require(1 <= count <= max(SIZES) and cut <= len(frame), 'frame length')
    hints = decode_hints(frame[cut:], count, MODES[frame[4]])
    return [frame[HEADER + i * BODY:HEADER + (i + 1) * BODY] + hint for i, hint in enumerate(hints)]


def expect_invalid(operation):
    try:
        operation()
    except (ValueError, zlib.error):
        return
    raise ValueError('accepted malformed fixture')


def self_test():
    # For m > 0 the sum of gaps is at most 1024-m. Putting all slack in
    # the last gap attains the maximum sum of quotients at this weight.
    maxima = []
    for m in range(OMEGA + 1):
        points = list(range(m - 1)) + [1023] if m else []
        hint = make_hint(points)
        require(positions(hint) == points, 'FIPS coordinate round trip')
        bound_bits = 5 * m + (1024 - m) // 16 if m else 0
        encoded = rice_encode(hint)
        require(len(encoded) == 1 + (bound_bits + 7) // 8, 'attained Rice bound')
        require(rice_decode(encoded, 0) == (hint, len(encoded)), 'boundary round trip')
        maxima.append(len(encoded))
    require(max(maxima) == 59, 'maximum Rice size')
    # Independent wire vectors for empty, first and seventeenth positions.
    for points, expected in [([], '00'), ([0], '0180'), ([16], '0140')]:
        require(rice_encode(make_hint(points)).hex() == expected, 'Rice bit order')
    sample = bytes(BODY) + make_hint([0, 255, 256, 511, 512, 767, 768, 1023])
    for mode in MODES:
        wire = packet([sample, sample], mode)
        require(unpack(wire) == [sample, sample], 'packet round trip')
        expect_invalid(lambda: unpack(wire[:-1]))
        expect_invalid(lambda: unpack(wire + bytes(1)))
    for malformed in ('51', '0181', '01000000000000000000'):
        expect_invalid(lambda: rice_decode(bytes.fromhex(malformed), 0))
    return maxima


def order(round_number):
    return [MODES[(index + round_number) % len(MODES)] for index in ROUND_ORDER]


def summarize(rows):
    raw = rows['raw']
    result = {}
    for mode, row in rows.items():
        times = row['decode_verify_thread_ns']
        baseline = raw['decode_verify_thread_ns']
        require(len(times) == len(baseline) == 8 and all(t > 0 for t in times), 'timing samples')
        result[mode] = {
            'packet_B': row['packet_B'],
            'saved_vs_raw_B': raw['packet_B'] - row['packet_B'],
            'median_decode_verify_batch_ms': statistics.median(times) / 1e6,
            'median_paired_cpu_over_raw': statistics.median(x / y for x, y in zip(times, baseline)),
        }
    return result


def measure():
    import oqs
    allowed = sorted(os.sched_getaffinity(0))
    cpu = allowed[0]
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'single-core affinity')
    keys, messages, signatures = [], [], []
    digest = hashlib.sha256()
    for i in range(max(SIZES)):
        message = hashlib.sha256(b'Sitoshi/ML44/relay/payment/v1' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(SCHEME) as signer:
            key = signer.generate_keypair()
            sig = signer.sign(message)
        require(len(key) == PK and len(sig) == SIG, 'liboqs wire profile')
        positions(sig[BODY:])
        keys.append(key)
        signatures.append(sig)
        messages.append(message)
        digest.update(key + message + sig)
    require(len(set(keys)) == len(keys), 'independent keys')
    runs = {}
    with oqs.Signature(SCHEME) as verifier:
        require(not verifier.verify(messages[1], signatures[0], keys[0]), 'payment binding control')
        for count in SIZES:
            originals = signatures[:count]
            wires = {mode: packet(originals, mode) for mode in MODES}
            rows = {}
            for mode, wire in wires.items():
                recovered = unpack(wire)
                require(recovered == originals, 'signature bytes changed')
                require(all(verifier.verify(messages[i], sig, keys[i]) for i, sig in enumerate(recovered)), 'warm-up signature failure')
                rows[mode] = {'packet_B': len(wire), 'wire_sha256': hashlib.sha256(wire).hexdigest(), 'decode_verify_thread_ns': []}
            for r in range(8):
                for mode in order(r):
                    wire = wires[mode]
                    start = time.thread_time_ns()
                    accepted = all(verifier.verify(messages[i], sig, keys[i]) for i, sig in enumerate(unpack(wire)))
                    elapsed = time.thread_time_ns() - start
                    require(accepted, 'timed verification failed')
                    rows[mode]['decode_verify_thread_ns'].append(elapsed)
            runs[str(count)] = {'rows': rows, 'summary': summarize(rows)}
    hint_blob = b''.join(s[BODY:] for s in signatures)
    return {
        'schema': 1, 'scheme': SCHEME, 'public_fixture_sha256': digest.hexdigest(),
        'public_hint_corpus_b64': base64.b64encode(hint_blob).decode('ascii'),
        'hint_corpus_sha256': hashlib.sha256(hint_blob).hexdigest(),
        'runs': runs, 'round_order': [order(r) for r in range(8)],
        'logical_cpu': cpu, 'platform': platform.platform(), 'python': sys.version,
        'liboqs': str(oqs.oqs_version()), 'zlib': zlib.ZLIB_RUNTIME_VERSION,
        'scope': 'Warm Python reference decoders plus liboqs verification on synthetic 32-byte payment digests. Prefix batches share fixtures. Every mode uses a seven-byte experimental envelope and the same signature bodies. Packet sizes exclude keys, digests, transactions and network headers. Receivers have the ordered keys and digests. Relay bytes do not change witness weight. The public hint corpus supports size replay; full cryptographic verification runs during measurement.'
    }


def replay(report):
    require(report['schema'] == 1 and report['scheme'] == SCHEME, 'dataset schema')
    require(report['round_order'] == [order(r) for r in range(8)], 'timing order')
    blob = base64.b64decode(report['public_hint_corpus_b64'], validate=True)
    require(len(blob) == max(SIZES) * HINT, 'corpus length')
    require(hashlib.sha256(blob).hexdigest() == report['hint_corpus_sha256'], 'corpus digest')
    hints = [blob[i:i + HINT] for i in range(0, len(blob), HINT)]
    for h in hints:
        require(make_hint(positions(h)) == h and len(rice_encode(h)) <= 59, 'live hint bound')
    for count in SIZES:
        run = report['runs'][str(count)]
        require(set(run['rows']) == set(MODES), 'missing comparator')
        for mode in MODES:
            tail = encode_hints(hints[:count], mode)
            require(decode_hints(tail, count, mode) == hints[:count], 'corpus replay')
            require(HEADER + BODY * count + len(tail) == run['rows'][mode]['packet_B'], 'packet size replay')
        require(summarize(run['rows']) == run['summary'], 'summary replay')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    maxima = self_test()
    if args.replay:
        report = json.loads(OUTPUT.read_text(encoding='utf-8'))
        replay(report)
    else:
        report = measure()
        replay(report)
        OUTPUT.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as temp:
            name = temp.name
            try:
                json.dump(report, temp, sort_keys=True, indent=2, allow_nan=False)
                temp.write('\n')
            except BaseException:
                temp.close()
                os.unlink(name)
                raise
        try:
            replay(json.loads(Path(name).read_text(encoding='utf-8')))
            os.replace(name, OUTPUT)
        finally:
            Path(name).unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'replay': args.replay, 'dataset': str(OUTPUT), 'dataset_sha256': hashlib.sha256(OUTPUT.read_bytes()).hexdigest(), 'max_rice_record_B': max(maxima), 'batches': {n: run['summary'] for n, run in report['runs'].items()}}, sort_keys=True))


if __name__ == '__main__':
    main()
