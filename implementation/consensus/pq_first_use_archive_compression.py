"""Measure the archive cost of repeated ML-DSA public-key fields.

This is a projection of the SIT-BIP-0002 first-use rule onto an offline
archive. Each record stores its one-byte key slot, one-byte field count,
optional CompactSize-prefixed public key, and CompactSize-prefixed signature.
Slot numbering and field order belong to this benchmark. Each archive has
its own key table and compressor stream. No transaction, block, or Bitcoin
Core storage format is assumed.
"""

import hashlib
import io
import json
import lzma
import os
import platform
import statistics
import struct
import sys
import tempfile
import zlib
from collections import Counter
from pathlib import Path

import oqs


SCHEME = 'ML-DSA-44'
INPUTS = 64
CORPORA = 5
ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'pq_first_use_archive_compression.json'
VERIFY = 'python3 implementation/consensus/pq_first_use_archive_compression.py'
MAGIC = b'SITARC\x01'
CODECS = {
    'raw': (bytes, bytes),
    'zlib_6': (lambda data: zlib.compress(data, 6), zlib.decompress),
    'xz_1': (lambda data: lzma.compress(data, format=lzma.FORMAT_XZ, preset=1), lzma.decompress),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact_field(value):
    size = len(value)
    require(253 <= size <= 65535, 'unexpected ML-DSA field length')
    return b'\xfd' + struct.pack('<H', size) + value


def take(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated archive')
    return data


def read_field(stream, expected_size):
    require(take(stream, 1) == b'\xfd', 'incorrect CompactSize prefix')
    size = int.from_bytes(take(stream, 2), 'little')
    require(size == expected_size, 'incorrect encoded field size')
    return take(stream, size)


def message(corpus, slot, occurrence):
    fields = struct.pack('<III', corpus, slot, occurrence)
    return hashlib.sha256(b'Sitoshi ML-DSA archive trial v1\0' + fields).digest()


def signed_records(corpus, verifier):
    # Generate each slot/occurrence pair once. Both 16-key layouts then use
    # byte-identical keys, signatures and messages in different orders.
    records = {}
    for slot in range(INPUTS):
        count = INPUTS if slot == 0 else (4 if slot < 16 else 1)
        with oqs.Signature(SCHEME) as signer:
            public_key = signer.generate_keypair()
            require(len(public_key) == 1312, 'unexpected public key size')
            for occurrence in range(count):
                digest = message(corpus, slot, occurrence)
                signature = signer.sign(digest)
                require(len(signature) == 2420, 'unexpected signature size')
                require(verifier.verify(digest, signature, public_key), 'native verification failed')
                records[slot, occurrence] = (slot, public_key, signature)
    require(len({records[s, 0][1] for s in range(INPUTS)}) == INPUTS, 'key slots alias')
    return records


def layouts(records):
    grouped = [(s, i) for s in range(16) for i in range(4)]
    interleaved = [(s, i) for i in range(4) for s in range(16)]
    require(sorted(grouped) == sorted(interleaved), 'paired layouts differ in membership')
    for name, order in (
        ('one_key', [(0, i) for i in range(INPUTS)]),
        ('sixteen_grouped', grouped),
        ('sixteen_interleaved', interleaved),
        ('all_distinct', [(s, 0) for s in range(INPUTS)]),
    ):
        yield name, [records[index] for index in order]


def encode(records, first_use):
    stream = io.BytesIO()
    stream.write(MAGIC + struct.pack('<H', len(records)))
    seen = set()
    for slot, key, signature in records:
        disclose = not first_use or slot not in seen
        stream.write(bytes((slot, 2 if disclose else 1)))
        if disclose:
            stream.write(compact_field(key))
        stream.write(compact_field(signature))
        seen.add(slot)
    return stream.getvalue()


def decode(data):
    stream = io.BytesIO(data)
    require(take(stream, len(MAGIC)) == MAGIC, 'bad archive header')
    count = int.from_bytes(take(stream, 2), 'little')
    keys = {}
    result = []
    for _ in range(count):
        slot, fields = take(stream, 2)
        require(fields in (1, 2), 'bad field count')
        if fields == 2:
            key = read_field(stream, 1312)
            require(keys.setdefault(slot, key) == key, 'conflicting key disclosure')
        require(slot in keys, 'reference before disclosure')
        result.append((slot, keys[slot], read_field(stream, 2420)))
    require(stream.read(1) == b'', 'trailing bytes')
    return result


def measure(corpus, name, records):
    require(len(records) == INPUTS, 'wrong layout length')
    full = encode(records, first_use=False)
    first = encode(records, first_use=True)
    counts = Counter(row[0] for row in records)
    require(len(full) - len(first) == (INPUTS - len(counts)) * 1315, 'raw key-field accounting')
    if len(counts) == INPUTS:
        require(full == first, 'all-distinct control must be byte-identical')
    rows = []
    for codec, (compress, decompress) in CODECS.items():
        literal = compress(full)
        referenced = compress(first)
        for packed, original in ((literal, full), (referenced, first)):
            recovered = decompress(packed)
            require(recovered == original, 'codec round trip failed')
            require(decode(recovered) == records, 'recovered records differ from native-verified inputs')
        rows.append({
            'corpus': corpus, 'layout': name, 'codec': codec, 'inputs': len(records),
            'distinct_keys': len(counts), 'full_key_bytes': len(literal),
            'first_use_bytes': len(referenced), 'bytes_saved': len(literal) - len(referenced),
            'full_archive_sha256': hashlib.sha256(literal).hexdigest(),
            'first_use_archive_sha256': hashlib.sha256(referenced).hexdigest(),
        })
    return rows


def publish(dataset):
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as f:
        temp = Path(f.name)
        try:
            json.dump(dataset, f, indent=2, allow_nan=False)
            f.write('\n')
        except BaseException:
            f.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, OUTPUT)
    finally:
        temp.unlink(missing_ok=True)


def main():
    rows = []
    with oqs.Signature(SCHEME) as verifier:
        for corpus in range(CORPORA):
            records = signed_records(corpus, verifier)
            for name, ordered in layouts(records):
                rows.extend(measure(corpus, name, ordered))
    summary = []
    for name, codec in sorted({(row['layout'], row['codec']) for row in rows}):
        samples = [r['bytes_saved'] for r in rows if r['layout'] == name and r['codec'] == codec]
        require(len(samples) == CORPORA, 'incomplete comparison')
        summary.append({'layout': name, 'codec': codec, 'min_bytes_saved': min(samples),
                        'median_bytes_saved': statistics.median(samples), 'max_bytes_saved': max(samples)})
    require(len(rows) == CORPORA * 4 * len(CODECS), 'missing benchmark rows')
    dataset = {'schema': 'sitoshi/pq-first-use-archive-compression/1', 'result': 'PASS',
               'scope': 'Key and signature archive fields only. Each compressor starts fresh per archive.',
               'sampling': 'Fresh provider-generated keys and signatures per corpus. Codec and disclosure comparisons are paired.',
               'scheme': SCHEME, 'provider_version': str(oqs.oqs_version()) if callable(getattr(oqs, 'oqs_version', None)) else None,
               'python': sys.version, 'platform': platform.platform(), 'zlib_runtime': zlib.ZLIB_RUNTIME_VERSION,
               'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'verify_cmd': VERIFY, 'rows': rows, 'summary': summary}
    publish(dataset)
    print(json.dumps({'result': 'PASS', 'dataset': str(OUTPUT.relative_to(ROOT)), 'rows': len(rows), 'summary': summary}))


if __name__ == '__main__':
    main()
