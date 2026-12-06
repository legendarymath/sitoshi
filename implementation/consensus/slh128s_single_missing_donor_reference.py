"""Compare signature-field encodings for a compact block missing exactly one payment.

Slots 0..63 identify the 64 non-coinbase payments in agreed block order. Each
has one stock SLH-DSA-SHA2-128s signature. The decoder receives the other 63
signatures, the missing slot and the frame boundary. Each candidate pays one
mode byte. The donor mode packs a six-bit slot and ten copy flags into two
additional bytes. Each flag copies one complete field at the same offset.
All public fixtures and individual measurements are saved for offline replay.
"""
import argparse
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

import oqs

SCHEME = 'SLH_DSA_PURE_SHA2_128S'
SIZE = 7856
WIDTHS = (560,) + (16,) * 9
LOW = SIZE - sum(WIDTHS)
MODES = ('raw', 'cold', 'ordered', 'digest', 'donor')
LAYOUTS = {'one_key': 1, 'eight_keys': 8, 'independent_keys': 64}
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'slh128s_single_missing_donor_reference.json'
ROUNDS = 5


def require(ok, message):
    if not ok:
        raise ValueError(message)


def top_fields(signature):
    require(len(signature) == SIZE, 'wrong stock signature size')
    fields = [signature[LOW:LOW + WIDTHS[0]]]
    start = LOW + WIDTHS[0]
    fields.extend(signature[i:i + 16] for i in range(start, SIZE, 16))
    return fields


def dictionary(held):
    return b''.join(sig[LOW:] for sig in held if sig is not None)[-32768:]


def pack_top(top, preset=b''):
    options = {'zdict': preset} if preset else {}
    codec = zlib.compressobj(level=6, wbits=-15, **options)
    return codec.compress(top) + codec.flush()


def best_donor(signature, held):
    target = top_fields(signature)
    best = None
    for slot, source in enumerate(held):
        if source is None:
            continue
        fields = top_fields(source)
        mask = sum(1 << i for i, part in enumerate(target) if part == fields[i])
        saved = sum(width for i, width in enumerate(WIDTHS) if mask & (1 << i))
        if best is None or saved > best[0]:
            best = saved, slot, mask
    _, slot, mask = best
    header = ((mask << 6) | slot).to_bytes(2, 'big')
    literals = b''.join(part for i, part in enumerate(target) if not mask & (1 << i))
    return b'\x04' + header + signature[:LOW] + literals


def encode_all(signature, held):
    lower, top = signature[:LOW], signature[LOW:]
    preset = dictionary(held)
    compressed = pack_top(top, preset)
    return (b'\x00' + signature,
            b'\x01' + lower + pack_top(top),
            b'\x02' + lower + compressed,
            b'\x03' + hashlib.sha256(preset).digest() + lower + compressed,
            best_donor(signature, held))


def restore(frame, held):
    mode = frame[0]
    if mode == 0:
        require(len(frame) == SIZE + 1, 'raw length')
        return frame[1:]
    if mode == 4:
        require(len(frame) >= 3 + LOW, 'donor prefix length')
        code = int.from_bytes(frame[1:3], 'big')
        source = held[code & 63]
        require(source is not None, 'donor absent')
        mask, cursor = code >> 6, 3 + LOW
        donor_cursor = LOW
        parts = [frame[3:cursor]]
        for i, width in enumerate(WIDTHS):
            if (mask >> i) & 1:
                parts.append(source[donor_cursor:donor_cursor + width])
            else:
                parts.append(frame[cursor:cursor + width])
                cursor += width
            donor_cursor += width
        require(cursor == len(frame), 'donor literal length')
        return b''.join(parts)
    require(mode in (1, 2, 3), 'unknown mode')
    start = 1
    preset = dictionary(held) if mode in (2, 3) else b''
    if mode == 3:
        require(hashlib.sha256(preset).digest() == frame[1:33], 'dictionary digest')
        start = 33
    lower = frame[start:start + LOW]
    kwargs = {'zdict': preset} if preset else {}
    codec = zlib.decompressobj(wbits=-15, **kwargs)
    top = codec.decompress(frame[start + LOW:], SIZE - LOW + 1)
    require(codec.eof and not codec.unused_data and not codec.unconsumed_tail,
            'incomplete or trailing compressed stream')
    require(len(lower) == LOW and len(top) == SIZE - LOW, 'top or lower length')
    return lower + top


def fixtures():
    panels = {}
    for layout, key_count in LAYOUTS.items():
        rows = [None] * 64
        for group in range(key_count):
            with oqs.Signature(SCHEME) as signer:
                pk = signer.generate_keypair()
                require(len(pk) == 32, 'stock public key size')
                for slot in range(group, 64, key_count):
                    message = hashlib.sha256(f'Sitoshi/donor/v1/{layout}/{slot}'.encode()).digest()
                    sig = signer.sign(message)
                    require(len(sig) == SIZE, 'stock signature size')
                    rows[slot] = [pk.hex(), message.hex(), sig.hex()]
        panels[layout] = rows
    return panels


def exercise(panels, measure):
    results = {}
    require(set(panels) == set(LAYOUTS), 'panel inventory')
    with oqs.Signature(SCHEME) as verifier:
        for layout, key_count in LAYOUTS.items():
            rows = [tuple(bytes.fromhex(x) for x in row) for row in panels[layout]]
            require(len(rows) == 64 and len({row[0] for row in rows}) == key_count,
                    'key layout mismatch')
            signatures = tuple(row[2] for row in rows)
            records = []
            for slot, (pk, message, stock) in enumerate(rows):
                require(pk == rows[slot % key_count][0], 'wrong wallet assignment')
                expected = hashlib.sha256(f'Sitoshi/donor/v1/{layout}/{slot}'.encode()).digest()
                require(message == expected, 'wrong payment digest fixture')
                held = signatures[:slot] + (None,) + signatures[slot + 1:]
                frames = encode_all(stock, held)
                for frame in frames:
                    recovered = restore(frame, held)
                    require(recovered == stock and verifier.verify(message, recovered, pk),
                            f'stock verification failed at {layout}/{slot}/{frame[0]}')
                # Separate byte-count oracle. It operates on absolute signature
                # offsets and never calls the encoder's field splitter.
                offsets = [(SIZE - 704, SIZE - 144)] + [(i, i + 16) for i in range(SIZE - 144, SIZE, 16)]
                matches = [sum(b - a for a, b in offsets if stock[a:b] == other[a:b])
                           if other is not None else -1 for other in held]
                ref = int.from_bytes(frames[4][1:3], 'big')
                require((ref & 63) == matches.index(max(matches)), 'donor choice')
                require(len(frames[4]) == 3 + SIZE - max(matches), 'reference byte accounting')
                require(len(frames[3]) == 32 + len(frames[2]), 'digest charge')
                record = {'slot': slot, 'frame_bytes': list(map(len, frames)),
                          'donor_slot': ref & 63, 'copy_mask': ref >> 6}
                if measure:
                    samples = [[] for _ in MODES]
                    for r in range(ROUNDS):
                        for j in range(len(MODES)):
                            index = (slot + r + j) % len(MODES)
                            begin = time.thread_time_ns()
                            recovered = restore(frames[index], held)
                            elapsed = time.thread_time_ns() - begin
                            require(recovered == stock and elapsed > 0, 'timed decode')
                            samples[index].append(elapsed)
                    record['decode_thread_ns'] = samples
                records.append(record)
            results[layout] = records
    return results


def distribution(values):
    return {'min': min(values), 'median': statistics.median(values), 'max': max(values)}


def summarize(results):
    summary = {}
    for layout, rows in results.items():
        sizes = [row['frame_bytes'] for row in rows]
        summary[layout] = {
            'savings_vs_unframed_stock_bytes': {
                name: distribution([SIZE - item[i] for item in sizes])
                for i, name in enumerate(MODES)},
            'additional_bytes_saved_by_adding_donor_to_best_of_raw_cold_digest':
                distribution([min(v[0], v[1], v[3]) - min(v[0], v[1], v[3], v[4]) for v in sizes]),
            'additional_bytes_saved_by_adding_donor_to_best_of_raw_cold_ordered':
                distribution([min(v[:3]) - min(v[0], v[1], v[2], v[4]) for v in sizes]),
            'donor_strict_wins_vs_best_digestless_alternative': sum(v[4] < min(v[:3]) for v in sizes),
            'per_slot_median_decode_thread_ns': {
                name: distribution([statistics.median(row['decode_thread_ns'][i]) for row in rows])
                for i, name in enumerate(MODES)}}
    return summary


def atomic_save(dataset):
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent,
                                     prefix=DATA.stem + '.', delete=False) as f:
        temp = Path(f.name)
        try:
            json.dump(dataset, f, separators=(',', ':'), allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp, DATA)
    finally:
        temp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if args.replay:
        dataset = json.loads(DATA.read_text())
        require(dataset['schema'] == 1 and dataset['modes'] == list(MODES), 'dataset schema')
        replay = exercise(dataset['public_fixtures'], False)
        for layout, records in replay.items():
            archived = dataset['results'][layout]
            require(len(records) == len(archived), 'case count')
            for row, saved in zip(records, archived):
                require(row == {k: v for k, v in saved.items() if k != 'decode_thread_ns'},
                        'wire replay mismatch')
                samples = saved['decode_thread_ns']
                require(len(samples) == len(MODES) and all(len(s) == ROUNDS and min(s) > 0 for s in samples),
                        'timing sample inventory')
        require(summarize(dataset['results']) == dataset['summary'], 'summary replay mismatch')
    else:
        panels = fixtures()
        results = exercise(panels, True)
        dataset = {'schema': 1, 'scheme': SCHEME, 'modes': list(MODES),
                   'host': {'machine': platform.machine(), 'kernel': platform.release(), 'cpu': cpu,
                            'python': sys.version, 'zlib': zlib.ZLIB_RUNTIME_VERSION,
                            'liboqs': str(oqs.oqs_version()) if hasattr(oqs, 'oqs_version') else 'unreported'},
                   'scope': 'Signature fields for one missing payment. All other payment slots agree. Ordered DEFLATE uses the last 32 KiB of their upper fields in block order. Timing covers warm Python receiver decoding and dictionary preparation where applicable. Stock verification runs outside timing. Transaction transport, block commitment validation, network latency and signer time are outside the measurement.',
                   'public_fixtures': panels, 'results': results, 'summary': summarize(results)}
        atomic_save(dataset)
    print(json.dumps({'status': 'PASS', 'replay': args.replay, 'cases': sum(map(len, dataset['results'].values())),
                      'dataset': str(DATA.relative_to(ROOT)), 'sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(),
                      'summary': dataset['summary']}, sort_keys=True))


if __name__ == '__main__':
    main()
