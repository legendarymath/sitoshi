"""Measure lossless SLH-DSA signature relay with shared and independent keys.

Run with --save FILE to retain the public panel. Use --replay FILE to repeat
all byte and verification measurements on those exact signatures.
"""
import argparse
import hashlib
import itertools
import json
import lzma
import multiprocessing
import os
import platform
import statistics
import struct
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import oqs


SCHEME = 'SLH_DSA_PURE_SHA2_128S'
COUNTS = (16, 64, 256, 1024)
COHORTS = ('shared', 'distinct')
MODES = ('raw', 'xz_rows', 'xz_fields')
PK_BYTES = 32
SIG_BYTES = 7856
# FIPS 205 SHA2-128s: R, FORS, then seven XMSS signatures. Keep each
# WOTS+ signature together and give each authentication height its own column.
WIDTHS = (16, 14 * 13 * 16) + ((35 * 16,) + (16,) * 9) * 7
XZ_FILTERS = [{'id': lzma.FILTER_LZMA2, 'preset': 1, 'dict_size': 1 << 23}]
PANEL_MAGIC = b'SLH128S-PANEL-1\n'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def message(index):
    # The same synthetic 32-byte messages in both cohorts isolate key reuse.
    return hashlib.sha256(b'Sitoshi/SLH128s/relay/1\x00' + struct.pack('>I', index)).digest()


def sign_chunk(job):
    cohort, start, stop, public, secret = job
    rows = []
    if cohort == 'shared':
        with oqs.Signature(SCHEME, secret_key=secret) as signer:
            for i in range(start, stop):
                rows.append((public, bytes(signer.sign(message(i)))))
    else:
        for i in range(start, stop):
            with oqs.Signature(SCHEME) as signer:
                key = bytes(signer.generate_keypair())
                rows.append((key, bytes(signer.sign(message(i)))))
    return rows


def make_panel():
    with oqs.Signature(SCHEME) as signer:
        public = bytes(signer.generate_keypair())
        secret = bytes(signer.export_secret_key())
    workers = min(12, len(os.sched_getaffinity(0)))
    panel = {}
    with ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context('spawn')) as pool:
        for cohort in COHORTS:
            jobs = [(cohort, i, min(i + 16, COUNTS[-1]), public, secret if cohort == 'shared' else b'')
                    for i in range(0, COUNTS[-1], 16)]
            panel[cohort] = [row for chunk in pool.map(sign_chunk, jobs) for row in chunk]
    return panel


def public_panel_bytes(panel):
    return PANEL_MAGIC + b''.join(pk + sig for cohort in COHORTS for pk, sig in panel[cohort])


def load_panel(path):
    stride = PK_BYTES + SIG_BYTES
    expected = len(PANEL_MAGIC) + len(COHORTS) * COUNTS[-1] * stride
    require(path.stat().st_size == expected, 'wrong public panel length')
    data = path.read_bytes()
    require(data.startswith(PANEL_MAGIC), 'wrong public panel format')
    pos = len(PANEL_MAGIC)
    panel = {}
    for cohort in COHORTS:
        rows = []
        for _ in range(COUNTS[-1]):
            rows.append((data[pos:pos + PK_BYTES], data[pos + PK_BYTES:pos + stride]))
            pos += stride
        panel[cohort] = rows
    return panel


def transpose(rows):
    columns = []
    start = 0
    for width in WIDTHS:
        columns.append(b''.join(row[start:start + width] for row in rows))
        start += width
    return b''.join(columns)


def untranspose(payload, n):
    rows = [bytearray() for _ in range(n)]
    start = 0
    view = memoryview(payload)
    for width in WIDTHS:
        for i, row in enumerate(rows):
            offset = start + i * width
            row.extend(view[offset:offset + width])
        start += n * width
    require(start == len(payload), 'column length mismatch')
    return [bytes(row) for row in rows]


def encode(rows, mode):
    payload = transpose(rows) if mode == 2 else b''.join(rows)
    if mode:
        payload = lzma.compress(payload, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC64, filters=XZ_FILTERS)
    return struct.pack('>BH', mode, len(rows)) + payload


def decode(packet, count):
    require(3 <= len(packet), 'short packet header')
    mode, n = struct.unpack_from('>BH', packet)
    require(mode < len(MODES) and n == count and n in COUNTS, 'unexpected packet header')
    size = n * SIG_BYTES
    require(len(packet) <= size + 65536, 'oversized packet')
    payload = packet[3:]
    if mode:
        stream = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=64 << 20)
        payload = stream.decompress(payload, max_length=size + 1)
        require(stream.eof and not stream.unused_data, 'incomplete or trailing XZ data')
    require(len(payload) == size, 'wrong decoded length')
    if mode == 2:
        return untranspose(payload, n)
    return [payload[i:i + SIG_BYTES] for i in range(0, size, SIG_BYTES)]


def layer_receipt(rows):
    # These counts explain byte reuse without assigning free references or
    # claiming that repeated public material eliminates signature checks.
    offset = WIDTHS[0] + WIDTHS[1]
    layers = []
    for layer in range(7):
        wots = {row[offset:offset + 560] for row in rows}
        offset += 560
        auth_counts = []
        for _ in range(9):
            auth_counts.append(len({row[offset:offset + 16] for row in rows}))
            offset += 16
        layers.append({'layer': layer, 'distinct_wots_records': len(wots),
                       'distinct_auth_nodes_by_height': auth_counts})
    require(offset == SIG_BYTES, 'unexpected signature layout')
    return layers


def measure(bank, n, verifier):
    keys = [pk for pk, _ in bank[:n]]
    rows = [sig for _, sig in bank[:n]]
    messages = [message(i) for i in range(n)]
    packets = [encode(rows, mode) for mode in range(len(MODES))]
    for packet in packets:
        require(decode(packet, n) == rows, 'signature identity failed')
    require(not verifier.verify(messages[1], rows[0], keys[0]), 'changed message verified')
    if keys[0] != keys[1]:
        require(not verifier.verify(messages[0], rows[0], keys[1]), 'wrong enrollment verified')
    for packet in packets:
        for invalid in (packet[:-1], packet + b'\x00'):
            try:
                decode(invalid, n)
            except (ValueError, lzma.LZMAError):
                continue
            raise ValueError('packet length control failed')
    timings = {mode: [] for mode in MODES}
    for order in itertools.permutations(range(3)):
        for mode in order:
            start = time.thread_time_ns()
            restored = decode(packets[mode], n)
            for digest, sig, pk in zip(messages, restored, keys, strict=True):
                require(verifier.verify(digest, sig, pk), 'restored signature rejected')
            del restored
            timings[MODES[mode]].append(time.thread_time_ns() - start)
    lengths = {mode: len(packet) for mode, packet in zip(MODES, packets, strict=True)}
    return {'signature_count': n, 'distinct_public_keys': len(set(keys)),
            'packet_B': lengths, 'saved_vs_raw_B': {mode: lengths['raw'] - size for mode, size in lengths.items()},
            'field_order_saving_vs_xz_rows_B': lengths['xz_rows'] - lengths['xz_fields'],
            'packet_sha256': {mode: hashlib.sha256(pkt).hexdigest() for mode, pkt in zip(MODES, packets, strict=True)},
            'under_50000_B': {mode: size < 50000 for mode, size in lengths.items()},
            'decode_and_verify_thread_ns': timings,
            'median_decode_and_verify_ms': {mode: statistics.median(times) / 1e6 for mode, times in timings.items()},
            'hypertree': layer_receipt(rows)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--save', type=Path)
    source.add_argument('--replay', type=Path)
    args = parser.parse_args()
    require(sum(WIDTHS) == SIG_BYTES, 'invalid field layout')
    panel = load_panel(args.replay) if args.replay else make_panel()
    for cohort, bank in panel.items():
        require(len(bank) == COUNTS[-1], 'incomplete cohort')
        require(all(len(pk) == PK_BYTES and len(sig) == SIG_BYTES for pk, sig in bank), 'stock size mismatch')
        expected_keys = 1 if cohort == 'shared' else COUNTS[-1]
        require(len({pk for pk, _ in bank}) == expected_keys, 'key ownership control failed')
    require(panel['shared'][0][0] not in {pk for pk, _ in panel['distinct']}, 'cohorts overlap')
    public = public_panel_bytes(panel)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    receipt = {'scheme': SCHEME, 'liboqs': oqs.oqs_version(), 'arch': platform.machine(), 'cpu': cpu,
               'public_panel_sha256': hashlib.sha256(public).hexdigest(), 'cohorts': {},
               'scope': 'Synthetic 32-byte messages. Signature packets include mode, count and all XZ framing. Keys and messages are available to all three receivers. CPU includes Python decoding and stock liboqs verification. Physical wallet RAM, consensus execution, block weight changes and succinct proofs are outside this benchmark.'}
    with oqs.Signature(SCHEME) as verifier:
        for cohort in COHORTS:
            receipt['cohorts'][cohort] = [measure(panel[cohort], n, verifier) for n in COUNTS]
    if args.save:
        with args.save.open('xb') as output:
            output.write(public)
    print(json.dumps(receipt, separators=(',', ':')))


if __name__ == '__main__':
    main()
