"""Measure the signature portion of a compact-block response for missing payments.

The sender knows which block positions the receiver requested. Both sides build
any preset dictionary from the other positions in block order. Modes below are
experimental encodings of the signature section. Bitcoin transaction framing,
short-ID lookup, network latency and consensus verification cost are outside the
byte comparison. All public fixtures and position masks are saved for replay.
"""
import argparse
import base64
import hashlib
import json
import os
import platform
import random
import statistics
import tempfile
import time
import zlib
from contextlib import ExitStack
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'slh128s_compact_block_missing_payments.json'
SCHEME = 'SLH_DSA_PURE_SHA2_128S'
N = 64
SIG = 7856
TOP = (35 + 9) * 16
PREFIX = SIG - TOP
WINDOW = 32768
MODES = {'R': 'raw', 'C': 'deflate', 'D': 'preset_deflate'}


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def fresh_corpus(shared):
    records = []
    with ExitStack() as stack:
        common = stack.enter_context(oqs.Signature(SCHEME)) if shared else None
        common_pk = common.generate_keypair() if shared else None
        for index in range(N):
            msg = digest(b'Sitoshi/SLH/missing-payment/v1' + bytes([int(shared), index]))
            if shared:
                pk, sig = common_pk, common.sign(msg)
            else:
                with oqs.Signature(SCHEME) as signer:
                    pk = signer.generate_keypair()
                    sig = signer.sign(msg)
            records.append((pk, msg, sig))
    return records


def verify_corpus(records, shared, verifier):
    require(len(records) == N, 'wrong corpus length')
    require(len({r[0] for r in records}) == (1 if shared else N), 'key population mismatch')
    require(len({r[1] for r in records}) == N, 'duplicate payment message')
    for pk, msg, sig in records:
        require(len(pk) == 32 and len(msg) == 32 and len(sig) == SIG, 'fixture dimensions')
        require(verifier.verify(msg, sig, pk), 'stock signature failed before encoding')


def dictionary(available):
    # The most recent 32 KiB of upper-tree data from matched block positions.
    return b''.join(sig[PREFIX:] for sig in available)[-WINDOW:]


def compress(data, preset=None):
    opts = {'zdict': preset} if preset else {}
    encoder = zlib.compressobj(level=6, wbits=zlib.MAX_WBITS, **opts)
    return encoder.compress(data) + encoder.flush()


def candidates(missing, available):
    if not missing:
        return {'R': b''}
    heads = b''.join(s[:PREFIX] for s in missing)
    tails = b''.join(s[PREFIX:] for s in missing)
    result = {'R': b'R' + b''.join(missing), 'C': b'C' + heads + compress(tails)}
    preset = dictionary(available)
    if preset:
        result['D'] = b'D' + digest(preset) + heads + compress(tails, preset)
    return result


def restore(frame, count, available):
    require(0 <= count <= N, 'bad response count')
    if count == 0:
        require(frame == b'', 'unexpected response for complete block')
        return []
    mode = frame[:1]
    if mode == b'R':
        require(len(frame) == 1 + count * SIG, 'raw frame length')
        return [frame[pos:pos + SIG] for pos in range(1, len(frame), SIG)]
    require(mode in (b'C', b'D'), 'unknown encoding')
    offset = 1
    opts = {}
    if mode == b'D':
        preset = dictionary(available)
        require(preset and frame[1:33] == digest(preset), 'dictionary mismatch')
        opts['zdict'] = preset
        offset += 32
    end = offset + count * PREFIX
    require(len(frame) > end, 'missing compressed stream')
    decoder = zlib.decompressobj(wbits=zlib.MAX_WBITS, **opts)
    tails = decoder.decompress(frame[end:], count * TOP + 1)
    require(len(tails) == count * TOP and decoder.eof, 'decoded upper-tree length')
    require(not decoder.unused_data and not decoder.unconsumed_tail, 'trailing compressed data')
    restored = []
    for index in range(count):
        start = offset + index * PREFIX
        restored.append(frame[start:start + PREFIX] + tails[index * TOP:(index + 1) * TOP])
    return restored


def masks():
    yield 0, []
    for seed in range(4):
        order = list(range(N))
        random.Random(1870 + seed).shuffle(order)
        for count in (1, 8, 32):
            yield seed, sorted(order[:count])
    yield 0, list(range(N))


def measure(records, verifier):
    rows = []
    for seed, positions in masks():
        chosen = set(positions)
        missing = [records[i][2] for i in positions]
        available = [r[2] for i, r in enumerate(records) if i not in chosen]
        # Rebuild receiver state from its matched entries only, in block order.
        receiver_cache = {i: records[i][2] for i in reversed(range(N)) if i not in chosen}
        receiver_known = [receiver_cache[i] for i in sorted(receiver_cache)]
        frames = candidates(missing, available)
        sizes = {key: len(value) for key, value in frames.items()}
        best = min(frames, key=sizes.get)
        stock_bytes = len(missing) * SIG
        timings = {key: [] for key in frames}
        for key, frame in frames.items():
            restored = restore(frame, len(positions), receiver_known)
            require(restored == missing, 'byte-for-byte reconstruction failed')
            for i, sig in zip(positions, restored, strict=True):
                pk, msg, _ = records[i]
                require(verifier.verify(msg, sig, pk), 'restored signature failed stock verification')
        # Interleave modes. Timing includes preset construction and digest checking
        # for D. Cache lookup, stock verification and correctness checks are untimed.
        if positions:
            modes = list(frames)
            for trial in range(3 * len(modes)):
                for delta in range(len(modes)):
                    key = modes[(trial + delta) % len(modes)]
                    start = time.thread_time_ns()
                    decoded = restore(frames[key], len(positions), receiver_known)
                    elapsed = time.thread_time_ns() - start
                    timings[key].append(elapsed)
                    del decoded
        if not positions:
            require(sizes == {'R': 0}, 'complete block incurred response bytes')
        else:
            require(sizes['R'] == stock_bytes + 1, 'raw fallback framing')
        if len(positions) == N:
            require('D' not in frames, 'empty receiver used preset')
        rows.append({'mask_seed_offset': seed, 'missing_positions': positions,
                     'stock_signature_bytes': stock_bytes, 'candidate_bytes': sizes,
                     'selected_mode': best, 'saved_bytes_vs_stock': stock_bytes - sizes[best],
                     'preset_saving_vs_cold_bytes': sizes['C'] - sizes['D'] if 'D' in sizes else None,
                     'decode_thread_ns': timings})
    return rows


def pack(records):
    return [[base64.b64encode(x).decode('ascii') for x in record] for record in records]


def unpack(encoded):
    return [tuple(base64.b64decode(x, validate=True) for x in row) for row in encoded]


def byte_results(rows):
    return [{k: v for k, v in row.items() if k != 'decode_thread_ns'} for row in rows]


def summaries(rows):
    result = {}
    for count in (0, 1, 8, 32, N):
        group = [r for r in rows if len(r['missing_positions']) == count]
        savings = [r['saved_bytes_vs_stock'] for r in group]
        warm = [r['preset_saving_vs_cold_bytes'] for r in group if r['preset_saving_vs_cold_bytes'] is not None]
        times = [t for r in group for t in r['decode_thread_ns'][r['selected_mode']]]
        result[str(count)] = {'masks': len(group), 'saved_bytes_range': [min(savings), max(savings)],
                              'preset_saving_vs_cold_range': [min(warm), max(warm)] if warm else None,
                              'selected_decode_thread_ns_median': statistics.median(times) if times else None}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path, help='verify saved public fixtures and reproduce byte counts')
    args = parser.parse_args()
    prior = json.loads(args.replay.read_text()) if args.replay else None
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    panels = {}
    with oqs.Signature(SCHEME) as verifier:
        for name, shared in [('one_wallet_key', True), ('independent_keys', False)]:
            records = unpack(prior['panels'][name]['public_fixtures_b64']) if prior else fresh_corpus(shared)
            verify_corpus(records, shared, verifier)
            rows = measure(records, verifier)
            if prior:
                require(byte_results(rows) == byte_results(prior['panels'][name]['rows']), 'saved byte results differ')
            panels[name] = {'public_fixtures_b64': pack(records), 'rows': rows, 'summary': summaries(rows)}
    data = {'schema': 1, 'scheme': SCHEME, 'signature_bytes': SIG, 'upper_tree_bytes': TOP,
            'zlib_runtime': zlib.ZLIB_RUNTIME_VERSION, 'zlib_level': 6, 'host': platform.machine(),
            'python': platform.python_version(), 'pinned_cpu': cpu, 'modes': MODES,
            'fixture_fields': ['public_key', 'payment_message', 'stock_signature'],
            'scope': 'Conditional signature-response bytes for prescribed missing positions. One experimental mode byte per nonempty response, with an additional SHA-256 dictionary digest in preset mode. Stock baseline has no selector. No transaction headers, short-ID matching, propagation times or consensus changes. Messages are payment fixtures. CPU timing covers reconstruction from an ordered list of matched signatures. Repeated masks share a corpus.',
            'panels': panels}
    if not prior:
        DATA.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False, encoding='utf-8') as f:
            temporary = Path(f.name)
            try:
                json.dump(data, f, separators=(',', ':'), allow_nan=False)
                f.write('\n')
            except BaseException:
                f.close()
                temporary.unlink(missing_ok=True)
                raise
        try:
            os.replace(temporary, DATA)
        finally:
            temporary.unlink(missing_ok=True)
    path = args.replay or DATA
    print(json.dumps({'status': 'PASS', 'replay': bool(prior), 'dataset': str(path),
                      'sha256': digest(path.read_bytes()).hex(), 'summary': {k: v['summary'] for k, v in panels.items()}}, sort_keys=True))


if __name__ == '__main__':
    main()
