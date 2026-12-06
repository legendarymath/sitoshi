"""Compare lossless relay frames for the signature portion of SLH-DSA payments.

Public keys, payment digests and their order are supplied by the common envelope.
Frames use a four-byte magic, one mode byte and a big-endian uint16 count.
Raw mode concatenates signatures. In either reference mode a zero tag introduces
one literal signature. A positive tag selects a suffix length, followed by an
absolute uint16 index of an earlier signature and the current literal prefix.
A peer needs no state from earlier batches. Run from any working directory.
"""
import hashlib
import itertools
import json
import multiprocessing as mp
import os
import platform
import statistics
import struct
import tempfile
import time
from collections import Counter
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'slh128s_payment_relay_suffix_paths.json'
MAGIC = b'SRP1'
HEADER = struct.Struct('>4sBH')
INDEX = struct.Struct('>H')
SIG_BYTES = 7856
MAX_COUNT = 1024
AUTH = tuple(range(16, 145, 16))
XMSS = (35 + 9) * 16
# The final XMSS signature ends in nine authentication nodes. After the
# whole final XMSS signature matches, the preceding layer offers nine more.
SUFFIXES = {1: (XMSS,), 2: AUTH + (XMSS,) + tuple(XMSS + x for x in AUTH) + (2 * XMSS,)}
NAMES = ('raw', 'whole_upper_field', 'authentication_suffix')
WALLETS = 8
PER_WALLET = 32


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def algorithm():
    names = oqs.get_enabled_sig_mechanisms()
    for name in names:
        normalized = ''.join(c for c in name.lower() if c.isalnum())
        if normalized in ('slhdsasha2128s', 'slhdsapuresha2128s'):
            return name
    raise RuntimeError('SLH-DSA-SHA2-128s unavailable. Enabled SLH names: ' + str([x for x in names if 'slh' in x.lower()]))


def sign_wallet(job):
    scheme, wallet = job
    rows = []
    with oqs.Signature(scheme) as signer:
        key = bytes(signer.generate_keypair())
        check(len(key) == 32, 'unexpected public-key length')
        for payment in range(PER_WALLET):
            msg = hashlib.sha256(b'Sitoshi/SLH/payment-relay-suffix/v1' + key + struct.pack('>HH', wallet, payment)).digest()
            signature = bytes(signer.sign(msg))
            check(len(signature) == SIG_BYTES, 'unexpected signature length')
            rows.append((key, msg, signature))
    return rows


def encode(signatures, mode):
    count = len(signatures)
    if not 1 <= count <= MAX_COUNT or any(len(s) != SIG_BYTES for s in signatures):
        raise ValueError('bad encoder input')
    out = bytearray(HEADER.pack(MAGIC, mode, count))
    if mode == 0:
        return bytes(out) + b''.join(signatures)
    widths = SUFFIXES[mode]
    first = [{} for _ in widths]
    for pos, sig in enumerate(signatures):
        tag = 0
        source = None
        for j, width in enumerate(widths):
            previous = first[j].setdefault(sig[-width:], pos)
            if previous < pos:
                tag, source = j + 1, previous
        out.append(tag)
        if tag:
            out.extend(INDEX.pack(source))
            out.extend(sig[:-widths[tag - 1]])
        else:
            out.extend(sig)
    return bytes(out)


def decode(frame):
    if len(frame) < HEADER.size:
        raise ValueError('short header')
    magic, mode, count = HEADER.unpack_from(frame)
    if magic != MAGIC or mode not in (0, 1, 2) or not 1 <= count <= MAX_COUNT:
        raise ValueError('invalid header')
    cursor = HEADER.size
    # Count bounds the expanded signature array before the first allocation.
    if len(frame) > cursor + count * (SIG_BYTES + 1):
        raise ValueError('oversized frame')
    signatures = []
    for pos in range(count):
        suffix = b''
        if mode:
            if cursor == len(frame):
                raise ValueError('missing tag')
            tag = frame[cursor]
            cursor += 1
            if tag > len(SUFFIXES[mode]):
                raise ValueError('unknown suffix')
            if tag:
                if len(frame) - cursor < INDEX.size:
                    raise ValueError('short index')
                source = INDEX.unpack_from(frame, cursor)[0]
                cursor += INDEX.size
                if source >= pos:
                    raise ValueError('reference must point backward')
                suffix = signatures[source][-SUFFIXES[mode][tag - 1]:]
        end = cursor + SIG_BYTES - len(suffix)
        if end > len(frame):
            raise ValueError('short literal')
        signatures.append(frame[cursor:end] + suffix)
        cursor = end
    if cursor != len(frame):
        raise ValueError('trailing bytes')
    return signatures


def account(signatures, mode):
    # Equal suffixes partition the batch. Each class has exactly one first
    # occurrence, regardless of order. Nesting makes the length increments
    # additive and gives a byte oracle independent of encoder references.
    n = len(signatures)
    raw = HEADER.size + n * SIG_BYTES
    if mode == 0:
        return raw, []
    previous_width = 0
    elided = 0
    rows = []
    for width in SUFFIXES[mode]:
        repeats = n - len({s[-width:] for s in signatures})
        elided += (width - previous_width) * repeats
        rows.append({'suffix_bytes': width, 'repeated_occurrences': repeats})
        previous_width = width
    indices = rows[0]['repeated_occurrences']
    return raw + n + INDEX.size * indices - elided, rows


def codec_tests():
    base = hashlib.shake_256(b'slh suffix codec test').digest(SIG_BYTES)
    for mode, widths in SUFFIXES.items():
        for tag, width in enumerate(widths, 1):
            other = bytes(v ^ 255 for v in base[:-width]) + base[-width:]
            pair = [base, other]
            frame = encode(pair, mode)
            check(frame[HEADER.size + 1 + SIG_BYTES] == tag, 'wrong longest suffix')
            check(decode(frame) == pair and len(frame) == account(pair, mode)[0], 'tier round trip')
    head = HEADER.pack(MAGIC, 2, 1)
    raw = encode([base], 0)
    invalid = (b'', raw[:-1], raw + b'x', HEADER.pack(MAGIC, 0, 0), HEADER.pack(MAGIC, 0, MAX_COUNT + 1), HEADER.pack(MAGIC, 3, 1), head + b'\xff', head + b'\x01\x00', head + b'\x01\x00\x00' + base[16:])
    for bad in invalid:
        try:
            decode(bad)
        except ValueError:
            continue
        raise RuntimeError('decoder accepted malformed fixture')


def receive(frame, rows, verifier):
    signatures = decode(frame)
    check(len(signatures) == len(rows), 'payment count mismatch')
    for (key, msg, _), sig in zip(rows, signatures):
        if not verifier.verify(msg, sig, key):
            raise RuntimeError('liboqs rejected reconstructed payment')


def panel(rows, verifier):
    signatures = [row[2] for row in rows]
    frames = []
    results = {}
    for mode, name in enumerate(NAMES):
        candidate = encode(signatures, mode)
        expected, tiers = account(signatures, mode)
        check(len(candidate) == expected and decode(candidate) == signatures, 'candidate bytes or round trip')
        selected = frames[0] if mode and len(candidate) >= len(frames[0]) else candidate
        frames.append(selected)
        receive(selected, rows, verifier)
        results[name] = {'candidate_bytes': len(candidate), 'wire_bytes': len(selected), 'selected_mode': NAMES[selected[4]], 'tier_counts': tiers, 'receiver_cpu_ns': []}
    for order in itertools.permutations(range(3)):
        for mode in order:
            start = time.thread_time_ns()
            receive(frames[mode], rows, verifier)
            elapsed = time.thread_time_ns() - start
            check(elapsed > 0, 'invalid receiver clock')
            results[NAMES[mode]]['receiver_cpu_ns'].append(elapsed)
    raw = results['raw']
    for result in results.values():
        pairs = zip(result['receiver_cpu_ns'], raw['receiver_cpu_ns'])
        result['median_paired_ratio_to_raw'] = statistics.median(a / b for a, b in pairs)
        result['saved_vs_raw_bytes'] = raw['wire_bytes'] - result['wire_bytes']
    return {'payments': len(rows), 'key_multiplicities': sorted(Counter(r[0] for r in rows).values()), 'ordered_corpus_sha256': hashlib.sha256(b''.join(k + m + s for k, m, s in rows)).hexdigest(), 'formats': results, 'extra_saved_vs_whole_upper_field_bytes': len(frames[1]) - len(frames[2])}


def main():
    codec_tests()
    scheme = algorithm()
    allowed = sorted(os.sched_getaffinity(0))
    with mp.get_context('spawn').Pool(min(WALLETS, len(allowed))) as pool:
        wallets = pool.map(sign_wallet, [(scheme, i) for i in range(WALLETS)])
    grouped = list(itertools.chain.from_iterable(wallets))
    interleaved = list(itertools.chain.from_iterable(zip(*wallets)))
    check(len({r[0] for r in grouped}) == WALLETS and len({r[1] for r in grouped}) == len(grouped), 'key or digest collision')
    cpu = allowed[len(allowed) // 3]
    os.sched_setaffinity(0, {cpu})
    check(os.sched_getaffinity(0) == {cpu}, 'affinity failed')
    with oqs.Signature(scheme) as verifier:
        key, msg, sig = grouped[0]
        check(not verifier.verify(grouped[1][1], sig, key), 'wrong payment accepted')
        check(not verifier.verify(msg, sig, wallets[1][0][0]), 'wrong wallet accepted')
        samples = {'fresh_control': [w[0] for w in wallets], 'single_wallet': wallets[0], 'eight_wallets_grouped': grouped, 'eight_wallets_interleaved': interleaved}
        panels = {name: panel(rows, verifier) for name, rows in samples.items()}
    for name in NAMES:
        a = panels['eight_wallets_grouped']['formats'][name]
        b = panels['eight_wallets_interleaved']['formats'][name]
        check(a['candidate_bytes'] == b['candidate_bytes'] and a['tier_counts'] == b['tier_counts'], 'ordering changed suffix accounting')
    report = {'status': 'PASS', 'algorithm': scheme, 'liboqs': str(oqs.oqs_version()) if hasattr(oqs, 'oqs_version') else None, 'python': platform.python_version(), 'machine': platform.machine(), 'cpu': cpu, 'clock': 'thread_time_ns', 'scheme_sizes': {'signature_bytes': SIG_BYTES, 'xmss_bytes': XMSS}, 'timing_scope': 'Decode plus stock verification of each payment in memory. The key, digest and order are provided. Frame sizes cover signatures and relay framing only. Both reference modes select raw on a tie. Whole-field mode is an in-panel comparator with the same header and index width.', 'panels': panels}
    payload = (json.dumps(report, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    OUTPUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=OUTPUT.parent, delete=False) as tmp:
        tmp.write(payload)
        temp = Path(tmp.name)
    try:
        os.replace(temp, OUTPUT)
    finally:
        temp.unlink(missing_ok=True)
    concise = {p: {'raw_bytes': data['formats']['raw']['wire_bytes'], 'whole_field_bytes': data['formats']['whole_upper_field']['wire_bytes'], 'suffix_bytes': data['formats']['authentication_suffix']['wire_bytes'], 'extra_bytes_saved': data['extra_saved_vs_whole_upper_field_bytes'], 'suffix_receiver_ratio': data['formats']['authentication_suffix']['median_paired_ratio_to_raw']} for p, data in panels.items()}
    print(json.dumps({'status': 'PASS', 'dataset': str(OUTPUT.relative_to(ROOT)), 'sha256': hashlib.sha256(payload).hexdigest(), 'panels': concise}, sort_keys=True))


if __name__ == '__main__':
    main()
