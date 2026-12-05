"""Measure lossless off-chain SLH-DSA transport over an ordered payment batch.

All modes receive the same ordered public keys and messages from the transaction
context. A frame has a one-byte mode and exactly one record per payment. The
cache is empty at batch boundaries. Stock liboqs verifies each recovered signature.
"""

import argparse
import hashlib
import itertools
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from pathlib import Path

import oqs


ALG = 'SLH_DSA_PURE_SHA2_128S'
SIG_BYTES = 7856
SLOTS = 8
# SHA2-128s has seven hypertree layers. In each of the last four layers,
# cache the 35-element WOTS+ signature and the nine authentication nodes.
CHUNK_SIZES = ([35 * 16] + [16] * 9) * 4
TAIL_BYTES = sum(CHUNK_SIZES)
PREFIX = SIG_BYTES - TAIL_BYTES
ENDS = tuple(itertools.accumulate(CHUNK_SIZES))
CHUNKS = tuple(zip((0,) + ENDS[:-1], ENDS))
MODES = ('literal', 'sorted_suffix', 'payment_order_cache')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def encode(mode, signatures, keys):
    require(len(signatures) == len(keys) and 0 < len(keys) <= 65535, 'batch shape')
    require(all(len(s) == SIG_BYTES for s in signatures), 'signature size')
    wire = bytearray([mode])
    if mode == 0:
        wire.extend(b''.join(signatures))
    elif mode == 1:
        previous = b''
        for i in sorted(range(len(keys)), key=lambda j: signatures[j][::-1]):
            sig = signatures[i]
            k = SIG_BYTES
            if previous:
                while k and sig[k - 1] == previous[k - 1]:
                    k -= 1
            wire.extend(struct.pack('<HH', i, k))
            wire.extend(sig[:k])
            previous = sig
    elif mode == 2:
        slots = [None] * SLOTS
        for pk, sig in zip(keys, signatures):
            slot = pk[0] % SLOTS
            old = slots[slot]
            tail = sig[PREFIX:]
            if old is None or old[0] != pk:
                wire.extend(sig)
            else:
                changed = bytearray()
                mask = 0
                for bit, (a, b) in enumerate(CHUNKS):
                    if old[1][a:b] != tail[a:b]:
                        mask |= 1 << bit
                        changed.extend(tail[a:b])
                wire.extend(mask.to_bytes(5, 'little'))
                wire.extend(sig[:PREFIX])
                wire.extend(changed)
            slots[slot] = (pk, tail)
    else:
        raise ValueError('unknown encoder')
    return bytes(wire)


def decode(wire, keys):
    cursor = 0

    def take(n):
        nonlocal cursor
        end = cursor + n
        require(end <= len(wire), 'truncated frame')
        part = wire[cursor:end]
        cursor = end
        return part

    mode = take(1)[0]
    if mode == 0:
        for i in range(len(keys)):
            yield i, take(SIG_BYTES)
    elif mode == 1:
        seen = bytearray(len(keys))
        previous = b''
        for _ in keys:
            i, k = struct.unpack('<HH', take(4))
            require(i < len(keys) and not seen[i], 'invalid payment index')
            require(k <= SIG_BYTES and (previous or k == SIG_BYTES), 'invalid prefix length')
            seen[i] = 1
            previous = take(k) + previous[k:]
            yield i, previous
    elif mode == 2:
        slots = [None] * SLOTS
        for i, pk in enumerate(keys):
            slot = pk[0] % SLOTS
            old = slots[slot]
            if old is None or old[0] != pk:
                sig = take(SIG_BYTES)
                slots[slot] = (pk, bytearray(sig[PREFIX:]))
            else:
                mask = int.from_bytes(take(5), 'little')
                prefix = take(PREFIX)
                tail = old[1]
                while mask:
                    low = mask & -mask
                    a, b = CHUNKS[low.bit_length() - 1]
                    tail[a:b] = take(b - a)
                    mask ^= low
                sig = prefix + bytes(tail)
            yield i, sig
    else:
        raise ValueError('unknown frame tag')
    require(cursor == len(wire), 'trailing frame bytes')


def check_reconstruction(wire, keys, signatures):
    rows = list(decode(wire, keys))
    require(sorted(i for i, _ in rows) == list(range(len(keys))), 'incomplete batch')
    require(all(s == signatures[i] for i, s in rows), 'signature reconstruction mismatch')
    if wire[0] == 2:
        require([i for i, _ in rows] == list(range(len(keys))), 'payment order changed')


def codec_controls():
    # Exercise each mask bit independently, a zero mask, a full mask, and
    # replacement of a wallet by a different full public key in the same slot.
    base = bytes(SIG_BYTES)
    k1, k2 = bytes(32), bytes([8]) + bytes(31)
    signatures = [base, base]
    for a, _ in CHUNKS:
        altered = bytearray(base)
        altered[PREFIX + a] = 1
        signatures.extend((bytes(altered), base))
    signatures.extend((bytes([255]) * SIG_BYTES, base, base))
    keys = [k1] * (len(signatures) - 2) + [k2, k1]
    for mode in range(3):
        wire = encode(mode, signatures, keys)
        check_reconstruction(wire, keys, signatures)
        for bad in (wire[:-1], wire + b'\0'):
            try:
                list(decode(bad, keys))
            except ValueError:
                continue
            raise ValueError('accepted incomplete or trailing data')
    full = encode(2, [base, base], [k1, k2])
    require(len(full) == 1 + 2 * SIG_BYTES, 'slot collision did not force a literal')
    same = encode(2, [base, base], [k1, k1])
    require(len(same) == 1 + SIG_BYTES + 5 + PREFIX, 'zero-mask size')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def make_payments(name, count, wallet_count):
    from contextlib import ExitStack
    with ExitStack() as handles:
        signers = [handles.enter_context(oqs.Signature(ALG)) for _ in range(wallet_count)]
        public = [s.generate_keypair() for s in signers]
        require(all(len(pk) == 32 for pk in public) and len(set(public)) == wallet_count, 'wallet keys')
        rows = []
        for i in range(count):
            j = i % wallet_count
            message = hashlib.sha256(f'sitoshi/slh/order-cache/v1/{name}/{i}'.encode()).digest()
            rows.append((public[j], message, signers[j].sign(message)))
        return rows


def measure(label, rows, verifier):
    keys, messages, signatures = map(list, zip(*rows))
    frames = [encode(m, signatures, keys) for m in range(3)]
    for frame in frames:
        check_reconstruction(frame, keys, signatures)
    require(not verifier.verify(bytes([messages[0][0] ^ 1]) + messages[0][1:], signatures[0], keys[0]), 'changed message accepted')

    def verify_frame(frame):
        count = 0
        for i, sig in decode(frame, keys):
            require(verifier.verify(messages[i], sig, keys[i]), 'stock verification failed')
            count += 1
        require(count == len(keys), 'verification count')

    # Warm all paths. Each mode then occupies each timing position twice.
    for frame in frames:
        verify_frame(frame)
    samples = [[] for _ in frames]
    for order in itertools.permutations(range(3)):
        for m in order:
            start = time.thread_time_ns()
            verify_frame(frames[m])
            samples[m].append(time.thread_time_ns() - start)
    sizes = list(map(len, frames))
    best_prior = min((0, 1), key=sizes.__getitem__)
    selected = min(range(3), key=sizes.__getitem__)
    by_mode = {}
    for m, name in enumerate(MODES):
        by_mode[name] = {
            'frame_bytes': sizes[m], 'frame_sha256': digest(frames[m]),
            'thread_cpu_ns': samples[m], 'median_decode_verify_ms': statistics.median(samples[m]) / 1e6,
            'median_paired_ratio_to_literal': statistics.median(a / b for a, b in zip(samples[m], samples[0]))}
    tags = [None] * SLOTS
    hits = 0
    for pk in keys:
        slot = pk[0] % SLOTS
        hits += tags[slot] == pk
        tags[slot] = pk
    return {'batch': label, 'payments': len(keys), 'wallets': len(set(keys)),
            'fixture_sha256': digest(b''.join(pk + msg + sig for pk, msg, sig in rows)),
            'cache_hits': hits, 'occupied_slots': sum(t is not None for t in tags),
            'modes': by_mode, 'smaller_baseline': MODES[best_prior], 'smallest_frame': MODES[selected],
            'cache_bytes_saved_vs_smaller_baseline': sizes[best_prior] - sizes[2],
            'cache_cpu_ratio_to_smaller_baseline': statistics.median(a / b for a, b in zip(samples[2], samples[best_prior]))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    codec_controls()
    global ALG
    candidates = ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')
    normalize = lambda s: ''.join(c for c in s.lower() if c.isalnum())
    enabled = {normalize(s): s for s in oqs.get_enabled_sig_mechanisms()}
    ALG = next((enabled[normalize(c)] for c in candidates if normalize(c) in enabled), None)
    require(ALG is not None, 'SLH-DSA pure SHA2-128s unavailable')
    affinity = os.sched_getaffinity(0)
    cpu = min(affinity)
    os.sched_setaffinity(0, {cpu})
    try:
        with oqs.Signature(ALG) as verifier:
            require(verifier.details['length_signature'] == SIG_BYTES, 'backend signature size')
            same = make_payments('one-wallet', 256, 1)
            batches = [measure(f'one-wallet-{n}', same[:n], verifier) for n in (16, 64, 256)]
            for label, count, wallets in [('four-wallet-round-robin', 64, 4), ('independent', 16, 16)]:
                batches.append(measure(label, make_payments(label, count, wallets), verifier))
    finally:
        os.sched_setaffinity(0, affinity)
    result = {'status': 'PASS', 'schema': 1, 'algorithm': ALG, 'liboqs_version': oqs.oqs_version(),
              'source_sha256': digest(Path(__file__).read_bytes()), 'machine': platform.machine(),
              'python_version': platform.python_version(), 'cpu': cpu, 'clock': 'thread_time_ns',
              'signature_bytes': SIG_BYTES, 'cache_slots': SLOTS, 'tail_bytes_per_occupied_slot': TAIL_BYTES,
              'scope': 'Off-chain signature frames. All modes start with ordered public keys and payment digests available. Timings include Python decoding, payment lookup and stock liboqs verification. Key generation, signing, sender encoding and network I/O are outside the timer. The one-wallet batches are nested prefixes.',
              'batches': batches}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=args.output.parent, encoding='utf-8', delete=False) as out:
        temp = Path(out.name)
        try:
            json.dump(result, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temp.read_text(encoding='utf-8')) == result, 'dataset readback')
        os.replace(temp, args.output)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(args.output), 'sha256': digest(args.output.read_bytes()),
                      'batches': [{'batch': b['batch'], 'frame_bytes': {m: v['frame_bytes'] for m, v in b['modes'].items()},
                                   'cache_hits': b['cache_hits'], 'cache_cpu_ratio_to_smaller_baseline': b['cache_cpu_ratio_to_smaller_baseline']} for b in batches]}, allow_nan=False))


if __name__ == '__main__':
    main()
