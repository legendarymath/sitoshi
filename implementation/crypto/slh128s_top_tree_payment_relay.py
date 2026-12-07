"""Measure lossless reuse of the top XMSS tree in pure SLH-DSA-SHA2-128s.

Both experimental frames carry every 32-byte public key and every 32-byte
message. Each starts with a mode byte and a two-byte big-endian record count.
Mode 0 carries the canonical signatures verbatim. Mode 1 carries R and the
lower signature components verbatim. Its top WOTS signature and nine auth
nodes are literal on first occurrence of their addresses under the full key.
All caches are local to one bounded frame. Ordinary SLH verification follows
decoding. This is a transport experiment for synthetic payment digests.
"""

import hashlib
import io
import json
import os
import platform
import statistics
import time

import oqs


N = 16
WOTS_BYTES = 35 * N
HEIGHT = 9
SIG_BYTES = 7856
TOP_START = SIG_BYTES - WOTS_BYTES - HEIGHT * N
MAX_RECORDS = 32


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def top_leaf(pk, message, randomizer):
    # FIPS 205 pure signing with empty context. The 30 bytes of H_msg
    # fit in MGF1's first SHA-256 output block. Bytes 21..27 encode the
    # 54-bit initial tree index. Its high nine bits select the top leaf.
    formatted = b'\x00\x00' + message
    inner = sha(randomizer + pk + formatted)
    block = sha(randomizer + pk[:N] + inner + bytes(4))
    tree = int.from_bytes(block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def components(pk, leaf):
    yield (pk, HEIGHT, leaf), WOTS_BYTES
    for height in range(HEIGHT):
        yield (pk, height, (leaf >> height) ^ 1), N


def header(mode, count):
    require(1 <= count <= MAX_RECORDS, 'unsupported frame count')
    return bytes([mode]) + count.to_bytes(2, 'big')


def raw_frame(records):
    return header(0, len(records)) + b''.join(pk + msg + sig for pk, msg, sig in records)


def pack(records):
    output = bytearray(header(1, len(records)))
    cache = {}
    skipped = {'wots': 0, 'auth': 0}
    for pk, msg, sig in records:
        require((len(pk), len(msg), len(sig)) == (32, 32, SIG_BYTES), 'record width')
        output.extend(pk + msg + sig[:TOP_START])
        leaf = top_leaf(pk, msg, sig[:N])
        pos = TOP_START
        for address, width in components(pk, leaf):
            value = sig[pos:pos + width]
            pos += width
            if address not in cache:
                cache[address] = value
                output.extend(value)
            elif cache[address] == value:
                skipped['wots' if width == WOTS_BYTES else 'auth'] += 1
            else:
                # A relay can preserve arbitrary bytes, even for a signature
                # whose contents disagree with an earlier record at this address.
                return raw_frame(records), {'wots': 0, 'auth': 0}, True
        require(pos == len(sig), 'signature layout')
    if not any(skipped.values()):
        return raw_frame(records), skipped, False
    return bytes(output), skipped, False


def read_exact(source, count):
    data = source.read(count)
    require(len(data) == count, 'short frame')
    return data


def unpack(frame):
    source = io.BytesIO(frame)
    mode, hi, lo = read_exact(source, 3)
    count = 256 * hi + lo
    require(mode in (0, 1) and 1 <= count <= MAX_RECORDS, 'invalid header')
    records = []
    cache = {}
    for _ in range(count):
        pk, msg = read_exact(source, 32), read_exact(source, 32)
        if mode == 0:
            sig = read_exact(source, SIG_BYTES)
        else:
            restored = bytearray(read_exact(source, TOP_START))
            leaf = top_leaf(pk, msg, restored[:N])
            for address, width in components(pk, leaf):
                if address not in cache:
                    cache[address] = read_exact(source, width)
                restored.extend(cache[address])
            sig = bytes(restored)
        records.append((pk, msg, sig))
    require(source.read(1) == b'', 'trailing bytes')
    return records


def rejects_frame(frame):
    try:
        unpack(frame)
    except ValueError:
        return True
    return False


def decode_times(raw, packed, expected):
    samples = {'raw': [], 'selected': []}
    for trial in range(12):
        pair = [('raw', raw), ('selected', packed)]
        for name, frame in pair[::1 if trial % 2 == 0 else -1]:
            start = time.thread_time_ns()
            recovered = unpack(frame)
            elapsed = time.thread_time_ns() - start
            require(recovered == expected, 'timed decode differs')
            samples[name].append(elapsed)
    return {name: statistics.median(values) for name, values in samples.items()}


def measure(records, verifier, key_count):
    raw = raw_frame(records)
    frame, skipped, conflict = pack(records)
    require(not conflict, 'valid signatures disagree at a predicted shared address')
    recovered = unpack(frame)
    require(recovered == records, 'reconstructed bytes differ')
    require(all(verifier.verify(msg, sig, pk) for pk, msg, sig in recovered), 'liboqs verification failed')
    saving = len(raw) - len(frame)
    require(saving == skipped['wots'] * WOTS_BYTES + skipped['auth'] * N, 'wire accounting')
    require(rejects_frame(frame[:-1]) and rejects_frame(frame + b'\x00'), 'framing control')
    if key_count == len(records):
        require(frame == raw and saving == 0, 'independent-key control must select raw')
    else:
        # Two leaves can coincide or share high path nodes. The complete
        # grid must actually exercise reconstruction on both reused-key panels.
        require(frame[0] == 1 and saving > 0, 'reuse path was not exercised')
    return {'payments': len(records), 'signing_keys': key_count, 'raw_frame_B': len(raw),
            'selected_frame_B': len(frame), 'saving_B': saving, 'mode': frame[0],
            'omitted_wots_blocks': skipped['wots'], 'omitted_auth_nodes': skipped['auth'],
            'distinct_key_leaf_pairs': len({(pk, top_leaf(pk, msg, sig[:N])) for pk, msg, sig in records}),
            'median_decode_thread_ns_per_frame': decode_times(raw, frame, records),
            'canonical_frame_sha256': sha(raw).hex()}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    names = [name for name in oqs.get_enabled_sig_mechanisms()
             if ''.join(c.lower() for c in name if c.isalnum()) in
             ('slhdsapuresha2128s', 'slhdsasha2128s')]
    require(bool(names), 'standardized pure SLH-DSA-SHA2-128s unavailable')
    alg = sorted(names)[0]
    signers = []
    keys = []
    try:
        for _ in range(MAX_RECORDS):
            signer = oqs.Signature(alg)
            signers.append(signer)
            keys.append(signer.generate_keypair())
        require(len(set(keys)) == MAX_RECORDS, 'key corpus contains duplicates')
        messages = [sha(b'Sitoshi SLH relay fixture v1' + i.to_bytes(4, 'big')) for i in range(MAX_RECORDS)]
        panels = []
        with oqs.Signature(alg) as verifier:
            for key_count in (1, 4, MAX_RECORDS):
                records = []
                for i, msg in enumerate(messages):
                    index = i % key_count
                    records.append((keys[index], msg, signers[index].sign(msg)))
                panels.append(measure(records, verifier, key_count))
            pk, msg, sig = records[0]
            # Same top address, conflicting bytes. A raw fallback must restore
            # both records exactly, leaving the rejection to the verifier.
            altered = sig[:-1] + bytes([sig[-1] ^ 1])
            bad_pair = [(pk, msg, sig), (pk, msg, altered)]
            frame, _, conflict = pack(bad_pair)
            require(conflict and frame[0] == 0 and unpack(frame) == bad_pair, 'literal fallback')
            require(not verifier.verify(msg, altered, pk), 'altered signature accepted')
            # Exercise top WOTS omission even on a run with no random top-leaf collision.
            repeated = [records[0], records[0]]
            frame, skipped, conflict = pack(repeated)
            require(not conflict and skipped == {'wots': 1, 'auth': HEIGHT} and unpack(frame) == repeated,
                    'repeated-record control')
        print(json.dumps({'status': 'PASS', 'algorithm': alg, 'liboqs': oqs.oqs_version(),
                          'architecture': platform.machine(), 'cpu': cpu, 'panels': panels,
                          'timing_scope': 'Twelve paired in-memory Python decodes on one pinned CPU. Signature verification runs outside the timer.',
                          'wire_scope': 'Complete experimental record frames. Bitcoin transaction framing, network transport and consensus weight are outside the measurement.'}, sort_keys=True))
    finally:
        for signer in signers:
            signer.free()


if __name__ == '__main__':
    main()
