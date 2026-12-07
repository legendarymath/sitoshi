"""Measure a lower bound on lossless, aligned literal/copy SLH-DSA relay.

Both ends know the algorithm, ordered messages, key, and signature count.
The dictionary starts empty. Each aligned 16-byte output word originates
in a transmitted literal or a copy of that word. Trace any copy back to
its literal: distinct word values require distinct literals. Thus 16*D
bytes are necessary even with free references, lengths and permutation.
This argument does not cover hash regeneration, entropy coding of literal
values, preloaded dictionaries, or a proof of signature verification.
"""
import hashlib
import json
import os
import statistics
import time
from concurrent.futures import ProcessPoolExecutor

import oqs

WORD = 16
SIG = 7856
WIDTHS = (16, 64, 256, 1024)
TARGET = 50_000
DOMAIN = b'Sitoshi/SLH128s/literal-copy-floor/v1\x00'


def message(i):
    return hashlib.sha256(DOMAIN + i.to_bytes(4, 'big')).digest()


def sign_group(job):
    alg, secret, start, stop = job
    with oqs.Signature(alg, secret_key=secret) as signer:
        return [signer.sign(message(i)) for i in range(start, stop)]


def uint(value):
    encoded = bytearray()
    while value >= 128:
        encoded.append(128 | (value & 127))
        value >>= 7
    encoded.append(value)
    return encoded


def read_uint(data, pos):
    value = 0
    for shift in (0, 7, 14, 21):
        if pos == len(data):
            raise ValueError('truncated integer')
        byte = data[pos]
        pos += 1
        value |= (byte & 127) << shift
        if byte < 128:
            if shift and byte == 0:
                raise ValueError('nonminimal integer')
            return value, pos
    raise ValueError('oversize integer')


def encode(raw):
    if len(raw) % WORD:
        raise ValueError('unaligned fixture')
    words = [raw[i:i + WORD] for i in range(0, len(raw), WORD)]
    last = {}
    encoded = bytearray([1])
    literal = 0
    i = 0
    runs = 0

    def flush(start, end):
        if start < end:
            encoded.extend(uint(2 * (end - start)))
            encoded.extend(raw[start * WORD:end * WORD])

    while i < len(words):
        previous = last.get(words[i])
        if previous is None:
            last[words[i]] = i
            i += 1
            continue
        flush(literal, i)
        length = 1
        distance = i - previous
        while length < distance and i + length < len(words) and words[previous + length] == words[i + length]:
            length += 1
        encoded.extend(uint(2 * length + 1))
        encoded.extend(uint(distance))
        for j in range(i, i + length):
            last[words[j]] = j
        i += length
        literal = i
        runs += 1
    flush(literal, len(words))
    raw_frame = b'\x00' + raw
    selected = bytes(encoded) if len(encoded) < len(raw_frame) else raw_frame
    return selected, runs


def decode(frame, size):
    if not frame or size % WORD or not 0 <= size <= WIDTHS[-1] * SIG:
        raise ValueError('invalid frame or expected size')
    if frame[0] == 0:
        if len(frame) != size + 1:
            raise ValueError('raw length')
        return frame[1:]
    if frame[0] != 1:
        raise ValueError('mode')
    pos = 1
    out = bytearray()
    while len(out) < size:
        token, pos = read_uint(frame, pos)
        count = (token >> 1) * WORD
        if not 0 < count <= size - len(out):
            raise ValueError('run length')
        if token & 1:
            distance, pos = read_uint(frame, pos)
            back = distance * WORD
            if not count <= back <= len(out):
                raise ValueError('copy range')
            start = len(out) - back
            out.extend(out[start:start + count])
        else:
            if count > len(frame) - pos:
                raise ValueError('truncated literals')
            out.extend(frame[pos:pos + count])
            pos += count
    if pos != len(frame):
        raise ValueError('trailing bytes')
    return bytes(out)


def controls():
    a, b, c = (bytes([k]) * WORD for k in (1, 2, 3))
    fixture = a + b + c + a + b + c + a
    packet, runs = encode(fixture)
    assert packet[0] == 1 and runs and decode(packet, len(fixture)) == fixture
    assert encode(a + b + c)[0] == b'\x00' + a + b + c
    for bad in (packet[:-1], packet + b'\x00', b'\x01\x03\x01', b'\x01\x00', b'\x01\x82\x00' + a):
        try:
            decode(bad, len(fixture))
        except ValueError:
            continue
        raise AssertionError('invalid frame accepted')


def checked_run(verifier, pk, messages, frame):
    start = time.thread_time_ns()
    raw = decode(frame, len(messages) * SIG)
    for i, msg in enumerate(messages):
        signature = raw[i * SIG:(i + 1) * SIG]
        if not verifier.verify(msg, signature, pk):
            raise AssertionError(f'stock verification failed at payment {i}')
    return time.thread_time_ns() - start


def main():
    controls()
    enabled = set(oqs.get_enabled_sig_mechanisms())
    alg = next((name for name in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple') if name in enabled), None)
    if alg is None:
        raise RuntimeError('SHA2-128s backend unavailable: ' + repr(sorted(n for n in enabled if '128s' in n.lower())))
    with oqs.Signature(alg) as signer:
        pk = signer.generate_keypair()
        secret = signer.export_secret_key()
    workers = min(8, len(os.sched_getaffinity(0)))
    n = WIDTHS[-1]
    jobs = [(alg, secret, start, min(start + 16, n)) for start in range(0, n, 16)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        signatures = [s for group in pool.map(sign_group, jobs) for s in group]
    assert len(pk) == 32 and len(signatures) == n and all(len(s) == SIG for s in signatures)
    msgs = [message(i) for i in range(n)]
    assert len(set(msgs)) == n
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    rows = []
    with oqs.Signature(alg) as verifier:
        assert not verifier.verify(msgs[1], signatures[0], pk)
        for width in WIDTHS:
            raw = b''.join(signatures[:width])
            plain = b'\x00' + raw
            packet, runs = encode(raw)
            assert decode(packet, len(raw)) == raw
            distinct = len({raw[i:i + WORD] for i in range(0, len(raw), WORD)})
            floor = WORD * distinct
            assert floor <= len(packet) <= len(plain)
            raw_ns, selected_ns = [], []
            frames = ((plain, raw_ns), (packet, selected_ns))
            for trial in range(4):
                for frame, samples in (frames if trial % 2 == 0 else reversed(frames)):
                    samples.append(checked_run(verifier, pk, msgs[:width], frame))
            rows.append({'payments': width, 'distinct_aligned_words': distinct,
                         'free_reference_floor_B': floor, 'floor_excludes_sub_50000_B': floor >= TARGET,
                         'raw_frame_B': len(plain), 'selected_frame_B': len(packet),
                         'mode': 'copy' if packet[0] else 'raw', 'copy_runs_in_candidate': runs,
                         'max_further_saving_in_model_B': len(packet) - floor,
                         'raw_stock_check_ns': raw_ns, 'selected_stock_check_ns': selected_ns,
                         'median_paired_extra_receiver_ns': statistics.median(b - a for a, b in zip(raw_ns, selected_ns)),
                         'fixture_sha256': hashlib.sha256(pk + b''.join(msgs[:width]) + raw).hexdigest()})
    print(json.dumps({'algorithm_reported_by_liboqs': alg, 'rows': rows,
                      'scope': 'One fresh key, nested prefixes, synthetic ordered messages. Counts include one frame mode byte and exclude common key and messages. Receiver thread CPU includes decode and all stock signature checks. The floor applies only to verbatim aligned-word copying with an empty dictionary.'}))


if __name__ == '__main__':
    main()
