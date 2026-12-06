"""Measure reuse of literal top-tree fields in separately signed SLH-DSA payments.

The transport already supplies the ordered public keys and messages. One mode
byte selects a raw or shared signature section. Decoding maintains a dictionary
local to that section. Stock signatures and their Bitcoin weight are unchanged.
Run on Linux with liboqs-python. All keys generated here are test fixtures.
"""
import hashlib
import json
import multiprocessing as mp
import os
import platform
import statistics
import time
from collections import Counter

import oqs

N = 16
HEIGHT = 9
WOTS = 35 * N
SIG = 7856
PREFIX = SIG - WOTS - HEIGHT * N
MAX_COUNT = 1024
PANELS = (16, 64, 256, MAX_COUNT)
WORK_KEY = None
METHOD = None


def require(value, message):
    if not value:
        raise ValueError(message)


def select_method():
    def norm(name):
        return ''.join(c for c in name.upper() if c.isalnum())
    names = [s for s in oqs.get_enabled_sig_mechanisms()
             if norm(s) in {'SLHDSAPURESHA2128S', 'SLHDSASHA2128S'}]
    require(len(names) == 1, f'Expected one pure SLH-DSA-SHA2-128s method, got {names}')
    return names[0]


def make_key(method):
    with oqs.Signature(method) as signer:
        pk = bytes(signer.generate_keypair())
        require(len(pk) == 2 * N, 'Unexpected public key length')
        return pk, bytes(signer.export_secret_key())


def init_worker(method, secret):
    global METHOD, WORK_KEY
    METHOD, WORK_KEY = method, secret


def sign_fixture(task):
    independent, index = task
    label = b'independent' if independent else b'shared'
    message = hashlib.sha256(b'Sitoshi SLH transport fixture/' + label + index.to_bytes(4, 'big')).digest()
    pk, sk = make_key(METHOD) if independent else (None, WORK_KEY)
    with oqs.Signature(METHOD, secret_key=sk) as signer:
        sig = bytes(signer.sign(message))
    require(len(sig) == SIG, 'Unexpected signature length')
    return pk, message, sig


def top_leaf(pk, message, r):
    # Pure SLH-DSA, empty context. H_msg uses MGF1-SHA256. The first
    # digest block contains the 21 FORS bytes and all seven tree bytes.
    inner = hashlib.sha256(r + pk + b'\x00\x00' + message).digest()
    block0 = hashlib.sha256(r + pk[:N] + inner + bytes(4)).digest()
    tree = int.from_bytes(block0[21:28], 'big') & ((1 << 54) - 1)
    return tree >> (54 - HEIGHT)


def fields(pk, msg, r):
    leaf = top_leaf(pk, msg, r)
    # At one top leaf, WOTS signs the root of one fixed child tree.
    yield (pk, -1, leaf), WOTS
    for height in range(HEIGHT):
        yield (pk, height, (leaf >> height) ^ 1), N


def check_context(context):
    require(1 <= len(context) <= MAX_COUNT, 'Payment count outside fixture bounds')
    require(all(len(pk) == 2 * N and len(msg) == 32 for pk, msg in context), 'Invalid fixture context')


def encode(context, signatures):
    check_context(context)
    require(len(context) == len(signatures), 'Signature count mismatch')
    require(all(len(sig) == SIG for sig in signatures), 'Invalid signature length')
    raw = b'\x00' + b''.join(signatures)
    packed = bytearray(b'\x01')
    seen = {}
    saved = Counter()
    for (pk, msg), sig in zip(context, signatures):
        packed.extend(sig[:PREFIX])
        pos = PREFIX
        for key, size in fields(pk, msg, sig[:N]):
            value = sig[pos:pos + size]
            pos += size
            if key not in seen:
                seen[key] = value
                packed.extend(value)
            elif seen[key] == value:
                saved['WOTS' if key[1] == -1 else 'auth'] += size
            else:
                # Preserve arbitrary input bytes if a coordinate disagrees.
                return raw, {'raw_reason': 'coordinate disagreement'}
        require(pos == SIG, 'Top-tree layout mismatch')
    require(len(raw) - len(packed) == sum(saved.values()), 'Wire accounting mismatch')
    if len(packed) >= len(raw):
        return raw, {'raw_reason': 'no saving'}
    return bytes(packed), {'WOTS_B': saved['WOTS'], 'auth_B': saved['auth']}


def decode(context, wire):
    check_context(context)
    require(bool(wire), 'Missing section mode')
    if wire[0] == 0:
        require(len(wire) == 1 + len(context) * SIG, 'Wrong raw section length')
        return [wire[i:i + SIG] for i in range(1, len(wire), SIG)]
    require(wire[0] == 1, 'Unknown section mode')
    pos = 1
    seen = {}
    signatures = []

    def take(size):
        nonlocal pos
        end = pos + size
        require(end <= len(wire), 'Truncated shared section')
        data = wire[pos:end]
        pos = end
        return data

    for pk, msg in context:
        sig = bytearray(take(PREFIX))
        for key, size in fields(pk, msg, sig[:N]):
            if key not in seen:
                seen[key] = take(size)
            sig.extend(seen[key])
        require(len(sig) == SIG, 'Reconstructed length mismatch')
        signatures.append(bytes(sig))
    require(pos == len(wire), 'Trailing section bytes')
    return signatures


def expect_invalid(context, wire):
    try:
        decode(context, wire)
    except ValueError:
        return
    raise AssertionError('Malformed section decoded')


def timed_ms(fn):
    start = time.thread_time_ns()
    value = fn()
    return value, (time.thread_time_ns() - start) / 1e6


def measure(method, label, rows):
    context = [(pk, msg) for pk, msg, _ in rows]
    signatures = [sig for _, _, sig in rows]
    raw = b'\x00' + b''.join(signatures)
    (packed, savings), encode_ms = timed_ms(lambda: encode(context, signatures))
    same_owner = label == 'shared'
    require(packed[0] == int(same_owner), f'Unexpected mode for {label}: {savings}')
    if same_owner:
        require(savings['auth_B'] > 0, 'Shared panel did not reuse authentication nodes')
    else:
        require(len(set(pk for pk, _ in context)) == len(rows), 'Control reused a public key')
        require(savings == {'raw_reason': 'no saving'} and packed == raw, 'Independent-key control failed')
    recovered, decode_ms = timed_ms(lambda: decode(context, packed))
    require(recovered == signatures, 'Signature bytes changed')
    expect_invalid(context, packed[:-1])
    expect_invalid(context, packed + b'\x00')
    expect_invalid(context, b'\xff')
    pairs = []
    with oqs.Signature(method) as verifier:
        def replay(wire):
            decoded = decode(context, wire)
            for (pk, msg), sig in zip(context, decoded):
                require(verifier.verify(msg, sig, pk), 'Stock verification failed')
        # Warm both modes, then balance their order. Each timed path includes
        # decoding, copying into stock signatures and every public-API verify.
        replay(raw)
        replay(packed)
        for order in [('raw', 'selected'), ('selected', 'raw')] * 2:
            times = {}
            for name in order:
                wire = raw if name == 'raw' else packed
                _, times[name] = timed_ms(lambda: replay(wire))
            pairs.append(times)
    return {'layout': label, 'payments': len(rows), 'unframed_signature_B': SIG * len(rows),
            'raw_section_B': len(raw), 'selected_section_B': len(packed),
            'net_B_vs_unframed': SIG * len(rows) - len(packed), 'breakdown': savings,
            'encode_cpu_ms': encode_ms, 'decode_cpu_ms': decode_ms, 'replay_cpu_ms': pairs,
            'median_paired_cpu_ratio': statistics.median(p['selected'] / p['raw'] for p in pairs),
            'raw_section_sha256': hashlib.sha256(raw).hexdigest(),
            'selected_section_sha256': hashlib.sha256(packed).hexdigest()}


def main():
    method = select_method()
    pk, sk = make_key(method)
    cpus = sorted(os.sched_getaffinity(0))
    workers = min(16, len(cpus))
    tasks = [(False, i) for i in range(MAX_COUNT)] + [(True, i) for i in range(64)]
    with mp.get_context('spawn').Pool(workers, initializer=init_worker, initargs=(method, sk)) as pool:
        results = pool.map(sign_fixture, tasks, chunksize=2)
    common = [(pk, msg, sig) for _, msg, sig in results[:MAX_COUNT]]
    independent = results[MAX_COUNT:]
    os.sched_setaffinity(0, {cpus[0]})
    reports = [measure(method, 'shared', common[:n]) for n in PANELS]
    reports.append(measure(method, 'independent', independent))
    print(json.dumps({'status': 'PASS', 'method': method, 'liboqs': oqs.oqs_version(),
                      'architecture': platform.machine(), 'fixture_workers': workers,
                      'verification_cpu': cpus[0], 'panels': reports,
                      'scope': 'Ordered keys and digests supplied to both decoders. Fresh signatures per run. Shared panels are nested prefixes. Every payer still requires a stock verification. No consensus weight or cross-key aggregation credit.'}, indent=2))


if __name__ == '__main__':
    main()
