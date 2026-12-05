"""Measure two delivery choices for a detached 256-owner sweep approval.

The caller authenticates each ordered prevout's amount and two-key policy root.
A wallet authorizes either credential when it creates the policy. Both signing
keys must therefore remain secure. A warm receiver retains one UOV public key
and the sibling digest needed to open its root. A cold receiver holds only the
prevout metadata. All network bytes needed beyond that state are in the packet.
Outputs are synthetic. This file exercises no Bitcoin consensus spending rule.
"""

import hashlib
import json
import os
import platform
import statistics
import struct
import sys
import tempfile
import time
from pathlib import Path

import oqs


N = 256
LIMIT = 50000
PASSES = 5
UOV = 'OV-Is-pkc'
SQI = 'SQIsign-p324-3'
MAGIC = b'USF1'
TAG = b'Sitoshi/UOV-SQI/sweep-benchmark/v1\x00'
AMOUNT = 100000
PAYOUT = N * AMOUNT - 120000
DEST = bytes.fromhex('512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
MODES_LEN = N // 4


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def leaf(which, key):
    return digest(TAG + b'K' + bytes([which]) + key)


def root(left, right):
    return digest(TAG + b'R' + left + right)


def outpoint(i):
    return digest(TAG + b'O' + struct.pack('<I', i)) + bytes(4)


def transaction(value):
    # Version 2, 256 empty-scriptSig inputs, one P2TR payout, locktime zero.
    ins = b''.join(outpoint(i) + b'\x00\xfd\xff\xff\xff' for i in range(N))
    return (struct.pack('<I', 2) + b'\xfd\x00\x01' + ins + b'\x01' +
            struct.pack('<Q', value) + bytes([len(DEST)]) + DEST + bytes(4))


TX = transaction(PAYOUT)
VALUE_OFFSET = len(TX) - len(DEST) - 4 - 1 - 8


def signed_context(tx, roots):
    # Fixed-size records ordered exactly as the transaction inputs.
    meta = b''.join(outpoint(i) + struct.pack('<Q', AMOUNT) + r for i, r in enumerate(roots))
    return digest(TAG + b'M' + tx + meta)


def credential(name):
    with oqs.Signature(name) as signer:
        public = signer.generate_keypair()
        return public, signer.export_secret_key()


def sign(name, secret, message):
    with oqs.Signature(name, secret_key=secret) as signer:
        return signer.sign(message)


def fixture():
    keys, roots, secrets = [], [], []
    for i in range(N):
        up, us = credential(UOV)
        sp, ss = credential(SQI)
        left, right = leaf(0, up), leaf(1, sp)
        keys.append((up, sp, left, right))
        roots.append(root(left, right))
        secrets.append((us, ss))
        if (i + 1) % 64 == 0:
            print(f'Generated credentials for {i + 1} owners', file=sys.stderr, flush=True)
    msg = signed_context(TX, roots)
    signatures = []
    for i, (us, ss) in enumerate(secrets):
        signatures.append((sign(UOV, us, msg), sign(SQI, ss, msg)))
        if (i + 1) % 64 == 0:
            print(f'Signed for {i + 1} owners', file=sys.stderr, flush=True)
    check(len(set(roots)) == N, 'duplicate owner root')
    return keys, roots, signatures


def records(keys, signatures):
    # Mode 0 uses cached UOV, 1 resends UOV, 2 discloses SQIsign.
    return [(us, up + right + us, sp + left + ss)
            for (up, sp, left, right), (us, ss) in zip(keys, signatures, strict=True)]


def packet(entries, misses, fallback):
    modes = bytearray(MODES_LEN)
    body = bytearray()
    for i, owner in enumerate(entries):
        mode = fallback if i < misses else 0
        modes[i // 4] |= mode << (2 * (i % 4))
        body.extend(owner[mode])
    return MAGIC + TX + modes + body


def verify(raw, roots, cache, engines, sizes):
    base = len(MAGIC) + len(TX)
    check(len(raw) >= base + MODES_LEN and raw[:4] == MAGIC, 'framing')
    tx = raw[4:base]
    check(tx[:VALUE_OFFSET] == TX[:VALUE_OFFSET] and tx[VALUE_OFFSET + 8:] == TX[VALUE_OFFSET + 8:], 'transaction template')
    check(0 < struct.unpack_from('<Q', tx, VALUE_OFFSET)[0] <= N * AMOUNT, 'output value')
    msg = signed_context(tx, roots)
    cursor = base + MODES_LEN

    def take(size):
        nonlocal cursor
        end = cursor + size
        check(end <= len(raw), 'truncated record')
        value = raw[cursor:end]
        cursor = end
        return value

    for i in range(N):
        mode = (raw[base + i // 4] >> (2 * (i % 4))) & 3
        check(mode <= 2, 'reserved mode')
        branch = int(mode == 2)
        pk_size, sig_size = sizes[branch]
        if mode == 0:
            check(i in cache, 'missing cached key')
            public, sibling = cache[i]
        else:
            public, sibling = take(pk_size), take(32)
        check(len(public) == pk_size and len(sibling) == 32, 'cache format')
        h = leaf(branch, public)
        opened = root(sibling, h) if branch else root(h, sibling)
        check(opened == roots[i], 'policy opening')
        signature = take(sig_size)
        check(engines[branch].verify(msg, signature, public), 'signature')
    check(cursor == len(raw), 'trailing data')


def expect_failure(reason, raw, roots, cache, engines, sizes):
    try:
        verify(raw, roots, cache, engines, sizes)
    except ValueError as exc:
        check(str(exc) == reason, f'expected {reason}, got {exc}')
        return
    raise RuntimeError('accepted control ' + reason)


def changed(raw, offset):
    out = bytearray(raw)
    out[offset] ^= 1
    return bytes(out)


def measured_boundary(entries, mode):
    # Accumulate actual serialized record lengths for every prefix of missing keys.
    # The encoder uses the same fixed two-bit field for all three choices.
    lengths = [len(packet(entries, 0, mode))]
    for row in entries:
        lengths.append(lengths[-1] + len(row[mode]) - len(row[0]))
    check(all(a < b for a, b in zip(lengths, lengths[1:])), 'non-increasing packet sizes')
    check(lengths[0] < LIMIT <= lengths[-1], 'fixture has no interior crossing')
    return max(i for i, size in enumerate(lengths) if size < LIMIT), lengths


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check(set((UOV, SQI)) <= set(oqs.get_enabled_sig_mechanisms()), 'required liboqs algorithms unavailable')
    keys, roots, signatures = fixture()
    entries = records(keys, signatures)
    cached = [(up, right) for up, _, _, right in keys]
    cuts, sizes_by_miss = {}, {}
    for mode in (1, 2):
        cuts[mode], sizes_by_miss[mode] = measured_boundary(entries, mode)
    points = sorted({0, 1, N, *cuts.values(), *(x + 1 for x in cuts.values())})
    rows = []
    with oqs.Signature(UOV) as uv, oqs.Signature(SQI) as sv:
        engines = (uv, sv)
        sizes = [(e.details['length_public_key'], e.details['length_signature']) for e in engines]
        for (up, sp, _, _), (us, ss) in zip(keys, signatures, strict=True):
            check([(len(up), len(us)), (len(sp), len(ss))] == sizes, 'requires fixed-width encodings')
        for misses in points:
            cache = {i: cached[i] for i in range(misses, N)}
            wire = {m: packet(entries, misses, m) for m in (1, 2)}
            times = {1: [], 2: []}
            for m in (1, 2):
                check(len(wire[m]) == sizes_by_miss[m][misses], 'serialized length mismatch')
                verify(wire[m], roots, cache, engines, sizes)
            for p in range(PASSES):
                for m in ((1, 2) if p % 2 == 0 else (2, 1)):
                    start = time.thread_time_ns()
                    verify(wire[m], roots, cache, engines, sizes)
                    times[m].append(time.thread_time_ns() - start)
            results = {}
            for m, name in ((1, 'resend_uov'), (2, 'use_sqisign')):
                results[name] = {'wire_bytes': len(wire[m]), 'below_limit': len(wire[m]) < LIMIT,
                                 'sha256': digest(wire[m]).hex(), 'verify_thread_ns': times[m],
                                 'median_verify_ms': statistics.median(times[m]) / 1e6}
            rows.append({'missing_keys': misses, 'cached_key_and_opening_bytes': sum(len(a) + len(b) for a, b in cache.values()),
                         'encodings': results, 'paired_median_extra_ns_for_sqisign': statistics.median(b - a for a, b in zip(times[1], times[2]))})
            print(f'Checked both encodings with {misses} missing keys', file=sys.stderr, flush=True)
        all_cached = dict(enumerate(cached))
        warm = packet(entries, 0, 2)
        mixed = packet(entries, 1, 2)
        rest = {i: cached[i] for i in range(1, N)}
        body = 4 + len(TX) + MODES_LEN
        expect_failure('missing cached key', warm, roots, rest, engines, sizes)
        expect_failure('policy opening', warm, roots, {**all_cached, 0: cached[1]}, engines, sizes)
        expect_failure('policy opening', changed(mixed, body + sizes[1][0]), roots, rest, engines, sizes)
        expect_failure('signature', changed(mixed, 4 + VALUE_OFFSET), roots, rest, engines, sizes)
        expect_failure('signature', changed(warm, body), roots, all_cached, engines, sizes)
        expect_failure('truncated record', mixed[:-1], roots, rest, engines, sizes)
        expect_failure('trailing data', mixed + b'\x00', roots, rest, engines, sizes)
        reserved = bytearray(mixed)
        reserved[4 + len(TX)] |= 3
        expect_failure('reserved mode', bytes(reserved), roots, rest, engines, sizes)
    result = {'status': 'PASS', 'owners': N, 'unsigned_tx_bytes': len(TX), 'strict_byte_limit': LIMIT,
              'max_missing_below_limit': {'resend_uov': cuts[1], 'use_sqisign': cuts[2]},
              'sizes_pk_sig': {name: list(pair) for name, pair in zip((UOV, SQI), sizes, strict=True)},
              'rows': rows, 'pinned_cpu': cpu,
              'machine': platform.machine(), 'liboqs_version': oqs.oqs_version(),
              'policy_roots_sha256': digest(b''.join(roots)).hex(), 'source_sha256': digest(Path(__file__).read_bytes()).hex(),
              'controls': ['missing cache entry', 'wrong cached credential', 'wrong cold opening', 'changed payout',
                           'invalid UOV signature', 'truncated record', 'trailing byte', 'reserved mode'],
              'scope': 'Detached wallet approvals. Each synthetic prevout authenticates a 32-byte two-key root and amount. Either credential authorizes the sweep. Timings cover parsing, hashing all prevouts, opening each policy and stock liboqs verification on one host. Bitcoin spending witnesses, funding, setup traffic, signing latency and host cache eviction are excluded.'}
    dest = Path(__file__).resolve().parents[2] / 'benchmarks/uov_sqisign_sweep_cache_fallback.json'
    data = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=dest.parent, delete=False) as tmp:
        tempname = tmp.name
        tmp.write(data)
    try:
        check(json.loads(Path(tempname).read_bytes()) == result, 'dataset round trip')
        os.replace(tempname, dest)
    finally:
        Path(tempname).unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + dest.name, 'sha256': digest(data).hex(),
                      'max_missing_below_limit': result['max_missing_below_limit'], 'rows': rows}, sort_keys=True))


if __name__ == '__main__':
    main()
