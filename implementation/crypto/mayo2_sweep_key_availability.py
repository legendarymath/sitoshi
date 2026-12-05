"""Measure detached MAYO-2 sweep approvals against receiver key availability.

Run from the repository root with the pod's liboqs Python environment. Each
input has its own owner. The caller authenticates the ordered enrollment and
input amounts. Cache entries are untrusted and are checked against enrollment.
Fixture outpoints are synthetic. This experiment grants no Bitcoin spending
authority and introduces no consensus dependency on a receiver's cache.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import time

import oqs


ALGORITHM = 'MAYO-2'
MAGIC = b'M2A1'
LIMIT = 50_000
SIZES = (16, 64, 256, 1024)
PASSES = 5
KEY_DOMAIN = b'Sitoshi/research/MAYO-2/enrolled-key/v1\x00'
SPEND_DOMAIN = b'Sitoshi/research/MAYO-2/detached-sweep/v1\x00'


def sha(data):
    return hashlib.sha256(data).digest()


def key_id(pk):
    return sha(KEY_DOMAIN + pk)


def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def unsigned_sweep(n):
    inputs = []
    for i in range(n):
        outpoint = sha(b'M2A1/fixture/outpoint' + struct.pack('<II', n, i)) + struct.pack('<I', 0)
        inputs.append(outpoint + b'\x00' + struct.pack('<I', 0xfffffffd))
    destination = b'\x00\x14' + sha(b'M2A1/fixture/destination')[:20]
    output = struct.pack('<Q', n * 100_000 - 1000) + compact_size(len(destination)) + destination
    return struct.pack('<I', 2) + compact_size(n) + b''.join(inputs) + b'\x01' + output + bytes(4)


def spend_digest(tx, enrollment):
    # Each enrollment row is the input amount (8 B) followed by its key ID.
    return sha(SPEND_DOMAIN + struct.pack('<II', len(tx), len(enrollment)) + tx + enrollment)


def fixture(n, pk_len, sig_len):
    tx = unsigned_sweep(n)
    keys, secrets = [], []
    for _ in range(n):
        with oqs.Signature(ALGORITHM) as signer:
            keys.append(signer.generate_keypair())
            secrets.append(signer.export_secret_key())
    ids = [key_id(pk) for pk in keys]
    if len(set(ids)) != n or any(len(pk) != pk_len for pk in keys):
        raise ValueError('Independent fixed-length public keys required')
    enrollment = b''.join(struct.pack('<Q', 100_000) + kid for kid in ids)
    message = spend_digest(tx, enrollment)
    signatures = []
    for secret in secrets:
        with oqs.Signature(ALGORITHM, secret_key=secret) as signer:
            signatures.append(signer.sign(message))
    if any(len(sig) != sig_len for sig in signatures):
        raise ValueError('This packet profile requires fixed-length MAYO-2 signatures')
    return tx, enrollment, ids, keys, signatures


def encode(keys, signatures, missing):
    n = len(keys)
    bitmap = bytearray((n + 7) // 8)
    records = []
    for i, (pk, sig) in enumerate(zip(keys, signatures)):
        if i in missing:
            bitmap[i // 8] |= 1 << (i % 8)
            records.append(pk)
        records.append(sig)
    return MAGIC + struct.pack('<H', n) + bitmap + b''.join(records)


def verify(verifier, tx, enrollment, packet, cache, pk_len, sig_len):
    # The benchmark caller supplies an authenticated enrollment row for every
    # input, in transaction order. Neither funding validation nor tx parsing
    # is timed. The verifier hashes the entire supplied transaction and rows.
    n, remainder = divmod(len(enrollment), 40)
    if remainder or not 1 <= n <= max(SIZES) or packet[:6] != MAGIC + struct.pack('<H', n):
        return False
    offset = 6 + (n + 7) // 8
    if len(packet) < offset:
        return False
    bitmap = packet[6:offset]
    if n % 8 and bitmap[-1] >> (n % 8):
        return False
    expected = offset + n * sig_len + sum(b.bit_count() for b in bitmap) * pk_len
    if len(packet) != expected:
        return False
    message = spend_digest(tx, enrollment)
    for i in range(n):
        kid = enrollment[40*i + 8:40*(i+1)]
        if bitmap[i // 8] & (1 << (i % 8)):
            pk = packet[offset:offset + pk_len]
            offset += pk_len
        else:
            pk = cache.get(kid)
        if pk is None or len(pk) != pk_len or key_id(pk) != kid:
            return False
        signature = packet[offset:offset + sig_len]
        offset += sig_len
        if not verifier.verify(message, signature, pk):
            return False
    return offset == len(packet)


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def run_size(n, verifier, pk_len, sig_len):
    tx, enrollment, ids, keys, signatures = fixture(n, pk_len, sig_len)
    warm_packet = encode(keys, signatures, set())
    # The byte formula chooses the fixtures. Actual serialization and stock
    # verification below independently establish which side of the limit fits.
    max_missing = (LIMIT - 1 - len(warm_packet)) // pk_len
    max_missing = min(n, max_missing) if max_missing >= 0 else None
    counts = {0, 1, n}
    if max_missing is not None:
        counts.add(max_missing)
        counts.add(min(n, max_missing + 1))
    # Choose misses across the input sequence. The mask represents arbitrary
    # positions and does not rely on missing keys occupying a common prefix.
    order = sorted(range(n), key=lambda i: sha(b'M2A1/miss-order' + struct.pack('<II', n, i)))
    packets, caches, samples = {}, {}, {}
    for count in sorted(counts):
        missing = set(order[:count])
        packets[count] = encode(keys, signatures, missing)
        caches[count] = {kid: pk for i, (kid, pk) in enumerate(zip(ids, keys)) if i not in missing}
        samples[count] = []
        packet = packets[count]
        require(len(packet) == len(warm_packet) + count * pk_len, 'Serialized length mismatch')
        require((len(packet) < LIMIT) == (max_missing is not None and count <= max_missing), 'Boundary mismatch')
        require(verify(verifier, tx, enrollment, packet, caches[count], pk_len, sig_len), 'Honest packet rejected')

    def accepts(packet, cache, body=tx, rows=enrollment):
        return verify(verifier, body, rows, packet, cache, pk_len, sig_len)

    cache = caches[0]
    lost = dict(cache)
    del lost[ids[order[0]]]
    wrong = dict(cache)
    wrong[ids[0]] = keys[1]
    altered_tx = tx[:-1] + bytes([tx[-1] ^ 1])
    altered_rows = bytes([enrollment[0] ^ 1]) + enrollment[1:]
    bad_sig = warm_packet[:-1] + bytes([warm_packet[-1] ^ 1])
    bad_inline_key = bytearray(packets[1])
    key_offset = 6 + (n + 7) // 8 + order[0] * sig_len
    bad_inline_key[key_offset:key_offset + pk_len] = keys[(order[0] + 1) % n]
    controls = {
        'missing_cached_key_rejected': not accepts(warm_packet, lost),
        'same_signatures_repaired_with_inline_key': accepts(packets[1], lost),
        'wrong_cached_key_rejected': not accepts(warm_packet, wrong),
        'wrong_inline_key_rejected': not accepts(bytes(bad_inline_key), lost),
        'changed_transaction_rejected': not accepts(warm_packet, cache, altered_tx),
        'changed_amount_rejected': not accepts(warm_packet, cache, rows=altered_rows),
        'changed_signature_rejected': not accepts(bad_sig, cache),
        'truncation_rejected': not accepts(warm_packet[:-1], cache),
        'trailing_byte_rejected': not accepts(warm_packet + b'\x00', cache),
    }
    require(all(controls.values()), str(controls))
    counts = sorted(counts)
    for turn in range(PASSES):
        shift = turn % len(counts)
        schedule = counts[shift:] + counts[:shift]
        for count in schedule:
            start = time.thread_time_ns()
            ok = accepts(packets[count], caches[count])
            elapsed = time.thread_time_ns() - start
            require(ok, 'Timed verification failed')
            samples[count].append(elapsed)
    cases = []
    for count in counts:
        packet = packets[count]
        cases.append({'missing_keys': count, 'detached_packet_bytes': len(packet),
                      'below_50000': len(packet) < LIMIT, 'packet_plus_unsigned_tx_bytes': len(packet) + len(tx),
                      'prior_cache_key_bytes': sum(map(len, caches[count].values())),
                      'packet_sha256': sha(packet).hex(), 'verify_thread_ns': samples[count],
                      'median_verify_ms': statistics.median(samples[count]) / 1e6})
    return {'owners': n, 'max_inline_keys_below_limit': max_missing, 'unsigned_tx_bytes': len(tx),
            'caller_authenticated_enrollment_bytes': len(enrollment), 'signature_bytes': sum(map(len, signatures)),
            'all_public_key_bytes': sum(map(len, keys)), 'signed_context_sha256': spend_digest(tx, enrollment).hex(),
            'controls': controls, 'cases': cases}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(ALGORITHM in oqs.get_enabled_sig_mechanisms(), 'MAYO-2 unavailable in loaded liboqs')
    with oqs.Signature(ALGORITHM) as verifier:
        params = verifier.details
        pk_len, sig_len = params['length_public_key'], params['length_signature']
        rows = []
        for n in SIZES:
            rows.append(run_size(n, verifier, pk_len, sig_len))
            print(f'Finished {n} independent owners', file=__import__('sys').stderr, flush=True)
    print(json.dumps({'status': 'PASS', 'algorithm': ALGORITHM, 'implementation_version': params.get('version'),
                      'machine': platform.machine(), 'pinned_cpu': cpu, 'public_key_bytes': pk_len,
                      'signature_bytes_per_owner': sig_len, 'strict_byte_limit': LIMIT, 'rows': rows,
                      'scope': 'Detached approvals with caller-authenticated prior enrollment. Each owner signs once. Timings include transaction and enrollment hashing, packet parsing, key binding and stock verification. Prior key delivery, cache construction, signing and Bitcoin spending witnesses are excluded. Cache bytes count raw public keys only.'}, sort_keys=True))


if __name__ == '__main__':
    main()
