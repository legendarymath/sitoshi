"""Measure optional signature relay with one missing public key.

The receiver already has the ordered payment digests and authenticated funding
commitments. Each commitment binds one suite and one key. The sender cannot
switch suites after funding. Counts exclude transaction bodies and transport
headers. Key-cache provisioning is reported separately. No consensus changes.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import time
from contextlib import ExitStack
from dataclasses import dataclass

import oqs


OV = 'OV-Is-pkc-skc'
QR = 'QRUOV-1q31L3-aes'
FALCON = 'Falcon-padded-512'
N = 256
LIMIT = 50_000
U16 = struct.Struct('>H')
U32 = struct.Struct('>I')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def key_id(suite, pk):
    return digest(b'Sitoshi/key/v1\x00' + suite.encode('ascii') + b'\x00' + pk)


@dataclass(frozen=True)
class Payment:
    suite: str
    message: bytes
    commitment: bytes
    pk: bytes
    sig: bytes


def sign_payment(suite, index):
    message = digest(b'Sitoshi/relay/payment-fixture/v1' + U16.pack(index))
    with oqs.Signature(suite) as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(message)
        check(len(pk) == signer.details['length_public_key'], 'unexpected public key width')
        check(len(sig) == signer.details['length_signature'], 'fixture requires fixed-width signatures')
    return Payment(suite, message, key_id(suite, pk), pk, sig)


def signature_packet(rows):
    return b'S1' + U16.pack(len(rows)) + b''.join(row.sig for row in rows)


def request_packet(manifest, missing):
    if not missing:
        return b''
    return b'K1' + U16.pack(len(missing)) + b''.join(U16.pack(i) + manifest[i][2] for i in missing)


def reply_packet(rows, request):
    if not request:
        return b''
    check(request[:2] == b'K1' and len(request) >= 4, 'request header')
    count = U16.unpack_from(request, 2)[0]
    check(0 < count <= len(rows) and len(request) == 4 + 34 * count, 'request length')
    reply = bytearray(b'R1' + U16.pack(count))
    previous = -1
    for pos in range(4, len(request), 34):
        i = U16.unpack_from(request, pos)[0]
        check(previous < i < len(rows), 'request order or index')
        row = rows[i]
        check(request[pos + 2:pos + 34] == row.commitment, 'requested key identity')
        reply.extend(U16.pack(i) + U32.pack(len(row.pk)) + row.pk)
        previous = i
    return bytes(reply)


def receive(manifest, cache, packet, missing, reply, sizes, verifiers):
    # The receiver gets no sender-side key array. Its funding data contains
    # only (suite, payment digest, key commitment). Cache entries were checked
    # on insertion. Each new key is checked before it becomes available.
    check(packet[:4] == b'S1' + U16.pack(len(manifest)), 'signature header')
    check(list(missing) == [i for i, (_, _, c) in enumerate(manifest) if c not in cache], 'cache placement')
    keys = cache.copy()
    if missing:
        check(reply[:4] == b'R1' + U16.pack(len(missing)), 'key reply header')
        pos = 4
        for i in missing:
            suite, _, commitment = manifest[i]
            check(len(reply) - pos >= 6, 'short key header')
            index, width = struct.unpack_from('>HI', reply, pos)
            check(index == i and width == sizes[suite][0], 'reply descriptor')
            pos += 6
            pk = reply[pos:pos + width]
            check(len(pk) == width and key_id(suite, pk) == commitment, 'funding commitment mismatch')
            keys[commitment] = pk
            pos += width
        check(pos == len(reply), 'trailing key data')
    else:
        check(reply == b'', 'unsolicited key data')
    pos = 4
    for suite, message, commitment in manifest:
        width = sizes[suite][1]
        sig = packet[pos:pos + width]
        check(len(sig) == width and verifiers[suite].verify(message, sig, keys[commitment]), 'signature verification')
        pos += width
    check(pos == len(packet), 'trailing signature data')


def model(qr_count, sizes):
    counts = {OV: N - qr_count, QR: qr_count}
    warm = 4 + sum(counts[s] * sizes[s][1] for s in counts)
    # One request has a 4-byte header, 2-byte position and 32-byte identity.
    # Its reply has a 4-byte header, 2-byte position, 4-byte size and the key.
    one = {s: warm + 48 + sizes[s][0] for s in counts if counts[s]}
    covered = sum(counts[s] for s in one if one[s] <= LIMIT)
    return {'qr_keys': qr_count, 'all_cached_B': warm, 'one_missing_B': one,
            'covered_single_missing_positions': covered}


def paired_timing(rows, verifiers):
    # Same messages and ordering on both sides. The high-level oqs binding's
    # argument copying is part of the measured host cost. No key generation
    # or hashing of a newly supplied key occurs inside the timed region.
    report = {}
    for suite in (OV, QR):
        sample = [(i, row) for i, row in enumerate(rows) if row.suite == suite][:16]
        if not sample:
            continue
        actual = [row for _, row in sample]
        baseline = [sign_payment(FALCON, i) for i, _ in sample]
        check([r.message for r in actual] == [r.message for r in baseline], 'timing digest mismatch')
        def elapsed(batch):
            start = time.thread_time_ns()
            for row in batch:
                check(verifiers[row.suite].verify(row.message, row.sig, row.pk), 'timing signature')
            return time.thread_time_ns() - start
        elapsed(actual)
        elapsed(baseline)
        pairs = []
        for turn in range(8):
            if turn % 2:
                falcon_ns = elapsed(baseline)
                suite_ns = elapsed(actual)
            else:
                suite_ns = elapsed(actual)
                falcon_ns = elapsed(baseline)
            pairs.append([suite_ns, falcon_ns])
        report[suite] = {'keys_per_batch': len(sample), 'suite_and_falcon_batch_thread_ns': pairs,
                         'median_suite_ns_per_verify': statistics.median(a for a, _ in pairs) / len(sample),
                         'max_paired_ratio': max(a / b for a, b in pairs)}
    return report


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check(os.sched_getaffinity(0) == {cpu}, 'single-core affinity')
    with ExitStack() as stack:
        verifiers = {s: stack.enter_context(oqs.Signature(s)) for s in (OV, QR, FALCON)}
        sizes = {s: (v.details['length_public_key'], v.details['length_signature']) for s, v in verifiers.items()}
        frontier = [model(k, sizes) for k in range(N + 1)]
        best = max(frontier, key=lambda row: (row['covered_single_missing_positions'], -row['all_cached_B']))
        k = best['qr_keys']
        # Prefer lower prior traffic on the wire when coverage ties. Even an
        # entirely infeasible frontier has a well-defined control panel.
        panels = sorted({max(0, k - 1), k, min(N, k + 1)})
        generated = {}
        receipts = []
        timing = {}
        for count in panels:
            rows = []
            for i in range(N):
                suite = QR if i < count else OV
                if (suite, i) not in generated:
                    generated[suite, i] = sign_payment(suite, i)
                rows.append(generated[suite, i])
            manifest = [(r.suite, r.message, r.commitment) for r in rows]
            check(len({r.commitment for r in rows}) == N and len({r.message for r in rows}) == N, 'distinct payments')
            packet = signature_packet(rows)
            all_keys = {r.commitment: r.pk for r in rows}
            check(len(packet) == frontier[count]['all_cached_B'], 'warm size disagrees with model')
            cases = [()]
            for suite in (OV, QR):
                indices = [i for i, row in enumerate(rows) if row.suite == suite]
                if indices:
                    cases.append((indices[0],))
                if len(indices) >= 2:
                    cases.append(tuple(indices[:2]))
            if 0 < count < N:
                cases.append((0, count))
            for missing in cases:
                cache = all_keys.copy()
                for i in missing:
                    del cache[rows[i].commitment]
                request = request_packet(manifest, missing)
                reply = reply_packet(rows, request)
                receive(manifest, cache, packet, missing, reply, sizes, verifiers)
                total = len(packet) + len(request) + len(reply)
                expected = len(packet) + (8 if missing else 0) + sum(40 + len(rows[i].pk) for i in missing)
                check(total == expected, 'serialized transfer length')
                if len(missing) == 1:
                    check(total == frontier[count]['one_missing_B'][rows[missing[0]].suite], 'single miss model')
                receipts.append({'qr_keys': count, 'missing_indices': missing, 'missing_suites': [rows[i].suite for i in missing],
                                 'signature_packet_B': len(packet), 'request_B': len(request), 'reply_B': len(reply),
                                 'total_B': total, 'within_limit': total <= LIMIT, 'verified': N,
                                 'preloaded_public_key_payload_B': sum(map(len, cache.values())),
                                 'transfer_sha256': digest(packet + request + reply).hex()})
            if count == k:
                timing = paired_timing(rows, verifiers)
        print(json.dumps({'status': 'PASS', 'budget_B': LIMIT, 'cpu': cpu, 'machine': platform.machine(),
                          'suites_pk_sig_B': sizes, 'mixes_enumerated': len(frontier), 'best': best,
                          'ties_qr_counts': [r['qr_keys'] for r in frontier if r['covered_single_missing_positions'] == best['covered_single_missing_positions']],
                          'native_panels': receipts, 'host_verify_timing': timing,
                          'scope': 'Fixed-width signatures, previously authenticated ordering and funding commitments, one missing position at a time. Coverage is a count of positions, not an observed cache-hit probability. Timings are descriptive. No full transaction, block, security estimate or device measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
