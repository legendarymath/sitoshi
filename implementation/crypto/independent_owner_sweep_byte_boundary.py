"""Measure first-use detached sweep approvals from independently enrolled keys.

The caller supplies ordered, authenticated enrollment commitments. Every packet
carries every public key and signature. No key table, aggregate proof, Bitcoin
spending witness or consensus work debit is assumed. The mixed portfolios are
alternative funding fixtures. An owner cannot switch algorithms after funding.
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


LIMIT = 50_000
PASSES = 7
MAGIC = b'IOA1'
FALCON = 0
SQI = 1


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def u16(n):
    return struct.pack('<H', n)


def enrollment(kind, public_key):
    return digest(b'Sitoshi/IOA1/enrollment\0' + bytes([kind]) + public_key)


@dataclass(frozen=True)
class Scheme:
    name: str
    pk_bytes: int
    sig_bytes: int

    def body_bytes(self, kind, compact):
        return self.pk_bytes + self.sig_bytes - 2 * int(compact and kind == FALCON)


def select_schemes():
    enabled = {name.casefold(): name for name in oqs.get_enabled_sig_mechanisms()}
    result = []
    for wanted in ('Falcon-padded-512', 'SQIsign-p324-3'):
        check(wanted.casefold() in enabled, 'Required implementation unavailable: ' + wanted)
        name = enabled[wanted.casefold()]
        with oqs.Signature(name) as obj:
            result.append(Scheme(name, obj.details['length_public_key'], obj.details['length_signature']))
    return result


def portfolio(n, small):
    # Spread the compact keys through the input order; exercise bitmap boundaries.
    return tuple(((i + 1) * small // n) - (i * small // n) for i in range(n))


def wire_size(schemes, n, small, compact):
    return (len(MAGIC) + 1 + 2 + (n + 7) // 8
            + (n - small) * schemes[FALCON].body_bytes(FALCON, compact)
            + small * schemes[SQI].body_bytes(SQI, compact))


def unsigned_payment(pins):
    # Stripped version-2 transaction fixture, with 1-byte CompactSize counts.
    # Funding outpoints are synthetic, distinct and bound to the enrollment.
    n = len(pins)
    check(0 < n < 253, 'fixture CompactSize domain')
    inputs = b''.join(digest(b'fixture/outpoint/' + u16(i) + pin) + struct.pack('<I', 0)
                      + b'\x00' + struct.pack('<I', 0xfffffffd) for i, pin in enumerate(pins))
    output_script = b'\x00\x20' + digest(b'fixture/destination')
    output = struct.pack('<Q', n * 100_000 - 1000) + bytes([len(output_script)]) + output_script
    return struct.pack('<I', 2) + bytes([n]) + inputs + b'\x01' + output + bytes(4)


def payment_context(tx, pins):
    prevouts = b''.join(struct.pack('<Q', 100_000) + pin for pin in pins)
    return digest(b'Sitoshi/IOA1/payment\0' + struct.pack('<I', len(tx)) + tx + u16(len(pins)) + prevouts)


def message(context, slot):
    return b'Sitoshi/IOA1/owner\0' + context + u16(slot)


def pack(kinds, records, compact):
    n = len(kinds)
    bits = bytearray((n + 7) // 8)
    body = bytearray()
    for slot, (kind, (public, sig)) in enumerate(zip(kinds, records, strict=True)):
        bits[slot // 8] |= kind << (slot % 8)
        if compact and kind == FALCON:
            check(public[:1] == b'\x09' and sig[:1] == b'\x39', 'unexpected Falcon encoding')
            public, sig = public[1:], sig[1:]
        body.extend(public)
        body.extend(sig)
    return MAGIC + bytes([int(compact)]) + u16(n) + bits + body


def open_packet(packet, n, schemes):
    header = len(MAGIC) + 3
    start = header + (n + 7) // 8
    if len(packet) < start or packet[:4] != MAGIC or packet[4] not in (0, 1):
        raise ValueError('header')
    if packet[5:7] != u16(n):
        raise ValueError('owner count')
    bits = packet[header:start]
    if n % 8 and bits[-1] >> (n % 8):
        raise ValueError('bitmap padding')
    small = sum(byte.bit_count() for byte in bits)
    compact = bool(packet[4])
    if len(packet) != wire_size(schemes, n, small, compact):
        raise ValueError('length')
    offset = start
    for slot in range(n):
        kind = (bits[slot // 8] >> (slot % 8)) & 1
        scheme = schemes[kind]
        trimmed = int(compact and kind == FALCON)
        middle = offset + scheme.pk_bytes - trimmed
        end = middle + scheme.sig_bytes - trimmed
        pk, sig = packet[offset:middle], packet[middle:end]
        if trimmed:
            pk, sig = b'\x09' + pk, b'\x39' + sig
        yield kind, pk, sig
        offset = end


def verify(packet, tx, pins, schemes, verifiers):
    context = payment_context(tx, pins)
    try:
        for slot, (kind, pk, sig) in enumerate(open_packet(packet, len(pins), schemes)):
            if enrollment(kind, pk) != pins[slot]:
                return False
            if not verifiers[kind].verify(message(context, slot), sig, pk):
                return False
        return True
    except ValueError:
        return False


def measure(n, small, schemes, signers, stack, verifiers):
    kinds = portfolio(n, small)
    keys = []
    for slot, kind in enumerate(kinds):
        index = (kind, slot)
        if index not in signers:
            obj = stack.enter_context(oqs.Signature(schemes[kind].name))
            signers[index] = (obj, obj.generate_keypair())
        keys.append(signers[index])
    pins = tuple(enrollment(kind, key[1]) for kind, key in zip(kinds, keys, strict=True))
    check(len(set(pins)) == n and len({key[1] for key in keys}) == n, 'duplicate owner key')
    tx = unsigned_payment(pins)
    context = payment_context(tx, pins)
    records = []
    for slot, (kind, (signer, pk)) in enumerate(zip(kinds, keys, strict=True)):
        sig = signer.sign(message(context, slot))
        check((len(pk), len(sig)) == (schemes[kind].pk_bytes, schemes[kind].sig_bytes), 'nonfixed wire length')
        records.append((pk, sig))
    frames = [pack(kinds, records, mode) for mode in (False, True)]
    for mode, frame in enumerate(frames):
        check(len(frame) == wire_size(schemes, n, small, mode), 'wire accounting')
        check(list(open_packet(frame, n, schemes)) == [(k, *r) for k, r in zip(kinds, records, strict=True)], 'round trip')
    def accepted(frame, body=tx, funded=pins):
        return verify(frame, body, funded, schemes, verifiers)
    frame = frames[1]
    altered_sig = bytearray(records[0][1])
    # Replace the signed object with a valid signature by the same owner on another payment.
    altered_sig = keys[0][0].sign(message(digest(b'different sweep'), 0))
    alien_records = [(records[0][0], altered_sig), *records[1:]]
    changed_map = bytearray(frame)
    changed_map[7] ^= 1
    check(not accepted(pack(kinds, alien_records, True)), 'wrong signature accepted')
    check(not accepted(bytes(changed_map)), 'changed algorithm accepted')
    check(not accepted(frame, tx[:-1] + b'\x01'), 'changed transaction accepted')
    check(not accepted(frame, funded=(pins[1], pins[0], *pins[2:])), 'swapped enrollment accepted')
    check(not accepted(frame[:-1]) and not accepted(frame + b'\x00'), 'length control')
    for candidate in frames:
        check(accepted(candidate), 'honest warmup')
    samples = [[], []]
    for repeat in range(PASSES):
        for mode in (repeat % 2, 1 - repeat % 2):
            before = time.thread_time_ns()
            ok = accepted(frames[mode])
            elapsed = time.thread_time_ns() - before
            check(ok, 'timed verification failed')
            samples[mode].append(elapsed)
    return {'owners': n, 'falcon': n - small, 'sqisign': small, 'unsigned_tx_bytes': len(tx),
            'literal_bytes': len(frames[0]), 'compact_bytes': len(frame), 'compact_below_limit': len(frame) < LIMIT,
            'compact_sha256': digest(frame).hex(), 'payment_context': context.hex(),
            'verify_thread_ns': dict(zip(('literal', 'compact'), samples)),
            'median_verify_ms': {label: statistics.median(times) / 1e6 for label, times in zip(('literal', 'compact'), samples)}}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    schemes = select_schemes()
    feasible = [k for k in range(65) if wire_size(schemes, 64, k, True) < LIMIT]
    boundary = min(feasible, default=None)
    cases = {(16, 0), (32, 0), (64, 0)}
    if boundary is None:
        cases.add((64, 64))
    else:
        cases.add((64, boundary))
        if boundary:
            cases.add((64, boundary - 1))
    rows = []
    with ExitStack() as stack:
        verifiers = [stack.enter_context(oqs.Signature(s.name)) for s in schemes]
        signers = {}
        for n, small in sorted(cases):
            row = measure(n, small, schemes, signers, stack, verifiers)
            rows.append(row)
            print(f'checked owners={n} sqisign={small} compact_bytes={row["compact_bytes"]}', flush=True)
    if boundary is not None:
        check(any(r['owners'] == 64 and r['sqisign'] == boundary and r['compact_below_limit'] for r in rows), 'boundary missing')
        if boundary:
            check(any(r['owners'] == 64 and r['sqisign'] == boundary - 1 and not r['compact_below_limit'] for r in rows), 'neighbor missing')
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'arch': platform.machine(), 'liboqs': str(oqs.oqs_version()),
                      'schemes': [vars(s) for s in schemes], 'strict_byte_limit': LIMIT,
                      'minimum_sqisign_of_64_in_this_codec': boundary, 'rows': rows,
                      'scope': 'First-use detached authorizations with caller-authenticated enrollment. Timings include context hashing, parsing, key binding and stock verification. Funding, signer latency and Bitcoin spending witnesses are excluded.'}, sort_keys=True))


if __name__ == '__main__':
    main()
