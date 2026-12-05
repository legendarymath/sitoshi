"""Minimize receiver key storage for a fully serialized, detached sweep approval.

Each owner chooses one suite before funding. The receiver already authenticates
its suite, key commitment, amount and outpoint. The optimization counts raw
cached public keys. It separately reports the size of the enrollment records.
There is no shared signing key, signature aggregation or consensus change.
"""
import hashlib
import json
import os
import statistics
import struct
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

import oqs
import z3


OWNERS = 256
LIMIT = 49_999
MAGIC = b'SKS1'
DOMAIN = b'Sitoshi/detached-sweep/storage/v1\x00'
BASE = ('OV-Is-pkc', 'MAYO-2', 'Falcon-padded-512', 'SQIsign-p324-3')


def digest(data):
    return hashlib.sha256(data).digest()


def u32(value):
    return struct.pack('<I', value)


def u64(value):
    return struct.pack('<Q', value)


def outpoint(index):
    return digest(b'SKS1 synthetic funding' + u32(index)) + u32(0)


def transaction(payout):
    inputs = b''.join(outpoint(i) + b'\x00' + u32(0xfffffffd) for i in range(OWNERS))
    script = b'\x00\x14' + digest(b'SKS1 receiver')[:20]
    output = u64(payout) + bytes([len(script)]) + script
    return u32(2) + b'\xfd' + struct.pack('<H', OWNERS) + inputs + b'\x01' + output + u32(0)


def suites():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    missing = set(BASE) - enabled
    if missing:
        raise RuntimeError('missing baseline suites: ' + str(sorted(missing)))
    profiles = {}
    for name in sorted(enabled):
        normalized = ''.join(c for c in name.lower() if c.isalnum())
        if name not in BASE and 'qruov' not in normalized:
            continue
        with oqs.Signature(name) as sig:
            info = sig.details
            if name not in BASE and info['claimed_nist_level'] != 1:
                continue
            profiles[name] = (int(info['length_public_key']), int(info['length_signature']))
    return profiles


def options(profiles):
    # (suite, inline key, bytes already held, bytes carried per owner).
    # The bitmap is charged once. Each signature has a u16 length and a
    # zero-padded capacity slot, so the allocation works for every signer draw.
    result = []
    for name, (pk, capacity) in profiles.items():
        if capacity <= 65535:
            result.append((name, False, pk, 2 + capacity))
            result.append((name, True, 0, 2 + capacity + pk))
    return result


def frontier(choices):
    unique = {}
    for item in choices:
        unique.setdefault(item[2:], item)
    return [item for (stored, wire), item in unique.items()
            if not any(s <= stored and w <= wire and (s, w) != (stored, wire)
                       for s, w in unique)]


def single_suite(choices, fixed):
    winners = {}
    for name, inline, pk, slot in choices:
        if inline or fixed + OWNERS * slot > LIMIT:
            continue
        carried = min(OWNERS, (LIMIT - fixed - OWNERS * slot) // pk)
        winners[name] = {'inline': carried, 'prior_bytes': (OWNERS - carried) * pk,
                         'wire_bytes': fixed + OWNERS * slot + carried * pk}
    return winners


def optimize(choices, fixed):
    counts = [z3.Int('count_' + str(i)) for i in range(len(choices))]
    prior = z3.Sum([n * item[2] for n, item in zip(counts, choices)])
    wire = fixed + z3.Sum([n * item[3] for n, item in zip(counts, choices)])
    constraints = [n >= 0 for n in counts] + [z3.Sum(counts) == OWNERS, wire <= LIMIT]
    opt = z3.Optimize()
    opt.add(*constraints)
    opt.minimize(prior)
    opt.minimize(wire)
    if opt.check() != z3.sat:
        raise RuntimeError('no verified allocation: ' + str(opt.reason_unknown()))
    model = opt.model()
    best = model.eval(prior).as_long()
    size = model.eval(wire).as_long()
    proof = z3.Solver()
    proof.add(*constraints, z3.Or(prior < best, z3.And(prior == best, wire < size)))
    if proof.check() != z3.unsat:
        raise RuntimeError('strictly better allocation was not ruled out')
    rows = []
    for n, (name, inline, _, _) in zip(counts, choices):
        rows.extend([(name, inline)] * model.eval(n).as_long())
    # Interleave profiles to avoid artificially grouping all verifier calls by suite.
    rows.sort(key=lambda item: item)
    order = sorted(range(OWNERS), key=lambda i: digest(b'SKS1 order' + u32(i)))
    return [rows[i] for i in order], best, size


def generate(row):
    name, _ = row
    with oqs.Signature(name) as signer:
        pk = signer.generate_keypair()
        return pk, signer.export_secret_key()


def record(index, name, pk, amount):
    suite = name.encode('ascii')
    return outpoint(index) + u64(amount) + struct.pack('<H', len(suite)) + suite + digest(pk)


def context(tx, enrollment):
    return digest(DOMAIN + u32(len(tx)) + tx + u32(len(enrollment)) + enrollment)


def sign(job):
    name, secret, message = job
    with oqs.Signature(name, secret_key=secret) as signer:
        return signer.sign(message)


def serialize(tx, plan, profiles, keys, signatures):
    bitmap = bytearray(OWNERS // 8)
    body = bytearray()
    for i, ((name, inline), pk, signature) in enumerate(zip(plan, keys, signatures)):
        pklen, capacity = profiles[name]
        if len(pk) != pklen or not 0 < len(signature) <= capacity:
            raise ValueError('unexpected liboqs output length')
        if inline:
            bitmap[i // 8] |= 1 << (i % 8)
            body.extend(pk)
        body.extend(struct.pack('<H', len(signature)))
        body.extend(signature)
        body.extend(bytes(capacity - len(signature)))
    return MAGIC + u32(len(tx)) + tx + bytes(bitmap) + bytes(body)


def verify(packet, expected_tx, names, enrollment, commitments, cache, profiles, verifiers):
    prefix = MAGIC + u32(len(expected_tx)) + expected_tx
    if not packet.startswith(prefix):
        return False
    offset = len(prefix)
    bitmap = packet[offset:offset + OWNERS // 8]
    if len(bitmap) != OWNERS // 8:
        return False
    offset += len(bitmap)
    message = context(expected_tx, enrollment)
    for i, name in enumerate(names):
        pklen, capacity = profiles[name]
        if bitmap[i // 8] & (1 << (i % 8)):
            pk = packet[offset:offset + pklen]
            offset += pklen
        else:
            pk = cache.get(i, b'')
        if len(pk) != pklen or digest(pk) != commitments[i]:
            return False
        if offset + 2 + capacity > len(packet):
            return False
        length = struct.unpack_from('<H', packet, offset)[0]
        offset += 2
        if not 0 < length <= capacity or any(packet[offset + length:offset + capacity]):
            return False
        if not verifiers[name].verify(message, packet[offset:offset + length], pk):
            return False
        offset += capacity
    return offset == len(packet)


def main():
    from contextlib import ExitStack
    available = sorted(os.sched_getaffinity(0))
    profiles = suites()
    amount = 50_000
    payout = OWNERS * amount - 10_000
    tx = transaction(payout)
    assert len(tx) == 10_539
    fixed = len(MAGIC) + 4 + len(tx) + OWNERS // 8
    choices = options(profiles)
    uniform = single_suite(choices, fixed)
    plan, prior, size = optimize(frontier(choices), fixed)
    assert len(plan) == OWNERS and prior <= min(v['prior_bytes'] for v in uniform.values())
    counts = Counter((name, 'inline' if inline else 'cached') for name, inline in plan)
    allocation = [{'suite': name, 'delivery': mode, 'owners': n}
                  for (name, mode), n in sorted(counts.items())]
    print(json.dumps({'stage': 'allocation', 'plan': allocation, 'prior_bytes': prior,
                      'wire_bytes': size}), flush=True)
    names = [name for name, _ in plan]
    with ThreadPoolExecutor(max_workers=min(8, len(available))) as pool:
        material = list(pool.map(generate, plan))
        keys = [pk for pk, _ in material]
        commitments = [digest(pk) for pk in keys]
        assert len(set(commitments)) == OWNERS
        records = [record(i, names[i], pk, amount) for i, pk in enumerate(keys)]
        enrollment = b''.join(records)
        message = context(tx, enrollment)
        signatures = list(pool.map(sign, [(names[i], sk, message)
                                          for i, (_, sk) in enumerate(material)]))
    del material
    packet = serialize(tx, plan, profiles, keys, signatures)
    cache = {i: keys[i] for i, (_, inline) in enumerate(plan) if not inline}
    assert len(packet) == size <= LIMIT and sum(map(len, cache.values())) == prior
    os.sched_setaffinity(0, {available[0]})
    try:
        with ExitStack() as stack:
            verifiers = {n: stack.enter_context(oqs.Signature(n)) for n in set(names)}
            def check(data, expected=tx, enrolled=enrollment, stored=cache):
                return verify(data, expected, names, enrolled, commitments, stored, profiles, verifiers)
            assert check(packet)
            modified_tx = transaction(payout - 1)
            changed = packet[:8] + modified_tx + packet[8 + len(tx):]
            assert not check(changed, expected=modified_tx)
            altered_record = record(0, names[0], keys[0], amount + 1)
            assert not check(packet, enrolled=altered_record + b''.join(records[1:]))
            assert not check(packet + b'\x00') and not check(packet[:-1])
            if cache:
                missing = cache.copy()
                index = next(iter(missing))
                del missing[index]
                assert not check(packet, stored=missing)
                wrong = cache.copy()
                wrong[index] = bytes(len(cache[index]))
                assert not check(packet, stored=wrong)
            trials = []
            for _ in range(5):
                start = time.thread_time_ns()
                passed = check(packet)
                trials.append(time.thread_time_ns() - start)
                assert passed
    finally:
        os.sched_setaffinity(0, set(available))
    print(json.dumps({'status': 'PASS', 'suite_pk_and_signature_capacity': profiles,
                      'best_uniform_by_suite': uniform, 'allocation': allocation,
                      'minimum_prior_raw_key_bytes': prior, 'serialized_packet_bytes': len(packet),
                      'enrollment_record_bytes': len(enrollment), 'unsigned_tx_bytes': len(tx),
                      'signature_padding_bytes': sum(profiles[n][1] - len(s) for n, s in zip(names, signatures)),
                      'packet_sha256': digest(packet).hex(), 'one_core_verify_thread_ns': trials,
                      'median_verify_ms': statistics.median(trials) / 1e6,
                      'better_allocation_query': 'unsat', 'independent_public_keys': len(set(commitments)),
                      'scope': 'Capacity-padded detached format, enumerated suites, pre-funded owner choices and authenticated enrollment. Storage counts raw public keys. CPU excludes key generation, signing and initial verifier construction. Bitcoin spending witnesses and enrollment authentication are outside the packet.'}, sort_keys=True))


if __name__ == '__main__':
    main()
