"""Benchmark an experimental first-disclosure operand for legacy Falcon-padded-512.

For a valid signature, s1 = c - h*s2 in F_q[X]/(X^512+1). Transmit s1
and h at precisely the transform slots where s2 vanishes. All other slots
of h follow by division. The verifier hashes the reconstructed standard key
and verifies the unchanged signature with liboqs. Tags are fixture-local.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import ssl
import statistics
import tempfile
import time

import oqs


N, Q = 512, 12289
NORM_LIMIT = 34034726
ALG = 'Falcon-padded-512'
DATA = Path(__file__).resolve().parents[2] / 'benchmarks/falcon_short_vector_key_disclosure.json'
RADIX_BYTES = ((Q ** N - 1).bit_length() + 7) // 8
MAX_SIDE_BYTES = 1 + (9*N + math.isqrt(N*NORM_LIMIT)//128 + 14*N + 7)//8
PSI = next(v for g in range(2, Q) if pow(v := pow(g, (Q-1)//(2*N), Q), N, Q) == Q-1)
TWIST = [pow(PSI, j, Q) for j in range(N)]
UNTWIST = [pow(v, -1, Q) for v in TWIST]
REVERSE = [int(format(j, '09b')[::-1], 2) for j in range(N)]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def transform(values, inverse=False):
    root = pow(PSI, -2 if inverse else 2, Q)
    a = list(values) if inverse else [x*t % Q for x, t in zip(values, TWIST)]
    a = [a[j] for j in REVERSE]
    width = 2
    while width <= N:
        half = width // 2
        step = pow(root, N//width, Q)
        factors = [pow(step, j, Q) for j in range(half)]
        for start in range(0, N, width):
            for j, factor in enumerate(factors):
                k = start + j
                x, y = a[k], a[k+half]*factor
                a[k], a[k+half] = (x+y) % Q, (x-y) % Q
        width *= 2
    if inverse:
        scale = pow(N, -1, Q)
        return [x*t*scale % Q for x, t in zip(a, UNTWIST)]
    return a


class Reader:
    def __init__(self, raw):
        self.value = int.from_bytes(raw, 'big')
        self.left = 8*len(raw)

    def take(self, count):
        require(self.left >= count, 'truncated bit stream')
        self.left -= count
        return (self.value >> self.left) & ((1 << count)-1)

    def finish(self, padded=False):
        require(padded or self.left < 8, 'trailing byte')
        require(self.take(self.left) == 0, 'nonzero padding')


class Writer:
    def __init__(self):
        self.value = 0
        self.bits = 0

    def put(self, value, bits):
        require(0 <= value < (1 << bits), 'bit field out of range')
        self.value = (self.value << bits) | value
        self.bits += bits

    def finish(self):
        pad = -self.bits % 8
        return (self.value << pad).to_bytes((self.bits+pad)//8, 'big')


def read_short(reader, bound):
    negative = reader.take(1)
    value = reader.take(7)
    while reader.take(1) == 0:
        value += 128
        require(value <= bound, 'short coefficient exceeds bound')
    require(value or not negative, 'negative zero')
    return -value if negative else value


def encode_public(poly):
    writer = Writer()
    for value in poly:
        require(0 <= value < Q, 'public coefficient out of range')
        writer.put(value, 14)
    return b'\x09' + writer.finish()


def public_poly(raw):
    require(len(raw) == 897 and raw[0] == 9, 'public key frame')
    reader = Reader(raw[1:])
    poly = [reader.take(14) for _ in range(N)]
    require(max(poly) < Q, 'public key coefficient')
    return poly


def signature_poly(raw):
    require(len(raw) == 666 and raw[0] == 0x39, 'padded signature frame')
    reader = Reader(raw[41:])
    poly = [read_short(reader, 2047) for _ in range(N)]
    reader.finish(padded=True)
    return poly


def challenge(message, signature):
    shake = hashlib.shake_256(signature[1:41] + message)
    size = 1536
    while True:
        raw = shake.digest(size)
        poly = []
        for j in range(0, size, 2):
            value = (raw[j] << 8) | raw[j+1]
            if value < 5*Q:
                poly.append(value % Q)
                if len(poly) == N:
                    return poly
        size *= 2


def dense_key(poly):
    value = 0
    for coefficient in reversed(poly):
        value = value*Q + coefficient
    return b'\x01' + value.to_bytes(RADIX_BYTES, 'big')


def open_dense(raw):
    require(len(raw) == 1+RADIX_BYTES and raw[0] == 1, 'dense key frame')
    value = int.from_bytes(raw[1:], 'big')
    poly = []
    for _ in range(N):
        value, digit = divmod(value, Q)
        poly.append(digit)
    require(value == 0, 'dense key outside ring')
    return encode_public(poly)


def check_norm(s1, s2):
    require(sum(x*x for x in s1) + sum(x*x for x in s2) <= NORM_LIMIT, 'Falcon norm')


def sidecar(poly, c, s2):
    hhat, shat = transform(poly), transform(s2)
    product = transform([a*b % Q for a, b in zip(hhat, shat)], inverse=True)
    s1 = [(a-b+Q//2) % Q - Q//2 for a, b in zip(c, product)]
    check_norm(s1, s2)
    writer = Writer()
    for x in s1:
        magnitude = abs(x)
        writer.put(int(x < 0), 1)
        writer.put(magnitude % 128, 7)
        writer.put(1, magnitude//128 + 1)
    missing = 0
    for h, s in zip(hhat, shat):
        if s == 0:
            writer.put(h, 14)
            missing += 1
    return b'\x02' + writer.finish(), missing, product


def divide_slots(numerators, denominators, reader):
    result = []
    for n, d in zip(numerators, denominators):
        if d:
            result.append(n*pow(d, -1, Q) % Q)
        else:
            require(n == 0, 'inconsistent singular slot')
            residue = reader.take(14)
            require(residue < Q, 'singular-slot residue outside field')
            result.append(residue)
    reader.finish()
    return result


def recover(raw, message, signature):
    require(1 <= len(raw) <= MAX_SIDE_BYTES and raw[0] == 2, 'sidecar frame')
    reader = Reader(raw[1:])
    s1 = [read_short(reader, math.isqrt(NORM_LIMIT)) for _ in range(N)]
    s2 = signature_poly(signature)
    check_norm(s1, s2)
    c = challenge(message, signature)
    numerator = transform([(v-x) % Q for v, x in zip(c, s1)])
    hhat = divide_slots(numerator, transform(s2), reader)
    return encode_public(transform(hhat, inverse=True))


def schoolbook(a, b):
    terms = [0]*(2*N)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            terms[i+j] += x*y
    return [(terms[i]-terms[i+N]) % Q for i in range(N)]


def must_reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError('accepted invalid control: ' + fn.__name__)


def singular_control():
    h = [(j*j + 17*j + 5) % Q for j in range(N)]
    shat = [1]*N
    for j in (0, 17, N-1):
        shat[j] = 0
    # This ring fixture controls the divisor directly, independent of signing.
    hhat = transform(h)
    numerators = [a*b % Q for a, b in zip(hhat, shat)]
    writer = Writer()
    for j, d in enumerate(shat):
        if not d:
            writer.put(hhat[j], 14)
    tail = writer.finish()
    result = divide_slots(numerators, shat, Reader(tail))
    require(transform(result, inverse=True) == h, 'singular fixture key mismatch')
    must_reject(divide_slots, numerators, shat, Reader(tail[:-1]))
    must_reject(divide_slots, numerators, shat, Reader(b'\xff\xff'+tail[2:]))
    must_reject(divide_slots, numerators, shat, Reader(tail[:-1]+bytes([tail[-1] | 1])))
    numerators[17] = 1
    must_reject(divide_slots, numerators, shat, Reader(tail))


def verify(mode, operand, message, sig, commitment, verifier):
    if mode == 'recover':
        key = recover(operand, message, sig)
    elif mode == 'dense':
        key = open_dense(operand)
    else:
        key = operand
    require(hashlib.sha256(key).digest() == commitment, 'key commitment mismatch')
    require(verifier.verify(message, sig, key), 'liboqs rejected signature')


def compact_size(n):
    if n < 253:
        return bytes([n])
    require(n <= 65535, 'fixture item too long')
    return b'\xfd' + n.to_bytes(2, 'little')


def vector_size(operand, sig):
    return len(b'\x02' + compact_size(len(operand)) + operand + compact_size(len(sig)) + sig)


def exercise(row, index, verifier, measure):
    key, msg, sig = (bytes.fromhex(row[k]) for k in ('standard_key', 'message', 'signature'))
    poly = public_poly(key)
    s2 = signature_poly(sig)
    packed, missing, product = sidecar(poly, challenge(msg, sig), s2)
    if index == 0:
        require(product == schoolbook(poly, s2), 'negacyclic product oracle mismatch')
    require(recover(packed, msg, sig) == key, 'key round trip')
    commitment = hashlib.sha256(key).digest()
    operands = {'standard': key, 'dense': dense_key(poly), 'recover': packed}
    for mode, operand in operands.items():
        verify(mode, operand, msg, sig, commitment, verifier)
    if index == 0:
        must_reject(verify, 'recover', packed, msg+b'x', sig, commitment, verifier)
        must_reject(verify, 'recover', packed, msg, sig, bytes(32), verifier)
        changed = sig[:1] + bytes([sig[1] ^ 1]) + sig[2:]
        must_reject(verify, 'recover', packed, msg, changed, commitment, verifier)
        must_reject(recover, packed+b'\x00', msg, sig)
        must_reject(recover, packed[:-1], msg, sig)
    facts = {'sidecar_hex': packed.hex(), 'singular_slots': missing,
             'two_item_vector_bytes': {k: vector_size(v, sig) for k, v in operands.items()}}
    if measure:
        row.update(facts)
        samples = {k: [] for k in operands}
        names = list(operands)
        for repeat in range(3):
            offset = (index+repeat) % len(names)
            for mode in names[offset:] + names[:offset]:
                start = time.process_time_ns()
                verify(mode, operands[mode], msg, sig, commitment, verifier)
                samples[mode].append(time.process_time_ns()-start)
        row['verify_cpu_ns'] = samples
    else:
        require(all(row[k] == v for k, v in facts.items()), 'serialized fixture replay')


def summarize(rows):
    sizes = [r['two_item_vector_bytes'] for r in rows]
    return {'keys': len(rows), 'with_singular_slots': sum(bool(r['singular_slots']) for r in rows),
            'recovery_smaller_than_dense': sum(s['recover'] < s['dense'] for s in sizes),
            'saved_bytes_vs_standard_min_median_max': stats([s['standard']-s['recover'] for s in sizes]),
            'saved_bytes_vs_dense_min_median_max': stats([s['dense']-s['recover'] for s in sizes]),
            'median_verify_cpu_ms': {mode: statistics.median([statistics.median(r['verify_cpu_ns'][mode]) for r in rows])/1e6 for mode in sizes[0]}}


def stats(values):
    return [min(values), statistics.median(values), max(values)]


def replay(doc, verifier):
    rows = doc['fixtures']
    require(len(rows) == len({r['standard_key'] for r in rows}) == 48, 'distinct key count')
    require(len({r['message'] for r in rows}) == 48, 'distinct message count')
    for i, row in enumerate(rows):
        exercise(row, i, verifier, False)
    require(summarize(rows) == doc['summary'], 'stored summary mismatch')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--replay', action='store_true')
    args = ap.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    singular_control()
    with oqs.Signature(ALG) as verifier:
        if args.replay:
            doc = json.loads(DATA.read_text())
            replay(doc, verifier)
        else:
            rows = []
            for i in range(48):
                with oqs.Signature(ALG) as signer:
                    key = signer.generate_keypair()
                    msg = hashlib.sha256(b'Sitoshi/FalconDisclosure/fixture/v1' + i.to_bytes(4, 'big') + key).digest()
                    sig = signer.sign(msg)
                row = {'standard_key': key.hex(), 'message': msg.hex(), 'signature': sig.hex()}
                exercise(row, i, verifier, True)
                rows.append(row)
            doc = {'schema': 1, 'algorithm': ALG, 'cpu_id': cpu, 'machine': platform.machine(),
                   'python': platform.python_version(), 'openssl': ssl.OPENSSL_VERSION,
                   'liboqs_algorithm_version': verifier.details.get('version'),
                   'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   'scope': 'Two-item witness serialization. All paths check the same fixture commitment and call stock liboqs. Recovery and dense decoding use Python. No script, transaction, block, or consensus charge is measured.',
                   'fixtures': rows, 'summary': summarize(rows)}
            DATA.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=DATA.parent, mode='w', delete=False) as f:
                tmp = Path(f.name)
            try:
                tmp.write_text(json.dumps(doc, sort_keys=True, indent=2)+'\n')
                replay(json.loads(tmp.read_text()), verifier)
                os.replace(tmp, DATA)
            finally:
                tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'replay': args.replay, 'dataset': 'benchmarks/'+DATA.name,
                      'sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(), **doc['summary']}))


if __name__ == '__main__':
    main()
