"""SIT-BIP-0103 research fixture. Run with Python 3.9+ and liboqs-python.

Each native output commits to an x-only Schnorr key and the hash of a shared
ML-DSA-44 key. A wallet can derive a fresh Schnorr key per deposit. Every
input must open its own commitment and supply its own BIP340 signature. The
first input additionally supplies the PQ key and a signature over the whole
transaction. The native program has no key path or alternative spend branch.
OP_16 is an illustrative wire encoding, without a requested version assignment.
Only all-enrolled, single-PQ-authority transactions are in scope. Existing
Bitcoin rules for UTXO lookup, amounts, fees, finality and conflicts still apply.
The validator takes decoded witnesses and authenticated prevouts in input order.
The comparison mode repeats the PQ key and signs separately for each input.
It is a benchmark control, never a second spend path of the proposed program.
The Python Schnorr implementation and deterministic secrets are for tests only.
"""
from dataclasses import dataclass, replace
from hashlib import sha256
from statistics import median
from time import perf_counter_ns
import json
import platform
import struct

import oqs


def h(data):
    return sha256(data).digest()


def tag(name, data):
    prefix = h(name.encode('ascii'))
    return h(prefix + prefix + data)


def u32(n):
    return struct.pack('<I', n)


def compact(n):
    if n < 253:
        return bytes([n])
    for limit, marker, fmt in [(65536, 253, '<H'), (1 << 32, 254, '<I'), (1 << 64, 255, '<Q')]:
        if n < limit:
            return bytes([marker]) + struct.pack(fmt, n)
    raise ValueError('CompactSize out of range')


def blob(data):
    return compact(len(data)) + data


def stack(items):
    return compact(len(items)) + b''.join(blob(x) for x in items)


# Readable affine BIP340 reference. Timings include this Python backend.
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    xx, yy = b
    if x == xx:
        if (y + yy) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (yy - y) * pow((xx - x) % P, -1, P) % P
    rx = (slope * slope - x - xx) % P
    return rx, (slope * (x - rx) - y) % P


def mul(k, point=G):
    acc = None
    while k:
        if k & 1:
            acc = add(acc, point)
        point = add(point, point)
        k >>= 1
    return acc


def be(n):
    return n.to_bytes(32, 'big')


def integer(data):
    return int.from_bytes(data, 'big')


def challenge(r, key, message):
    return integer(tag('BIP0340/challenge', r + key + message)) % N


def schnorr_sign(secret, message):
    x, y = mul(secret)
    key = be(x)
    d = N - secret if y & 1 else secret
    masked = bytes(a ^ b for a, b in zip(be(d), tag('BIP0340/aux', bytes(32))))
    nonce = integer(tag('BIP0340/nonce', masked + key + message)) % N
    if not nonce:
        raise ValueError('zero nonce')
    rx, ry = mul(nonce)
    k = N - nonce if ry & 1 else nonce
    r = be(rx)
    return r + be((k + challenge(r, key, message) * d) % N)


def schnorr_ok(key, message, sig):
    if len(key) != 32 or len(sig) != 64:
        return False
    x, r, s = integer(key), integer(sig[:32]), integer(sig[32:])
    if x >= P or r >= P or s >= N:
        return False
    yy = (x**3 + 7) % P
    y = pow(yy, (P + 1) // 4, P)
    if y * y % P != yy:
        return False
    point = (x, P - y if y & 1 else y)
    e = challenge(sig[:32], key, message)
    result = add(mul(s), mul((-e) % N, point))
    return result is not None and result[0] == r and result[1] % 2 == 0


DOMAIN = 'Sitoshi/0103/v0/'
NETWORK = h(b'Sitoshi isolated fixture network')
ALGORITHM = b'\x01'  # fixed in this version: pure ML-DSA-44, empty context


def program(classical_key, pq_key_hash):
    return b'\x60\x20' + tag(DOMAIN + 'Output', ALGORITHM + classical_key + pq_key_hash)


@dataclass(frozen=True)
class Coin:
    outpoint: bytes  # serialized 32-byte tx hash followed by little-endian vout
    value: int
    script: bytes
    sequence: int = 0xfffffffd


@dataclass(frozen=True)
class Tx:
    inputs: tuple
    outputs: tuple  # (value, scriptPubKey)
    version: int = 2
    locktime: int = 0


def txout(value, script):
    return struct.pack('<Q', value) + blob(script)


def body(tx):
    vin = b''.join(c.outpoint + b'\x00' + u32(c.sequence) for c in tx.inputs)
    vout = b''.join(txout(value, script) for value, script in tx.outputs)
    return compact(len(tx.inputs)) + vin + compact(len(tx.outputs)) + vout


def stripped(tx):
    return u32(tx.version) + body(tx) + u32(tx.locktime)


def root(tx, pq_hash):
    spent = b''.join(txout(c.value, c.script) for c in tx.inputs)
    return tag(DOMAIN + 'Transaction', NETWORK + ALGORITHM + pq_hash + h(stripped(tx)) + h(spent))


def indexed(digest, index):
    return tag(DOMAIN + 'Input', digest + u32(index))


def signed_rows(tx, secrets, pq_key, signer, shared):
    digest = root(tx, h(pq_key))
    rows = []
    for i, secret in enumerate(secrets):
        message = indexed(digest, i)
        row = [be(mul(secret)[0]), schnorr_sign(secret, message)]
        if i == 0 or not shared:
            pq_message = digest if shared else message
            row.extend([pq_key, signer.sign(pq_message)])
        rows.append(tuple(row))
    return tuple(rows)


def check(tx, rows, verifier, shared=True):
    coins = tx.inputs
    if not coins or not tx.outputs or len(rows) != len(coins):
        return 'shape'
    if len({c.outpoint for c in coins}) != len(coins) or any(len(c.outpoint) != 36 for c in coins):
        return 'outpoint'
    for i, row in enumerate(rows):
        anchor = i == 0 or not shared
        expected = (32, 64, 1312, 2420) if anchor else (32, 64)
        if tuple(map(len, row)) != expected:
            return 'shape'
        charge = 50 + (1312 + 2420 if anchor else 0)
        if 50 + len(stack(row)) < charge:
            return 'budget'
    pq_key = rows[0][2]
    pq_hash = h(pq_key)
    for c, row in zip(coins, rows):
        if len(row) == 4 and row[2] != pq_key:
            return 'key'
        if c.script != program(row[0], pq_hash):
            return 'commitment'
    digest = root(tx, pq_hash)
    if shared and not verifier.verify(digest, rows[0][3], pq_key):
        return 'pq'
    for i, row in enumerate(rows):
        message = indexed(digest, i)
        if not schnorr_ok(row[0], message, row[1]):
            return 'schnorr'
        if not shared and not verifier.verify(message, row[3], pq_key):
            return 'pq'
    return 'ok'


def measure(tx, rows, verifier, shared):
    witness = b''.join(stack(row) for row in rows)
    full = u32(tx.version) + b'\x00\x01' + body(tx) + witness + u32(tx.locktime)
    durations = []
    for _ in range(5):
        start = perf_counter_ns()
        result = check(tx, rows, verifier, shared)
        durations.append((perf_counter_ns() - start) / 1e6)
        assert result == 'ok', result
    return dict(witness_B=len(witness), stripped_B=len(stripped(tx)), full_B=len(full),
                weight_WU=3 * len(stripped(tx)) + len(full), schnorr_checks=len(rows),
                pq_checks=1 if shared else len(rows), host_verify_median_ms=median(durations))


def controls(tx, rows, secrets, key, signer, verifier):
    def expect(name, candidate, witness, reason):
        actual = check(candidate, witness, verifier)
        assert actual == reason, (name, actual, reason)
        passed.append(name)

    passed = []
    a, b = rows
    c, d = tx.inputs
    expect('missing_pq_signature', tx, (a[:-1], b), 'shape')
    expect('missing_second_schnorr', tx, (a, b[:1]), 'shape')
    expect('surplus_second_disclosure', tx, (a, b + a[2:]), 'shape')
    expect('swapped_schnorr_signature', tx, (a, (b[0], a[1])), 'schnorr')
    expect('substituted_classical_key', tx, (a, (a[0], b[1])), 'commitment')
    expect('duplicate_input', replace(tx, inputs=(c, c)), rows, 'outpoint')
    expect('reordered_outputs', replace(tx, outputs=tx.outputs[::-1]), rows, 'pq')
    expect('wrong_authenticated_amount', replace(tx, inputs=(c, replace(d, value=d.value+1))), rows, 'pq')
    expect('changed_sequence', replace(tx, inputs=(c, replace(d, sequence=1))), rows, 'pq')
    expect('changed_version', replace(tx, version=1), rows, 'pq')
    expect('changed_locktime', replace(tx, locktime=1), rows, 'pq')
    expect('changed_outpoint', replace(tx, inputs=(c, replace(d, outpoint=h(b'other')+u32(0)))), rows, 'pq')
    expect('reordered_inputs_and_signers', replace(tx, inputs=(d, c)), (b + a[2:], a[:2]), 'pq')
    foreign = replace(tx, inputs=(c, replace(d, script=program(b[0], h(b'foreign authority')))))
    expect('fresh_signatures_for_mixed_authorities', foreign, signed_rows(foreign, secrets, key, signer, True), 'commitment')
    changed = replace(tx, outputs=((tx.outputs[0][0], b'\x00\x14' + bytes(20)),) + tx.outputs[1:])
    fresh = signed_rows(changed, secrets, key, signer, True)
    expect('only_schnorr_signers_approve_new_destination', changed, (fresh[0][:2]+a[2:], fresh[1]), 'pq')
    expect('only_pq_signer_approves_new_destination', changed, (a[:2]+fresh[0][2:], b), 'schnorr')
    expect('one_depositor_withholds_approval', changed, (fresh[0], b), 'schnorr')
    expect('all_signers_approve_new_destination', changed, fresh, 'ok')
    return passed


def main():
    if not __debug__:
        raise RuntimeError('self-tests require ordinary Python without -O')
    vector_key = bytes.fromhex('F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9')
    vector_sig = bytes.fromhex('E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA821525F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0')
    assert schnorr_sign(3, bytes(32)) == vector_sig and schnorr_ok(vector_key, bytes(32), vector_sig)
    results = []
    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
        key = signer.generate_keypair()
        assert len(key) == 1312
        for count in (1, 2, 8, 32):
            secrets = [1 + integer(h(b'test-only secp key' + u32(i))) % (N-1) for i in range(count)]
            coins = tuple(Coin(h(b'test coin' + u32(i)) + u32(0), 100000,
                               program(be(mul(secret)[0]), h(key))) for i, secret in enumerate(secrets))
            assert len({c.script for c in coins}) == count
            outputs = ((count*100000 - 2100, b'\x00\x14' + b'\x11'*20), (1000, b'\x00\x14' + b'\x22'*20))
            tx = Tx(coins, outputs)
            baseline = signed_rows(tx, secrets, key, signer, False)
            shared = signed_rows(tx, secrets, key, signer, True)
            assert [row[:2] for row in baseline] == [row[:2] for row in shared]
            before = measure(tx, baseline, verifier, False)
            after = measure(tx, shared, verifier, True)
            saved = before['weight_WU'] - after['weight_WU']
            expected = (count-1) * (len(blob(key)) + len(blob(shared[0][3])))
            assert saved == expected == before['witness_B'] - after['witness_B']
            results.append(dict(inputs=count, independent=before, shared=after, saved_WU=saved))
            if count == 2:
                passed = controls(tx, shared, secrets, key, signer, verifier)
    print(json.dumps(dict(python=platform.python_version(), machine=platform.machine(),
                          liboqs=oqs.oqs_version() if hasattr(oqs, 'oqs_version') else 'unreported',
                          bip340_vector_zero=True, cases=results, controls=passed,
                          scope='Decoded fixture prevouts, Python affine Schnorr, native liboqs. Weight uses Bitcoin wire serialization. Host timings include policy checks. Core activation, hardware signing, relay, PSBT and recovery are outside this fixture.'), indent=2))


if __name__ == '__main__':
    main()
