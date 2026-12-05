"""Measure detached, whole-transaction SLH-DSA approvals for a coordinated sweep.

The verifier receives the unsigned transaction template and authenticated prevouts
from its caller. Fixture P2WSH scripts commit to the approval key. Their ordinary
Bitcoin spending condition is ECDSA. No transaction is funded or broadcast.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import time
from contextlib import ExitStack
from typing import NamedTuple

import oqs


LIMIT = 50_000
MAGIC = b'SGA\x01'
# Compressed secp256k1 generator, used only for the synthetic spending scripts.
EC_KEY = bytes.fromhex('0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(label, data):
    tag = sha(label)
    return sha(tag + tag + data)


def cs(n):
    if n < 253:
        return bytes([n])
    for marker, fmt, maximum in ((253, '<H', 65535), (254, '<I', 0xffffffff), (255, '<Q', 0xffffffffffffffff)):
        if n <= maximum:
            return bytes([marker]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def field(data):
    return cs(len(data)) + data


def funding_script(pk):
    # P2WSH of PUSH32 <approval key> DROP PUSH33 <fixture EC key> CHECKSIG.
    witness_script = b'\x20' + pk + b'\x75\x21' + EC_KEY + b'\xac'
    return b'\x00\x20' + sha(witness_script)


class Coin(NamedTuple):
    outpoint: bytes
    value: int
    script: bytes
    sequence: int


class Sweep(NamedTuple):
    coins: tuple
    value_out: int
    destination: bytes
    locktime: int


def fixture(n, pks):
    scripts = [funding_script(pk) for pk in pks]
    coins = tuple(Coin(sha(b'Sitoshi fixture outpoint' + struct.pack('<I', i)) + bytes(4),
                       100_000 + i, scripts[i % len(scripts)], 0xfffffffd) for i in range(n))
    return Sweep(coins, sum(c.value for c in coins) - 10_000, b'\x00\x14' + sha(b'fixture destination')[:20], 0)


def stripped(tx):
    inputs = b''.join(c.outpoint + b'\x00' + struct.pack('<I', c.sequence) for c in tx.coins)
    output = struct.pack('<Q', tx.value_out) + field(tx.destination)
    return struct.pack('<I', 2) + cs(len(tx.coins)) + inputs + b'\x01' + output + struct.pack('<I', tx.locktime)


def context(tx):
    if not tx.coins or len({c.outpoint for c in tx.coins}) != len(tx.coins):
        raise ValueError('empty or repeated input')
    prevouts = b''.join(struct.pack('<Q', c.value) + field(c.script) for c in tx.coins)
    return tagged(b'Sitoshi/research/SLH-whole-sweep/v1', sha(stripped(tx)) + sha(prevouts))


def make_packet(tx, owners):
    digest = context(tx)
    # The receiver independently derives the same order from authenticated prevouts.
    scripts = list(dict.fromkeys(c.script for c in tx.coins))
    records = []
    for script in scripts:
        pk, signer = owners[script]
        sig = signer.sign(digest)
        if len(pk) != 32 or len(sig) != 7856:
            raise ValueError('unexpected signature suite or format')
        records.append(pk + sig)
    return MAGIC + cs(len(records)) + b''.join(records)


def verify(tx, packet, verifier):
    try:
        digest = context(tx)
    except ValueError:
        return False
    scripts = list(dict.fromkeys(c.script for c in tx.coins))
    prefix = MAGIC + cs(len(scripts))
    record_size = 32 + 7856
    if not packet.startswith(prefix) or len(packet) != len(prefix) + len(scripts) * record_size:
        return False
    pos = len(prefix)
    for script in scripts:
        pk = packet[pos:pos + 32]
        sig = packet[pos + 32:pos + record_size]
        if funding_script(pk) != script or not verifier.verify(digest, sig, pk):
            return False
        pos += record_size
    return True


def check(ok, what):
    if not ok:
        raise RuntimeError(what)


def controls(tx, packet, verifier):
    coin = tx.coins[0]
    changed_inputs = {
        'outpoint': coin._replace(outpoint=coin.outpoint[:32] + struct.pack('<I', 1)),
        'amount': coin._replace(value=coin.value + 1),
        'sequence': coin._replace(sequence=coin.sequence - 1),
        'prevout_script': coin._replace(script=tx.coins[1].script),
    }
    alternatives = {name: tx._replace(coins=(replacement,) + tx.coins[1:])
                    for name, replacement in changed_inputs.items()}
    alternatives.update({
        'destination': tx._replace(destination=tx.destination[:-1] + bytes([tx.destination[-1] ^ 1])),
        'output_amount': tx._replace(value_out=tx.value_out + 1),
        'locktime': tx._replace(locktime=1),
        'input_order': tx._replace(coins=(tx.coins[1], coin) + tx.coins[2:]),
        'duplicate_input': tx._replace(coins=(tx.coins[1],) + tx.coins[1:]),
    })
    for name, other in alternatives.items():
        check(not verify(other, packet, verifier), name)
    width = 32 + 7856
    start = len(MAGIC) + len(cs(len(set(c.script for c in tx.coins))))
    records = packet[start:]
    packets = {
        'missing_owner': packet[:-width],
        'trailing_byte': packet + b'\x00',
        'duplicate_owner': packet[:start] + records[:width] + records[:width] + records[2 * width:],
        'reordered_owners': packet[:start] + records[width:2 * width] + records[:width] + records[2 * width:],
        'changed_signature': packet[:-1] + bytes([packet[-1] ^ 1]),
        'wrong_version': MAGIC[:-1] + b'\x02' + packet[len(MAGIC):],
    }
    for name, other in packets.items():
        check(not verify(tx, other, verifier), name)
    return sorted([*alternatives, *packets])


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    names = [n for n in oqs.get_enabled_sig_mechanisms()
             if ''.join(c for c in n.lower() if c.isalnum()) in ('slhdsapuresha2128s', 'slhdsasha2128s')]
    check(bool(names), 'stock pure SLH-DSA-SHA2-128s unavailable')
    alg = sorted(names)[0]
    rows = []
    with ExitStack() as stack:
        verifier = stack.enter_context(oqs.Signature(alg))
        owners = {}
        pks = []
        for _ in range(16):
            signer = stack.enter_context(oqs.Signature(alg))
            pk = signer.generate_keypair()
            pks.append(pk)
            owners[funding_script(pk)] = (pk, signer)
        check(len(owners) == len(pks), 'duplicate fixture key')
        negative = []
        for n in (16, 64, 256, 1024):
            groups_to_test = (1, 6, 7, 16) if n == 16 else (1, 6, 7)
            for groups in groups_to_test:
                tx = fixture(n, pks[:groups])
                packet = make_packet(tx, owners)
                check(verify(tx, packet, verifier), 'valid fixture rejected')
                samples = []
                for _ in range(9):
                    start = time.thread_time_ns()
                    valid = verify(tx, packet, verifier)
                    samples.append(time.thread_time_ns() - start)
                    check(valid, 'timed verification rejected')
                if n == 16 and groups == 6:
                    negative = controls(tx, packet, verifier)
                check((len(packet) < LIMIT) == (groups <= 6), 'approval byte boundary')
                rows.append({'inputs': n, 'independent_approval_keys': groups,
                             'approval_bytes': len(packet), 'unsigned_tx_bytes': len(stripped(tx)),
                             'approval_plus_unsigned_tx_bytes': len(packet) + len(stripped(tx)),
                             'approval_sha256': sha(packet).hex(), 'verify_thread_ns': samples,
                             'median_verify_ms': statistics.median(samples) / 1e6})
    check(bool(negative), 'negative controls missing')
    print(json.dumps({'status': 'PASS', 'algorithm': alg, 'cpu': cpu, 'machine': platform.machine(),
                      'liboqs': oqs.oqs_version(), 'negative_controls_rejected': negative, 'rows': rows,
                      'scope': 'Coordinated detached approvals. Timing includes transaction and prevout hashing, group discovery, packet checks and stock PQ verification. Authenticated prevouts are supplied by the caller. Bitcoin spending witnesses are excluded.'}, sort_keys=True))


if __name__ == '__main__':
    main()
