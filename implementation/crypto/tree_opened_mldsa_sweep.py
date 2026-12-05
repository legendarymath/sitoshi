"""SIT-BIP-0102 candidate wire and wallet fixture. Run with python3 and liboqs-python.

The wallet keeps an independent, backed-up 32-byte receive-tree secret. Its
children are HMAC-SHA256(parent, branch label). At a fixed wallet depth, each
leaf is a deposit salt. A watch-only wallet with the tree secret and public-key
hash can issue and recognize addresses. It cannot sign. Anyone obtaining that
secret can also scan the tree. Wallets must record their tree depth, account,
key and issued range, or supply a recovery scan bound.

This candidate uses a dedicated witness program. OP_16 below is a local wire
fixture, not a requested assignment. Every input spends this profile under the
same ML-DSA-44 key. The first witness carries [pk, sig, opening]. Subsequent
witnesses carry [opening] at group starts and [] at continuations. A 32-byte
opening is one salt. A 33-byte opening is height || seed, height 1..8. Expand
left first and match leaves to consecutive transaction inputs. Validate actual
prevout scripts. Consensus need not know a wallet's address indices or depth.
The signature binds the exact opening layout, including empty continuations.
The output commitment and signing domain below are specific to this candidate.
"""
import hashlib
import hmac
import json
import secrets
import statistics
import struct
import time
from dataclasses import dataclass, replace
from functools import lru_cache

import oqs


ALG = 'ML-DSA-44'
PK_BYTES, SIG_BYTES = 1312, 2420
DEPTH, MAX_HEIGHT = 12, 8
PROGRAM = bytes.fromhex('6020')
BRANCH = (b'SIT-BIP-0102/left', b'SIT-BIP-0102/right')


@lru_cache(maxsize=8)
def tag_prefix(label):
    digest = hashlib.sha256(('SIT-BIP-0102/' + label).encode('ascii')).digest()
    return digest + digest


def tagged(label, payload):
    return hashlib.sha256(tag_prefix(label) + payload).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    for limit, prefix, fmt in ((65535, 253, '<H'), (4294967295, 254, '<I'), (2**64-1, 255, '<Q')):
        if n <= limit:
            return bytes([prefix]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def stack(items):
    return compact(len(items)) + b''.join(field(x) for x in items)


def child(seed, side):
    return hmac.digest(seed, BRANCH[side], 'sha256')


def wallet_node(root, start, height):
    if start < 0 or start + (1 << height) > (1 << DEPTH) or start % (1 << height):
        raise ValueError('wallet interval')
    seed = root
    for shift in range(DEPTH - 1, height - 1, -1):
        seed = child(seed, (start >> shift) & 1)
    return seed


def leaves(seed, height):
    if height == 0:
        yield seed
    else:
        for side in (0, 1):
            yield from leaves(child(seed, side), height - 1)


def script(key_hash, salt):
    return PROGRAM + tagged('deposit', key_hash + salt)


def wallet_records(root, indices, compress):
    records = []
    pos = 0
    while pos < len(indices):
        start = indices[pos]
        height = 0
        while compress and height < MAX_HEIGHT:
            width = 1 << (height + 1)
            if start % width or indices[pos:pos + width] != list(range(start, start + width)):
                break
            height += 1
        seed = wallet_node(root, start, height)
        records.append(bytes([height]) + seed if height else seed)
        records.extend([None] * ((1 << height) - 1))
        pos += 1 << height
    return tuple(records)


@dataclass(frozen=True)
class Tx:
    points: tuple
    sequences: tuple
    outputs: tuple
    version: int = 2
    locktime: int = 0

    def body(self):
        if len(self.points) != len(self.sequences):
            raise ValueError('sequences')
        ins = b''.join(p + b'\x00' + struct.pack('<I', seq) for p, seq in zip(self.points, self.sequences))
        outs = b''.join(coin_bytes(c) for c in self.outputs)
        return compact(len(self.points)) + ins + compact(len(self.outputs)) + outs

    def stripped(self):
        return struct.pack('<i', self.version) + self.body() + struct.pack('<I', self.locktime)


def coin_bytes(coin):
    amount, spk = coin
    return struct.pack('<Q', amount) + field(spk)


def message(tx, utxos, records):
    prevouts = b''.join(coin_bytes(utxos[p]) for p in tx.points)
    layout = b''.join(field(r if r is not None else b'') for r in records)
    return tagged('spend', tx.stripped() + prevouts + layout)


def make_witness(key, sig, records):
    return tuple(((key, sig) if i == 0 else ()) + (() if r is None else (r,)) for i, r in enumerate(records))


class Invalid(ValueError):
    pass


def validate(tx, utxos, witness, verifier):
    n = len(tx.points)
    if n == 0 or len(witness) != n or len(set(tx.points)) != n or any(p not in utxos for p in tx.points):
        raise Invalid('inputs')
    if len(witness[0]) != 3:
        raise Invalid('first witness')
    pk, sig = witness[0][:2]
    if len(pk) != PK_BYTES or len(sig) != SIG_BYTES:
        raise Invalid('key or signature size')
    key_hash = tagged('key', pk)
    records = [None] * n
    pos = nodes = 0
    while pos < n:
        start = witness[pos][2:] if pos == 0 else witness[pos]
        if len(start) != 1:
            raise Invalid('opening count')
        record = start[0]
        if len(record) == 32:
            height, seed = 0, record
        elif len(record) == 33 and 1 <= record[0] <= MAX_HEIGHT:
            height, seed = record[0], record[1:]
        else:
            raise Invalid('opening format')
        width = 1 << height
        if width > n - pos:
            raise Invalid('range')
        if any(witness[j] for j in range(pos + 1, pos + width)):
            raise Invalid('continuation')
        records[pos] = record
        for j, salt in enumerate(leaves(seed, height), pos):
            if utxos[tx.points[j]][1] != script(key_hash, salt):
                raise Invalid('deposit')
        nodes += 1
        pos += width
    if not verifier.verify(message(tx, utxos, records), sig, pk):
        raise Invalid('signature')
    return nodes, 2 * (n - nodes)


def fixture(indices, root, key_hash):
    points = tuple(tagged('fixture-txid', struct.pack('<I', j)) + bytes(4) for j in range(len(indices)))
    coins = {p: (100000, script(key_hash, wallet_node(root, ix, 0))) for p, ix in zip(points, indices)}
    outputs = ((70000, b'\x00\x14' + bytes(20)), (len(points)*100000 - 71000, b'\x00\x14' + bytes([1])*20))
    return Tx(points, (0xfffffffd,) * len(points), outputs), coins


def wire_cost(tx, witness):
    witness_bytes = b''.join(stack(w) for w in witness)
    stripped = tx.stripped()
    full = stripped[:4] + b'\x00\x01' + stripped[4:-4] + witness_bytes + stripped[-4:]
    return len(witness_bytes), 3 * len(stripped) + len(full)


def check_rejection(expected, tx, coins, witness, verifier):
    try:
        validate(tx, coins, witness, verifier)
    except Invalid as exc:
        if str(exc) == expected:
            return
        raise AssertionError((expected, str(exc))) from exc
    raise AssertionError('accepted ' + expected)


def controls(root, pk, signer, verifier):
    kh = tagged('key', pk)
    tx, coins = fixture(list(range(8, 16)), root, kh)
    tree = wallet_records(root, list(range(8, 16)), True)
    raw = wallet_records(root, list(range(8, 16)), False)
    sig = signer.sign(message(tx, coins, tree))
    w = make_witness(pk, sig, tree)
    assert validate(tx, coins, w, verifier) == (1, 14)
    assert tree[0][0] == 3
    opened = tuple(script(kh, s) for s in leaves(tree[0][1:], 3))
    assert opened == tuple(coins[p][1] for p in tx.points)
    for neighbor in (7, 16):
        assert script(kh, wallet_node(root, neighbor, 0)) not in opened
    check_rejection('signature', tx, coins, make_witness(pk, sig, raw), verifier)
    check_rejection('continuation', tx, coins, (w[0], (raw[1],)) + w[2:], verifier)
    for header, reason in ((0, 'opening format'), (9, 'opening format'), (4, 'range')):
        bad = (bytes([header]) + tree[0][1:],) + tree[1:]
        check_rejection(reason, tx, coins, make_witness(pk, sig, bad), verifier)
    other = (bytes([3]) + wallet_node(root, 16, 3),) + tree[1:]
    check_rejection('deposit', tx, coins, make_witness(pk, sig, other), verifier)
    changed = dict(coins)
    amount, spk = changed[tx.points[-1]]
    changed[tx.points[-1]] = (amount + 1, spk)
    check_rejection('signature', tx, changed, w, verifier)
    check_rejection('signature', replace(tx, outputs=tx.outputs[::-1]), coins, w, verifier)
    check_rejection('signature', replace(tx, locktime=1), coins, w, verifier)
    check_rejection('signature', replace(tx, sequences=(1,) + tx.sequences[1:]), coins, w, verifier)
    check_rejection('inputs', replace(tx, points=(tx.points[1],) + tx.points[1:]), coins, w, verifier)
    check_rejection('deposit', replace(tx, points=tx.points[::-1]), coins, w, verifier)
    return 'passed'


def main():
    root = secrets.token_bytes(32)
    reports = []
    cases = {'singleton': [41], 'aligned_8': list(range(8, 16)), 'aligned_32': list(range(32)),
             'scattered': [4, 18, 66, 201, 76, 41, 500, 59], 'partial_run': list(range(3, 13)),
             'repeated_address_distinct_outpoints': [10, 11, 10, 11], 'max_height': list(range(256))}
    with oqs.Signature(ALG) as signer, oqs.Signature(ALG) as verifier:
        pk = signer.generate_keypair()
        assert len(pk) == PK_BYTES
        kh = tagged('key', pk)
        checks = controls(root, pk, signer, verifier)
        for name, indices in cases.items():
            tx, coins = fixture(indices, root, kh)
            modes = {}
            for mode in ('individual', 'tree'):
                records = wallet_records(root, indices, mode == 'tree')
                sig = signer.sign(message(tx, coins, records))
                w = make_witness(pk, sig, records)
                nodes, calls = validate(tx, coins, w, verifier)
                times = []
                for _ in range(21):
                    before = time.perf_counter_ns()
                    validate(tx, coins, w, verifier)
                    times.append(time.perf_counter_ns() - before)
                size, weight = wire_cost(tx, w)
                modes[mode] = {'witness_B': size, 'weight_WU': weight, 'opening_records': nodes,
                               'child_HMAC_calls': calls, 'host_verify_median_us': statistics.median(times)/1000}
            saving = modes['individual']['weight_WU'] - modes['tree']['weight_WU']
            assert saving == modes['individual']['witness_B'] - modes['tree']['witness_B']
            assert saving >= 0
            if name in ('singleton', 'scattered'):
                assert saving == 0
            else:
                assert saving > 0
            if name in ('aligned_8', 'aligned_32'):
                assert modes['individual']['witness_B'] == {8: 4010, 32: 4826}[len(indices)]
            reports.append({'case': name, 'inputs': len(indices), 'modes': modes, 'saved_WU': saving})
    print(json.dumps({'algorithm': ALG, 'controls': checks, 'cases': reports,
                      'scope': 'Serialized synthetic Bitcoin transactions and authenticated fixture prevouts. Both modes use the candidate digest. Host timing includes Python, HMAC and one liboqs verify. No device, Core activation, recovery-scan or STARK measurement.'}, indent=2))


if __name__ == '__main__':
    main()
