"""Measure independent first disclosures against block weight and warm relay bytes.

The two-item witness is an optimistic serialization fixture for a committed-key
spend. A real tapleaf's script, control block and extra operands can cost more.
The lower-bound test does not depend on that fixture or on transaction grouping.
The cached receiver knows the funded suite, input order and every public key.
Each suite uses its native signature encoding. Cross-signature compression,
proof aggregation, prior on-chain key publication and repeated keys are outside
this experiment. No stock Core acceptance or soft-fork activation is asserted.
"""
import argparse
import hashlib
import json
import os
import platform
import struct
import tempfile
from pathlib import Path

N = 256
BLOCK = 4_000_000
RELAY = 50_000
OV = 'OV-Ip-pkc'
CONTROLS = ('Falcon-padded-512', 'ML-DSA-44')
PATH = Path(__file__).resolve().parents[2] / 'benchmarks/ov_first_spend_block_relay_frontier.json'
ZERO = bytes(32)
# A fixed, ordinary P2TR destination using the generator's x coordinate.
DEST = bytes.fromhex('512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')


def check(ok, label):
    if not ok:
        raise ValueError(label)


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def item(data):
    return cs(len(data)) + data


def sha(data):
    return hashlib.sha256(data).digest()


def h256(data):
    return sha(sha(data))


def merkle(leaves):
    level = list(leaves)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [h256(a + b) for a, b in zip(level[::2], level[1::2])]
    return level[0]


def tx_pair(body, stack):
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + cs(len(stack)) + b''.join(map(item, stack)) + locktime
    return stripped, full


def payment_body(outpoint):
    txin = outpoint + bytes(4) + item(b'') + bytes.fromhex('fdffffff')
    txout = struct.pack('<Q', 99000) + item(DEST)
    return cs(1) + txin + cs(1) + txout


def coinbase(commitment):
    txin = ZERO + b'\xff' * 4 + item(b'\x51\x00') + b'\xff' * 4
    output = bytes(8) + item(bytes.fromhex('6a24aa21a9ed') + commitment)
    return tx_pair(cs(1) + txin + cs(1) + output, [ZERO])


def disclosure_digest(suite, pubkey, stripped):
    # Domain-separated benchmark authorization over the exact unsigned tx,
    # the spent amount, suite and key commitment. This is a fixture sighash.
    return sha(b'Sitoshi/first-spend/block-relay/v1\x00' + item(suite.encode()) +
               sha(pubkey) + struct.pack('<Q', 100000) + stripped)


def make_panel(oqs, suite, seen_keys):
    rows = []
    profile = None
    with oqs.Signature(suite) as verifier:
        for index in range(N):
            with oqs.Signature(suite) as signer:
                key = signer.generate_keypair()
                key_id = sha(key)
                check(key_id not in seen_keys, 'duplicate public key')
                seen_keys.add(key_id)
                outpoint = h256(b'fixture funding' + key_id + struct.pack('<I', index))
                body = payment_body(outpoint)
                stripped, _ = tx_pair(body, [])
                digest = disclosure_digest(suite, key, stripped)
                sig = signer.sign(digest)
            check(verifier.verify(digest, sig, key), 'native payment verification')
            if index == 0:
                check(not verifier.verify(sha(digest), sig, key), 'wrong-payment control')
            stripped, full = tx_pair(body, [sig, key])
            sizes = dict(pk_B=len(key), sig_B=len(sig), stripped_B=len(stripped), full_B=len(full))
            if profile is None:
                profile = sizes
            check(sizes == profile, 'suite has variable sizes; retain individual rows before sweeping')
            rows.append((stripped, full, sig, h256(stripped), h256(full)))
    return rows, profile


def overhead():
    base, full = coinbase(ZERO)
    prefix = 80 + len(cs(N + 1))
    return 3 * (prefix + len(base)) + prefix + len(full)


def measures(profiles, other, count):
    def total(name):
        return count * profiles[OV][name] + (N - count) * profiles[other][name]
    signatures = total('sig_B')
    # Both envelope suite IDs occupy one byte. The funding fixes the suite of
    # each payment. The test orders OV first, so no per-payment selector is due.
    return dict(ov=count, signature_floor_B=signatures,
                disclosure_floor_WU=signatures + total('pk_B'),
                warm_frame_B=2 + len(cs(N)) + len(cs(count)) + signatures,
                block_WU=overhead() + 3 * total('stripped_B') + total('full_B'))


def frontier(curve):
    def projection(block_key, relay_key):
        block_ok = [r for r in curve if r[block_key] <= BLOCK]
        relay_ok = [r for r in curve if r[relay_key] <= RELAY]
        joint = [r['ov'] for r in block_ok if r[relay_key] <= RELAY]
        return dict(max_ov_under_block=max((r['ov'] for r in block_ok), default=None),
                    min_ov_under_relay=min((r['ov'] for r in relay_ok), default=None),
                    min_relay_bytes_under_block=min((r[relay_key] for r in block_ok), default=None),
                    min_block_weight_under_relay=min((r[block_key] for r in relay_ok), default=None),
                    jointly_feasible_ov_counts=joint)
    return dict(payload_lower_bounds=projection('disclosure_floor_WU', 'signature_floor_B'),
                serialized_fixture=projection('block_WU', 'warm_frame_B'))


def boundary_counts(result):
    counts = {0, N}
    for projection in result.values():
        for field in ('max_ov_under_block', 'min_ov_under_relay'):
            value = projection[field]
            if value is not None:
                counts.update(k for k in (value - 1, value, value + 1) if 0 <= k <= N)
    return sorted(counts)


def serialize_boundary(panels, other, count):
    rows = panels[OV][:count] + panels[other][count:]
    ids = [row[3] for row in rows]
    check(len(set(ids)) == N, 'duplicate transaction')
    witness_root = merkle([ZERO] + [row[4] for row in rows])
    base_cb, full_cb = coinbase(h256(witness_root + ZERO))
    root = merkle([h256(base_cb)] + ids)
    header = struct.pack('<I', 4) + ZERO + root + struct.pack('<III', 1700000000, 0x207fffff, 0)
    check(len(header) == 80, 'header length')
    prefix = header + cs(N + 1)
    stripped = prefix + base_cb + b''.join(row[0] for row in rows)
    full = prefix + full_cb + b''.join(row[1] for row in rows)
    frame = bytes([1, 2 + CONTROLS.index(other)]) + cs(N) + cs(count) + b''.join(row[2] for row in rows)
    return dict(ov=count, stripped_B=len(stripped), full_B=len(full),
                block_WU=3 * len(stripped) + len(full), warm_frame_B=len(frame),
                full_block_sha256=sha(full).hex(), warm_frame_sha256=sha(frame).hex())


def validate(data):
    check((data['payments'], data['block_limit_WU'], data['relay_limit_B']) == (N, BLOCK, RELAY), 'limits')
    profiles = data['native_profiles']
    check(set(profiles) == {OV, *CONTROLS}, 'suite set')
    check(data['independent_keys'] == N * len(profiles), 'independent keys')
    for p in profiles.values():
        sig, key = p['sig_B'], p['pk_B']
        check(min(sig, key) > 0, 'empty authorization')
        expected_delta = 2 + 1 + len(cs(sig)) + sig + len(cs(key)) + key
        check(p['full_B'] - p['stripped_B'] == expected_delta, 'witness serialization')
    check(set(data['mixes']) == set(CONTROLS), 'mix coverage')
    for other, panel in data['mixes'].items():
        curve = [measures(profiles, other, i) for i in range(N + 1)]
        result = frontier(curve)
        check(curve == panel['curve'] and result == panel['frontier'], 'curve replay')
        for row in curve:
            check(row['block_WU'] >= row['disclosure_floor_WU'], 'weight lower bound')
            check(row['warm_frame_B'] >= row['signature_floor_B'], 'relay lower bound')
        check([r['ov'] for r in panel['serialized']] == boundary_counts(result), 'boundary coverage')
        for wire in panel['serialized']:
            row = curve[wire['ov']]
            check(wire['block_WU'] == 3 * wire['stripped_B'] + wire['full_B'] == row['block_WU'], 'block weight')
            check(wire['warm_frame_B'] == row['warm_frame_B'], 'frame bytes')
            for field in ('full_block_sha256', 'warm_frame_sha256'):
                check(len(bytes.fromhex(wire[field])) == 32, 'fixture fingerprint')


def live():
    import oqs
    panels, profiles, seen = {}, {}, set()
    for suite in (OV, *CONTROLS):
        panels[suite], profiles[suite] = make_panel(oqs, suite, seen)
    mixes = {}
    for other in CONTROLS:
        curve = [measures(profiles, other, i) for i in range(N + 1)]
        result = frontier(curve)
        wires = [serialize_boundary(panels, other, i) for i in boundary_counts(result)]
        mixes[other] = dict(curve=curve, frontier=result, serialized=wires)
    return dict(schema=1, payments=N, block_limit_WU=BLOCK, relay_limit_B=RELAY,
                machine=platform.machine(), liboqs=oqs.oqs_version(), independent_keys=len(seen),
                native_profiles=profiles, mixes=mixes,
                scope='Independent first spends with full public-key disclosure. Warm relay counts authorizations only. One-input one-output two-item serialization fixtures, synthetic funding and sighash, no Core acceptance test. Payload floors omit all framing.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        data = json.loads(PATH.read_bytes())
        validate(data)
    else:
        data = live()
        validate(data)
        PATH.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=PATH.parent, delete=False) as tmp:
            name = tmp.name
            try:
                json.dump(data, tmp, sort_keys=True, separators=(',', ':'))
                tmp.write('\n')
                tmp.flush()
                os.fsync(tmp.fileno())
            except BaseException:
                os.unlink(name)
                raise
        try:
            validate(json.loads(Path(name).read_bytes()))
            os.replace(name, PATH)
        finally:
            Path(name).unlink(missing_ok=True)
    print(json.dumps(dict(status='PASS', mode='arithmetic_replay' if args.replay else 'live_native',
                          dataset='benchmarks/' + PATH.name, sha256=sha(PATH.read_bytes()).hex(),
                          profiles=data['native_profiles'],
                          frontiers={k: v['frontier'] for k, v in data['mixes'].items()}), sort_keys=True))


if __name__ == '__main__':
    main()
