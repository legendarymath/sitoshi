"""Measure T2635's homogeneous group on complete experimental payment frames.

Research fixture only. No witness version or leaf is proposed for activation.
The spent output has the shape OP_2 PUSH32 root. The synthetic single-leaf
control is fe. The leaf body is local_id || shared_id || policy_hash. The
policy hash commits to both algorithm IDs and both length-framed public keys.
ID 0 denotes an absent shared signer and its key is the empty string.

Every input carries [local_pk, local_sig, leaf, control]. With a shared signer,
input zero inserts [shared_pk, shared_sig] immediately before leaf. Every input
must open its own authenticated funding output using that same shared key.
Only one homogeneous group is in scope. Group membership is the entire input
vector. A local signer signs its input index and the payment digest. The group
signer signs the payment digest in a separate domain. There are no hash flags.

The payment digest commits to the complete stripped transaction and the ordered
spent amounts and scriptPubKeys. Thus it also commits to every enrolled policy.
This is an experimental digest, not a Bitcoin signing interface. Outpoints and
funding records are synthetic. BIP141 weight is computed from serialized bytes.
The experiment assigns no consensus verifier price.
"""
import hashlib
import io
import itertools
import json
import os
import platform
import statistics
import struct
import time
from contextlib import ExitStack

import oqs

NAMES = {1: 'Falcon-padded-512', 2: 'MAYO-1', 3: 'SQIsign-p324-3', 4: 'ML-DSA-44'}
PROFILES = ((1, 0), (2, 3), (1, 3), (1, 4))
COUNTS = (1, 8, 32, 64)
CONTROL = b'\xfe'


def u32(value):
    return struct.pack('<I', value)


def u64(value):
    return struct.pack('<Q', value)


def size(value):
    if 0 <= value < 253:
        return bytes([value])
    if 253 <= value <= 65535:
        return b'\xfd' + struct.pack('<H', value)
    raise ValueError('outside fixture CompactSize range')


def item(data):
    return size(len(data)) + data


def tag(name, data):
    prefix = hashlib.sha256(name.encode('ascii')).digest()
    return hashlib.sha256(prefix + prefix + data).digest()


def leaf_for(profile, local_pk, shared_pk):
    ids = bytes(profile)
    return ids + tag('Sitoshi/lab/joint/policy', ids + item(local_pk) + item(shared_pk))


def output_program(leaf):
    return b'\x52\x20' + tag('TapLeaf', CONTROL + item(leaf))


def payment_digest(stripped, coins):
    spent = b''.join(u64(value) + item(script) for value, script in coins)
    return tag('Sitoshi/lab/joint/payment', stripped + spent)


def local_message(digest, index):
    return tag('Sitoshi/lab/joint/local', digest + u32(index))


def shared_message(digest):
    return tag('Sitoshi/lab/joint/shared', digest)


def wire(version, body, witnesses, locktime):
    witness = b''.join(size(len(stack)) + b''.join(map(item, stack)) for stack in witnesses)
    return version + b'\x00\x01' + body + witness + locktime


class Reader(io.BytesIO):
    def take(self, count):
        data = self.read(count)
        if len(data) != count:
            raise ValueError('truncated payment')
        return data

    def compact(self):
        first = self.take(1)[0]
        if first < 253:
            return first
        if first != 253:
            raise ValueError('length outside fixture range')
        value = int.from_bytes(self.take(2), 'little')
        if value < 253:
            raise ValueError('nonminimal CompactSize')
        return value

    def field(self):
        return self.take(self.compact())


def verify(raw, utxos, engines):
    r = Reader(raw)
    version = r.take(4)
    if version != u32(2) or r.take(2) != b'\x00\x01':
        raise ValueError('header')
    start = r.tell()
    n = r.compact()
    if not 1 <= n <= max(COUNTS):
        raise ValueError('input count')
    points = []
    for _ in range(n):
        point = r.take(36)
        if point not in utxos or r.field() != b'':
            raise ValueError('input')
        r.take(4)
        points.append(point)
    if len(set(points)) != n or r.compact() != 1:
        raise ValueError('payment shape')
    paid = int.from_bytes(r.take(8), 'little')
    destination = r.field()
    if len(destination) != 34 or destination[:2] != b'\x52\x20':
        raise ValueError('destination')
    coins = [utxos[p] for p in points]
    if paid > sum(value for value, _ in coins):
        raise ValueError('overspend')
    body = raw[start:r.tell()]
    stacks = []
    for _ in range(n):
        count = r.compact()
        if count not in (4, 6):
            raise ValueError('witness arity')
        stacks.append([r.field() for _ in range(count)])
    locktime = r.take(4)
    if r.read(1):
        raise ValueError('trailing bytes')
    stripped = version + body + locktime
    digest = payment_digest(stripped, coins)
    first_leaf = stacks[0][-2]
    if len(first_leaf) != 34 or tuple(first_leaf[:2]) not in PROFILES:
        raise ValueError('profile')
    local, shared = first_leaf[:2]
    if len(stacks[0]) != (6 if shared else 4):
        raise ValueError('shared disclosure')
    shared_pk = stacks[0][2] if shared else b''
    if shared and len(shared_pk) != engines[shared].details['length_public_key']:
        raise ValueError('shared key length')
    for i, stack in enumerate(stacks):
        if i and len(stack) != 4:
            raise ValueError('extra disclosure')
        pk, signature = stack[:2]
        leaf, control = stack[-2:]
        if len(pk) != engines[local].details['length_public_key']:
            raise ValueError('local key length')
        if control != CONTROL or leaf != leaf_for((local, shared), pk, shared_pk):
            raise ValueError('policy opening')
        if output_program(leaf) != coins[i][1]:
            raise ValueError('funding commitment')
        if len(signature) != engines[local].details['length_signature']:
            raise ValueError('local signature length')
        if not engines[local].verify(local_message(digest, i), signature, pk):
            raise ValueError('local signature')
    if shared:
        signature = stacks[0][3]
        if len(signature) != engines[shared].details['length_signature']:
            raise ValueError('shared signature length')
        if not engines[shared].verify(shared_message(digest), signature, shared_pk):
            raise ValueError('shared signature')
    return len(stripped), len(raw) - len(stripped)


def fixture(profile, local_keys, shared_keys, n, engines):
    local, shared = profile
    keys = local_keys[local][:n]
    shared_key, shared_pk = shared_keys[shared] if shared else (None, b'')
    leaves = [leaf_for(profile, pk, shared_pk) for _, pk in keys]
    scripts = [output_program(leaf) for leaf in leaves]
    points = [tag('Sitoshi/lab/joint/funding', u32(i) + script) + u32(0) for i, script in enumerate(scripts)]
    coins = [(100000, script) for script in scripts]
    utxos = dict(zip(points, coins))
    inputs = size(n) + b''.join(p + b'\x00' + u32(0xfffffffd) for p in points)
    dest = b'\x52\x20' + tag('Sitoshi/lab/joint/recipient', b'one')
    outputs = b'\x01' + u64(100000 * n - 1000) + item(dest)
    body = inputs + outputs
    version, locktime = u32(2), u32(0)
    stripped = version + body + locktime
    digest = payment_digest(stripped, coins)
    stacks = []
    for i, (key, pk) in enumerate(keys):
        stack = [pk, key.sign(local_message(digest, i))]
        if shared and i == 0:
            stack.extend([shared_pk, shared_key.sign(shared_message(digest))])
        stacks.append(stack + [leaves[i], CONTROL])

    def encode():
        return wire(version, body, stacks, locktime)

    raw = encode()
    base, witness = verify(raw, utxos, engines)
    if base != len(stripped) or base + witness != len(raw):
        raise AssertionError('wire accounting')

    def reject(candidate, reason):
        try:
            verify(candidate, utxos, engines)
        except ValueError as exc:
            if str(exc) != reason:
                raise AssertionError((reason, str(exc))) from exc
        else:
            raise AssertionError('accepted control: ' + reason)

    # Each replacement is a real signature from the correct key on another digest.
    other = tag('Sitoshi/lab/joint/other', digest)
    saved = stacks[-1][1]
    stacks[-1][1] = keys[-1][0].sign(local_message(other, n - 1))
    reject(encode(), 'local signature')
    stacks[-1][1] = saved
    if shared:
        saved = stacks[0][3]
        stacks[0][3] = shared_key.sign(shared_message(other))
        reject(encode(), 'shared signature')
        stacks[0][3] = saved
    changed_body = body[:-1] + bytes([body[-1] ^ 1])
    reject(wire(version, changed_body, stacks, locktime), 'local signature')
    # Have every local signer approve the changed destination. The old shared
    # signature must still independently prevent the changed payment.
    if shared:
        changed_digest = payment_digest(version + changed_body + locktime, coins)
        changed_stacks = [stack.copy() for stack in stacks]
        for i, (key, _) in enumerate(keys):
            changed_stacks[i][1] = key.sign(local_message(changed_digest, i))
        reject(wire(version, changed_body, changed_stacks, locktime), 'shared signature')
    return raw, utxos, {'base_B': base, 'witness_B_including_marker_flag': witness,
                        'total_B': len(raw), 'serialized_WU': 4 * base + witness}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = []
    with ExitStack() as resources:
        def engine(alg):
            return resources.enter_context(oqs.Signature(NAMES[alg]))

        def keypair(alg):
            signer = engine(alg)
            return signer, signer.generate_keypair()

        engines = {alg: engine(alg) for alg in NAMES}
        local_keys = {alg: [keypair(alg) for _ in range(max(COUNTS))] for alg in (1, 2)}
        shared_keys = {alg: keypair(alg) for alg in (3, 4)}
        for n in COUNTS:
            cases = [fixture(p, local_keys, shared_keys, n, engines) for p in PROFILES]
            times = [[] for _ in cases]
            # Each profile occupies each timing position equally often.
            for order in itertools.permutations(range(len(cases))):
                for k in order:
                    raw, coins, _ = cases[k]
                    start = time.thread_time_ns()
                    verify(raw, coins, engines)
                    times[k].append((time.thread_time_ns() - start) / 1e6)
            for k, (local, shared) in enumerate(PROFILES):
                stats = cases[k][2]
                base_stats = cases[0][2]
                row = dict(stats, inputs=n, local=NAMES[local], shared=NAMES.get(shared),
                           median_verify_ms=statistics.median(times[k]),
                           delta_WU_vs_solo_falcon=stats['serialized_WU'] - base_stats['serialized_WU'],
                           median_paired_delta_ms_vs_solo_falcon=statistics.median(
                               a - b for a, b in zip(times[k], times[0])),
                           median_paired_ratio_vs_solo_falcon=statistics.median(
                               a / b for a, b in zip(times[k], times[0])))
                if (local, shared) == (1, 3):
                    row['delta_WU_vs_mayo_same_shared_signer'] = stats['serialized_WU'] - cases[1][2]['serialized_WU']
                    row['paired_ratio_vs_mayo_same_shared_signer'] = statistics.median(
                        a / b for a, b in zip(times[k], times[1]))
                rows.append(row)
    print(json.dumps({'schema': 'sitoshi-joint-payment-weight/1', 'status': 'passed',
                      'arch': platform.machine(), 'pinned_cpu': cpu, 'liboqs': oqs.oqs_version(),
                      'rounds_per_cell': 24, 'rows': rows,
                      'scope': 'One synthetic funded payment per cell. Warm, single-thread Python parsing, policy hashing and stock liboqs verification. Paired differences compare variants of the same payment intent. No deployment or consensus pricing verdict.'}))


if __name__ == '__main__':
    main()
