"""Measure explicit owner rosters on synthetic Bitcoin witness transactions.

Both profiles reveal a salted committed key once and reference it thereafter.
The individual profile signs each index. The roster profile signs the exact
ordered indices belonging to that key. Both commit to the full stripped spend
and all spent amounts and scripts. This research framing has no activation or
relay rule and does not implement the SIT-BIP-0102 tree-opening format.
"""
import argparse
import concurrent.futures
import hashlib
import hmac
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from pathlib import Path

import oqs


N = 64
IND = 'individual'
GROUP = 'roster'
LAYOUTS = {
    'shared': [0] * N,
    'balanced_16': [i % 16 for i in range(N)],
    'skewed_16': [0] * 49 + list(range(1, 16)),
    'independent': list(range(N)),
}


class Invalid(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise Invalid(reason)


def u32(x):
    return struct.pack('<I', x)


def u64(x):
    return struct.pack('<Q', x)


def compact(x):
    if x < 253:
        return bytes([x])
    if x <= 65535:
        return b'\xfd' + struct.pack('<H', x)
    raise ValueError('fixture exceeds supported vector length')


def vector(data):
    return compact(len(data)) + data


def tag(name, data):
    prefix = hashlib.sha256(('Sitoshi/OwnerRosterBench/v1/' + name).encode()).digest()
    return hashlib.sha256(prefix + prefix + data).digest()


def program(alg, salt, pk):
    return b'\x52\x20' + tag('funding', vector(alg.encode()) + salt + vector(pk))


def transaction(payment):
    inputs = [tag('outpoint', u32(i)) + u32(i) + b'\x00' + u32(0xfffffffd) for i in range(N)]
    return u32(2) + compact(N) + b''.join(inputs) + b'\x01' + payment + u32(0)


def context(alg, stripped, coins):
    prevouts = b''.join(u64(amount) + vector(script) for amount, script in coins)
    return tag('transaction', vector(alg.encode()) + vector(stripped) + compact(len(coins)) + prevouts)


def message(mode, ctx, pk, indices):
    return tag(mode, ctx + vector(pk) + compact(len(indices)) + b''.join(u32(i) for i in indices))


def encode(rows):
    return b''.join(compact(len(row)) + b''.join(vector(item) for item in row) for row in rows)


def decode(wire):
    pos = 0

    def take(count):
        nonlocal pos
        require(count <= len(wire) - pos, 'truncated witness')
        data = wire[pos:pos + count]
        pos += count
        return data

    def size():
        n = take(1)[0]
        if n == 253:
            n = int.from_bytes(take(2), 'little')
            require(n >= 253, 'nonminimal size')
        elif n > 253:
            raise Invalid('unsupported fixture size')
        return n

    rows = []
    for _ in range(N):
        count = size()
        require(count in (2, 3), 'item count')
        rows.append([take(size()) for _ in range(count)])
    require(pos == len(wire), 'trailing witness')
    return rows


def verify(alg, mode, stripped, coins, wire, verifier):
    require(mode in (IND, GROUP) and len(coins) == N, 'profile')
    pklen = verifier.details['length_public_key']
    siglen = verifier.details['length_signature']
    rows = decode(wire)
    owners = {}
    known = set()
    checks = []
    ctx = context(alg, stripped, coins)
    for i, row in enumerate(rows):
        salt, key = row[:2]
        require(len(salt) == 32, 'salt length')
        if len(key) == pklen:
            require(key not in known, 'duplicate key disclosure')
            known.add(key)
            first = i
            owners[i] = (key, [])
        else:
            require(len(key) == 4, 'key reference length')
            first = int.from_bytes(key, 'little')
            require(first in owners, 'unknown leader')
        pk, members = owners[first]
        require(hmac.compare_digest(program(alg, salt, pk), coins[i][1]), 'funding commitment')
        members.append(i)
        signed = mode == IND or first == i
        require(len(row) == (3 if signed else 2), 'signature placement')
        if signed:
            require(len(row[2]) == siglen, 'signature length')
            checks.append((first, i, row[2]))
    for first, i, sig in checks:
        pk, members = owners[first]
        digest = message(mode, ctx, pk, members if mode == GROUP else [i])
        require(verifier.verify(digest, sig, pk), 'signature')
    return len(checks)


def select_algorithms():
    names = oqs.get_enabled_sig_mechanisms()
    def normalized(name):
        return ''.join(c for c in name.lower() if c.isalnum())
    slh = [n for n in names if normalized(n) in {'slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure'}]
    require(bool(slh) and 'ML-DSA-44' in names, 'required pure SLH-DSA and ML-DSA mechanisms unavailable')
    return [sorted(slh)[0], 'ML-DSA-44']


def keypair(alg):
    with oqs.Signature(alg) as signer:
        pk = signer.generate_keypair()
        return pk, signer.export_secret_key()


def sign(alg, sk, digest):
    with oqs.Signature(alg, secret_key=sk) as signer:
        return signer.sign(digest)


def expect_rejection(reason, call):
    try:
        call()
    except Invalid as err:
        if str(err) == reason:
            return
        raise AssertionError((reason, str(err))) from err
    raise AssertionError('accepted control: ' + reason)


def experiment(alg, layout, labels, keys, pool, verifier, cpu):
    members = {}
    for i, owner in enumerate(labels):
        members.setdefault(owner, []).append(i)
    salts = [tag('fixture salt', u32(i)) for i in range(N)]
    coins = [(100000 + i, program(alg, salts[i], keys[owner][0])) for i, owner in enumerate(labels)]
    output_amount = sum(amount for amount, _ in coins) - 10000
    change = program(alg, tag('fixture change salt', b''), keys[labels[0]][0])
    stripped = transaction(u64(output_amount) + vector(change))
    ctx = context(alg, stripped, coins)
    frames, all_rows = {}, {}
    for mode in (IND, GROUP):
        jobs = {}
        rows = []
        for i, owner in enumerate(labels):
            pk, sk = keys[owner]
            indices = members[owner]
            first = indices[0]
            rows.append([salts[i], pk if i == first else u32(first)])
            if mode == IND or i == first:
                digest = message(mode, ctx, pk, indices if mode == GROUP else [i])
                jobs[i] = pool.submit(sign, alg, sk, digest)
        for i, future in jobs.items():
            rows[i].append(future.result())
        all_rows[mode] = rows
        frames[mode] = encode(rows)

    def check(mode, wire, body=stripped, spent=coins):
        return verify(alg, mode, body, spent, wire, verifier)

    counts = {mode: check(mode, frame) for mode, frame in frames.items()}
    require(counts == {IND: N, GROUP: len(members)}, 'verification call count')
    siglen = verifier.details['length_signature']
    saving = len(frames[IND]) - len(frames[GROUP])
    require(saving == (N - len(members)) * (len(compact(siglen)) + siglen), 'serialized difference')
    group_frame = frames[GROUP]
    controls = []

    def control(name, reason, action):
        expect_rejection(reason, action)
        controls.append(name)

    control('trailing byte', 'trailing witness', lambda: check(GROUP, group_frame + b'\x00'))
    control('truncation', 'truncated witness', lambda: check(GROUP, group_frame[:-1]))
    modified = [(coins[0][0] + 1, coins[0][1])] + coins[1:]
    changed_payment = transaction(u64(output_amount - 1) + vector(change))
    for mode in (IND, GROUP):
        control(mode + ' amount', 'signature', lambda: check(mode, frames[mode], spent=modified))
        control(mode + ' payment', 'signature', lambda: check(mode, frames[mode], body=changed_payment))
    rows = [row.copy() for row in all_rows[GROUP]]
    rows[0][0] = bytes([rows[0][0][0] ^ 1]) + rows[0][0][1:]
    control('wrong opening', 'funding commitment', lambda: check(GROUP, encode(rows)))
    owner = labels[0]
    pk, sk = keys[owner]
    rows = [row.copy() for row in all_rows[GROUP]]
    wrong_indices = members[owner][1:] if len(members[owner]) > 1 else [1]
    rows[0][2] = sign(alg, sk, message(GROUP, ctx, pk, wrong_indices))
    control('genuine signature on wrong roster', 'signature', lambda: check(GROUP, encode(rows)))
    rows[0][2] = all_rows[IND][0][2]
    control('individual signature in roster', 'signature', lambda: check(GROUP, encode(rows)))
    if 1 < len(members) < N:
        follower = next(i for i, label in enumerate(labels) if i > 0 and label != labels[0] and members[label][0] != i) if layout == 'balanced_16' else 1
        rows = [row.copy() for row in all_rows[GROUP]]
        if layout == 'balanced_16':
            rows[follower][1] = u32(0)
        else:
            # The first singleton follows the shared owner's 49 inputs.
            follower = members[1][0]
            rows[follower][1] = u32(0)
        control('redirected owner', 'funding commitment', lambda: check(GROUP, encode(rows)))

    samples = {IND: [], GROUP: []}
    affinity = os.sched_getaffinity(0)
    try:
        os.sched_setaffinity(0, {cpu})
        for rep in range(6):
            order = (IND, GROUP) if rep % 2 == 0 else (GROUP, IND)
            for mode in order:
                start = time.thread_time_ns()
                actual = check(mode, frames[mode])
                elapsed = time.thread_time_ns() - start
                require(actual == counts[mode], 'timed call count')
                samples[mode].append(elapsed)
    finally:
        os.sched_setaffinity(0, affinity)
    profiles = {}
    for mode, frame in frames.items():
        raw = stripped[:4] + b'\x00\x01' + stripped[4:-4] + frame + stripped[-4:]
        profiles[mode] = {'serialized_bytes': len(raw), 'stripped_bytes': len(stripped),
                          'weight_wu': 3 * len(stripped) + len(raw), 'sig_checks': counts[mode],
                          'wire_sha256': hashlib.sha256(raw).hexdigest(), 'thread_ns': samples[mode],
                          'median_thread_ns': statistics.median(samples[mode])}
    require(profiles[IND]['weight_wu'] - profiles[GROUP]['weight_wu'] == saving, 'weight delta')
    paired = [a - b for a, b in zip(samples[IND], samples[GROUP])]
    return {'algorithm': alg, 'layout': layout, 'inputs': N, 'owner_input_counts': [len(v) for v in members.values()],
            'context_hex': ctx.hex(), 'profiles': profiles, 'saved_wire_bytes': saving,
            'median_paired_thread_ns_saved': statistics.median(paired), 'rejected_controls': controls}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    available = os.sched_getaffinity(0)
    cpu = min(available)
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, len(available))) as pool:
        for alg in select_algorithms():
            jobs = [pool.submit(keypair, alg) for _ in range(N)]
            keys = [job.result() for job in jobs]
            require(len({pk for pk, _ in keys}) == N, 'distinct fixture keys')
            with oqs.Signature(alg) as verifier:
                expected = (1312, 2420) if alg == 'ML-DSA-44' else (32, 7856)
                require((verifier.details['length_public_key'], verifier.details['length_signature']) == expected, 'mechanism widths')
                for layout, labels in LAYOUTS.items():
                    results.append(experiment(alg, layout, labels, keys, pool, verifier, cpu))
    dataset = {'schema': 1, 'status': 'PASS', 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'machine': platform.machine(), 'python': platform.python_version(), 'liboqs': oqs.oqs_version(),
               'pinned_verify_cpu': cpu, 'order': 'individual first on even zero-based pairs; roster first on odd pairs',
               'scope': 'Synthetic opt-in direct salted commitments. Timed work includes witness decoding, all funding openings, transaction and roster hashes and liboqs verification. Fresh keys and signatures per run. Core relay, a production sighash, tree openings and independent-key aggregation are outside this experiment.',
               'results': results}
    encoded = json.dumps(dataset, indent=2, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as out:
        temp = Path(out.name)
        try:
            out.write(encoded)
        except BaseException:
            out.close()
            temp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temp.read_text(encoding='utf-8')) == dataset, 'dataset round trip')
        os.replace(temp, args.output)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(args.output), 'source_sha256': dataset['source_sha256'],
                      'results': [[r['algorithm'], r['layout'], r['saved_wire_bytes'], r['median_paired_thread_ns_saved']] for r in results],
                      'columns': ['algorithm', 'layout', 'saved_wire_bytes', 'median_paired_thread_ns_saved']}))


if __name__ == '__main__':
    main()
