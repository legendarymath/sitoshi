"""Measure stateless SLH-DSA-SHA2-128s signer top-path reconstruction.

The wallet already trusts the enrolled 32-byte public key. The optional file
holds only public subtree roots. Each use authenticates the whole file against
that key. Stock liboqs signs independently and supplies the path oracle.
Run with python3 implementation/crypto/slh128s_enrollment_subtree_signer_restore.py.
"""
import hashlib
import json
import os
import platform
import random
import statistics
import sys
import time

import oqs


N = 16
HEIGHT = 9
CUTS = (2, 4, 6)
MAGIC = b'STC1'
TOP = bytes([6]) + bytes(8)  # compressed layer and tree address
ZERO = bytes(4)


def u32(value):
    return value.to_bytes(4, 'big')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class BadRecord(ValueError):
    pass


class TopTree:
    def __init__(self, pk, sk_seed):
        require(len(pk) == 32 and len(sk_seed) == N, 'bad enrollment fields')
        self.pk = pk
        self.secret = sk_seed
        self.prefix = hashlib.sha256(pk[:N] + bytes(64 - N))
        self.calls = 0

    def digest(self, address, data):
        self.calls += 1
        ctx = self.prefix.copy()
        ctx.update(address)
        ctx.update(data)
        return ctx.digest()[:N]

    def leaf(self, index):
        pair = u32(index)
        secret_address = TOP + b'\x05' + pair
        chain_address = TOP + b'\x00' + pair
        ends = bytearray()
        for chain in range(35):
            number = u32(chain)
            value = self.digest(secret_address + number + ZERO, self.secret)
            prefix = chain_address + number
            for step in range(15):
                value = self.digest(prefix + u32(step), value)
            ends.extend(value)
        return self.digest(TOP + b'\x01' + pair + ZERO + ZERO, ends)

    def fold(self, nodes, first, base_height, target=None):
        # first is the absolute node index in units of 2**base_height leaves.
        stack = []
        siblings = {}
        for position, value in enumerate(nodes, first):
            height = base_height
            while True:
                if target is not None and position == ((target >> height) ^ 1):
                    siblings[height] = value
                if not stack or stack[-1][0] != height:
                    stack.append((height, position, value))
                    break
                _, left_pos, left = stack.pop()
                require(position & 1 and left_pos == position - 1, 'misaligned subtree')
                height += 1
                position >>= 1
                address = TOP + b'\x02' + ZERO + u32(height) + u32(position)
                value = self.digest(address, left + value)
        require(len(stack) == 1, 'incomplete subtree')
        return stack[0][2], siblings

    def subtree(self, first_leaf, height, target=None):
        leaves = (self.leaf(i) for i in range(first_leaf, first_leaf + (1 << height)))
        return self.fold(leaves, first_leaf, 0, target)

    def cold_path(self, target):
        root, siblings = self.subtree(0, HEIGHT, target)
        require(root == self.pk[N:], 'regenerated tree disagrees with enrollment')
        return b''.join(siblings[h] for h in range(HEIGHT))

    def enroll(self, cut):
        roots = [self.subtree(first, cut)[0] for first in range(0, 1 << HEIGHT, 1 << cut)]
        require(self.fold(roots, 0, cut)[0] == self.pk[N:], 'cache enrollment root mismatch')
        return MAGIC + bytes([cut]) + b''.join(roots)

    def open_record(self, record, target):
        if len(record) < 5 or record[:4] != MAGIC or record[4] not in CUTS:
            raise BadRecord('unknown record')
        cut = record[4]
        if len(record) != 5 + N * (1 << (HEIGHT - cut)):
            raise BadRecord('record length')
        roots = [record[i:i + N] for i in range(5, len(record), N)]
        root, upper = self.fold(roots, 0, cut, target)
        if root != self.pk[N:]:
            raise BadRecord('record disagrees with enrolled root')
        return cut, roots[target >> cut], upper

    def cached_path(self, record, target):
        cut, expected, upper = self.open_record(record, target)
        first = (target >> cut) << cut
        root, lower = self.subtree(first, cut, target)
        require(root == expected, 'restored seed disagrees with authenticated subtree')
        lower.update(upper)
        return b''.join(lower[h] for h in range(HEIGHT))

    def restore_path(self, record, target):
        if record is not None:
            try:
                return self.cached_path(record, target), 'cache'
            except BadRecord:
                pass
        return self.cold_path(target), 'regenerated'


def top_index(pk, message, sig):
    # FIPS 205 pure signing with empty context. H_msg uses 30 MGF1 bytes,
    # so only its first SHA-256 counter block is needed. The first 21 bytes
    # select FORS positions. The next seven contain the 54 tree-index bits.
    randomness = sig[:N]
    inner = hashlib.sha256(randomness + pk + b'\x00\x00' + message).digest()
    block = hashlib.sha256(randomness + pk[:N] + inner + ZERO).digest()
    tree = int.from_bytes(block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def measured(tree, fn, *args):
    count = tree.calls
    start = time.thread_time_ns()
    result = fn(*args)
    return result, {'thread_ns': time.thread_time_ns() - start, 'hash_calls': tree.calls - count}


def rejected(tree, record):
    try:
        tree.open_record(record, 0)
    except BadRecord:
        return True
    return False


def main():
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    names = oqs.get_enabled_sig_mechanisms()
    accepted_names = {'slhdsapuresha2128s', 'slhdsasha2128s'}
    scheme = next((name for name in names if ''.join(c for c in name.lower() if c.isalnum()) in accepted_names), None)
    require(scheme is not None, 'FIPS 205 pure SHA2-128s mechanism required')
    shuffle = random.Random(2575)
    rows = []
    enrollment = []
    previous = None
    rejected_edits = 0
    stale_checks = 0
    fallback_checks = 0
    for key_id in range(2):
        with oqs.Signature(scheme) as wallet:
            pk = bytes(wallet.generate_keypair())
            sk = bytes(wallet.export_secret_key())
        require(len(sk) == 64 and sk[32:] == pk, 'unexpected FIPS 205 key encoding')
        tree = TopTree(pk, sk[:N])
        records = {}
        for cut in CUTS:
            record, cost = measured(tree, tree.enroll, cut)
            records[cut] = record
            enrollment.append(dict(key=key_id, cut=cut, record_bytes=len(record), **cost))
            # Edit every stored root separately, including the one containing target 0.
            for offset in range(5, len(record), N):
                edit = bytearray(record)
                edit[offset] ^= 1
                require(rejected(tree, bytes(edit)), 'edited subtree root accepted')
                rejected_edits += 1
            for edit in (b'', record[:-1], record + b'\x00', b'X' + record[1:], MAGIC + b'\xff' + record[5:]):
                require(rejected(tree, edit), 'bad framing accepted')
                rejected_edits += 1
            if previous is not None:
                require(rejected(tree, previous[cut]), 'different enrollment accepted')
                stale_checks += 1
        with oqs.Signature(scheme, secret_key=sk) as restored:
            for sample in range(4):
                msg = hashlib.sha256(b'Sitoshi SLH signer restore fixture' + u32(key_id) + u32(sample)).digest()
                sig = bytes(restored.sign(msg))
                require(len(sig) == 7856 and restored.verify(msg, sig, pk), 'invalid stock fixture')
                idx = top_index(pk, msg, sig)
                expected = sig[-HEIGHT * N:]
                modes = [0, *CUTS]
                shuffle.shuffle(modes)
                results = {}
                for cut in modes:
                    record = records.get(cut)
                    (path, source), cost = measured(tree, tree.restore_path, record, idx)
                    require(source == ('cache' if cut else 'regenerated'), 'unexpected restore path')
                    replay = sig[:-HEIGHT * N] + path
                    require(path == expected and restored.verify(msg, replay, pk), 'stock path replay mismatch')
                    results[cut] = cost
                require(all(results[c]['hash_calls'] < results[0]['hash_calls'] for c in CUTS), 'no hash-work saving')
                require(not restored.verify(msg + b'!', sig, pk), 'changed message accepted')
                if sample == 0:
                    damaged = records[4][:-1]
                    for bad in ([damaged, previous[4]] if previous is not None else [damaged]):
                        path, source = tree.restore_path(bad, idx)
                        require(source == 'regenerated' and path == expected, 'fallback path mismatch')
                        fallback_checks += 1
                rows.append(dict(key=key_id, sample=sample, top_leaf=idx, order=modes, modes=results))
        previous = records
    summary = {}
    for cut in (0, *CUTS):
        paired = [row['modes'][0]['thread_ns'] - row['modes'][cut]['thread_ns'] for row in rows]
        counts = {row['modes'][cut]['hash_calls'] for row in rows}
        require(len(counts) == 1, 'authentication work varies by top leaf')
        summary[cut] = {'hash_calls': counts.pop(), 'median_paired_ns_saved': statistics.median(paired),
                        'median_path_thread_ns': statistics.median(row['modes'][cut]['thread_ns'] for row in rows)}
    print(json.dumps({'status': 'passed', 'scheme': scheme, 'liboqs': oqs.oqs_version(), 'cpu': cpu,
                      'machine': platform.machine(), 'python': sys.version.split()[0], 'messages': len(rows),
                      'rejected_record_edits': rejected_edits, 'cross_key_rejections': stale_checks,
                      'damaged_or_stale_record_fallbacks': fallback_checks, 'enrollment': enrollment,
                      'paired_path_measurements': rows, 'summary_by_cut': summary,
                      'scope': 'Python signer top-path reconstruction including cache authentication. Hash calls count address-bound FIPS functions. Timing excludes liboqs signing, flash I/O and key generation.'}))


if __name__ == '__main__':
    main()
