"""SIT-BIP-0002 wallet appendix candidate: bounded SLH-DSA-SHA2-128s top-path reconstruction.

The optional wallet-local record is exactly 0x01 followed by ten raw 16-byte
roots. Height zero denotes a WOTS+ public-key leaf. In wire order the node
coordinates (height, index) are (5,0)..(5,3), then (6,2)..(6,7). Indices
increase left to right. The record is scoped by the enclosing wallet descriptor
to the enrolled SLH-DSA-SHA2-128s public key. Before use, combine its roots at
their prescribed addresses and compare the resulting top root with that key.
An absent, malformed or mismatched record selects ordinary reconstruction.

For target i, obtain sibling (h, (i >> h) XOR 1) at each height h=0..8.
Use authenticated nodes when present. Derive every other requested subtree
from the signing seed. The target WOTS+ leaf itself is never needed to produce
its authentication path. An implementation may collect the ten roots during
enrollment or derive them later. This check builds a separate enrollment tree.
The record contains public data. It adds no transaction or consensus field.

The optimality claim is limited to partitions of the top tree into at most ten
complete subtrees, storing one root per subtree and no other hints. The unit
of work is a WOTS+ leaf regenerated for a single authentication path. The mean
assumes uniform target positions. Hashing, storage I/O and complete signing
have different costs. Timings below include record authentication and path
construction, with stock signing and subsequent verification outside the timer.
"""
import hashlib
import hmac
import json
import os
import statistics
import struct
import time
from functools import lru_cache

import oqs

HEIGHT = 9
LEAVES = 1 << HEIGHT
TOP = (HEIGHT, 0)
COVER = tuple((5, i) for i in range(4)) + tuple((6, i) for i in range(2, 8))
LABEL = 'SLH_DSA_PURE_SHA2_128S'


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def address(kind, keypair, chain, step):
    # Compressed SHA2 address: layer 6, tree 0, type, three big-endian words.
    return bytes([6]) + bytes(8) + bytes([kind]) + struct.pack('>III', keypair, chain, step)


class TopTree:
    def __init__(self, public_seed, secret_seed):
        self.prefix = hashlib.sha256(public_seed + bytes(48))
        self.secret_seed = secret_seed
        self.built = 0

    def digest(self, addr, data):
        state = self.prefix.copy()
        state.update(addr)
        state.update(data)
        return state.digest()[:16]

    def leaf(self, index):
        self.built += 1
        ends = bytearray()
        for chain in range(35):
            value = self.digest(address(5, index, chain, 0), self.secret_seed)
            for step in range(15):
                value = self.digest(address(0, index, chain, step), value)
            ends.extend(value)
        return self.digest(address(1, index, 0, 0), ends)

    def parent(self, height, index, left, right):
        return self.digest(address(2, 0, height, index), left + right)

    def node(self, height, index, known, save=False):
        pos = (height, index)
        if pos in known:
            return known[pos]
        if height == 0:
            value = self.leaf(index)
        else:
            left = self.node(height - 1, 2 * index, known, save)
            right = self.node(height - 1, 2 * index + 1, known, save)
            value = self.parent(height, index, left, right)
        if save:
            known[pos] = value
        return value

    def authenticate(self, record, expected_root, mode):
        if mode == 'cold' or not record:
            return {}
        if mode == 'enrollment':
            if len(record) != 161 or record[0] != 1:
                return {}
            known = {pos: record[1 + 16*j:17 + 16*j] for j, pos in enumerate(COVER)}
        elif mode == 'prior':
            # Local comparison adapter: tag, 2-byte index, leaf, nine siblings.
            if len(record) != 163 or record[0] != 1:
                return {}
            index = int.from_bytes(record[1:3], 'big')
            if index >= LEAVES:
                return {}
            known = {(0, index): record[3:19]}
            for h, pos in enumerate(siblings(index)):
                known[pos] = record[19 + 16*h:35 + 16*h]
        else:
            raise ValueError(mode)
        before = self.built
        root = self.node(*TOP, known, save=True)
        require(self.built == before, 'cache authentication required secret leaf work')
        return known if hmac.compare_digest(root, expected_root) else {}

    def path(self, index, known):
        return b''.join(self.node(h, j, known) for h, j in siblings(index))


def siblings(i):
    return [(h, (i >> h) ^ 1) for h in range(HEIGHT)]


def exact_bounds():
    # Each nontrivial partition splits into a positive left and right quota.
    # Minimize worst cost and total cost independently over every such split.
    @lru_cache(None)
    def best(height, quota):
        size = 1 << height
        if quota == 1:
            return size - 1, size * (size - 1)
        half = size // 2
        choices = [(best(height-1, left), best(height-1, quota-left))
                   for left in range(max(1, quota-half), min(half, quota-1)+1)]
        return (min(max(a[0], b[0]) for a, b in choices),
                min(a[1] + b[1] for a, b in choices))

    cover_cost = []
    for i in range(LEAVES):
        sizes = [1 << h for h, j in COVER if i >> h == j]
        require(len(sizes) == 1, 'cover overlaps or misses a leaf')
        cover_cost.append(sizes[0] - 1)
    candidates = [best(HEIGHT, k) for k in range(1, len(COVER)+1)]
    optimum = (min(v[0] for v in candidates), min(v[1] for v in candidates))
    require(optimum == (max(cover_cost), sum(cover_cost)) == (63, 55 * LEAVES), 'partition bound')
    return cover_cost


def check_all_positions(known, reference, costs):
    # An independent traversal counts each missing leaf. Reference hashes speed
    # up this exhaustive topology check. Timed payments derive real leaves.
    def missing(h, j):
        if (h, j) in known:
            require(known[h, j] == reference[h, j], 'wrong authenticated node')
            return 0
        if h == 0:
            return 1
        return missing(h-1, j*2) + missing(h-1, j*2+1)
    for i, expected in enumerate(costs):
        require(sum(missing(h, j) for h, j in siblings(i)) == expected, 'position cost')


def timed_path(tree, target, record, root, mode):
    before = tree.built
    start = time.thread_time_ns()
    known = tree.authenticate(record, root, mode)
    path = tree.path(target, known)
    return path, {'thread_ns': time.thread_time_ns()-start, 'wots_leaves': tree.built-before,
                  'cache_used': bool(known)}


def run():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    costs = exact_bounds()
    normalize = lambda name: ''.join(ch for ch in name.upper() if ch.isalnum())
    names = [n for n in oqs.get_enabled_sig_mechanisms() if normalize(n) == normalize(LABEL)]
    require(len(names) == 1, 'expected the pure SHA2-128s stock mechanism')
    rows = []
    invalid_cases = 0
    enrollment_ns = []
    previous = None
    for wallet in range(2):
        with oqs.Signature(names[0]) as signer:
            pk = bytes(signer.generate_keypair())
            sk = bytes(signer.export_secret_key())
            require(len(pk) == 32 and len(sk) == 64 and sk[32:] == pk, 'stock key layout')
            tree = TopTree(pk[:16], sk[:16])
            ref = {}
            start = time.thread_time_ns()
            root = tree.node(*TOP, ref, save=True)
            enrollment = b'\x01' + b''.join(ref[pos] for pos in COVER)
            enrollment_ns.append(time.thread_time_ns()-start)
            require(root == pk[16:] and len(enrollment) == 161, 'stock enrolled root or record size')
            by_path = {b''.join(ref[pos] for pos in siblings(i)): i for i in range(LEAVES)}
            require(len(by_path) == LEAVES, 'ambiguous stock-path lookup')
            check_all_positions(tree.authenticate(enrollment, root, 'enrollment'), ref, costs)

            old_msg = b'Sitoshi bounded path enrollment control' + bytes([wallet])
            old_sig = bytes(signer.sign(old_msg))
            require(len(old_sig) == 7856 and signer.verify(old_msg, old_sig, pk), 'prior stock signature')
            old_path = old_sig[-144:]
            old_index = by_path[old_path]
            prior = b'\x01' + old_index.to_bytes(2, 'big') + ref[0, old_index] + old_path
            records = {'cold': b'', 'prior': prior, 'enrollment': enrollment}
            modes = list(records)
            for sample in range(4):
                msg = hashlib.sha256(b'Sitoshi bounded path payment' + bytes([wallet, sample])).digest()
                sig = bytes(signer.sign(msg))
                require(len(sig) == 7856 and signer.verify(msg, sig, pk), 'fresh stock signature')
                index = by_path[sig[-144:]]
                row = {'wallet': wallet, 'sample': sample, 'target': index, 'prior_target': old_index}
                offset = (4*wallet + sample) % 3
                for mode in modes[offset:] + modes[:offset]:
                    path, row[mode] = timed_path(tree, index, records[mode], root, mode)
                    require(row[mode]['cache_used'] == (mode != 'cold'), 'unexpected fallback')
                    rebuilt = sig[:-144] + path
                    require(rebuilt == sig and signer.verify(msg, rebuilt, pk), 'stock path replay')
                require(row['enrollment']['wots_leaves'] == costs[index], 'measured leaf count')
                require(row['cold']['wots_leaves'] == LEAVES - 1, 'cold leaf count')
                require(not signer.verify(msg + b'!', rebuilt, pk), 'changed payment accepted')
                rows.append(row)

            edits = [b'', enrollment[:-1], enrollment + b'\x00', b'\x02' + enrollment[1:]]
            for j in range(len(COVER)):
                changed = bytearray(enrollment)
                changed[1+16*j] ^= 1
                edits.append(bytes(changed))
            if previous is not None:
                edits.append(previous)
            for changed in edits:
                require(tree.authenticate(changed, root, 'enrollment') == {}, 'invalid record admitted')
            fallback, detail = timed_path(tree, index, edits[-1], root, 'enrollment')
            require(not detail['cache_used'] and detail['wots_leaves'] == 511, 'cold fallback cost')
            require(signer.verify(msg, sig[:-144] + fallback, pk), 'fallback payment')
            invalid_cases += len(edits)
            previous = enrollment
    print(json.dumps({'status': 'passed', 'algorithm': names[0], 'cpu': core,
                      'enrollment_record_B': 161, 'prior_comparison_record_B': 163,
                      'positions_checked_per_key': LEAVES, 'max_leaves': max(costs),
                      'uniform_mean_leaves': statistics.mean(costs), 'invalid_records_checked': invalid_cases,
                      'separate_enrollment_tree_thread_ns': enrollment_ns, 'rows': rows,
                      'median_paired_ns_saved_vs_cold': statistics.median(r['cold']['thread_ns']-r['enrollment']['thread_ns'] for r in rows),
                      'median_paired_ns_saved_vs_prior': statistics.median(r['prior']['thread_ns']-r['enrollment']['thread_ns'] for r in rows),
                      'scope': 'Python top path on a pinned host CPU. Stock signatures on synthetic payment digests. Prior comparison uses the same target-leaf omission. No full-signer or physical verifier timing.'}))


if __name__ == '__main__':
    run()
