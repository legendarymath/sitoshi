"""Optional signer cache for the SHA2-128s SLH payment path in SIT-BIP-0002.

Wire v1: 0x01 || uint16_le(top_leaf_index) || leaf[16] || sibling[9][16].
Siblings run from leaf level to root level. The index must be below 512.
The wallet gets PK.seed and PK.root from its existing enrollment. Recompute
all nine address-bound parents and compare the last parent to PK.root before
using any supplied node. On failure discard the entire cache and regenerate
from the signing key. The record is public, optional and safe to copy across
backups. Sharing it can link wallet activity. It is never a Bitcoin witness.

The signer can make this record from an existing valid payment signature and
one public WOTS leaf computed with its signing key. Each authenticated sibling
and each computed ancestor can terminate a later subtree calculation at its
exact (height, index). The payment digest still selects the fresh target leaf.
This file benchmarks just that top path. Native signatures supply independent
expected paths and exercise full-signature verification outside the timer.
"""
import hashlib
import hmac
import json
import os
import statistics
import struct
import time

import oqs


N = 16
HEIGHT = 9
LEAVES = 1 << HEIGHT
PATH_BYTES = N * HEIGHT
RECORD_BYTES = 1 + 2 + N + PATH_BYTES


def require(condition, message):
    if not condition:
        raise ValueError(message)


def select_algorithm():
    names = oqs.get_enabled_sig_mechanisms()
    normalized = {''.join(c for c in name.lower() if c.isalnum()): name for name in names}
    for name in ('slhdsapuresha2128s', 'slhdsasha2128s'):
        if name in normalized:
            return normalized[name], True
    legacy = 'sphincssha2128ssimple'
    if legacy in normalized:
        return normalized[legacy], False
    raise RuntimeError('No native pure SHA2-128s or SPHINCS+ SHA2-128s-simple control')


def top_index(public, message, signature, pure):
    require(len(public) == 32 and len(signature) == 7856, 'unexpected native dimensions')
    external_message = b'\x00\x00' + message if pure else message
    randomizer = signature[:N]
    inner = hashlib.sha256(randomizer + public + external_message).digest()
    mgf_seed = randomizer + public[:N] + inner
    first_block = hashlib.sha256(mgf_seed + bytes(4)).digest()
    # FORS takes the first 21 bytes. The 54 tree bits follow in seven bytes.
    tree = int.from_bytes(first_block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


class TopTree:
    def __init__(self, public, secret_seed):
        self.public_root = public[N:]
        self.seed = secret_seed
        self.prefix = hashlib.sha256(public[:N] + bytes(64 - N))
        self.calls = 0
        self.leaves_built = 0

    def digest(self, kind, keypair, field1, field2, data):
        # Compressed SHA2 address: layer 6, tree 0, type and three uint32 fields.
        address = struct.pack('>BQBIII', 6, 0, kind, keypair, field1, field2)
        state = self.prefix.copy()
        state.update(address)
        state.update(data)
        self.calls += 1
        return state.digest()[:N]

    def leaf(self, index):
        self.leaves_built += 1
        tips = bytearray()
        for chain in range(35):
            value = self.digest(5, index, chain, 0, self.seed)
            for step in range(15):
                value = self.digest(0, index, chain, step, value)
            tips.extend(value)
        return self.digest(1, index, 0, 0, tips)

    def parent(self, height, index, left, right):
        return self.digest(2, 0, height, index, left + right)

    def ascend(self, index, leaf, siblings):
        require(len(siblings) == PATH_BYTES, 'bad authentication path length')
        nodes = {(0, index): leaf}
        value = leaf
        for height in range(HEIGHT):
            sibling = siblings[height * N:(height + 1) * N]
            nodes[height, index ^ 1] = sibling
            left, right = (sibling, value) if index & 1 else (value, sibling)
            index >>= 1
            value = self.parent(height + 1, index, left, right)
            nodes[height + 1, index] = value
        require(hmac.compare_digest(value, self.public_root), 'cache root differs from enrollment')
        return nodes

    def open_record(self, record):
        if record is None or len(record) != RECORD_BYTES or record[0] != 1:
            return {}
        index = int.from_bytes(record[1:3], 'little')
        if index >= LEAVES:
            return {}
        try:
            return self.ascend(index, record[3:19], record[19:])
        except ValueError:
            return {}

    def reconstruct(self, target, record):
        known = self.open_record(record)

        def subtree(height, index):
            if (height, index) in known:
                return known[height, index]
            if height == 0:
                return self.leaf(index)
            left = subtree(height - 1, 2 * index)
            right = subtree(height - 1, 2 * index + 1)
            return self.parent(height, index, left, right)

        path = b''.join(subtree(h, (target >> h) ^ 1) for h in range(HEIGHT))
        self.ascend(target, subtree(0, target), path)
        return path, bool(known)


def measure(public, seed, target, record):
    tree = TopTree(public, seed)
    start = time.thread_time_ns()
    path, used = tree.reconstruct(target, record)
    elapsed = time.thread_time_ns() - start
    return path, {'thread_ns': elapsed, 'hash_calls': tree.calls,
                  'wots_leaves_built': tree.leaves_built, 'used_cache': used}


def make_record(public, seed, index, native_signature):
    tree = TopTree(public, seed)
    start = time.thread_time_ns()
    path = native_signature[-PATH_BYTES:]
    leaf = tree.leaf(index)
    tree.ascend(index, leaf, path)
    record = b'\x01' + index.to_bytes(2, 'little') + leaf + path
    require(len(record) == RECORD_BYTES, 'record size')
    return record, {'thread_ns': time.thread_time_ns() - start, 'hash_calls': tree.calls}


def check_coverage(public, seed, record):
    known = TopTree(public, seed).open_record(record)
    require(bool(known), 'coverage needs an authenticated record')
    # Both children of the root are authenticated. For every target, the
    # sibling half of its tree can therefore be supplied without building leaves.
    for target in range(LEAVES):
        opposite_half = (target >> (HEIGHT - 1)) ^ 1
        require((HEIGHT - 1, opposite_half) in known, 'missing opposite half')
    return LEAVES


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    algorithm, pure = select_algorithm()
    fixtures = []
    builds = []
    coverage = []
    for wallet in range(2):
        with oqs.Signature(algorithm) as signer:
            public = bytes(signer.generate_keypair())
            secret = bytes(signer.export_secret_key())
            require(len(secret) == 64 and secret[32:] == public, 'key layout differs')
            message = b'Sitoshi SLH path archive v1' + bytes([wallet])
            signature = bytes(signer.sign(message))
            require(signer.verify(message, signature, public), 'archived signature')
            old = top_index(public, message, signature, pure)
            record, build = make_record(public, secret[:N], old, signature)
        fixtures.append((public, secret, old, record))
        builds.append(build)
        coverage.append(check_coverage(public, secret[:N], record))

    rows = []
    fallback_rows = []
    for wallet, (public, secret, old, record) in enumerate(fixtures):
        with oqs.Signature(algorithm, secret_key=secret) as restored:
            for sample in range(4):
                message = hashlib.sha256(b'Sitoshi fresh payment v1' + bytes([wallet, sample])).digest()
                signature = bytes(restored.sign(message))
                require(restored.verify(message, signature, public), 'native payment failed')
                target = top_index(public, message, signature, pure)
                order = ('cold', 'cached') if (wallet + sample) % 2 == 0 else ('cached', 'cold')
                row = {'wallet': wallet, 'sample': sample, 'old_index': old, 'target_index': target}
                for mode in order:
                    path, result = measure(public, secret[:N], target, record if mode == 'cached' else None)
                    rebuilt = signature[:-PATH_BYTES] + path
                    require(rebuilt == signature, 'native signature bytes differ')
                    require(restored.verify(message, rebuilt, public), 'native replay failed')
                    require(result['used_cache'] == (mode == 'cached'), 'unexpected cache decision')
                    row[mode] = result
                require(row['cold']['wots_leaves_built'] == LEAVES, 'cold reference incomplete')
                require(row['cached']['wots_leaves_built'] <= LEAVES // 2, 'opposite half rebuilt')
                require(row['cached']['hash_calls'] < row['cold']['hash_calls'], 'no hash-work saving')
                rows.append(row)
                if sample == 0:
                    edits = {'foreign_key': fixtures[1 - wallet][3], 'truncated': record[:-1],
                             'high_index': record[:1] + b'\x00\x02' + record[3:],
                             'edited_path': record[:-1] + bytes([record[-1] ^ 1])}
                    for case, invalid in edits.items():
                        path, result = measure(public, secret[:N], target, invalid)
                        require(not result['used_cache'] and path == signature[-PATH_BYTES:], 'fallback ' + case)
                        fallback_rows.append({'wallet': wallet, 'case': case, **result})
    require(any(r['old_index'] != r['target_index'] for r in rows), 'cross-leaf control missing')
    median = statistics.median
    print(json.dumps({'status': 'passed', 'algorithm': algorithm, 'pure_message_framing': pure,
                      'cpu': cpu, 'record_bytes': RECORD_BYTES, 'builds': builds,
                      'target_indices_checked_by_structure': coverage, 'payments': rows,
                      'fallbacks': fallback_rows,
                      'median_paired_path_ns_saved': median(r['cold']['thread_ns'] - r['cached']['thread_ns'] for r in rows),
                      'median_paired_hash_calls_saved': median(r['cold']['hash_calls'] - r['cached']['hash_calls'] for r in rows),
                      'scope': 'Python top-path reconstruction including cache authentication and final root check. Full native signing and verification are outside the timer. Synthetic payment digests.'}))


if __name__ == '__main__':
    main()
