import hashlib
import hmac
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
V08 = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
R65 = 'implementation/formal/release_r65_mixed_row_work_bound_z3.py'
PREVIOUS = 'implementation/crypto/slh128s_previous_payment_path.py'
TITLE = 'A 160-byte public cache for SLH-DSA top paths'
HEIGHT = 9
N = 16


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(name):
    path = ROOT / name
    digest = sha(path)
    if name == R65:
        assert digest == '340a2347d5d8ac6a4ead079810a4ea3ef8bb18aa10536a8893c998d640ba16ec'
    subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, stdout=subprocess.DEVNULL, timeout=240)
    assert sha(path) == digest
    return {'source': name, 'sha256': digest, 'exit_code': 0}


def cut_proof():
    # Each split costs one 16-byte mask. Ten splits leave eleven disjoint subtrees.
    # A subtree of size s contributes s*s leaf evaluations over all 512 positions.
    sizes = [1 << h for h in range(HEIGHT + 1)]
    counts = z3.IntVector('subtrees', len(sizes))
    total = z3.Sum([s * c for s, c in zip(sizes, counts)])
    work = z3.Sum([s * s * c for s, c in zip(sizes, counts)])
    base = [c >= 0 for c in counts] + [z3.Sum(counts) <= 11, total == 512]
    # These inequalities hold pointwise because there is no dyadic size between 32 and 64.
    assert all(s * s >= 96 * s - 2048 for s in sizes)
    queries = {
        'smaller_mean': ([work < 26624], z3.unsat),
        'smaller_worst_case': ([c == 0 for s, c in zip(sizes, counts) if s >= 64], z3.unsat),
        'reachable_histogram': ([c == {32: 6, 64: 5}.get(s, 0) for s, c in zip(sizes, counts)] + [work == 26624], z3.sat),
    }
    results = {}
    for label, (extra, expected) in queries.items():
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*(base + extra))
        result = solver.check()
        assert result == expected, (label, result)
        results[label] = str(result)
    return results


def xor16(a, b):
    assert len(a) == len(b) == N
    return bytes(x ^ y for x, y in zip(a, b))


class TopTree:
    def __init__(self, public_key, sk_seed):
        self.root = public_key[N:]
        self.seed = sk_seed
        self.prefix = hashlib.sha256(public_key[:N] + bytes(64 - N))
        self.leaves_built = 0

    def digest(self, address, data):
        state = self.prefix.copy()
        state.update(address + data)
        return state.digest()[:N]

    @staticmethod
    def address(kind, keypair, field1, field2):
        # Compressed SHA2 address for layer 6, tree 0, of SHA2-128s.
        return bytes([6]) + bytes(8) + bytes([kind]) + b''.join(v.to_bytes(4, 'big') for v in (keypair, field1, field2))

    def leaf(self, index):
        self.leaves_built += 1
        ends = bytearray()
        for chain in range(35):
            value = self.digest(self.address(5, index, chain, 0), self.seed)
            base = self.address(0, index, chain, 0)[:-1]
            for step in range(15):
                value = self.digest(base + bytes([step]), value)
            ends.extend(value)
        return self.digest(self.address(1, index, 0, 0), ends)

    def parent(self, height, index, left, right):
        return self.digest(self.address(2, 0, height, index), left + right)

    def subtree(self, start, size, leaf_fn):
        levels = [[leaf_fn(i) for i in range(start, start + size)]]
        while len(levels[-1]) > 1:
            height = len(levels)
            level = levels[-1]
            first = start >> height
            levels.append([self.parent(height, first + j // 2, level[j], level[j + 1]) for j in range(0, len(level), 2)])
        return levels


def path_from(levels, offset):
    return [level[(offset >> h) ^ 1] for h, level in enumerate(levels[:-1])]


def heap_value(levels, node):
    depth = node.bit_length() - 1
    return levels[HEIGHT - depth][node - (1 << depth)]


def make_cache(levels):
    # Breadth-first splits at heap nodes 1..10. Nodes 11..21 form the cut.
    return b''.join(xor16(heap_value(levels, 2 * p), heap_value(levels, 2 * p + 1)) for p in range(1, 11))


def reconstruct(tree, index, cache, leaf_fn):
    if cache is None or len(cache) != 160:
        levels = tree.subtree(0, 512, leaf_fn)
        assert hmac.compare_digest(levels[-1][0], tree.root)
        return b''.join(path_from(levels, index)), False
    node = 1
    height = HEIGHT
    while node <= 10:
        height -= 1
        node = 2 * node + ((index >> height) & 1)
    size = 1 << height
    start = (index // size) * size
    levels = tree.subtree(start, size, leaf_fn)
    path = path_from(levels, index - start)
    value = levels[-1][0]
    while node > 1:
        parent = node // 2
        sibling = xor16(value, cache[N * (parent - 1):N * parent])
        path.append(sibling)
        left, right = (sibling, value) if node & 1 else (value, sibling)
        value = tree.parent(len(path), index >> len(path), left, right)
        node = parent
    if not hmac.compare_digest(value, tree.root):
        return reconstruct(tree, index, None, leaf_fn)
    return b''.join(path), True


def timed_path(tree, index, cache):
    before = tree.leaves_built
    start = time.thread_time_ns()
    result = reconstruct(tree, index, cache, tree.leaf)
    return result, time.thread_time_ns() - start, tree.leaves_built - before


def exercise(algorithm):
    samples = []
    previous_cache = None
    for key_index in range(2):
        with oqs.Signature(algorithm) as signer:
            pk = signer.generate_keypair()
            assert len(pk) == 32
            tree = TopTree(pk, signer.export_secret_key()[:N])
            full = tree.subtree(0, 512, tree.leaf)
            assert full[-1][0] == pk[N:]
            cache = make_cache(full)
            assert len(cache) == 160
            lookup = {}
            histogram = {}
            for i in range(512):
                expected = b''.join(path_from(full, i))
                assert expected not in lookup
                lookup[expected] = i
                reads = []
                def indexed_leaf(j):
                    reads.append(j)
                    return full[0][j]
                assert reconstruct(tree, i, cache, indexed_leaf) == (expected, True)
                assert len(reads) == len(set(reads)) and i in reads
                histogram[len(reads)] = histogram.get(len(reads), 0) + 1
            assert histogram == {32: 192, 64: 320}
            for trial in range(4):
                message = f'Sitoshi top path, disposable key {key_index}, payment {trial}'.encode()
                signature = signer.sign(message)
                assert len(signature) == 7856 and signer.verify(message, signature, pk)
                stock_path = signature[-HEIGHT * N:]
                i = lookup[stock_path]
                arms = [('cached', cache), ('direct', None)]
                if trial & 1:
                    arms.reverse()
                row = {'key': key_index, 'trial': trial, 'leaf': i}
                for name, record in arms:
                    (path, hit), ns, count = timed_path(tree, i, record)
                    assert path == stock_path and hit == (name == 'cached')
                    assert count in ((32, 64) if hit else (512,))
                    row[name + '_ns'] = ns
                    row[name + '_leaves'] = count
                samples.append(row)
            # The root mask is consumed on every path. A stale key record exercises the same recovery branch.
            bad = bytes([cache[0] ^ 1]) + cache[1:]
            records = [bad, cache[:-1], None]
            if previous_cache is not None:
                records.append(previous_cache)
            for record in records:
                assert reconstruct(tree, i, record, tree.leaf) == (stock_path, False)
            previous_cache = cache
    return samples


def archive(ratio):
    original = DRAFT.read_bytes()
    if ('== ' + TITLE + '\n').encode() in original:
        return 'existing entry retained'
    addition = (f'\n\n== {TITLE}\n\n'
        'A wallet can retain ten 16-byte public masks from the top tree of SLH-DSA-SHA2-128s. '
        'Each mask is the XOR of two child hashes. The signer rebuilds the subtree containing its selected leaf, '
        'recovers each higher sibling with one mask, and checks the enrolled root before using the path. '
        'A missing record or a failed root check triggers full local reconstruction.\n\n'
        'Five subtrees contain 64 leaves each and six contain 32 each. Including the selected leaf, '
        'the cached path requires 52 leaf evaluations on average across all 512 positions and at most 64. '
        'Z3 certified both minima for binary tree cuts with at most ten masks and full reconstruction of the selected subtree. '
        'The replay matched every path for two fresh keys and the path bytes in eight stock liboqs signatures. '
        f'The median paired cached/direct thread CPU ratio for those eight path constructions was {ratio:.6f}. '
        'This timing covers path construction and root authentication on the measured host. Full signing latency, '
        'device peak RAM and flash I/O remain unmeasured. The 160-byte figure covers the persistent mask payload.\n').encode()
    candidate = original + addition
    with tempfile.TemporaryDirectory(dir=DRAFT.parent, prefix='.cut160-') as scratch:
        staged = Path(scratch) / 'archive.typ'
        # Keep the input in the draft directory so its relative Typst imports resolve normally.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.cut160-', suffix='.typ', delete=False) as handle:
            handle.write(candidate)
            source = Path(handle.name)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(staged.with_suffix('.pdf'))], cwd=ROOT, check=True)
            assert sha(PDF) == V08 and DRAFT.read_bytes() == original
            source.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return 'private draft updated'


def main():
    assert sha(PDF) == V08
    replays = [replay(name) for name in (R65, PREVIOUS)]
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    proof = cut_proof()
    names = {'slhdsapuresha2128s', 'slhdsasha2128spure', 'slhdsasha2128s'}
    matches = [s for s in oqs.get_enabled_sig_mechanisms() if ''.join(c for c in s.lower() if c.isalnum()) in names]
    assert matches, 'Stock SLH-DSA-SHA2-128s is required'
    samples = exercise(matches[0])
    ratio = statistics.median(s['cached_ns'] / s['direct_ns'] for s in samples)
    publication = archive(ratio)
    print(json.dumps({'status': 'PASS', 'algorithm': matches[0], 'proof': proof, 'z3': z3.get_version_string(), 'replays': replays, 'cache_bytes': 160, 'mean_leaves_uniform': 52, 'max_leaves': 64, 'cold_direct_leaves': 512, 'paths_checked': 1024, 'stock_payments': len(samples), 'affinity_cpu': cpu, 'median_paired_path_cpu_ratio': ratio, 'samples': samples, 'archive': publication, 'draft_sha256': sha(DRAFT), 'v08_sha256': sha(PDF), 'public_release': False}, sort_keys=True))


if __name__ == '__main__':
    main()
