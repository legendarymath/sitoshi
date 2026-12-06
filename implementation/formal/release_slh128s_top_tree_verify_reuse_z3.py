"""Replay pure SLH-DSA-SHA2-128s and check bounded, batch-local top-tree reuse."""
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
V08 = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
N = 16
TREE_HEIGHT = 9
LAYERS = 7
FORS_HEIGHT = 12
FORS_TREES = 14
WOTS_BYTES = 35 * N
MARKER = '// release-slh128s-top-tree-verification-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def formal_root():
    # Each occupied cell records the evaluation of a deterministic function on
    # its saved inputs. Model arbitrary contents satisfying just that invariant.
    # The namespace denotes the complete public key. No injectivity axiom.
    D = z3.DeclareSort('Digest')
    K = z3.DeclareSort('PublicKey')
    W = z3.DeclareSort('WotsBytes')
    I = z3.BitVecSort(TREE_HEIGHT)
    leaf_fn = z3.Function('wots_leaf', K, I, D, W, D)
    parent_fn = z3.Function('parent', K, z3.IntSort(), I, D, D, D)
    key, old_key = z3.Consts('key old_key', K)
    child, old_child = z3.Consts('child old_child', D)
    sig, old_sig = z3.Consts('sig old_sig', W)
    index = z3.BitVec('top_leaf', TREE_HEIGHT)
    direct = leaf_fn(key, index, child, sig)
    hit = z3.And(z3.Bool('leaf_occupied'), key == old_key, child == old_child, sig == old_sig)
    reused = z3.If(hit, leaf_fn(old_key, index, old_child, old_sig), direct)
    solver = z3.Solver()
    solver.set(timeout=15000)

    def equal_everywhere(a, b):
        solver.push()
        solver.add(a != b)
        result = solver.check()
        solver.pop()
        require(result == z3.unsat, 'root refinement query returned ' + str(result))
        # An already-proved equality keeps the next induction step small.
        solver.add(a == b)

    equal_everywhere(reused, direct)
    for height in range(1, TREE_HEIGHT + 1):
        sibling, saved_left, saved_right = z3.Consts(f'sibling{height} left{height} right{height}', D)
        saved_key = z3.Const(f'key{height}', K)
        odd = z3.Extract(0, 0, index) == 1
        parent = z3.LShR(index, 1)
        left = z3.If(odd, sibling, reused)
        right = z3.If(odd, reused, sibling)
        direct = parent_fn(key, height, parent, z3.If(odd, sibling, direct), z3.If(odd, direct, sibling))
        hit = z3.And(z3.Bool(f'occupied{height}'), key == saved_key, left == saved_left, right == saved_right)
        reused = z3.If(hit, parent_fn(saved_key, height, parent, saved_left, saved_right), parent_fn(key, height, parent, left, right))
        equal_everywhere(reused, direct)
        index = parent
    require(solver.check() == z3.sat, 'inconsistent proof premises')
    return {'unequal_leaf_or_parent': 'unsat', 'induction_steps': TREE_HEIGHT + 1, 'premises': 'sat', 'z3': z3.get_version_string()}


def address(layer, tree, kind, pair, first=0, second=0):
    return bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) + pair.to_bytes(4, 'big') + first.to_bytes(4, 'big') + second.to_bytes(4, 'big')


class TopTree:
    def __init__(self):
        self.key = None
        self.leaves = {}
        self.parents = {}
        self.leaf_hits = 0
        self.parent_hits = 0

    def select(self, key):
        if self.key != key:
            self.leaves.clear()
            self.parents.clear()
            self.key = key


class Replay:
    def __init__(self, cached):
        self.cache = TopTree() if cached else None
        self.calls = 0

    def verify(self, key, message, signature):
        if len(key) != 32 or len(signature) != 7856:
            return False
        seed, expected_root = key[:N], key[N:]
        randomizer = signature[:N]
        inner = hashlib.sha256(randomizer + key + b'\x00\x00' + message).digest()
        # The 30-byte H_msg output fits in MGF1 block zero.
        digest = hashlib.sha256(randomizer + seed + inner + bytes(4)).digest()[:30]
        forest_digits = int.from_bytes(digest[:21], 'big')
        tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
        leaf = int.from_bytes(digest[28:], 'big') & 511
        prefix = hashlib.sha256(seed + bytes(48))
        offset = N

        def take(size):
            nonlocal offset
            result = signature[offset:offset + size]
            offset += size
            return result

        def thash(addr, data):
            self.calls += 1
            ctx = prefix.copy()
            ctx.update(addr + data)
            return ctx.digest()[:N]

        def ascend(node, idx, height, layer, kind, pair, cache=None):
            for level in range(1, height + 1):
                sibling = take(N)
                children = sibling + node if idx & 1 else node + sibling
                idx >>= 1
                pos = (level, idx)
                record = cache.parents.get(pos) if cache is not None else None
                if record is not None and record[0] == children:
                    node = record[1]
                    cache.parent_hits += 1
                else:
                    node = thash(address(layer, tree, kind, pair, level, idx), children)
                    if cache is not None:
                        cache.parents[pos] = (children, node)
            return node

        roots = []
        for group in range(FORS_TREES):
            digit = (forest_digits >> (FORS_HEIGHT * (FORS_TREES - 1 - group))) & 4095
            idx = (group << FORS_HEIGHT) + digit
            node = thash(address(0, tree, 3, leaf, 0, idx), take(N))
            roots.append(ascend(node, idx, FORS_HEIGHT, 0, 3, leaf))
        node = thash(address(0, tree, 4, leaf), b''.join(roots))

        for layer in range(LAYERS):
            cache = self.cache if layer == LAYERS - 1 else None
            wots = take(WOTS_BYTES)
            child = node
            if cache is not None:
                require(tree == 0, 'unexpected top-tree address')
                cache.select(key)
            record = cache.leaves.get(leaf) if cache is not None else None
            if record is not None and record[:2] == (child, wots):
                node = record[2]
                cache.leaf_hits += 1
            else:
                digits = [d for b in child for d in (b >> 4, b & 15)]
                checksum = sum(15 - d for d in digits)
                digits.extend([checksum >> 8, (checksum >> 4) & 15, checksum & 15])
                ends = bytearray()
                for chain, digit in enumerate(digits):
                    value = wots[chain * N:(chain + 1) * N]
                    for step in range(digit, 15):
                        value = thash(address(layer, tree, 0, leaf, chain, step), value)
                    ends.extend(value)
                node = thash(address(layer, tree, 1, leaf), bytes(ends))
                if cache is not None:
                    cache.leaves[leaf] = (child, wots, node)
            node = ascend(node, leaf, TREE_HEIGHT, layer, 2, 0, cache)
            leaf = tree & 511
            tree >>= TREE_HEIGHT
        require(offset == len(signature), 'signature parser did not consume the complete wire')
        return node == expected_root


def mechanism():
    names = oqs.get_enabled_sig_mechanisms()
    for name in names:
        normalized = ''.join(ch for ch in name.lower() if ch.isalnum())
        if normalized in {'slhdsapuresha2128s', 'slhdsasha2128spure', 'slhdsasha2128s'}:
            return name
    raise ValueError('pure SHA2-128s mechanism missing: ' + repr([n for n in names if '128s' in n.lower()]))


def panel(method, shared):
    rows = []
    def add(signer, pk, i):
        msg = hashlib.sha256(b'Sitoshi SLH verification fixture v1' + bytes([shared, i])).digest()
        rows.append((pk, msg, signer.sign(msg)))
    if shared:
        with oqs.Signature(method) as signer:
            pk = signer.generate_keypair()
            for i in range(64):
                add(signer, pk, i)
    else:
        for i in range(64):
            with oqs.Signature(method) as signer:
                add(signer, signer.generate_keypair(), i)
    require(len({pk for pk, _, _ in rows}) == (1 if shared else 64), 'key layout mismatch')
    require(len({m for _, m, _ in rows}) == 64, 'message layout mismatch')
    return rows


def measure(method, shared):
    rows = panel(method, shared)
    pk, msg, sig = rows[0]
    other_msg = bytes([msg[0] ^ 1]) + msg[1:]
    # Changes in the last WOTS signature and last authentication node exercise
    # occupied cache cells. A repeated valid fixture is a control only.
    controls = [(pk, other_msg, sig)]
    for pos in (len(sig) - TREE_HEIGHT * N - 1, len(sig) - 1):
        edited = bytearray(sig)
        edited[pos] ^= 1
        controls.append((pk, msg, bytes(edited)))
    with oqs.Signature(method) as stock:
        def stock_ok(row):
            key, message, signature = row
            return bool(stock.verify(message, signature, key))
        require(all(map(stock_ok, rows)), 'liboqs rejected a fixture')
        for row in controls:
            require(not stock_ok(row), 'unexpected stock control verdict')
    for enabled in (False, True):
        replay = Replay(enabled)
        require(replay.verify(*rows[0]) and replay.verify(*rows[0]), 'repeated valid control')
        if enabled:
            require((replay.cache.leaf_hits, replay.cache.parent_hits) == (1, 9), 'exact reuse control')
        for row in controls:
            require(not replay.verify(*row), 'independent verifier accepted a negative control')
            require(replay.verify(*rows[0]), 'original failed after negative control')

    counts = {}
    times = {False: [], True: []}
    for round_no in range(5):
        for enabled in ((False, True) if round_no % 2 == 0 else (True, False)):
            start = time.thread_time_ns()
            replay = Replay(enabled)
            ok = all(replay.verify(*row) for row in rows)
            elapsed = time.thread_time_ns() - start
            require(ok, 'independent reconstruction disagrees with liboqs')
            require(counts.setdefault(enabled, replay.calls) == replay.calls, 'hash count drift')
            times[enabled].append(elapsed)
            if enabled:
                hits = (replay.cache.leaf_hits, replay.cache.parent_hits)
                require(len(replay.cache.leaves) <= 512 and len(replay.cache.parents) <= 511, 'cache bound')
    saved = counts[False] - counts[True]
    if shared:
        require(saved > 0 and hits[1] >= 63, 'shared root work was repeated')
    else:
        require(saved == 0 and hits == (0, 0), 'unexpected cross-key reuse')
    return {'payments': len(rows), 'keys': len({row[0] for row in rows}), 'ordinary_hash_calls': counts[False], 'cached_hash_calls': counts[True], 'saved_hash_calls': saved, 'wots_leaf_hits': hits[0], 'merkle_parent_hits': hits[1], 'ordinary_cpu_ns': times[False], 'cached_cpu_ns': times[True], 'median_paired_cpu_ratio': statistics.median(b / a for a, b in zip(times[False], times[True]))}


def archive(result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    published = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
    require(hashlib.sha256(published.read_bytes()).hexdigest() == V08, 'v0.8 digest mismatch')
    original = draft.read_bytes()
    shared, independent = result['panels']
    paragraphs = [MARKER, '== Shared verification work in SLH-DSA payments', 'Turn 1599 transmitted 502,785 bytes for 64 independently keyed SHA2-128s signatures with a one-byte selector. The following test kept the complete signature for every payment and measured hash reuse during verification.', f'One key signed 64 distinct payment digests. Ordinary verification used {shared["ordinary_hash_calls"]:,} tweakable-hash calls. A batch-local cache for the top hypertree layer used {shared["cached_hash_calls"]:,}. It reused {shared["wots_leaf_hits"]} WOTS+ leaf calculations and {shared["merkle_parent_hits"]} Merkle parents. The median paired cached-to-ordinary CPU ratio was {shared["median_paired_cpu_ratio"]:.4f} across five rounds of the instrumented Python verifier.', f'The 64-key control used {independent["ordinary_hash_calls"]:,} tweakable-hash calls in each mode. Its median paired CPU ratio was {independent["median_paired_cpu_ratio"]:.4f}. Stock liboqs accepted every original payment signature. Timings cover the Python verifier on one pinned host core. They establish no native speedup or consensus discount.', 'Z3 checked the WOTS+ leaf and all nine parent steps for arbitrary valid cache contents. Reuse requires an exact public-key namespace, node address and function inputs. The evidence applies to local verification of the existing signature wire. The cross-input authorization proof remains open.', 'Turn 1600 independently checked the highest qualifying BIP-141 coinbase output in three Core-accepted blocks. Their selected outputs had zero-based indices 1, 2 and 3. Annex P peer attribution and refetch remain under Red-Team review.']
    contains = MARKER.encode() in original
    staged = original if contains else original + ('\n\n' + '\n\n'.join(paragraphs) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
        tmp.write(staged)
    try:
        candidate.chmod(draft.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as scratch:
            pdf = Path(scratch) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private typeset missing')
        require(draft.read_bytes() == original, 'concurrent draft update; retry against current text')
        if not contains:
            candidate.replace(draft)
    finally:
        candidate.unlink(missing_ok=True)
    return {'first_verified_panel_archived': not contains, 'private_typeset': True, 'published_v08_sha256': V08}


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    proof = formal_root()
    method = mechanism()
    result = {'formal': proof, 'core': core, 'mechanism': method, 'panels': [measure(method, True), measure(method, False)], 'unit': 'one SHA2-128s tweakable-hash invocation; H_msg and SHA-256 compression-block counts excluded', 'scope': 'complete signature verification on 32-byte payment fixtures; instrumented Python CPU, full unmodified signatures, no consensus change'}
    result['archive'] = archive(result)
    print(json.dumps(dict(status='PASS', public_release=False, **result)), flush=True)


if __name__ == '__main__':
    main()
