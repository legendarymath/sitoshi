"""Check an offline SLH-DSA-SHA2-128s top-tree cache against funded liboqs keys."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
N = 16
HEIGHT = 9
CUTS = (5, 3)
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def xor_node(a, b):
    require(len(a) == len(b) == N, 'node length')
    return bytes(x ^ y for x, y in zip(a, b))


def prove_step():
    node = z3.BitVecSort(8 * N)
    left, right = z3.Consts('left right', node)
    from_right = z3.Bool('from_right')
    parent = z3.Function('addressed_parent', node, node, node)
    own = z3.If(from_right, right, left)
    recovered = own ^ (left ^ right)
    result = z3.If(from_right, parent(recovered, own), parent(own, recovered))
    solver = z3.Solver()
    solver.add(z3.Or(recovered != z3.If(from_right, left, right), result != parent(left, right)))
    require(solver.check() == z3.unsat, 'symbolic sibling or parent mismatch')
    index = z3.Int('leaf_index')
    for cut in CUTS:
        offset = 0
        slots = (1 << (HEIGHT - cut)) - 1
        invalid = []
        for level in range(cut, HEIGHT):
            count = 1 << (HEIGHT - level - 1)
            slot = offset + index / (1 << (level + 1))
            invalid.extend((slot < offset, slot >= offset + count))
            offset += count
        require(offset == slots, 'cache size identity')
        solver = z3.Solver()
        solver.add(index >= 0, index < 1 << HEIGHT, z3.Or(*invalid))
        require(solver.check() == z3.unsat, 'symbolic cache indexing')
    return {'wrong_sibling_or_ordered_parent': 'unsat', 'out_of_bounds_record': 'unsat'}


class TopTree:
    def __init__(self, public_seed, secret_seed):
        self.prefix = hashlib.sha256(public_seed + bytes(64 - N))
        self.secret_seed = secret_seed

    def hash_at(self, kind, keypair, word1, word2, data):
        # SHA2 compressed address. Top layer 6, tree address 0.
        addr = b'\x06' + bytes(8) + bytes([kind]) + struct.pack('>III', keypair, word1, word2)
        state = self.prefix.copy()
        state.update(addr + data)
        return state.digest()[:N]

    def leaf(self, index):
        ends = bytearray()
        for chain in range(35):
            value = self.hash_at(5, index, chain, 0, self.secret_seed)
            for step in range(15):
                value = self.hash_at(0, index, chain, step, value)
            ends.extend(value)
        return self.hash_at(1, index, 0, 0, ends)

    def parent(self, height, index, left, right):
        return self.hash_at(2, 0, height, index, left + right)

    def levels(self, first, height):
        rows = [[self.leaf(i) for i in range(first, first + (1 << height))]]
        for level in range(1, height + 1):
            prev = rows[-1]
            rows.append([self.parent(level, (first >> level) + j // 2, prev[j], prev[j + 1])
                         for j in range(0, len(prev), 2)])
        return rows


def make_cache(rows, cut):
    return b''.join(xor_node(row[j], row[j + 1]) for row in rows[cut:HEIGHT]
                    for j in range(0, len(row), 2))


def path_from_rows(rows, local_index):
    return b''.join(row[(local_index >> h) ^ 1] for h, row in enumerate(rows[:-1]))


def finish_path(tree, cut, index, current, cache, funded_root):
    require(len(cache) == N * ((1 << (HEIGHT - cut)) - 1), 'cache length')
    upper = bytearray()
    offsets = []
    base = 0
    for level in range(cut, HEIGHT):
        parent_index = index >> (level + 1)
        pos = N * (base + parent_index)
        sibling = xor_node(current, cache[pos:pos + N])
        upper.extend(sibling)
        offsets.append(pos)
        if (index >> level) & 1:
            current = tree.parent(level + 1, parent_index, sibling, current)
        else:
            current = tree.parent(level + 1, parent_index, current, sibling)
        base += 1 << (HEIGHT - level - 1)
    if current != funded_root:
        raise ValueError('funded root mismatch')
    return bytes(upper), offsets


def reconstruct(tree, cut, index, cache, funded_root):
    width = 1 << cut
    first = index // width * width
    rows = tree.levels(first, cut)
    upper, offsets = finish_path(tree, cut, index, rows[-1][0], cache, funded_root)
    return path_from_rows(rows, index - first) + upper, rows[-1][0], offsets, len(rows[0])


def run_wallets():
    names = [name for name in oqs.get_enabled_sig_mechanisms()
             if ''.join(c for c in name.lower() if c.isalnum()) in
             {'slhdsapuresha2128s', 'slhdsasha2128s'}]
    require(bool(names), 'pure SLH-DSA-SHA2-128s unavailable')
    algorithm = sorted(names)[0]
    stats = {cut: {'cache_bytes': N * ((1 << (HEIGHT - cut)) - 1),
                   'flat_root_bytes': N * (1 << (HEIGHT - cut)), 'all_index_checks': 0,
                   'matched_signature_paths': 0, 'bad_cache_checks': 0, 'path_cpu_ns': []} for cut in CUTS}
    for wallet in range(2):
        with oqs.Signature(algorithm) as signer:
            public = signer.generate_keypair()
            secret = signer.export_secret_key()
            require(len(public) == 32 and len(secret) == 64 and secret[32:] == public, 'key format')
            tree = TopTree(public[:N], secret[:N])
            funded_root = public[N:]
            rows = tree.levels(0, HEIGHT)
            require(rows[-1] == [funded_root], 'independent SHA2 tree disagrees with liboqs')
            paths = {path_from_rows(rows, i): i for i in range(1 << HEIGHT)}
            require(len(paths) == 1 << HEIGHT, 'ambiguous top path in fixture')
            caches = {cut: make_cache(rows, cut) for cut in CUTS}
            for cut, cache in caches.items():
                require(len(cache) == stats[cut]['cache_bytes'], 'serialized length')
                for expected, index in paths.items():
                    upper, _ = finish_path(tree, cut, index, rows[cut][index >> cut], cache, funded_root)
                    require(upper == expected[N * cut:], 'all-index path differs')
                    stats[cut]['all_index_checks'] += 1
            for payment in range(6):
                message = f'Sitoshi offline top path / {wallet} / {payment}'.encode()
                signature = signer.sign(message)
                require(len(signature) == 7856 and signer.verify(message, signature, public), 'liboqs approval')
                expected = signature[-HEIGHT * N:]
                require(expected in paths, 'liboqs top path missing from independent tree')
                index = paths[expected]
                order = CUTS if payment % 2 == 0 else CUTS[::-1]
                for cut in order:
                    start = time.thread_time_ns()
                    path, subtree, offsets, leaves = reconstruct(tree, cut, index, caches[cut], funded_root)
                    elapsed = time.thread_time_ns() - start
                    require(path == expected and leaves == 1 << cut, 'offline path or work mismatch')
                    stats[cut]['path_cpu_ns'].append(elapsed)
                    stats[cut]['matched_signature_paths'] += 1
                    for pos in offsets:
                        corrupt = bytearray(caches[cut])
                        corrupt[pos] ^= 1
                        try:
                            finish_path(tree, cut, index, subtree, corrupt, funded_root)
                        except ValueError as error:
                            require(str(error) == 'funded root mismatch', 'unexpected control failure')
                        else:
                            raise ValueError('corrupt path released')
                        stats[cut]['bad_cache_checks'] += 1
    for cut, row in stats.items():
        require(row['all_index_checks'] == 1024 and row['matched_signature_paths'] == 12, 'coverage')
        require(row['bad_cache_checks'] == 12 * (HEIGHT - cut), 'corruption coverage')
        row['leaves_per_payment'] = 1 << cut
        row['median_path_cpu_ns'] = int(statistics.median(row['path_cpu_ns']))
    return algorithm, stats


def replay():
    results = {}
    for name, expected in REPLAYS.items():
        source = Path(__file__).with_name(name)
        actual = digest(source.read_bytes())
        require(actual == expected, 'archived replay source changed: ' + name)
        run = subprocess.run([sys.executable, str(source)], cwd=ROOT, capture_output=True, text=True, timeout=300)
        if run.returncode:
            raise RuntimeError(name + '\n' + (run.stdout + run.stderr)[-3000:])
        results[name] = {'exit': run.returncode, 'sha256': actual}
    return results


def archive(stats):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// release-editor: slh128s-sibling-xor-cache-v1'
    original = draft.read_bytes()
    if marker.encode() in original:
        return 'existing entry retained'
    section = '''\n\nMARKER\n== Offline SLH-DSA top-tree cache\n\nTurn 1189 checked 12 payments with 256 or 1,024 bytes of stored public roots. The two profiles recomputed 32 or 8 WOTS+ leaves per payment. The release replay reconstructed the funded root from each of two fresh liboqs keys. For every parent above the chosen subtree, the wallet stores the bitwise XOR of its two children. Starting with its computed child, the wallet recovers the sibling, hashes the children in address order, and checks the final root against the funded key before returning the path.\n\nThe 32-leaf profile used 240 bytes and the 8-leaf profile used 1,008 bytes. Each matched all 512 upper paths for each key and the complete 144-byte path in all 12 standard 7,856-byte signatures. The funded-root check withheld the path in BAD corruption trials across both profiles. Z3 checked the ordered-parent identity for arbitrary 128-bit children and the cache offsets for every leaf. These figures cover persistent cache data. Provisioning, peak signer RAM, physical-device latency and side-channel leakage remain open.\n\nHost Python median top-path CPU time across the 12 payments was TIME32 ms for 32 leaves and TIME8 ms for 8 leaves. The timer covers subtree reconstruction through the funded-root check. The signature oracle and one-time cache construction run outside the timer.\n\n=== Frontier decisions pending public release\n\nFor Falcon FE-1, Turn 1186 measured a maximum flushed-evaluation to pre-touched-stock ratio of 0.634660 on the tested x86 host. Turn 1187 obtained 1.1991 times the honest block workload for its evaluation-slot cost model. ARM64 measurements and activation review remain open.\n\nFor SR-1, Turn 1183 measured 100,008 bytes for the unmasked Booleanity component and 119,720 bytes for the masked fixture. Turn 1190 established hiding for 272 fixed first-oracle coordinates and their same-point quotients. Full-transcript privacy remains open. Turn 1188 identified a separate spend-binding failure and tested inclusion of the statement and spend digest in the initial transcript. The candidate repair adds zero explicit wire bytes. Independent clearance of the complete recovery verifier remains open.\n'''
    section = section.replace('MARKER', marker).replace('BAD', str(sum(r['bad_cache_checks'] for r in stats.values())))
    for token, cut in [('TIME32', 5), ('TIME8', 3)]:
        section = section.replace(token, format(stats[cut]['median_path_cpu_ns'] / 1e6, '.3f'))
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(original + section.encode('utf-8'))
            preview = Path(out) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True, timeout=300)
            require(preview.stat().st_size > 0 and preview.read_bytes().startswith(b'%PDF-'), 'missing preview')
            shutil.copymode(draft, candidate)
            require(draft.read_bytes() == original, 'archival source changed during preview')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'draft updated after preview compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public_digest = digest((ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf').read_bytes())
    require(public_digest == PUBLIC_SHA, 'public v0.7 SHA-256')
    proof = prove_step()
    algorithm, stats = run_wallets()
    replays = replay()
    archival_status = archive(stats) if args.archive else 'verify only'
    print(json.dumps({'status': 'PASS', 'algorithm': algorithm, 'z3_version': z3.get_version_string(),
                      'z3': proof, 'cache_profiles_by_subtree_height': stats, 'replays': replays,
                      'liboqs_version': oqs.oqs_version(), 'public_v07_sha256': public_digest,
                      'archive': archival_status, 'scope': 'Public cache data and host Python top-path CPU. Physical device performance and full signer memory remain unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
