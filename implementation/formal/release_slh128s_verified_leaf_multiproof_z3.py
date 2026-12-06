"""Verify an opt-in relay encoding for stock SLH-DSA-SHA2-128s signatures.

The caller supplies the ordered public keys and messages, hence also the count.
Mode 0 carries complete stock signatures. Mode 1 requires a common public key.
It carries every signature except its last nine authentication nodes, followed
by the missing sibling subtrees in increasing (height, index) order. No index,
count, secret key or signer-generated side information is used by the decoder.
The stock signature and its Bitcoin witness representation stay unchanged.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
N = 16
HEIGHT = 9
LEAVES = 1 << HEIGHT
WOTS = 35 * N
PATH = HEIGHT * N
SIG = 7856
PREFIX = SIG - PATH
MARKER = '// release-slh128s-verified-leaf-multiproof-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hexdigest(data):
    return hashlib.sha256(data).hexdigest()


def archived_replays():
    results = {}
    for name, (expected_source, expected_output) in REPLAYS.items():
        path = Path(__file__).with_name(name)
        source = hexdigest(path.read_bytes())
        require(source == expected_source, f'{name} source changed')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, check=True, timeout=180)
        output = hexdigest(run.stdout)
        require(output == expected_output, f'{name} output changed: {output}')
        results[name] = {'source_sha256': source, 'stdout_sha256': output}
    return results


def frontier(indices):
    active = set(indices)
    require(bool(active) and all(0 <= i < LEAVES for i in active), 'top leaf index')
    missing = []
    for height in range(HEIGHT):
        missing.extend((height, j) for j in sorted({i ^ 1 for i in active} - active))
        active = {i >> 1 for i in active}
    return missing


def prove(count):
    # a[h] counts occupied subtrees at height h. Each occupied parent
    # has one or two occupied children. Its unoccupied children cost literals.
    a = [z3.Int(f'a_{count}_{h}') for h in range(HEIGHT + 1)]
    solver = z3.Solver()
    solver.add(a[0] >= 1, a[0] <= min(LEAVES, count), a[-1] == 1)
    for h in range(HEIGHT):
        solver.add(a[h + 1] <= a[h], a[h] <= 2 * a[h + 1])
    literals = z3.Sum([2 * a[h + 1] - a[h] for h in range(HEIGHT)])
    # Construct a concrete extremizer. Repeated indices fill the batch
    # after all chosen distinct leaves have each appeared once.
    distinct = min(count, LEAVES // 2)
    indices = [(i % distinct) * (LEAVES // distinct) for i in range(count)]
    observed = len(frontier(indices))
    solver.push()
    solver.add(literals > observed)
    require(solver.check() == z3.unsat, f'{count}: larger frontier possible')
    solver.pop()
    for h in range(HEIGHT + 1):
        solver.add(a[h] == len({i >> h for i in indices}))
    solver.add(literals == observed)
    require(solver.check() == z3.sat, f'{count}: inconsistent attainment')
    return {'max_literal_nodes': observed, 'min_saved_bytes': count * PATH - N * observed,
            'larger_frontier': 'unsat', 'attained_in_index_model': True}


def address(layer, tree, kind, keypair=0, level=0, index=0):
    # FIPS 205 SHA2 compressed address, including all three trailing words.
    return (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind])
            + keypair.to_bytes(4, 'big') + level.to_bytes(4, 'big') + index.to_bytes(4, 'big'))


class PublicHashes:
    def __init__(self, public_key):
        require(len(public_key) == 2 * N, 'public key length')
        self.key = public_key
        self.seeded = hashlib.sha256(public_key[:N] + bytes(64 - N))

    def thash(self, addr, value):
        state = self.seeded.copy()
        state.update(addr)
        state.update(value)
        return state.digest()[:N]

    def coordinates(self, randomness, message):
        # Pure SLH-DSA external signing interface, empty context, SHA2-128s.
        inner = sha(randomness + self.key + b'\x00\x00' + message)
        digest = sha(randomness + self.key[:N] + inner + bytes(4))[:30]
        fors = int.from_bytes(digest[:21], 'big')
        tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
        leaf = int.from_bytes(digest[28:], 'big') & 511
        return fors, tree, leaf

    def ascend(self, value, auth, layer, tree, leaf, kind, keypair):
        for h in range(len(auth) // N):
            sibling = auth[h*N:(h+1)*N]
            pair = sibling + value if leaf & 1 else value + sibling
            leaf >>= 1
            value = self.thash(address(layer, tree, kind, keypair, h + 1, leaf), pair)
        return value

    def fors_root(self, data, bits, tree, leaf):
        roots = []
        for k in range(14):
            local = (bits >> (12 * (13 - k))) & 4095
            index = k * 4096 + local
            part = data[k*13*N:(k+1)*13*N]
            value = self.thash(address(0, tree, 3, leaf, 0, index), part[:N])
            roots.append(self.ascend(value, part[N:], 0, tree, index, 3, leaf))
        return self.thash(address(0, tree, 4, leaf), b''.join(roots))

    def wots_leaf(self, signature, child, layer, tree, leaf):
        digits = [digit for byte in child for digit in (byte >> 4, byte & 15)]
        checksum = sum(15 - d for d in digits)
        digits.extend([(checksum >> 8) & 15, (checksum >> 4) & 15, checksum & 15])
        tips = []
        for j, start in enumerate(digits):
            value = signature[j*N:(j+1)*N]
            for step in range(start, 15):
                value = self.thash(address(layer, tree, 0, leaf, j, step), value)
            tips.append(value)
        return self.thash(address(layer, tree, 1, leaf), b''.join(tips))

    def top_leaf(self, prefix, message):
        require(len(prefix) == PREFIX, 'signature prefix length')
        bits, tree, leaf = self.coordinates(prefix[:N], message)
        pos = N + 14 * 13 * N
        child = self.fors_root(prefix[N:pos], bits, tree, leaf)
        for layer in range(7):
            value = self.wots_leaf(prefix[pos:pos+WOTS], child, layer, tree, leaf)
            pos += WOTS
            if layer == 6:
                require(tree == 0 and pos == PREFIX, 'top layer boundary')
                return leaf, value
            child = self.ascend(value, prefix[pos:pos+PATH], layer, tree, leaf, 2, 0)
            pos += PATH
            tree, leaf = tree >> HEIGHT, tree & (LEAVES - 1)
        raise AssertionError('missing top layer')


def encode(keys, messages, signatures):
    require(0 < len(keys) == len(messages) == len(signatures), 'batch shape')
    require(all(len(s) == SIG for s in signatures), 'stock signature length')
    raw = b'\x00' + b''.join(signatures)
    if len(set(keys)) != 1:
        return raw
    hashes = PublicHashes(keys[0])
    indices = [hashes.coordinates(s[:N], m)[1] >> 45 for s, m in zip(signatures, messages)]
    needed = frontier(indices)
    if len(needed) * N >= PATH * len(signatures):
        return raw
    nodes = {}
    for index, sig in zip(indices, signatures):
        for h in range(HEIGHT):
            loc = (h, (index >> h) ^ 1)
            value = sig[PREFIX+h*N:PREFIX+(h+1)*N]
            if nodes.setdefault(loc, value) != value:
                return raw
    return b'\x01' + b''.join(s[:PREFIX] for s in signatures) + b''.join(nodes[p] for p in needed)


def decode(keys, messages, frame):
    count = len(keys)
    require(count > 0 and count == len(messages) and frame, 'empty or mismatched batch')
    if frame[0] == 0:
        require(len(frame) == 1 + count * SIG, 'raw length')
        return [frame[1+i*SIG:1+(i+1)*SIG] for i in range(count)]
    require(frame[0] == 1 and len(set(keys)) == 1, 'compressed mode needs a common key')
    pos = 1 + count * PREFIX
    require(pos <= len(frame) < 1 + count * SIG, 'compressed frame size')
    hashes = PublicHashes(keys[0])
    prefixes = [frame[1+i*PREFIX:1+(i+1)*PREFIX] for i in range(count)]
    indices = [hashes.coordinates(p[:N], m)[1] >> 45 for p, m in zip(prefixes, messages)]
    needed = frontier(indices)
    require(len(frame) == pos + N * len(needed), 'frontier length')
    nodes = {loc: frame[pos+j*N:pos+(j+1)*N] for j, loc in enumerate(needed)}
    for index, prefix, message in zip(indices, prefixes, messages):
        leaf, value = hashes.top_leaf(prefix, message)
        require(leaf == index and nodes.setdefault((0, leaf), value) == value, 'leaf disagreement')
    active = set(indices)
    for h in range(HEIGHT):
        active = {i >> 1 for i in active}
        for parent in active:
            children = nodes[h, 2*parent] + nodes[h, 2*parent+1]
            nodes[h+1, parent] = hashes.thash(address(6, 0, 2, 0, h + 1, parent), children)
    require(nodes[HEIGHT, 0] == keys[0][N:], 'stock public root mismatch')
    return [p + b''.join(nodes[h, (i >> h) ^ 1] for h in range(HEIGHT)) for p, i in zip(prefixes, indices)]


def fixtures(scheme, count, shared, bound):
    keys, messages, signatures = [], [], []
    with oqs.Signature(scheme) as signer:
        for i in range(count):
            if i == 0 or not shared:
                public = signer.generate_keypair()
            message = sha(b'Sitoshi SLH verified-leaf relay fixture v1' + i.to_bytes(4, 'big'))
            keys.append(public)
            messages.append(message)
            signatures.append(signer.sign(message))
    frame = encode(keys, messages, signatures)
    start = time.process_time_ns()
    restored = decode(keys, messages, frame)
    cpu_ns = time.process_time_ns() - start
    require(restored == signatures, 'byte-for-byte restoration failed')
    with oqs.Signature(scheme) as verifier:
        require(all(verifier.verify(m, s, k) for m, s, k in zip(messages, restored, keys)), 'stock verification failed')
    raw = 1 + count * SIG
    require(frame[0] == int(shared), 'unexpected frame mode')
    require(raw - len(frame) >= bound if shared else len(frame) == raw, 'wire length gate')
    return {'payments': count, 'frame_bytes': len(frame), 'framed_raw_bytes': raw,
            'saved_bytes': raw - len(frame), 'mode': frame[0], 'stock_verified': count,
            'python_decode_process_cpu_ns_one_batch': cpu_ns, 'frame_sha256': hexdigest(frame)}


def record(bounds, panel, scheme):
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        return 'section already present'
    section = [MARKER, '== Reconstructing SLH-DSA top paths from payment signatures', '',
        'A receiver with the ordered public keys and payment messages can derive each top leaf from the signature prefix. For payments under one key, the relay sends one hash for each missing sibling subtree. The receiver rebuilds the paths and checks the public root.', '',
        'Turn 1855 used literal authentication nodes to start reconstruction. Computing the selected leaves raises the guaranteed saving on 64 same-key payments from 5,120 to 6,144 bytes. Both measurements use a one-byte mode and an externally known payment count.', '']
    for n, b in bounds.items():
        section.append(f"- {n} payments under one key need at most {b['max_literal_nodes']:,} literal nodes and save at least {b['min_saved_bytes']:,} relay bytes. The maximum is attainable in the leaf-index model.")
    section.extend(['', f'Stock implementation: `{scheme}`. Each restored signature matched the original bytes and verified against its payment.'])
    for label, row in panel.items():
        section.append(f"- {label} used {row['frame_bytes']:,} framed bytes for {row['stock_verified']} verified payments, saving {row['saved_bytes']:,} bytes.")
    section.extend(['', 'The receiver processes FORS and the lower signature layers to reconstruct the top leaves. The benchmark reports decoder process CPU separately from subsequent stock verification. Each payment retains its 7,856-byte consensus signature.', '',
        'Public v0.9 remains the release of record. Red-Team keeps SR1-F36 open pending same-run timing of the complete recovery receiver. The ARM64 paired trial for SIT-BIP-0304 remains outstanding.'])
    staged = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            staged = Path(f.name)
            f.write(original + ('\n\n' + '\n'.join(section) + '\n').encode())
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=300)
        require(DRAFT.read_bytes() == original, 'draft changed during preview; retry against latest source')
        shutil.copymode(DRAFT, staged)
        os.replace(staged, DRAFT)
    finally:
        if staged is not None:
            staged.unlink(missing_ok=True)
    return 'added after Typst preview'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public_hash = hexdigest(PUBLIC.read_bytes())
    require(public_hash == PUBLIC_HASH, 'public v0.9 SHA-256 mismatch')
    replays = archived_replays()
    bounds = {n: prove(n) for n in (16, 64, 256, 1024)}
    require([b['min_saved_bytes'] for b in bounds.values()] == [1024, 6144, 32768, 143360], 'published bound gate')
    enabled = set(oqs.get_enabled_sig_mechanisms())
    scheme = next((s for s in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s') if s in enabled), None)
    require(scheme is not None, 'stock pure SLH-DSA-SHA2-128s required')
    panel = {}
    for n in (16, 64):
        panel[f'{n} same-key payments'] = fixtures(scheme, n, True, bounds[n]['min_saved_bytes'])
    panel['16 independently keyed payments'] = fixtures(scheme, 16, False, 0)
    archived = record(bounds, panel, scheme) if args.archive else 'check only'
    print(json.dumps({'status': 'PASS', 'scheme': scheme, 'z3_version': z3.get_version_string(),
        'bounds': bounds, 'fixtures': panel, 'replays': replays, 'draft': archived,
        'public_v09_sha256': public_hash, 'vote': 'WORKING',
        'scope': 'Formal sizes assume valid stock signatures and externally supplied ordered keys and messages. Fresh fixture lengths vary. Decoder CPU is a single Python process-time observation per batch. No block-work discount or aggregate-signature security claim.'}, sort_keys=True))


if __name__ == '__main__':
    main()
