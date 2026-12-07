"""Check extraction of a public SLH-DSA signing cache during SHA2-128s key generation."""
import hashlib
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARKER = '// release-slh128s-keygen-cache-capture-v1'
N = 16
HEIGHT = 9
CUT = 4
WIDTH = 1 << HEIGHT


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def mechanism():
    enabled = {re.sub('[^a-z0-9]', '', name.lower()): name for name in oqs.get_enabled_sig_mechanisms()}
    for name in ('slhdsapuresha2128s', 'slhdsasha2128s'):
        if name in enabled:
            return enabled[name]
    raise RuntimeError('SHA2-128s pure SLH-DSA mechanism missing: ' + str([name for name in enabled if '128s' in name and 'sha2' in name]))


def formal_indices():
    i, j = z3.BitVecs('leaf cut_index', 16)
    proofs = []

    def exclude(label, assumptions, violation):
        solver = z3.Solver()
        solver.add(*assumptions, violation)
        require(solver.check() == z3.unsat, label)
        proofs.append(label)

    for h in range(HEIGHT):
        sibling = z3.LShR(i, h) ^ 1
        if h < CUT:
            wrong = z3.LShR(sibling, CUT - h) != z3.LShR(i, CUT)
        else:
            wrong = sibling != (z3.LShR(z3.LShR(i, CUT), h - CUT) ^ 1)
        exclude(f'sibling address at height {h}', [z3.ULT(i, WIDTH)], wrong)
    last_leaf = (j << CUT) + (1 << CUT) - 1
    exclude('each requested root completes within the traversal', [z3.ULT(j, WIDTH >> CUT)], z3.Or(z3.UGE(last_leaf, WIDTH), z3.LShR(last_leaf, CUT) != j))
    return proofs


class TopTree:
    def __init__(self, public_seed, secret_seed):
        self.seed = secret_seed
        self.prefix = hashlib.sha256(public_seed + bytes(64 - N))
        self.calls = Counter()

    def digest(self, kind, keypair, word1, word2, data):
        # Compressed SHA2 address: top layer 6, tree 0, one-byte type, three u32s.
        addr = b'\x06' + bytes(8) + bytes([kind]) + b''.join(x.to_bytes(4, 'big') for x in (keypair, word1, word2))
        ctx = self.prefix.copy()
        ctx.update(addr + data)
        self.calls[kind] += 1
        return ctx.digest()[:N]

    def leaf(self, index):
        endpoints = bytearray()
        for chain in range(35):
            value = self.digest(5, index, chain, 0, self.seed)
            for step in range(15):
                value = self.digest(0, index, chain, step, value)
            endpoints.extend(value)
        return self.digest(1, index, 0, 0, endpoints)

    def parent(self, height, index, left, right):
        return self.digest(2, 0, height, index, left + right)


def generate(public_seed, secret_seed, capture):
    tree = TopTree(public_seed, secret_seed)
    stack = []
    roots = []
    for leaf in range(WIDTH):
        index, height, value = leaf, 0, tree.leaf(leaf)
        while index & 1:
            left_height, left = stack.pop()
            require(left_height == height, 'unaligned treehash stack')
            index >>= 1
            height += 1
            value = tree.parent(height, index, left, value)
            if capture and height == CUT:
                require(index == len(roots), 'cut root emitted twice or out of order')
                roots.append(value)
        stack.append((height, value))
    require(len(stack) == 1 and stack[0][0] == HEIGHT, 'incomplete key generation')
    return stack[0][1], roots, tree.calls


def levels(tree, nodes, start_height):
    result = [nodes]
    while len(result[-1]) > 1:
        prev = result[-1]
        height = start_height + len(result)
        result.append([tree.parent(height, k // 2, prev[k], prev[k + 1]) for k in range(0, len(prev), 2)])
    return result


def interoperability(alg, signer, pk, secret_seed, roots):
    tree = TopTree(pk[:N], secret_seed)
    # Full materialization is confined to the independent path oracle.
    full = levels(tree, [tree.leaf(i) for i in range(WIDTH)], 0)
    upper = levels(tree, roots, CUT)
    require(full[CUT:] == upper and upper[-1] == [pk[N:]], 'cache disagrees with full tree or stock key')
    candidates = {}
    for i in range(WIDTH):
        ordinary = b''.join(full[h][(i >> h) ^ 1] for h in range(HEIGHT))
        lower = b''.join(full[h][(i >> h) ^ 1] for h in range(CUT))
        high = b''.join(upper[h][((i >> CUT) >> h) ^ 1] for h in range(HEIGHT - CUT))
        require(lower + high == ordinary and ordinary not in candidates, 'ambiguous or mismatched path')
        candidates[ordinary] = (i, high)
    selected = []
    with oqs.Signature(alg) as verifier:
        for n in range(4):
            message = b'Sitoshi top-tree enrollment test ' + bytes([n])
            signature = signer.sign(message)
            require(len(signature) == 7856 and verifier.verify(message, signature, pk), 'stock signature failed')
            path = signature[-N * HEIGHT:]
            require(path in candidates, 'stock top path missing from independent tree')
            i, high = candidates[path]
            rebuilt = signature[:-len(high)] + high
            require(rebuilt == signature and verifier.verify(message, rebuilt, pk), 'rebuilt path failed stock verification')
            damaged = rebuilt[:-1] + bytes([rebuilt[-1] ^ 1])
            require(not verifier.verify(message, damaged, pk), 'changed upper path accepted')
            selected.append(i)
    return selected


def run_key(alg):
    with oqs.Signature(alg) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
        require(len(pk) == 32 and len(sk) == 64 and sk[2*N:] == pk, 'unexpected key layout')
        timings = []
        expected = {5: WIDTH * 35, 0: WIDTH * 35 * 15, 1: WIDTH, 2: WIDTH - 1}
        cache = None
        for order in ((False, True), (True, False)):
            row = {}
            for capture in order:
                start = time.thread_time_ns()
                root, roots, counts = generate(pk[:N], sk[:N], capture)
                elapsed = time.thread_time_ns() - start
                require(root == pk[N:] and counts == expected, 'stock root or function counts disagree')
                require(len(roots) == ((WIDTH >> CUT) if capture else 0), 'incorrect cache length')
                if capture:
                    require(cache is None or roots == cache, 'capture changed between runs')
                    cache = roots
                row['capture' if capture else 'ordinary'] = elapsed
            timings.append(row)
        indices = interoperability(alg, signer, pk, sk[:N], cache)
    return {'function_calls_each_schedule': expected, 'shared_SHA256_prefix_initializations_each': 1, 'paired_thread_ns': timings, 'stock_top_leaf_indices': indices, 'cache_B': sum(map(len, cache))}


def replay_bip84():
    path = ROOT / 'implementation/formal/redteam_bip84_paired_column_carries.py'
    proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, capture_output=True, text=True, timeout=180)
    decoder = json.JSONDecoder()
    for match in re.finditer(r'\{', proc.stdout):
        try:
            obj, _ = decoder.raw_decode(proc.stdout[match.start():])
        except ValueError:
            continue
        if not isinstance(obj, dict) or 'panels' not in obj:
            continue
        actual = [(p['terms'], p['single_column_record_B'], p['paired_column_record_B']) for p in obj['panels']]
        require(actual == [(3, 157, 93), (18, 157, 93), (66, 157, 93), (258, 158, 94)], 'T2747 replay drift')
        return actual
    raise RuntimeError('missing T2747 result')


def release_hashes():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text()
    count = 0
    for pdf in sorted(RELEASES.glob('Sitoshi-PQ-BTC-v*.pdf')):
        digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
        entries = [line.split() for line in manifest.splitlines() if line.split() and Path(line.split()[-1].lstrip('*')).name == pdf.name]
        require(len(entries) == 1 and entries[0][0].lower() == digest, 'release manifest mismatch for ' + pdf.name)
        if pdf.name == 'Sitoshi-PQ-BTC-v1.3.pdf':
            require(digest == V13, 'published v1.3 digest changed')
        count += 1
    require((RELEASES / 'Sitoshi-PQ-BTC-v1.3.pdf').is_file() and count == 13, 'unexpected release inventory for v1.3 sprint')
    return count


def archive(section):
    before = DRAFT.read_bytes()
    encoded = section.encode('utf-8')
    if MARKER.encode() in before:
        require(encoded in before, 'existing archive section differs')
        return 'section already archived'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as work:
        # Keep the source beside the real draft so relative Typst includes still resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            staged = Path(f.name)
        try:
            staged.write_bytes(before.rstrip(b'\r\n') + b'\n\n' + encoded + b'\n')
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(work) / 'draft.pdf')], cwd=ROOT, check=True, timeout=240)
            require(DRAFT.read_bytes() == before, 'draft changed during compilation')
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'draft compiled and section archived'


def main():
    alg = mechanism()
    proofs = formal_indices()
    if hasattr(os, 'sched_getaffinity'):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    keys = [run_key(alg) for _ in range(2)]
    replay = replay_bip84()
    hashes = release_hashes()
    section = '\n'.join([MARKER, '== SLH-DSA-128s signing cache at key generation', 'T2753 measured a median saving of 121.3 ms across four paired signing runs with a 512-byte public cache. That experiment built the cache after stock key generation and estimated that two signatures repaid enrollment CPU.', '', 'A wallet implementing SHA2-128s key generation can retain the 32 public nodes at height four as its top Merkle tree is built. For two independently generated liboqs keys, the reference traversal reproduced the stock root with and without capture. Each traversal made 17,920 secret-element derivations, 268,800 chain steps, 512 WOTS public-key compressions and 511 internal-node hashes. Capture added 512 bytes of public output and zero hash calls in that traversal. A wallet using an opaque stock key-generation API still needs a way to obtain those intermediate nodes.', '', 'For each key, all 512 upper authentication paths matched the full-tree reference. Eight stock signatures retained their exact bytes after upper-path reconstruction, and stock verification rejected a changed upper path in every case. This establishes key and signature compatibility on the Core host. Physical signer RAM, persistent-write latency and leakage remain open.', '', 'For SIT-BIP-0501, the independent T2747 replay reproduced the 94-byte paired-column record at 258 terms. This measures the private arithmetic record. The complete seed proof and its verification cost remain open.'])
    draft = archive(section)
    deltas = [row['capture'] - row['ordinary'] for k in keys for row in k['paired_thread_ns']]
    print(json.dumps({'status': 'verified', 'algorithm': alg, 'z3_unsat': proofs, 'key_runs': keys, 'median_paired_capture_minus_ordinary_thread_ns': statistics.median(deltas), 'all_path_comparisons': len(keys) * WIDTH, 'stock_signature_reconstructions': sum(len(k['stock_top_leaf_indices']) for k in keys), 'T2747_replay': replay, 'public_pdf_hashes_checked': hashes, 'draft': draft, 'scope': 'Reference top-tree CPU and optional public cache capture. Native keygen timing, flash writes and physical wallet RAM are unmeasured.'}))


if __name__ == '__main__':
    main()
