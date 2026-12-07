import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARKER = '// release-slh128s-indexed-paths-to-cut-v1'


def require(test, message):
    if not test:
        raise ValueError(message)


def prove(label, violation):
    solver = z3.Solver()
    solver.set(timeout=20000)
    solver.add(violation)
    result = solver.check()
    require(result == z3.unsat, f'{label}: {result}')
    return label


def formal_bounds():
    source, target = z3.BitVecs('source target', 9)
    covers = z3.Or(*[(z3.LShR(source, h) ^ 1) == z3.LShR(target, h) for h in range(5)])
    same_region = z3.LShR(source, 5) == z3.LShR(target, 5)
    proofs = [prove('usable sibling covers exactly a different leaf in the same region',
                    covers != z3.And(same_region, source != target))]
    k, present = z3.Ints('distinct_indices target_present')
    domain = z3.And(k >= 0, k <= 32, present >= 0, present <= 1, present <= k, k - present <= 31)
    proofs.append(prove('uncovered leaf has no other distinct source', z3.And(domain,
        (k - present == 0) != z3.Or(k == 0, z3.And(k == 1, present == 1)))))
    # A present target has k-1 other sources. An absent target has k.
    missing = z3.If(k == 1, k, 0) + z3.If(k == 0, 32 - k, 0)
    proofs.append(prove('exact number of uncovered leaves', z3.And(k >= 0, k <= 32,
        missing != z3.If(k == 0, 32, z3.If(k == 1, 1, 0)))))
    return proofs


class TopTree:
    def __init__(self, public_seed, secret_seed):
        self.prefix = hashlib.sha256(public_seed + bytes(48))
        self.secret_seed = secret_seed

    def digest(self, kind, a, b, c, data):
        # Compressed SHA2 address for top XMSS layer 6, tree number 0.
        address = bytes([6]) + bytes(8) + bytes([kind]) + b''.join(v.to_bytes(4, 'big') for v in (a, b, c))
        state = self.prefix.copy()
        state.update(address + data)
        return state.digest()[:16]

    def leaf(self, index):
        ends = bytearray()
        for chain in range(35):
            value = self.digest(5, index, chain, 0, self.secret_seed)
            for step in range(15):
                value = self.digest(0, index, chain, step, value)
            ends.extend(value)
        return self.digest(1, index, 0, 0, ends)

    def parent(self, height, index, left, right):
        return self.digest(2, 0, height, index, left + right)


def up(tree, row, height):
    return [tree.parent(height, i, row[2*i], row[2*i+1]) for i in range(len(row)//2)]


def full_reference(tree, public_root):
    rows = [[tree.leaf(i) for i in range(512)]]
    for height in range(1, 10):
        rows.append(up(tree, rows[-1], height))
    require(rows[9] == [public_root], 'independent top tree disagrees with stock public key')
    return rows


def indexed_record(rows, index):
    return index, tuple(rows[h][(index >> h) ^ 1] for h in range(9))


def recover(tree, records, public_root):
    # Only heights 0..4 open nodes at or below the desired cut. A root
    # above the cut cannot be expanded into its children by hashing forward.
    supplied = {}
    for index, path in records:
        require(0 <= index < 512 and len(path) == 9 and all(len(v) == 16 for v in path), 'malformed path')
        for h, value in enumerate(path[:5]):
            address = h, (index >> h) ^ 1
            require(supplied.setdefault(address, value) == value, 'conflicting path nodes')
    regenerated = 0

    def resolve(h, i):
        nonlocal regenerated
        if (h, i) in supplied:
            return supplied[h, i]
        if h == 0:
            regenerated += 1
            return tree.leaf(i)
        return tree.parent(h, i, resolve(h-1, 2*i), resolve(h-1, 2*i+1))

    cut = [resolve(4, i) for i in range(32)]
    row = cut
    for height in range(5, 10):
        row = up(tree, row, height)
    require(row == [public_root], 'reconstructed cache fails public-root check')
    return b''.join(cut), regenerated


def predicted(records):
    regions = [set() for _ in range(16)]
    for index, _ in records:
        regions[index >> 5].add(index)
    return sum(32 if not group else int(len(group) == 1) for group in regions)


def stock_panels():
    enabled = oqs.get_enabled_sig_mechanisms()
    names = [s for s in enabled if re.sub('[^a-z0-9]', '', s.lower()) in
             ('slhdsapuresha2128s', 'slhdsasha2128s')]
    require(names, 'stock pure SLH-DSA-SHA2-128s unavailable')
    panels = []
    with oqs.Signature(names[0]) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
        require(len(pk) == 32 and len(sk) == 64 and sk[32:] == pk, 'unexpected stock key format')
        tree = TopTree(pk[:16], sk[:16])
        rows = full_reference(tree, pk[16:])
        expected = b''.join(rows[4])
        require(len(expected) == 512, 'wrong cut size')

        def check(label, records, fixed=None):
            cache, actual = recover(tree, records, pk[16:])
            require(cache == expected and actual == predicted(records), label)
            if fixed is not None:
                require(actual == fixed, label + ' fixed count')
            panels.append({'panel': label, 'records': len(records), 'distinct_indices': len(set(i for i, _ in records)),
                           'regenerated_WOTS_leaves': actual})

        def fixture(label, indices, fixed):
            check(label, [indexed_record(rows, i) for i in indices], fixed)

        fixture('no history', [], 512)
        fixture('one prior index', [7], 481)
        fixture('same index twice', [7, 7], 481)
        fixture('two indices on same side', [7, 6], 480)
        fixture('two indices on opposite sides', [7, 31], 480)
        fixture('one index in every region', list(range(0, 512, 32)), 16)
        fixture('two indices in every region', [32*g+j for g in range(16) for j in (0, 1)], 0)

        # The importer consumes indexed wallet records. Use the independent
        # full-tree oracle only to label genuine signature paths in this test.
        labels = {indexed_record(rows, i)[1]: i for i in range(512)}
        require(len(labels) == 512, 'ambiguous fixture path')
        history = []
        for i in range(8):
            message = b'Sitoshi prior payment path test ' + bytes([i])
            sig = signer.sign(message)
            require(len(sig) == 7856 and signer.verify(message, sig, pk), 'stock signature failed')
            tail = sig[-144:]
            path = tuple(tail[j:j+16] for j in range(0, 144, 16))
            require(path in labels, 'stock top authentication path differs from reference')
            history.append((labels[path], path))
        check('eight stock payments', history)
        check('same payments in reverse order', list(reversed(history)))
        index, path = history[0]
        bad = list(path)
        bad[4] = bytes([bad[4][0] ^ 1]) + bad[4][1:]
        try:
            recover(tree, [(index, bad)], pk[16:])
        except ValueError as error:
            require(str(error) == 'reconstructed cache fails public-root check', 'wrong rejection')
        else:
            raise ValueError('accepted a changed cut root')
    return names[0], panels


def replay():
    prior = ROOT / 'implementation/formal/release_slh128s_keygen_cache_capture_z3.py'
    run = subprocess.run([sys.executable, str(prior)], cwd=ROOT, capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError((run.stdout + run.stderr)[-3000:])
    for line in run.stdout.splitlines():
        try:
            data = json.loads(line)
        except ValueError:
            continue
        if isinstance(data, dict) and data.get('all_path_comparisons') == 1024:
            require(data.get('stock_signature_reconstructions') == 8, 'T2761 signature replay')
            require(data.get('T2747_replay') == [[3,157,93],[18,157,93],[66,157,93],[258,158,94]],
                    'SIT-BIP-0501 private carry record replay')
            return {'T2761_paths': 1024, 'T2761_stock_signatures': 8, 'T2747_private_records': data['T2747_replay']}
    raise ValueError('T2761 did not emit its expected replay receipt')


def archive():
    releases = ROOT / 'specs/releases'
    manifest = (releases / 'SHA256SUMS.txt').read_text()
    pdfs = sorted(releases.glob('Sitoshi-PQ-BTC-v*.pdf'))
    for pdf in pdfs:
        digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
        require(any(pdf.name in line.split('*')[-1] and digest in line.split() for line in manifest.splitlines()),
                'release manifest mismatch for ' + pdf.name)
    require(len(pdfs) == 13 and hashlib.sha256((releases / 'Sitoshi-PQ-BTC-v1.3.pdf').read_bytes()).hexdigest() == PUBLIC_HASH,
            'public release baseline changed')
    section = '''

// release-slh128s-indexed-paths-to-cut-v1
= Restoring the SLH-DSA-128s signing cache from indexed payment paths

A wallet can rebuild the 512-byte top-tree cache from its seed and indexed authentication paths retained from earlier payments. Divide the 512 leaves into 16 regions of 32 leaves. Within each region, count distinct prior leaf indices. An empty region requires 32 WOTS+ leaf computations. A region with one prior index requires one. Two different indices supply enough sibling hashes to recover both cache roots using public hashes alone, even when the indices are adjacent. Repeated use of the same index adds no coverage. Hash all 32 recovered roots up to the public key before accepting the cache.

The RunPod verifier compared each reconstructed table with a full tree derived from a stock key. Sixteen fixture records, one in each region, required 16 leaf computations. Thirty-two fixture records, two distinct indices per region, required zero. Eight stock signatures supplied a separate payment-history test. These counts assume indexed paths are available and count regenerated WOTS+ leaves. Retrieving the records, computing internal hashes, and checking the public root still take work. T2761 separately reproduced 1,024 paths across two keys and eight stock signature reconstructions during key-generation cache capture.

For SIT-BIP-0501, T2760 confirmed the three-deposit grouped payout at 1,594 WU versus 1,766 WU for three owner outputs. Both schedules delivered 2,010,000 and 1,020,000 sat to the same two owners with a 4,500 sat sponsor fee. Stock Core confirmed the P2TR control destinations. Enforcement of a post-quantum destination remains open.

The R6.5 veto remains open. T2759 reconstructed the reported ratios for T-005 shards 123, 125, 127, 128 and 129 and obtained zero first-connection CPU measurements from those expressions. The release gate still requires paired candidate and honest block measurements from the same parent.
'''
    before = DRAFT.read_bytes()
    if MARKER.encode() in before:
        require(section.encode() in before, 'existing archival passage differs')
        return 'already archived'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        # Keep the temporary source beside the draft for relative Typst imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(before + section.encode())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp)/'check.pdf')],
                           cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == before, 'draft changed during compilation')
            candidate.chmod(DRAFT.stat().st_mode)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    proofs = formal_bounds()
    algorithm, panels = stock_panels()
    earlier = replay()
    draft = archive()
    print(json.dumps({'status': 'verified', 'algorithm': algorithm, 'unsat': proofs, 'panels': panels,
                      'existing_benchmarks': earlier, 'draft': draft, 'public_v1_3_sha256': PUBLIC_HASH,
                      'scope': 'Indexed paths, forward tree hashing and regenerated WOTS+ leaves. Physical signer timing, RAM and record retrieval are unmeasured.'}))


if __name__ == '__main__':
    main()
