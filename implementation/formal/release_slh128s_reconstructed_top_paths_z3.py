"""Reconstruct SHA2-128s top authentication paths from a shared relay frame.

The receiver already has ordered public keys and messages. Mode 0 copies stock
signatures. Mode 1 sends their prefixes, then literal nodes in (key,height,index)
order. The encoder selects mode 1 only if smaller and lossless. Signatures
restored by either mode still go through ordinary signature verification.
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

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
SCHEME = 'SLH_DSA_PURE_SHA2_128S'
HEIGHT, WIDTH, SIG = 9, 16, 7856
PREFIX = SIG - HEIGHT * WIDTH
MARK = '// release-slh128s-reconstructed-top-paths-v1'


def require(test, label):
    if not test:
        raise ValueError(label)


def sha(data):
    return hashlib.sha256(data).digest()


def top_leaf(pk, msg, prefix):
    # FIPS 205 pure signing with empty context. H_msg outputs 21 FORS bytes,
    # 7 tree bytes (54 useful bits), then 2 leaf bytes. The top tree uses
    # the most significant nine of those 54 tree bits.
    r = prefix[:WIDTH]
    inner = sha(r + pk + b'\x00\x00' + msg)
    first_mgf_block = sha(r + pk[:WIDTH] + inner + bytes(4))
    return (int.from_bytes(first_mgf_block[21:28], 'big') >> 45) & 511


def parent(pk, height, index, left, right):
    # Compressed SHA2 address: layer 6, tree 0, TREE type 2, zero padding,
    # parent height, parent index. pk begins with the 16-byte public seed.
    address = b'\x06' + bytes(8) + b'\x02' + bytes(4)
    address += height.to_bytes(4, 'big') + index.to_bytes(4, 'big')
    return sha(pk[:WIDTH] + bytes(48) + address + left + right)[:WIDTH]


def layout(leaves, height=HEIGHT):
    occupied = {}
    for leaf in set(leaves):
        for level in range(height + 1):
            node = (level, leaf >> level)
            occupied[node] = occupied.get(node, 0) + 1
    requested = {(level, index ^ 1) for level, index in occupied if level < height}
    literals = sorted(node for node in requested if occupied.get(node, 0) < 2)
    return sorted(occupied), requested, literals


def groups(keys, msgs, prefixes):
    require(len(keys) == len(msgs) == len(prefixes) and len(keys) > 0, 'batch shape')
    result = {}
    for pos, (pk, msg, prefix) in enumerate(zip(keys, msgs, prefixes)):
        require(len(pk) == 32 and len(prefix) == PREFIX, 'stock field size')
        result.setdefault(pk, []).append((pos, top_leaf(pk, msg, prefix)))
    return sorted(result.items())


def decode(keys, msgs, frame):
    n = len(keys)
    require(n and len(msgs) == n and frame, 'empty or inconsistent frame')
    if frame[0] == 0:
        require(len(frame) == 1 + n * SIG, 'raw frame length')
        return [frame[1+i*SIG:1+(i+1)*SIG] for i in range(n)]
    require(frame[0] == 1 and len(frame) >= 1+n*PREFIX, 'compressed header')
    prefixes = [frame[1+i*PREFIX:1+(i+1)*PREFIX] for i in range(n)]
    restored = list(prefixes)
    cursor = 1 + n * PREFIX
    for pk, rows in groups(keys, msgs, prefixes):
        occupied, requested, literals = layout(leaf for _, leaf in rows)
        require(cursor + WIDTH * len(literals) <= len(frame), 'missing literal')
        nodes = {}
        for node in literals:
            nodes[node] = frame[cursor:cursor+WIDTH]
            cursor += WIDTH
        for level, index in occupied:
            if level == 0 or level == HEIGHT or (level, index) in nodes:
                continue
            left = nodes.get((level-1, 2*index))
            right = nodes.get((level-1, 2*index+1))
            if left is not None and right is not None:
                nodes[level, index] = parent(pk, level, index, left, right)
        require(requested <= nodes.keys(), 'incomplete top tree')
        for pos, leaf in rows:
            restored[pos] += b''.join(nodes[level, (leaf >> level) ^ 1] for level in range(HEIGHT))
    require(cursor == len(frame), 'extra literal')
    return restored


def encode(keys, msgs, signatures):
    raw = b'\x00' + b''.join(signatures)
    require(all(len(sig) == SIG for sig in signatures), 'stock signature size')
    prefixes = [sig[:PREFIX] for sig in signatures]
    parts = [b'\x01', *prefixes]
    distinct_only = 1 + len(keys) * PREFIX
    for _, rows in groups(keys, msgs, prefixes):
        _, requested, literals = layout(leaf for _, leaf in rows)
        distinct_only += WIDTH * len(requested)
        observed = {}
        for pos, leaf in rows:
            tail = signatures[pos][PREFIX:]
            for level in range(HEIGHT):
                node = level, (leaf >> level) ^ 1
                value = tail[level*WIDTH:(level+1)*WIDTH]
                if observed.setdefault(node, value) != value:
                    return raw, len(raw)
        parts.extend(observed[node] for node in literals)
    candidate = b''.join(parts)
    if len(candidate) < len(raw) and decode(keys, msgs, candidate) == signatures:
        return candidate, distinct_only
    return raw, distinct_only


def proof(n):
    # a[h] counts occupied subtrees at height h. Empty siblings number
    # sum(2*a[h+1]-a[h]). For k>1, every distinct leaf contributes exactly
    # one demanded singleton: its side of its first branching ancestor.
    # All demanded subtrees with >=2 leaves can be hashed from a branch:
    # both children there are requested, and the path upward has its siblings.
    a = z3.Ints(' '.join(f'a{n}_{h}' for h in range(HEIGHT+1)))
    solver = z3.Solver()
    solver.add(a[0] >= 1, a[0] <= n, a[-1] == 1)
    for h in range(HEIGHT):
        solver.add(a[h+1] <= a[h], a[h] <= 2*a[h+1])
    empty = sum(2*a[h+1] - a[h] for h in range(HEIGHT))
    literals = empty + z3.If(a[0] == 1, 0, a[0])
    k = min(n, 1 << HEIGHT)
    spread = [i * (1 << HEIGHT) // k for i in range(k)]
    limit = len(layout(spread)[2])
    solver.add(literals > limit)
    require(solver.check() == z3.unsat, 'literal-count upper bound')
    saving = (n*HEIGHT-limit)*WIDTH
    require(saving == {16:768, 64:5120, 256:28672, 1024:139264}[n], 'published arithmetic')
    return {'max_literal_nodes':limit, 'min_saved_bytes':saving, 'larger_count':'unsat', 'attained_in_index_model':True}


def exhaustive_small_trees():
    # Check the count identity and reconstruction invariant independently
    # for every nonempty subset of an eight-leaf tree using concrete hashes.
    pk = bytes(range(32))
    tree = {(0,i):sha(bytes([i]))[:WIDTH] for i in range(8)}
    for h in range(1,4):
        for i in range(8 >> h):
            tree[h,i] = parent(pk,h,i,tree[h-1,2*i],tree[h-1,2*i+1])
    for mask in range(1,256):
        leaves = [i for i in range(8) if mask & (1 << i)]
        occupied, requested, literals = layout(leaves,3)
        sizes = [len({i >> h for i in leaves}) for h in range(4)]
        expected = sum(2*b-a for a,b in zip(sizes,sizes[1:]))
        expected += len(leaves) if len(leaves)>1 else 0
        require(len(literals) == expected, 'small-tree count')
        known = {node:tree[node] for node in literals}
        for h,i in occupied:
            if h and (h-1,2*i) in known and (h-1,2*i+1) in known:
                known[h,i] = parent(pk,h,i,known[h-1,2*i],known[h-1,2*i+1])
        require(all(known.get(node) == tree[node] for node in requested), 'small-tree reconstruction')


def panel(keys, msgs, sigs, verifier, minimum, raw_control=False):
    frame, distinct_bytes = encode(keys,msgs,sigs)
    restored = decode(keys,msgs,frame)
    require(restored == sigs, 'byte-for-byte restoration')
    require(all(verifier.verify(msg,sig,pk) for pk,msg,sig in zip(keys,msgs,restored)), 'stock verification')
    for bad in (frame[:-1],frame+b'\x00'):
        try:
            decode(keys,msgs,bad)
        except ValueError:
            continue
        raise ValueError('non-exact frame length accepted')
    saved = 1 + len(keys)*SIG - len(frame)
    require(saved >= minimum, 'fixture missed guaranteed saving')
    if raw_control:
        require(frame[0] == 0 and saved == 0, 'independent-key control')
    return {'frame_bytes':len(frame), 'saved_bytes':saved, 'distinct_node_frame_bytes':distinct_bytes, 'stock_verified':len(keys), 'mode':frame[0], 'fixture_sha256':sha(b''.join(keys)+b''.join(msgs)+b''.join(sigs)).hex()}


def fixtures(bounds):
    messages = [sha(b'Sitoshi SLH payment fixture v1'+i.to_bytes(4,'big')) for i in range(64)]
    with oqs.Signature(SCHEME) as signer, oqs.Signature(SCHEME) as verifier:
        key = signer.generate_keypair()
        signatures = [signer.sign(msg) for msg in messages]
        results = {str(n):panel([key]*n,messages[:n],signatures[:n],verifier,bounds[n]['min_saved_bytes']) for n in (16,64)}
        keys, sigs = [], []
        for msg in messages[:16]:
            with oqs.Signature(SCHEME) as other:
                keys.append(other.generate_keypair())
                sigs.append(other.sign(msg))
        require(len(set(keys)) == 16, 'control keys')
        results['independent16'] = panel(keys,messages[:16],sigs,verifier,0,True)
    return results


def replay():
    pins = {
        'release_mldsa44_hint_reference_crossover_z3.py':('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c','fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
        'release_sr1h_scalar_range_prefix_deficits_z3.py':('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb','11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33')}
    for name,(source,stdout) in pins.items():
        path = FORMAL / name
        require(sha(path.read_bytes()).hex() == source, name+' source')
        run = subprocess.run([sys.executable,str(path)],cwd=ROOT,stdout=subprocess.PIPE,check=True,timeout=90)
        require(sha(run.stdout).hex() == stdout, name+' stdout')
    return pins


def archive(results):
    previous = DRAFT.read_bytes()
    if MARK.encode() in previous:
        return 'section already present'
    block = f'''\n\n{MARK}
== Reconstructing shared SLH-DSA authentication paths

Turn 1851 sent each distinct top-tree authentication node once. Its 64-payment fixture saved 5,920 relay bytes. A receiver can also rebuild internal nodes by hashing their two children with the stock tree address and public seed. For 64 signatures under one key it needs at most 256 literal 16-byte nodes for all top paths. This saves at least 5,120 bytes against the equally framed stock batch. For 16 signatures the minimum saving is 768 bytes. The bounds assume ordered keys and payment messages are already available at both ends.

The fresh 64-payment frame occupied {results['64']['frame_bytes']:,} bytes and saved {results['64']['saved_bytes']:,} bytes. Sending each distinct node once on the same fixture would have occupied {results['64']['distinct_node_frame_bytes']:,} bytes. The 16 independent keys used the raw frame of {results['independent16']['frame_bytes']:,} bytes. Every restored signature matched the original bytes and passed stock verification. The measurements cover relay bandwidth. Each on-chain input still carries its stock signature. Receiver timing and the cost of the additional tree hashes require a separate benchmark.
'''
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        candidate = Path(directory)/DRAFT.name
        # Keep relative Typst resources relative to the original draft directory.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent,suffix='.typ',delete=False) as handle:
            preview = Path(handle.name)
            handle.write(previous+block.encode('utf-8'))
        try:
            subprocess.run(['typst','compile','--root',str(ROOT),str(preview),str(candidate.with_suffix('.pdf'))],cwd=ROOT,check=True,timeout=120)
            require(DRAFT.read_bytes() == previous, 'draft changed during preview')
            shutil.copymode(DRAFT,preview)
            os.replace(preview,DRAFT)
        finally:
            preview.unlink(missing_ok=True)
    return 'added to draft'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive',action='store_true')
    args = parser.parse_args()
    require(sha((ROOT/'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf').read_bytes()).hex() == PDF_HASH,'public v0.9 digest')
    pins = replay()
    exhaustive_small_trees()
    bounds = {n:proof(n) for n in (16,64,256,1024)}
    results = fixtures(bounds)
    record = archive(results) if args.archive else 'verification only'
    print(json.dumps({'status':'PASS','scheme':SCHEME,'bounds':bounds,'fixtures':results,'small_subsets':255,'archived_replays':pins,'public_v09_sha256':PDF_HASH,'draft':record,'vote':'WORKING'},sort_keys=True))


if __name__ == '__main__':
    main()
