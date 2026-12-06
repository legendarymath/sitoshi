'''Verify the uniform Merkle cut omitted from the Turn 1490 panel.

Run without arguments for a read-only replay. --archive also compiles and
installs the checked Typst addition. No public PDF is generated.
'''
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
HEIGHT = 20
PAIRS = 1 << HEIGHT
OWNERS = 12
QUERIES = 81
DIGEST = 32
UPLOAD_CAP = 4 << 20
HEADER = struct.Struct('>BHHI')
# Turn 1490 RunPod stdout, selected_opening_B and selected_extra_opening_vs_depth_zero_B.
OBSERVED_FOUR = 178249
OBSERVED_EXTRA = 114048


def require(condition, message):
    if not condition:
        raise ValueError(message)


def h(data):
    return hashlib.sha256(data).digest()


def parent(left, right):
    return h(b'N' + left + right)


def upload(depth):
    return DIGEST * (PAIRS >> depth)


def missing_counts(positions):
    active = set(positions)
    counts = []
    for _ in range(HEIGHT):
        counts.append(len({i ^ 1 for i in active} - active))
        active = {i >> 1 for i in active}
    return counts


def wire_size(counts, depth):
    # Each opened pair carries two eight-byte values and a sixteen-byte salt.
    return HEADER.size + DIGEST + 32 * QUERIES * OWNERS + DIGEST * (OWNERS * sum(counts[:depth]) + sum(counts[depth:]))


def check(solver, condition, expected, name):
    solver.push()
    solver.add(condition)
    result = solver.check()
    solver.pop()
    require(result == expected, f'{name}: {result}, expected {expected}')
    return str(result)


def reverse_bits(i):
    return int(f'{i:0{HEIGHT}b}'[::-1], 2)


def cut_proof():
    # a[l] is the number of nodes touched by queries at level l. Every active
    # parent has two children. Exactly 2*a[l+1]-a[l] sibling digests are sent.
    a = z3.IntVector('active', HEIGHT + 1)
    s = z3.Solver()
    s.add(a[0] == QUERIES, a[HEIGHT] == 1)
    for level in range(HEIGHT):
        s.add(a[level + 1] >= 1, a[level + 1] <= a[level], a[level] <= 2 * a[level + 1], a[level] <= PAIRS >> level)
    missing = [2 * a[i + 1] - a[i] for i in range(HEIGHT)]
    def size(depth):
        return HEADER.size + DIGEST + 32 * OWNERS * QUERIES + DIGEST * (OWNERS * sum(missing[:depth]) + sum(missing[depth:]))
    depth = min(d for d in range(HEIGHT + 1) if upload(d) <= UPLOAD_CAP)
    require(depth == 3 and upload(depth) == UPLOAD_CAP and upload(2) == 2 * UPLOAD_CAP, 'upload threshold')
    feasible = range(depth, HEIGHT + 1)
    checks = {'cheaper_feasible_uniform_cut': check(s, z3.Or(*[size(d) < size(depth) for d in feasible]), z3.unsat, 'uniform cut optimum')}
    worst_positions = [reverse_bits(i) for i in range(QUERIES)]
    ceiling = wire_size(missing_counts(worst_positions), depth)
    checks['above_ceiling'] = check(s, size(depth) > ceiling, z3.unsat, 'ceiling')
    checks['ceiling_reachable_in_model'] = check(s, size(depth) == ceiling, z3.sat, 'attainment')
    # Every one of the first four levels contributed the maximum possible 81
    # missing siblings. The aggregate delta suffices to recover the omitted cut.
    s.add(size(4) == OBSERVED_FOUR, size(4) - size(0) == OBSERVED_EXTRA)
    checks['published_ledger_consistent'] = check(s, True, z3.sat, 'nonvacuous ledger')
    inferred = OBSERVED_FOUR - DIGEST * (OWNERS - 1) * QUERIES
    checks['other_depth_three_size_on_published_ledger'] = check(s, size(depth) != inferred, z3.unsat, 'Turn 1490 inference')
    require(inferred == 149737, 'published ledger depth-three replay')
    return {'depth': depth, 'upload_per_wallet_B': upload(depth), 'turn1490_inferred_B': inferred, 'ceiling_B': ceiling, 'z3': checks}


def external_slh_replay():
    # SLH-DSA-SHA2-128s WOTS+ uses 32 message nibbles and three checksum
    # nibbles. The verifier hashes each encoded digit through step 15.
    ds = z3.IntVector('msg_digit', 32)
    hi, mid, lo = z3.Ints('checksum_hi checksum_mid checksum_lo')
    s = z3.Solver()
    for digit in [*ds, hi, mid, lo]:
        s.add(digit >= 0, digit <= 15)
    s.add(256 * hi + 16 * mid + lo == 480 - z3.Sum(ds))
    work = 525 - z3.Sum(ds) - hi - mid - lo
    return {name: check(s, expr, expected, name) for name, expr, expected in [
        ('outside_chain_step_interval', z3.Or(work < 45, work > 510), z3.unsat),
        ('off_fifteen_step_grid', work % 15 != 0, z3.unsat),
        ('minimum_attained', work == 45, z3.sat), ('maximum_attained', work == 510, z3.sat)]}


def levels(entries, default, depth):
    '''Sparse representation of a complete binary tree on a public fixture.'''
    out = [(entries, default)]
    for _ in range(depth):
        parents = {i >> 1 for i in entries}
        entries = {p: parent(entries.get(2*p, default), entries.get(2*p+1, default)) for p in parents}
        default = parent(default, default)
        out.append((entries, default))
    return out


def get(layer, index):
    entries, default = layer
    return entries.get(index, default)


def pair_leaf(owner, payload):
    return h(b'P' + owner.to_bytes(2, 'big') + payload)


def bundle(roots):
    return h(b'B' + b''.join(roots))


def fixture():
    # Fixed before selecting queries. Repeated public defaults keep a 2^20-pair
    # test cheap. The explicit wire always includes every required sibling.
    rng = random.Random(5011491)
    changed = sorted(set(range(96)) | set(rng.sample(range(PAIRS), 256)))
    return [{i: h(struct.pack('>HI', owner, i)) for i in changed} for owner in range(OWNERS)]


def trees(payloads, depth):
    local = [levels({i: pair_leaf(j, p) for i, p in rows.items()}, pair_leaf(j, bytes(32)), depth) for j, rows in enumerate(payloads)]
    indices = set().union(*(tree[-1][0].keys() for tree in local))
    common = levels({i: bundle(get(tree[-1], i) for tree in local) for i in indices}, bundle(tree[-1][1] for tree in local), HEIGHT - depth)
    return local, common


def siblings(tree, queries):
    active = set(queries)
    result = bytearray()
    for layer in tree[:-1]:
        for i in sorted({i ^ 1 for i in active} - active):
            result.extend(get(layer, i))
        active = {i >> 1 for i in active}
    return result


def encode(payloads, local, common, positions, depth):
    root = get(common[-1], 0)
    data = bytearray(HEADER.pack(depth, OWNERS, QUERIES, PAIRS) + root)
    for owner in range(OWNERS):
        for i in positions:
            data.extend(payloads[owner].get(i, bytes(32)))
    for tree in local:
        data.extend(siblings(tree, positions))
    data.extend(siblings(common, {i >> depth for i in positions}))
    return bytes(data), root


def verify(data, expected_root, positions, depth):
    # The query list and root arrive independently from the transcript.
    if len(positions) != QUERIES or sorted(set(positions)) != positions or positions[0] < 0 or positions[-1] >= PAIRS:
        return False
    at = 0
    def read(n):
        nonlocal at
        end = at + n
        if end > len(data):
            raise EOFError
        part = data[at:end]
        at = end
        return part
    def fold(active, count):
        for _ in range(count):
            result = {}
            for p in sorted({i // 2 for i in active}):
                left, right = 2*p, 2*p+1
                result[p] = parent(active[left] if left in active else read(DIGEST), active[right] if right in active else read(DIGEST))
            active = result
        return active
    try:
        if HEADER.unpack(read(HEADER.size)) != (depth, OWNERS, QUERIES, PAIRS) or read(DIGEST) != expected_root:
            return False
        owners = [{i: pair_leaf(j, read(32)) for i in positions} for j in range(OWNERS)]
        cuts = [fold(active, depth) for active in owners]
        joint = {i: bundle(cut[i] for cut in cuts) for i in cuts[0]}
        top = fold(joint, HEIGHT - depth)
        return at == len(data) and top == {0: expected_root}
    except EOFError:
        return False


def serialize_panels(proof):
    payloads = fixture()
    rng = random.Random(149103)
    queries = {'worst': sorted(reverse_bits(i) for i in range(QUERIES)), 'uniform': sorted(rng.sample(range(PAIRS), QUERIES)), 'clustered': list(range(QUERIES))}
    results = {}
    for depth in (3, 4):
        local, common = trees(payloads, depth)
        for label, positions in queries.items():
            data, root = encode(payloads, local, common, positions, depth)
            require(verify(data, root, positions, depth), 'independent wire reader')
            require(len(data) == wire_size(missing_counts(positions), depth), 'serialized size disagrees with path count')
            require(not verify(data[:-1], root, positions, depth) and not verify(data + bytes(1), root, positions, depth), 'wire length controls')
            changed = bytearray(data)
            changed[HEADER.size + DIGEST] ^= 1
            require(not verify(changed, root, positions, depth), 'payload mutation accepted')
            require(not verify(data, bytes(DIGEST), positions, depth), 'external root ignored')
            results[f'{label}_d{depth}'] = {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}
    require(results['worst_d3']['bytes'] == proof['ceiling_B'], 'missing constructive worst case')
    return results


def release_hashes():
    folder = ROOT / 'specs/releases'
    recorded = {}
    for line in (folder / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        m = re.fullmatch(r'([0-9a-fA-F]{64})\s+\*?(.+)', line.strip())
        require(m is not None, 'malformed SHA256SUMS entry')
        name = Path(m[2]).name
        require(name not in recorded, 'duplicate release manifest entry')
        digest = hashlib.sha256((folder / name).read_bytes()).hexdigest()
        require(digest == m[1].lower(), f'release digest mismatch for {name}')
        recorded[name] = digest
    require(set(recorded) == {p.name for p in folder.glob('*.pdf')} and 'Sitoshi-PQ-BTC-v0.7.pdf' in recorded, 'incomplete release manifest')
    return recorded


def archive(proof):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// sr1-uniform-cut-certificate-v1'
    original = path.read_bytes()
    addition = f'''\n\n{marker}
== Recovery openings under a wallet upload limit

Turn 1490 selected a 178,249-byte opening at local tree depth four. In its uniform binary layout, each wallet can use depth three and upload exactly 4,194,304 bytes of roots. The published depth-zero and depth-four measurements determine a depth-three opening of 149,737 bytes on those query positions. This figure is inferred from the two measured endpoints. Moving each of the first four levels into the local trees added 81 sibling hashes for each of the 11 additional owners.

For 12 owners and any 81 distinct antipodal pairs in the 2,097,152-row domain, the depth-three opening is at most {proof['ceiling_B']:,} bytes under this framing. A separately serialized public fixture attains the bound. It includes the header, commitment, opened pairs, salts and sibling hashes. It excludes the remaining proof components and transport. The test establishes no witness privacy or signing-device timing result.

Turn 1488 tested fresh commitments and masks on retry. Independent Red-Team clearance of SR1-F26 remains pending in the council record for this checkpoint. The 30 KiB complete private proof target remains open.

At the same checkpoint, SIT-BIP-0412 R6.1 is adopted. Turn 1485 recorded 6,744 accepted transactions among 200,000 fuzz cases, zero independent-validator mismatches and a maximum of 1,497 WU (375 vB). SIT-BIP-0413 R8.12.2 remains under review. Turn 1480 recorded fresh issuance in 300 of 300 histories at both unpaid-invoice burst sizes, with 84,887 hand-out resets across the reset panels and zero modeled key reuses or stranded coins.

Turn 1486 measured the cost of keeping the ML-DSA signer offline after payment selection. From a pool of 1,024 payments, the pre-signed manifest added 39 WU for all payments, 71 WU with one deferred, 16,425 WU for a scattered quarter and 361 WU for one payment, each against a fresh signature over the same selection.
'''.encode('utf-8')
    if marker.encode() in original:
        require(addition.strip() in original, 'existing archive entry differs')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(original + addition)
        shutil.copymode(path, candidate)
        with tempfile.TemporaryDirectory() as work:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(work) / 'private.pdf')], cwd=ROOT, check=True)
        require(path.read_bytes() == original, 'archival source changed during verification')
        os.replace(candidate, path)
    finally:
        candidate.unlink(missing_ok=True)
    return 'compiled and recorded'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proof = cut_proof()
    report = {'uniform_cut': proof, 'independent_serializations': serialize_panels(proof), 'external_SLH_WOTS': external_slh_replay(), 'release_sha256': release_hashes(), 'z3_version': z3.get_version_string(), 'scope': 'Fixed uniform cut, fixed-size digests and independent public fixtures. The 149737-byte Turn 1490 figure is inferred. No complete proof, timing, or privacy claim.'}
    if args.archive:
        report['private_archive'] = archive(proof)
    print(json.dumps(dict(status='PASS', **report), sort_keys=True))


if __name__ == '__main__':
    main()
