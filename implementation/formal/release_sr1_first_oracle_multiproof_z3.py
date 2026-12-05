"""Verify the first-oracle opening budget for a four-value binary Merkle leaf.

Run from the repository with python3 implementation/formal/release_sr1_first_oracle_multiproof_z3.py.
Pass --update-draft to render and install the archival paragraph after verification.
"""
import argparse
import hashlib
import json
import math
import os
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
HEIGHT = 16
LEAVES = 1 << HEIGHT
FIELD = (1 << 251) + 17 * (1 << 192) + 1
LEAF_BYTES = 128
HASH_BYTES = 32
CAP = 29999
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
BASELINES = (
    'implementation/formal/release_slh128s_complete_fors_floor_z3.py',
    'specs/drafts/sit_bip_0304_r5_per_check_charge_gate.py',
)
MARKER = '// release-sr1-first-oracle-multiproof-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def build_fixture():
    # A reproducible public field-value fixture. It supplies no recovery witness.
    values = []
    for index in range(LEAVES):
        raw = hashlib.shake_256(b'SR1/first-oracle/v1' + index.to_bytes(4, 'big')).digest(160)
        words = [int.from_bytes(raw[pos:pos + 40], 'big') % FIELD for pos in range(0, 160, 40)]
        values.append(b''.join(word.to_bytes(32, 'big') for word in words))
    levels = [[sha(b'L' + value) for value in values]]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([sha(b'N' + row[i] + row[i + 1]) for i in range(0, len(row), 2)])
    return values, levels


def encode(indices, values, levels):
    # Positions are already known to the verifier. Send values in index order,
    # then missing siblings in increasing index order, from leaves to root.
    active = set(indices)
    packet = bytearray(b''.join(values[i] for i in sorted(active)))
    for row in levels[:-1]:
        missing = sorted((i ^ 1) for i in active if (i ^ 1) not in active)
        for sibling in missing:
            packet.extend(row[sibling])
        active = {i // 2 for i in active}
    return bytes(packet)


def verify(indices, packet, root):
    keys = sorted(indices)
    if not keys or len(set(keys)) != len(keys) or keys[0] < 0 or keys[-1] >= LEAVES:
        return False
    cursor = 0
    row = {}
    for key in keys:
        payload = packet[cursor:cursor + LEAF_BYTES]
        if len(payload) != LEAF_BYTES:
            return False
        row[key] = sha(b'L' + payload)
        cursor += LEAF_BYTES
    for _ in range(HEIGHT):
        parents = {}
        for parent in sorted({key // 2 for key in row}):
            children = []
            for child in (2 * parent, 2 * parent + 1):
                digest = row.get(child)
                if digest is None:
                    digest = packet[cursor:cursor + HASH_BYTES]
                    if len(digest) != HASH_BYTES:
                        return False
                    cursor += HASH_BYTES
                children.append(digest)
            parents[parent] = sha(b'N' + b''.join(children))
        row = parents
    return cursor == len(packet) and row.get(0) == root


def count_hashes(indices):
    occupied = [len({i >> (HEIGHT - d) for i in indices}) for d in range(HEIGHT + 1)]
    return sum(2 * parents - children for parents, children in zip(occupied, occupied[1:]))


def exact_bounds(q):
    # At depth d, a nonempty node covers at most 2^(h-d) queried leaves.
    # The other extreme occupies every possible prefix until q is reached.
    low = 2 - q
    high = 2 - q
    for d in range(1, HEIGHT):
        capacity = 1 << (HEIGHT - d)
        low += (q + capacity - 1) // capacity
        high += min(q, 1 << d)
    n = z3.IntVector('occupied_' + str(q), HEIGHT + 1)
    check = z3.Solver()
    check.add(n[0] == 1, n[-1] == q)
    for d in range(HEIGHT):
        check.add(n[d] <= n[d + 1], n[d + 1] <= 2 * n[d])
    frontier = z3.Sum([2 * n[d] - n[d + 1] for d in range(HEIGHT)])
    check.add(z3.Or(frontier < low, frontier > high))
    require(check.check() == z3.unsat, 'Z3 did not certify both extrema')
    return low, high


def expected_hashes(q):
    # Uniform sampling without replacement. The chance of missing a prefix
    # is the fraction of q-subsets entirely outside it.
    total = math.comb(LEAVES, q)
    mean = Fraction(2 - q)
    for d in range(1, HEIGHT):
        prefixes = 1 << d
        missing = Fraction(math.comb(LEAVES - LEAVES // prefixes, q), total)
        mean += prefixes * (1 - missing)
    return mean


def measure(q, values, levels):
    low, high = exact_bounds(q)
    root = levels[-1][0]
    compact = list(range(q))
    spread = [int(format(i, '016b')[::-1], 2) for i in range(q)]
    rng = random.Random(1170000 + q)
    sizes = []
    for indices in [compact, spread] + [rng.sample(range(LEAVES), q) for _ in range(64)]:
        packet = encode(indices, values, levels)
        hashes = count_hashes(indices)
        require(low <= hashes <= high, 'occupancy bound')
        require(len(packet) == LEAF_BYTES * q + HASH_BYTES * hashes, 'wire accounting')
        require(verify(indices, packet, root), 'honest opening rejected')
        sizes.append(len(packet))
    require(count_hashes(compact) == low and count_hashes(spread) == high, 'extrema not attained')
    packet = encode(spread, values, levels)
    for pos in (0, LEAF_BYTES * q):
        damaged = bytearray(packet)
        damaged[pos] ^= 1
        require(not verify(spread, damaged, root), 'corrupted opening accepted')
    require(not verify(spread, packet[:-1], root), 'truncation accepted')
    require(not verify(spread, packet + b'\x00', root), 'trailing byte accepted')
    require(not verify(compact, packet, root), 'wrong positions accepted')
    require(not verify(spread, packet, bytes(32)), 'wrong root accepted')
    avg = LEAF_BYTES * q + HASH_BYTES * expected_hashes(q)
    return {'queries': q, 'minimum_bytes': sizes[0], 'maximum_bytes': sizes[1],
            'maximum_hash_bytes': HASH_BYTES * high, 'opened_value_bytes': LEAF_BYTES * q,
            'exact_mean_bytes_rounded': round(float(avg), 2),
            'sample_median_bytes': statistics.median(sizes[2:]),
            'sample_fits_cap': sum(size <= CAP for size in sizes[2:]),
            'sample_count': 64, 'outside_extrema_z3': 'unsat'}


def replay_baselines():
    # Some historical release scripts update their working draft. Give both
    # entry points a disposable repository tree, including their fixtures.
    results = {}
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for name in ('implementation', 'specs', 'benchmarks', 'site/data'):
            if (ROOT / name).is_dir():
                shutil.copytree(ROOT / name, work / name)
        for rel in BASELINES:
            run = subprocess.run([sys.executable, str(work / rel)], cwd=work,
                                 capture_output=True, text=True)
            if run.returncode or 'PASS' not in run.stdout:
                raise RuntimeError(rel + '\n' + (run.stdout + run.stderr)[-3000:])
            results[rel] = {'exit': run.returncode, 'source_sha256': sha((work / rel).read_bytes()).hex()}
    return results


def update_draft(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    a, b, c = rows
    section = f'''{MARKER}
== SR-1 first-oracle authentication budget

Turn 1168 measured complete Booleanity packets of 53,024, 108,480 and 190,080 bytes at 32, 75 and 150 queries. The latter two query counts come from different decoding assumptions. Seed privacy, the HMAC transition constraints and binding recovery to a Bitcoin spend remain separate obligations.

A candidate opening format packs four 32-byte field values per leaf in a binary SHA-256 tree with 65,536 leaves. The verifier receives the root and distinct query positions separately. The serialized fixture authenticates every opened byte. Counting the occupied prefixes gives the tight size range, and Z3 checks both ends against the binary branching constraints. Contiguous queries attain the minimum. Reversing the bits of consecutive indices attains the maximum.

At 32 queries the first opening ranges from {a['minimum_bytes']:,} to {a['maximum_bytes']:,} bytes. At 75 queries it ranges from {b['minimum_bytes']:,} to {b['maximum_bytes']:,} bytes, including up to {b['maximum_hash_bytes']:,} bytes of sibling hashes. At 150 queries the sibling hashes alone can occupy {c['maximum_hash_bytes']:,} bytes against the complete recovery budget of 29,999 bytes. These bounds cover one commitment in this candidate encoding. The remaining FRI rounds, Bitcoin transport and recovery checks would add further costs.

Turn 1169 measured a worst paired FE-1 reference ratio of 0.5382 on the warm x86 table, against the R5.1 limit of 1.10. The largest fixture used 256 keys. Cold-table and ARM64 evidence remain open. Turn 1171's streaming SLH-DSA signer reached the stack-watermark boundary and its submission was reverted. A 64 KiB signer profile remains unverified.
'''
    encoded = section.encode('utf-8')
    if MARKER.encode() in original:
        require(encoded in original.replace(b'\r\n', b'\n'), 'existing archival section differs')
        return 'already current'
    with tempfile.TemporaryDirectory() as output:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as fp:
            candidate = Path(fp.name)
        try:
            candidate.write_bytes(original + b'\n\n' + encoded)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(output) / 'draft.pdf')], cwd=ROOT, check=True)
            require(draft.read_bytes() == original, 'draft changed during verification')
            shutil.copymode(draft, candidate)
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(sha(public.read_bytes()).hex() == PUBLIC_SHA, 'public v0.7 digest mismatch')
    baselines = replay_baselines()
    values, levels = build_fixture()
    rows = [measure(q, values, levels) for q in (32, 75, 150)]
    repeat = encode(range(75), values, levels)
    require(repeat == encode(reversed(range(75)), values, levels), 'serialization order drift')
    draft = update_draft(rows) if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'profiles': rows,
                      'fixture_root': levels[-1][0].hex(), 'benchmark_packet_sha256': sha(repeat).hex(),
                      'existing_checks': baselines, 'draft': draft, 'public_v07_sha256': PUBLIC_SHA,
                      'scope': 'Distinct four-value leaf queries to a single commitment. Synthetic public field values. No end-to-end proof or quantum security estimate.'}, sort_keys=True))


if __name__ == '__main__':
    main()
