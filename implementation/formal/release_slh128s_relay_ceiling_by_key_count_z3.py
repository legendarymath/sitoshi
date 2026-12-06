"""Verify the fused SLH top-tree relay envelope and update the archival draft.

Run from the repository root with the Core pod's Python environment.
"""
import argparse
import ast
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BENCH = ROOT / 'implementation/crypto/slh128s_fused_top_tree_payment_verify.py'
ARCHIVE = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
ARCHIVE_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
PAYMENTS, HEIGHT, NODE_BYTES, SIG_BYTES = 64, 9, 16, 7856
BODY = 1 + PAYMENTS * (SIG_BYTES - HEIGHT * NODE_BYTES)
RAW = 1 + PAYMENTS * SIG_BYTES


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def frontier_limit(keys, minimum=min):
    # Sum of missing children telescopes to twice the roots, plus internal
    # occupied nodes, minus occupied leaves. Maximize with 64 distinct leaves.
    return 2 * keys + sum(minimum(keys * 2**d, PAYMENTS) for d in range(1, HEIGHT)) - PAYMENTS


def formal():
    keys = z3.Int('keys')
    occupied = [z3.Int('occupied_%d' % d) for d in range(HEIGHT + 1)]
    solver = z3.Solver()
    solver.add(keys >= 1, keys <= PAYMENTS, occupied[0] == keys, occupied[-1] <= PAYMENTS)
    for parent, child in zip(occupied, occupied[1:]):
        solver.add(parent <= child, child <= 2 * parent)
    sent = sum(2 * parent - child for parent, child in zip(occupied, occupied[1:]))
    limit = frontier_limit(keys, lambda a, b: z3.If(a <= b, a, b))
    require(solver.check() == z3.sat, 'empty forest model')
    solver.add(sent > limit)
    require(solver.check() == z3.unsat, 'forest exceeds the claimed ceiling')

    # SIT-BIP-0002 charges each SLH check at least 28,105 WU. Other block
    # weight is nonnegative. This is a necessary bound on signature checks.
    checks, other = z3.Ints('checks other_weight')
    meter = z3.Solver()
    meter.add(other >= 0, checks >= 0, checks * 28105 + other <= 4000000)
    require(meter.check(checks == 142, other == 0) == z3.sat, 'wrong floor boundary')
    require(meter.check(checks >= 143) == z3.unsat, 'original tapleaf floor exceeded')
    return {'above_relay_ceiling': 'unsat', 'above_142_floor_charges': 'unsat'}


def address_frontier(placements):
    live = set(placements)
    sent = 0
    for _ in range(HEIGHT):
        sent += sum((key, pos ^ 1) not in live for key, pos in live)
        live = {(key, pos // 2) for key, pos in live}
    require(all(pos == 0 for _, pos in live), 'leaf outside the top tree')
    return sent


def witnesses():
    result = {}
    for keys in range(1, PAYMENTS + 1):
        # Balance the payments across keys, then spread each key's leaves
        # over distinct top-level prefixes before reusing a prefix.
        placed = [(i % keys, int(format(i // keys, '09b')[::-1], 2)) for i in range(PAYMENTS)]
        measured = address_frontier(placed)
        require(measured == frontier_limit(keys), ('unattained ceiling', keys, measured))
        repeated = [(i % keys, 0) for i in range(PAYMENTS)]
        require(address_frontier(repeated) == HEIGHT * keys, ('duplicate leaf', keys))
        result[keys] = BODY + NODE_BYTES * measured
    require((result[1], result[8], result[64]) == (496641, 499713, RAW), 'packet framing drift')
    return result


def dictionaries(value):
    if isinstance(value, dict):
        yield value
        for item in value.values():
            yield from dictionaries(item)
    elif isinstance(value, list):
        for item in value:
            yield from dictionaries(item)


def replay(limits):
    # A few repository benchmarks use an explicit self-test entry point.
    tree = ast.parse(BENCH.read_text(encoding='utf-8'))
    switches = {n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, str)}
    command = [sys.executable, str(BENCH)]
    if '--self-test' in switches:
        command.append('--self-test')
    run = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=900)
    require(run.returncode == 0, 'fused replay failed\n' + (run.stdout + run.stderr)[-3000:])
    decoder = json.JSONDecoder()
    reports = []
    cursor = 0
    while True:
        start = run.stdout.find('{', cursor)
        if start < 0:
            break
        try:
            obj, length = decoder.raw_decode(run.stdout[start:])
        except ValueError:
            cursor = start + 1
            continue
        reports.append(obj)
        cursor = start + length
    passed = [r for r in reports if isinstance(r, dict) and r.get('status') == 'PASS']
    require(len(passed) == 1, 'missing or ambiguous fused PASS receipt')
    panels = {}
    for row in dictionaries(passed[0]):
        if 'packet_B' not in row or 'keys' not in row:
            continue
        k = row['keys']
        require(k in (1, 8, 64) and k not in panels, ('unexpected panel', k))
        sizes = row['packet_B']
        require(sizes['full'] == RAW and BODY <= sizes['compact'] <= limits[k], ('wire mismatch', k, sizes))
        require((sizes['compact'] - BODY) % NODE_BYTES == 0, ('partial top-tree hash', k))
        if k == PAYMENTS:
            require(sizes['compact'] == RAW, 'independent keys changed packet size')
        times = row['thread_cpu_ns_per_64_payments']
        for mode in ('liboqs_full', 'reference_full', 'reference_compact'):
            require(len(times[mode]) == 6 and all(math.isfinite(x) and x > 0 for x in times[mode]), ('timing panel', k, mode))
        panels[k] = {'actual_B': sizes['compact'], 'ceiling_B': limits[k], 'thread_cpu_ns_per_64': times}
    require(set(panels) == {1, 8, 64}, 'incomplete fused replay')
    return panels


def archive_hash():
    actual = hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()
    require(actual == ARCHIVE_HASH, 'public v1.3 digest changed')
    lines = (ARCHIVE.parent / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    require(any(ARCHIVE.name in line and actual in line.lower() for line in lines), 'v1.3 manifest mismatch')
    return actual


SECTION = '''// BEGIN release-slh128s-relay-by-key-count
= Relay costs for independently signed payments

For 64 SLH-DSA-SHA2-128s payments, the full-signature packet takes 502,785 bytes, including its one-byte header. The fused verifier derives each occupied top-tree leaf from its signature. The sender supplies one 16-byte hash for each missing sibling needed to reach the public roots. Both formats receive public keys, payment digests and payment order separately.

With one signing key, the compact packet takes at most 496,641 bytes, saving at least 6,144 bytes. With eight keys it takes at most 499,713 bytes, saving at least 3,072 bytes. With 64 independent keys it takes exactly 502,785 bytes. These are worst-case sizes over leaf placements. Actual payments can share more of a path. The proof covers repeated leaves, and an explicit placement attains each ceiling for every key count from one to 64. Attainment is a property of tree addresses. A wallet signing a given payment does not choose its leaf address in this benchmark.

At each tree depth, twice the occupied parent count minus the occupied child count gives the number of sibling hashes to transmit. Summing that difference proves the upper bound. Turn 2241 checks the fused path against stock liboqs. The release replay checks its fresh one-, eight- and 64-key packets against the same bounds. Timing covers host verification and excludes optional canonical reserialization. SIT-BIP-0002 retains its 28,105 WU floor per SLH check. At most 142 such floor charges fit in 4,000,000 WU before transaction and block overhead.

For ML-DSA-44 hint relay, Turn 2245 measured a maximum native Rice decode time of 436 ns against 15,691 ns for verification on the tested core. The combinatorial decoder reached 7,973 ns and used a 4,649,400-byte table. Its 51-byte record ceiling improves on Rice's 59-byte ceiling, but the measured saving averaged only 1.63 bytes per signature. Retain Rice for this relay comparison. The full ML-DSA-44 consensus signature remains 2,420 bytes.
// END release-slh128s-relay-by-key-count
'''


def update_draft():
    original = DRAFT.read_bytes()
    source = original.decode('utf-8').replace('\r\n', '\n')
    marker = SECTION.splitlines()[0]
    if marker in source:
        require(source.count(marker) == 1 and SECTION in source, 'existing archival section differs')
        return 'already present'
    newline = '\r\n' if b'\r\n' in original else '\n'
    addition = ('\n\n' + SECTION).replace('\n', newline).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='relay-key-count-', suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(original + addition)
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as scratch:
            pdf = Path(scratch) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=300)
            with pdf.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'invalid Typst output')
        require(DRAFT.read_bytes() == original, 'draft changed during typesetting')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    proofs = formal()
    limits = witnesses()
    digest = archive_hash()
    panels = replay(limits)
    draft = update_draft() if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'proofs': proofs, 'tight_key_counts': len(limits), 'replay': panels, 'public_v1.3_sha256': digest, 'draft': draft}, sort_keys=True))


if __name__ == '__main__':
    main()
