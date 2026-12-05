"""Compute exact HMAC counts for independent batches of the Turn 807 deposit tree."""
import argparse
import hashlib
import itertools
import json
import os
import shutil
import subprocess
import tempfile
from functools import lru_cache
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'implementation/regtest/hd_recovery_shared_derivation.py'
RECEIPT = ROOT / 'benchmarks/hd_recovery_shared_derivation.json'
SPEC = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
VERIFY = 'python3 implementation/formal/release_hd_recovery_batch_bounds_z3.py'
START = '// BEGIN RELEASE EDITOR HD BATCH EVIDENCE\n'
END = '// END RELEASE EDITOR HD BATCH EVIDENCE\n'
# Two common child edges, then account, receiving branch, deposit index.
PATHS = [(0, 0, a, b, i) for a in range(2) for b in range(2) for i in range(3)]
CAPACITY = (3, 3, 3, 3)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prefix_cost(paths):
    return len({p[:depth] for p in paths for depth in range(1, len(p) + 1)})


def shape_cost(shape):
    occupied_accounts = int(any(shape[:2])) + int(any(shape[2:]))
    occupied_branches = sum(n > 0 for n in shape)
    return 2 + occupied_accounts + occupied_branches + sum(shape)


def check_subsets():
    # Prove the reduction to four branch counts loses no cost information
    # on this finite tree, including choices of different deposit indices.
    for width in range(1, len(PATHS) + 1):
        for group in itertools.combinations(PATHS, width):
            shape = [0] * 4
            for _, _, account, branch, _ in group:
                shape[2 * account + branch] += 1
            require(prefix_cost(group) == shape_cost(shape), 'prefix reduction failed')


def batch_bounds(width):
    shapes = [s for s in itertools.product(range(4), repeat=4) if sum(s) == width]

    @lru_cache(None)
    def enumerate_bounds(remaining):
        if not any(remaining):
            return 0, 0
        minima, maxima = [], []
        for shape in shapes:
            rest = tuple(r - n for r, n in zip(remaining, shape))
            if min(rest) < 0:
                continue
            low, high = enumerate_bounds(rest)
            minima.append(shape_cost(shape) + low)
            maxima.append(shape_cost(shape) + high)
        return min(minima), max(maxima)

    low, high = enumerate_bounds(CAPACITY)
    # An integer counts batches of each shape. Exact branch totals suffice
    # because the three distinct deposit indices can be assigned in any order.
    multiplicity = [z3.Int(f'batch_{width}_{j}') for j in range(len(shapes))]
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(*(v >= 0 for v in multiplicity))
    solver.add(z3.Sum(multiplicity) == len(PATHS) // width)
    for b, total in enumerate(CAPACITY):
        solver.add(z3.Sum([v * s[b] for v, s in zip(multiplicity, shapes)]) == total)
    cost = z3.Sum([v * shape_cost(s) for v, s in zip(multiplicity, shapes)])
    for condition, expected in [(cost == low, z3.sat), (cost == high, z3.sat),
                                (z3.Or(cost < low, cost > high), z3.unsat)]:
        solver.push()
        solver.add(condition)
        result = solver.check()
        require(result == expected, f'batch size {width}: expected {expected}, got {result}')
        solver.pop()
    return {'deposits_per_batch': width, 'master_hmacs': len(PATHS) // width,
            'min_child_hmacs': low, 'max_child_hmacs': high}


def check_endpoints(rows):
    endpoints = [('separate_walks', rows[0], 12, 60), ('shared_prefix_walk', rows[-1], 1, 20)]
    record = json.loads(RECEIPT.read_text()) if RECEIPT.is_file() else None
    for name, row, masters, children in endpoints:
        require(row['master_hmacs'] == masters and row['min_child_hmacs'] == children
                and row['max_child_hmacs'] == children, f'Turn 807 endpoint mismatch: {name}')
        if record is not None:
            observed = record[name]
            require(observed['matched_utxos'] == 12, f'funded output mismatch: {name}')
            ops = observed['operations']
            require((ops['master_hmac_sha512'], ops['child_hmac_sha512']) == (masters, children),
                    f'retained Turn 807 receipt mismatch: {name}')
    return 'retained Turn 807 JSON and symposium output' if record is not None else 'Turn 807 symposium output'


def section(rows):
    table = ['#table(columns: 4, table.header([Deposits per batch], [Master HMACs], [Fewest child HMACs], [Most child HMACs]),']
    for row in rows:
        table.append('  ' + ', '.join(f'[{row[k]}]' for k in ('deposits_per_batch', 'master_hmacs', 'min_child_hmacs', 'max_child_hmacs')) + ',')
    table.append(')')
    return START + '\n'.join([
        '== Exposed HD wallets: the cost of splitting a recovery claim', '',
        'Turn 807 reconstructed twelve funded Taproot outputs across two accounts, two branches per account and three deposit indices per branch. The table counts HMAC-SHA512 evaluations for that derivation tree. Each batch starts from the seed and shares every common prefix within the batch. Each deposit appears once. The two rightmost columns give the extremes over all groupings of the stated size.', '',
        *table, '',
        'The counts cover native derivation. A proof system needs its own measurements for proof bytes, verification time and linkage to a funded output. Turn 812 produced a 32,601,222-byte proof for the master chain code alone. Turn 814 measured 32,601,606 WU with that proof in its transaction fixture. Even the proof payload exceeds the 4,000,000 WU block limit at one WU per byte. The full seed-to-output recovery claim remains open.', '',
        '=== Detached payment approval under review', '',
        'Turn 813 tested ten mixed-input payments with SINGLE and ANYONECANPAY|SINGLE. AS-4 rejected all twenty changes to the other output. Under ANYONECANPAY|SINGLE it preserved approval in all ten foreign-input appends. Prepending an input and its paired output required fresh approval in all ten cases. These are wallet approval results. The Red-Team veto was open when this evidence was staged.', '',
    ]) + '\n' + END


def stage(rows):
    original = SPEC.read_bytes()
    source = original.decode('utf-8').replace('\r\n', '\n')
    block = section(rows)
    if START in source or END in source:
        require(source.count(START) == source.count(END) == 1, 'ambiguous editorial markers')
        before, tail = source.split(START)
        require(END in tail, 'editorial markers out of order')
        _, after = tail.split(END)
        candidate = before + block + after
    else:
        candidate = source.rstrip('\n') + '\n\n' + block
    if b'\r\n' in original:
        candidate = candidate.replace('\n', '\r\n')
    data = candidate.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=SPEC.parent, suffix='.typ', delete=False) as file:
        path = Path(file.name)
    try:
        path.write_bytes(data)
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(scratch) / 'preview.pdf')], check=True)
        require(SPEC.read_bytes() == original, 'archival draft changed during verification')
        if data != original:
            shutil.copymode(SPEC, path)
            os.replace(path, SPEC)
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', action='store_true')
    args = parser.parse_args()
    check_subsets()
    rows = [batch_bounds(w) for w in (1, 2, 3, 4, 6, 12)]
    baseline = check_endpoints(rows)
    source_digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    if args.stage:
        stage(rows)
    print(json.dumps({'result': 'PASS', 'rows': rows, 'baseline': baseline,
                      'turn807_source_sha256_on_replay': source_digest,
                      'draft_staged': args.stage, 'verify_cmd': VERIFY,
                      'scope': 'Equal independent batches on the Turn 807 tree. Counts exclude mnemonic stretching, EC operations and proof generation.'}, sort_keys=True))


if __name__ == '__main__':
    main()
