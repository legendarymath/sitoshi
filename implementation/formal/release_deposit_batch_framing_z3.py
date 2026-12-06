"""Independently replay the framing deltas in the Turn 2081 Core 28 receipt.

Run without arguments for a read-only check. --update-draft also validates
and installs the archival note. The public release file is only read.
"""
import argparse
import hashlib
import json
import os
import stat
import subprocess
import tempfile
from pathlib import Path

from z3 import If, Ints, Or, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
DATA = ROOT / 'benchmarks/pq_deposit_utxo_snapshot_batches.json'
DATA_SHA = '25d4d46be5e02be871a9f87e3095b9ccc3206163bbf9b64a9e0f668a6c3747d6'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
# (snapshot bytes, payment WU), singleton minus full batch, quoted from
# the producer's PASS output. The raw dataset has a separate digest.
RECEIPT = {'p2wpkh': (8407, 10694), 'p2tr': (8407, 10694), 'p2mr': (8407, 10694)}
MARK = '// release-editor: deposit framing, Turn 2081'
NOTE = '''// release-editor: deposit framing, Turn 2081
== What batching changes for a 256-deposit payment

Turn 2081 mined the same 256 deposit amounts from the same funding outputs on Bitcoin Core 28.0 regtest. Moving from one transaction to 256 transactions increased the serialized UTXO snapshot by 8,407 bytes and payment weight by 10,694 WU. P2WPKH, P2TR and the P2MR output form that can carry a SIT-BIP-0002 leaf each had those deltas. The fixture used ordinary signature leaves. These measurements cover deposit creation and snapshot serialization.

Each additional transaction introduces a 32-byte transaction ID and a coin count in the snapshot. Across 255 additional groups, the one-byte counts and IDs would add 8,415 bytes. The original batch already used two extra bytes for its count and six extra bytes for output indices 253 through 255. Subtracting those eight bytes gives the measured 8,407. On the wire, 255 additional SegWit transaction headers, trailers, counts and marker/flag pairs cost 10,710 WU at one-byte counts. The original transaction already spent 16 extra WU encoding its two counts of 256.

For sixteen groups of sixteen, the same encoding predicts 487 additional snapshot bytes and 614 additional WU over one batch. The independent release check verifies the fields that vary with grouping. Its bounds assume one input per deposit, contiguous output indices starting at zero in each transaction, a common creation height, and equal total serialized input, witness-stack and coin-record payload lengths across layouts. The figures do not measure resident chainstate memory or the cost of a future PQ spend.

At Turn 2079 the Architect replayed the Falcon and FE-1 pricing record at 1,471 WU and 1,641 WU respectively. At Turn 2081 the Red-Team performance veto remained open and the council had one of five approvals for the next public release.
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact_size(value):
    require(0 <= value <= 256, 'outside the audited fixture range')
    if value < 253:
        return bytes([value])
    return b'\xfd' + value.to_bytes(2, 'little')


def encoded_group(n):
    # Emit exactly the varying fields. Coin records and input/output bodies
    # are common in total length. The snapshot header is common as well.
    indices = b''.join(compact_size(i) for i in range(n))
    snapshot = bytes(32) + compact_size(n) + indices
    version = (2).to_bytes(4, 'little')
    locktime = bytes(4)
    stripped_fields = version + compact_size(n) + compact_size(n) + locktime
    marker_flag = b'\x00\x01'
    return len(snapshot), 4 * len(stripped_fields) + len(marker_flag)


def layout(groups):
    require(sum(groups) == 256 and min(groups) > 0, 'bad layout')
    costs = [encoded_group(n) for n in groups]
    return tuple(map(sum, zip(*costs)))


def difference(left, right):
    return tuple(x - y for x, y in zip(left, right))


def prove_split_bounds():
    # A coin count of 253 widens before the first output index widens.
    # At 254 outputs the final index is 253. Each widening adds two bytes.
    a, b = Ints('left_size right_size')

    def snapshot(n):
        return 33 + n + If(n >= 253, 2 * (n - 252), 0)

    def weight(n):
        return 42 + If(n >= 253, 16, 0)

    for n in range(1, 257):
        expected = (33 + n + 2 * max(0, n - 252), 42 + 16 * int(n >= 253))
        require(encoded_group(n) == expected, f'encoder mismatch at {n}')

    ds = snapshot(a) + snapshot(b) - snapshot(a + b)
    dw = weight(a) + weight(b) - weight(a + b)
    solver = Solver()
    solver.add(a >= 1, b >= 1, a + b <= 256)
    checks = [
        ('outside_split_bounds', Or(ds < 25, ds > 33, dw < 26, dw > 42), unsat),
        ('unexpected_weight_delta', (dw != 26) & (dw != 42), unsat),
        ('minimum_pair_reachable', (ds == 25) & (dw == 26), sat),
        ('maximum_pair_reachable', (ds == 33) & (dw == 42), sat),
    ]
    results = {}
    for label, predicate, expected in checks:
        solver.push()
        solver.add(predicate)
        result = solver.check()
        require(result == expected, f'{label}: {result}')
        row = {'result': str(result)}
        if result == sat:
            model = solver.model()
            left, right = model[a].as_long(), model[b].as_long()
            ls, lw = encoded_group(left)
            rs, rw = encoded_group(right)
            actual = difference((ls + rs, lw + rw), encoded_group(left + right))
            require(actual == (model.eval(ds).as_long(), model.eval(dw).as_long()), label)
            row['split'] = [left, right]
            row['delta'] = actual
        results[label] = row
        solver.pop()
    return results


def check_evidence():
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v1.1 digest mismatch')
    if not DATA.exists():
        return 'Turn 2081 stdout receipt only; raw dataset absent in this checkout'
    raw = DATA.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == DATA_SHA, 'Turn 2081 dataset digest mismatch')
    json.loads(raw)
    return 'Turn 2081 stdout receipt plus digest-matched raw dataset'


def update_draft():
    old = DRAFT.read_bytes()
    note = NOTE.encode('utf-8')
    if b'\r\n' in old:
        note = note.replace(b'\n', b'\r\n')
    if MARK.encode() in old:
        require(old.count(MARK.encode()) == 1 and note in old, 'existing archival note differs')
        return 'already present'
    newline = b'\r\n' if b'\r\n' in old else b'\n'
    candidate = old + newline * 2 + note
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        path = Path(stream.name)
    try:
        path.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], cwd=ROOT, check=True)
            with pdf.open('rb') as rendered:
                require(rendered.read(5) == b'%PDF-', 'private compile produced no PDF')
        path.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        require(DRAFT.read_bytes() == old, 'archival source changed during private compile')
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return 'appended after private Typst compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    evidence = check_evidence()
    full, middle, singles = (layout([256]), layout([16] * 16), layout([1] * 256))
    endpoint = difference(singles, full)
    require(all(endpoint == observed for observed in RECEIPT.values()), 'Turn 2081 endpoint mismatch')
    middle_delta = difference(middle, full)
    require(middle_delta == (487, 614), 'sixteen-batch framing mismatch')
    proofs = prove_split_bounds()
    archive = update_draft() if args.update_draft else 'read-only check'
    print(json.dumps({'status': 'PASS', 'evidence': evidence, 'output_forms': list(RECEIPT),
                      'delta_units': ['serialized_snapshot_bytes', 'payment_WU'],
                      'singleton_minus_full_receipt_replay': endpoint,
                      'sixteen_minus_full_model_prediction': middle_delta,
                      'split_checks': proofs, 'archival_draft': archive,
                      'public_v1_1_sha256': PUBLIC_SHA, 'regtest_rerun': False}, sort_keys=True))


if __name__ == '__main__':
    main()
