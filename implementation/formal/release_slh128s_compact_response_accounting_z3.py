'''Replay the published compact-block byte counts and the F6 mixed-work bound.'''
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/slh128s_compact_block_missing_payments.json'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
DATA_SHA = '0826152f0b78131a9bbd7e6da476858d6b922afd3d882840e002c031725380e1'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
# Published Core stdout, Turn 2073. The hash above separately identifies the full dataset.
# Pattern, missing transactions, stock payload, response-only saving, assisted saving.
RECEIPT = (
    ('uniform', 1, 8022, 0, 68),
    ('uniform', 4, 31989, 6, 890),
    ('uniform', 16, 127857, 150, 1734),
    ('uniform', 64, 511329, 1580, 6824),
    ('uniform', 128, 1022625, 5584, 13608),
    ('both', 256, 2045219, 19796, 19796),
    ('wallet_clustered', 1, 8022, 0, 40),
    ('wallet_clustered', 4, 31989, 76, 876),
    ('wallet_clustered', 16, 127857, 1398, 2970),
    ('wallet_clustered', 64, 511329, 5128, 5128),
    ('wallet_clustered', 128, 1022625, 10144, 10144),
)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def compact_size(value):
    if value < 253:
        return bytes([value])
    if value <= 65535:
        return b'\xfd' + value.to_bytes(2, 'little')
    raise ValueError('outside fixture range')


def relay_accounting():
    require(compact_size(252) == b'\xfc' and compact_size(253) == b'\xfd\xfd\x00', 'CompactSize boundary')
    # Infer a fixed serialized transaction length from one stock response. Check
    # that prediction against every other reported length, including the 256 case.
    tx_bytes = RECEIPT[0][2] - 32 - len(compact_size(1))
    rows = []
    for pattern, missing, stock, within, assisted in RECEIPT:
        predicted = 32 + len(compact_size(missing)) + missing * tx_bytes
        require(predicted == stock, f'stock payload mismatch at {pattern}/{missing}')
        require(0 <= within <= assisted < stock, 'invalid nested savings')
        response_only = stock - within
        with_mempool = stock - assisted
        extra = response_only - with_mempool
        rows.append({'pattern': pattern, 'missing': missing, 'stock_bytes': stock,
                     'response_only_bytes': response_only, 'assisted_bytes': with_mempool,
                     'extra_bytes_saved': extra})
    by_case = {(r['pattern'], r['missing']): r for r in rows}
    require(len(by_case) == 11, 'duplicate case')
    require(by_case['uniform', 128]['extra_bytes_saved'] == 8024, 'uniform attribution')
    require(by_case['wallet_clustered', 128]['extra_bytes_saved'] == 0, 'clustered attribution')
    require(by_case['both', 256]['extra_bytes_saved'] == 0, 'empty receiver dictionary')
    return rows


def rational(value):
    return z3.RealVal(f'{value.numerator}/{value.denominator}')


def mixed_work():
    # F6 bills Falcon at the archived maximum with the 5% spread allowance.
    # FE-1 uses the coupled trigger rule. Filler may use its entire allowance.
    alpha = Fraction(3459, 5000000)
    robust_delta = Fraction(163978, 10000000) * Fraction(105, 100)
    falcon_cost = (1 + robust_delta) / alpha
    trigger = 1471 * alpha - 1
    fe_cost = 1602 + Fraction(3, 2) * trigger / alpha
    require(1470 < falcon_cost <= 1471, 'Falcon price boundary')
    require(1640 < fe_cost <= 1641, 'FE-1 coupled price boundary')
    falcon, fe, filler = z3.Ints('falcon_count fe_count filler_wu')
    modeled = falcon * rational(falcon_cost) + fe * rational(fe_cost) + filler
    results = {}
    for fc, ec, expected in [(1471, 1641, z3.unsat), (1470, 1641, z3.sat), (1471, 1640, z3.sat)]:
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(falcon >= 0, fe >= 0, filler >= 0)
        solver.add(fc * falcon + ec * fe + filler <= 4000000, modeled > 4000000)
        outcome = solver.check()
        require(outcome == expected, f'mixed-work check {fc}/{ec} returned {outcome}')
        results[f'{fc}/{ec}'] = str(outcome)
    return results


NOTE = '''// release-editor: slh128s-compact-response-t2073
== What the receiver contributed to SLH-DSA relay savings

Turn 2073 mined 256 signed payments from eight wallets. With 128 transactions missing, both request patterns had a stock response of 1,022,625 bytes. For uniformly spaced misses, references within the response saved 5,584 bytes. Access to transactions already in the receiver's mempool raised the saving to 13,608 bytes, an additional 8,024. For wallet-clustered misses, references within the response accounted for the full 10,144-byte saving. With all 256 payments missing, both encodings saved 19,796 bytes against a 2,045,219-byte stock response. These figures measure response payloads. The receiver reconstructed the original signed transactions for verification.

For release accounting, Turn 2072's F6 model uses 1,471 WU for Falcon and 1,641 WU for FE-1. The earlier 1,468 and 1,636 WU figures describe previous decisions. F6 used a maximum measured slowdown of 1.63978% and applied a 5% margin to that slowdown. Turn 2075 measured 1.61299% and 1.61114% on its two distinct-key sibling-load runs. The mixed-work proof is conditional on the calibrated cost model. The Red-Team performance veto remains open at this checkpoint.
'''


def archive():
    original = DRAFT.read_bytes()
    marker = NOTE.splitlines()[0].encode()
    note = NOTE.encode()
    if marker in original:
        require(original.count(marker) == 1 and note in original, 'archive entry differs')
        return sha(original)
    candidate = original + b'\n\n' + note
    # Keep Typst relative includes rooted at the original draft directory.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        path = Path(out.name)
    try:
        path.write_bytes(candidate)
        shutil.copymode(DRAFT, path)
        with tempfile.TemporaryDirectory() as tmp:
            proof = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(proof)], cwd=ROOT, check=True, timeout=120)
            require(proof.is_file() and proof.stat().st_size > 0, 'draft compilation produced no PDF')
        require(DRAFT.read_bytes() == original, 'draft changed during compilation')
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return sha(candidate)


def main():
    data = DATA.read_bytes()
    require(sha(data) == DATA_SHA, 'Turn 2073 dataset hash mismatch')
    json.loads(data)
    require(sha(PUBLIC.read_bytes()) == PUBLIC_SHA, 'public v1.1 hash mismatch')
    rows = relay_accounting()
    work = mixed_work()
    draft_sha = archive()
    print(json.dumps({'status': 'PASS', 'turn_2073_dataset_sha256': DATA_SHA,
                      'relay_rows_from_published_receipt': rows, 'mixed_work_z3': work,
                      'draft_sha256': draft_sha, 'public_v1_1_sha256': PUBLIC_SHA,
                      'new_signatures_generated': False, 'timings_remeasured': False}, sort_keys=True))


if __name__ == '__main__':
    main()
