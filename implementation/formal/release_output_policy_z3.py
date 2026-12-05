"""Check output-wide authorization and replay the Turn 18 size comparisons."""
import argparse
import hashlib
import itertools
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RECEIPT = ROOT / 'benchmarks/pq_deposit_utxo_footprint.json'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'


def check_policies():
    # Each credential means authorization for this spend by its designated key.
    # A listed leaf is assumed reachable and executable. These are policy models.
    names = ('output_schnorr', 'leaf_schnorr', 'ml_dsa', 'slh_dsa')
    credentials = z3.Bools(' '.join(names))
    output_key, leaf_key, ml, slh = credentials
    hybrid = z3.And(leaf_key, ml)
    active = frozenset(('leaf_schnorr', 'ml_dsa'))
    recovery = frozenset(('slh_dsa',))
    key_path = frozenset(('output_schnorr',))
    cases = [
        ('taproot_hybrid', z3.Or(output_key, hybrid), {key_path, active}, z3.sat),
        ('script_only_hybrid', hybrid, {active}, z3.unsat),
        ('taproot_hybrid_and_recovery_leaves', z3.Or(output_key, hybrid, slh), {key_path, active, recovery}, z3.sat),
        ('script_only_hybrid_and_recovery_leaves', z3.Or(hybrid, slh), {active, recovery}, z3.unsat),
        ('script_only_classical_leaf_control', z3.Or(hybrid, leaf_key), {frozenset(('leaf_schnorr',))}, z3.sat),
    ]
    rows = {}
    for name, policy, expected_minimal, expected_query in cases:
        solver = z3.Solver()
        solver.add(policy)
        allowed = set()
        for bits in itertools.product((False, True), repeat=len(names)):
            assignment = [var == value for var, value in zip(credentials, bits)]
            result = solver.check(*assignment)
            if result == z3.sat:
                allowed.add(frozenset(n for n, value in zip(names, bits) if value))
            elif result != z3.unsat:
                raise RuntimeError(f'{name}: solver returned {result}')
        minimal = {group for group in allowed if not any(other < group for other in allowed)}
        if minimal != expected_minimal:
            raise ValueError(f'{name}: unexpected minimal authorizations {minimal}')
        no_pq = solver.check(z3.Not(ml), z3.Not(slh))
        if no_pq != expected_query:
            raise ValueError(f'{name}: successful spend without PQ authorization returned {no_pq}')
        rows[name] = {'minimal_authorizations': sorted(sorted(group) for group in minimal),
                      'success_without_either_pq_authorization': str(no_pq)}
    return rows


def comparison_rows(obj):
    if isinstance(obj, dict):
        if {'deposits', 'left', 'right', 'left_minus_right_snapshot_bytes'} <= obj.keys():
            yield obj
        for child in obj.values():
            yield from comparison_rows(child)
    elif isinstance(obj, list):
        for child in obj:
            yield from comparison_rows(child)


def check_utxo_receipt():
    raw = RECEIPT.read_bytes()
    rows = list(comparison_rows(json.loads(raw)))
    measures = ('left_minus_right_utxos', 'left_minus_right_bogosize', 'left_minus_right_snapshot_bytes')
    # Both native witness scripts have a one-byte version and a one-byte push.
    # Their script lengths also use equally wide length prefixes in these fixtures.
    delta_per_coin = (1 + 1 + 32) - (1 + 1 + 20)
    checked = []
    for count in (32, 256):
        for left, right, per_coin in (
            ('pq_commitment_salted', 'pq_commitment_repeated', 0),
            ('pq_commitment_salted', 'bip360_root_distinct', 0),
            ('bip360_root_distinct', 'wpkh_distinct', delta_per_coin),
        ):
            matching = [r for r in rows if (r['deposits'], r['left'], r['right']) == (count, left, right)]
            expected = (0, count * per_coin, count * per_coin)
            if not matching or any(tuple(r.get(k) for k in measures) != expected for r in matching):
                raise ValueError(f'{RECEIPT.name}: missing or inconsistent {count}-deposit comparison {left}/{right}, expected {expected}')
            checked.append({'deposits': count, 'left': left, 'right': right, 'deltas': list(expected)})
    return {'receipt_sha256': hashlib.sha256(raw).hexdigest(), 'measures': measures, 'checked': checked}


SECTION = '''
== Which paths can spend the output?

Turn 16 passed 63 signature-message vectors across ML-DSA-44, Falcon-padded-512 and SLH-DSA-SHA2-128s. Its synthetic Taproot output keys left the output tweak, control block and leaf dispatch outside the fixture. A wallet choosing a deposit address needs to check the outer output as well as the signing rule inside the leaf.

The release Z3 model places the same hybrid leaf under two output policies. Under Taproot, the output-key Schnorr signature alone authorizes the key path. Under the BIP-360-style script-only policy with just that leaf, every successful spend requires both the leaf Schnorr signature and the ML-DSA signature. Adding a separate SLH-DSA recovery leaf gives the holder a second way to spend with SLH-DSA alone. Adding a classical-only leaf permits a spend without either PQ signature. These results assume the listed leaves are reachable, each designated signature authorizes the same spend, and each leaf enforces its stated checks. Wire decoding, Merkle membership and consensus activation require separate evidence.

The Turn 18 Core snapshots give a separate result about deposits while they remain unspent. At both 32 and 256 deposits, salted commitments, repeated commitments and distinct BIP-360-shaped roots had equal UTXO counts, bogosize and snapshot bytes in the paired comparisons. Relative to distinct 20-byte witness key hashes, the 32-byte roots added 384 and 3,072 snapshot bytes respectively. The receipt replay checks all six comparisons against the 12-byte difference per output. The funding fixtures establish storage costs. Spending authorization depends on the rules above.
'''


def install_checked_draft():
    original = DRAFT.read_bytes()
    addition = SECTION.encode('utf-8')
    marker = b'== Which paths can spend the output?'
    if marker in original and addition not in original:
        raise ValueError('A different draft section already uses this heading. Reconcile the text before installing.')
    candidate = original if addition in original else original + b'\n' + addition
    fd, name = tempfile.mkstemp(dir=DRAFT.parent, suffix='.typ')
    source = Path(name)
    try:
        with os.fdopen(fd, 'wb') as handle:
            handle.write(candidate)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'private-review.pdf'
            binary = shutil.which('typst')
            if binary:
                subprocess.run([binary, 'compile', '--root', str(ROOT), str(source), str(pdf)], check=True)
            else:
                import typst
                typst.compile(str(source), output=str(pdf), root=str(ROOT))
            with pdf.open('rb') as handle:
                if handle.read(5) != b'%PDF-':
                    raise ValueError('Private compile did not produce a PDF')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Draft changed during the private compile. Rerun against the new draft.')
        if candidate != original:
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
    finally:
        source.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    result = {'z3_version': z3.get_version_string(), 'policies': check_policies()}
    print(json.dumps(result, indent=2), flush=True)
    print(json.dumps(check_utxo_receipt(), indent=2), flush=True)
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    if digest != PUBLIC_HASH:
        raise ValueError(f'Public v0.1 digest mismatch: {digest}')
    print('verified_public_v01_sha256', digest)
    if args.update_draft:
        print('privately_compiled_typst_source_sha256', install_checked_draft())


if __name__ == '__main__':
    main()
