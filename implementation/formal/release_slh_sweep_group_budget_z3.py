"""Measure a prospective owner-shared SLH authorization field for four equal sweeps."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
BUDGET = 50 * 1024
LAYOUTS = {
    'owner_aligned': [[4, 0, 0, 0], [0, 4, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4]],
    'two_owners_exchange_one_payment': [[3, 1, 0, 0], [1, 3, 0, 0], [0, 0, 4, 0], [0, 0, 0, 4]],
    'three_owners_rotate_one_payment': [[3, 1, 0, 0], [0, 3, 1, 0], [1, 0, 3, 0], [0, 0, 0, 4]],
    'every_owner_in_every_transaction': [[1, 1, 1, 1] for _ in range(4)],
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def formal_budget(record_bytes):
    # Rows are transactions. Columns are owners. Each input pays one recipient.
    cells = [[z3.Int(f'payments_{r}_{c}') for c in range(4)] for r in range(4)]
    solver = z3.Solver()
    for row in cells:
        solver.add(*(x >= 0 for x in row), z3.Sum(row) == 4)
    for col in zip(*cells):
        solver.add(z3.Sum(list(col)) == 4)
    groups = z3.Sum([z3.If(x > 0, 1, 0) for row in cells for x in row])
    wire = 4 + record_bytes * groups
    checks = [
        ('five_owner_transaction_pairs', groups == 5, z3.unsat),
        ('six_pairs_within_budget', z3.And(groups == 6, wire <= BUDGET), z3.sat),
        ('seven_or_more_within_budget', z3.And(groups >= 7, wire <= BUDGET), z3.unsat),
        ('six_or_fewer_exceed_budget', z3.And(groups <= 6, wire > BUDGET), z3.unsat),
    ]
    result = {}
    for label, condition, expected in checks:
        solver.push()
        solver.add(condition)
        verdict = solver.check()
        solver.pop()
        require(verdict == expected, f'{label}: {verdict}')
        result[label] = str(verdict)
    return result


def transactions(layout, public_keys):
    require(all(sum(row) == 4 for row in layout), 'Wrong transaction size')
    require(all(sum(col) == 4 for col in zip(*layout)), 'Wrong owner total')
    used = [0] * 4
    for row in layout:
        records = []
        owners = []
        for owner, count in enumerate(row):
            if count:
                owners.append(owner)
            for _ in range(count):
                identity = bytes([owner, used[owner]])
                used[owner] += 1
                prevout = hashlib.sha256(b'fund' + identity).digest() + bytes(4)
                recipient = hashlib.sha256(b'pay' + identity).digest()
                records.append(prevout + public_keys[owner] + (10000).to_bytes(8, 'little') + recipient)
        # A fixture digest binds every ordered payment and its funding key.
        # Only the authorization field is serialized and charged below.
        msg = hashlib.sha256(b'Sitoshi/SLH/sweep-test/v1' + bytes([len(records)]) + b''.join(records)).digest()
        yield msg, owners


def verify_bundle(verifier, bundle, msg, keys, pk_len, sig_len):
    if len(bundle) != 1 + len(keys) * (pk_len + sig_len) or bundle[0] != len(keys):
        return False
    offset = 1
    for expected_key in keys:
        key = bundle[offset:offset + pk_len]
        offset += pk_len
        sig = bundle[offset:offset + sig_len]
        offset += sig_len
        if key != expected_key or not verifier.verify(msg, sig, key):
            return False
    return True


def measure(layout, signers, public_keys, verifier, pk_len, sig_len):
    cases = []
    for msg, owners in transactions(layout, public_keys):
        keys = [public_keys[i] for i in owners]
        bundle = bytearray([len(owners)])
        for i in owners:
            sig = signers[i].sign(msg)
            require(len(sig) == sig_len, 'Signature length changed')
            bundle.extend(public_keys[i])
            bundle.extend(sig)
        cases.append((bytes(bundle), msg, keys))
    samples = []
    for _ in range(5):
        start = time.thread_time_ns()
        for bundle, msg, keys in cases:
            require(verify_bundle(verifier, bundle, msg, keys, pk_len, sig_len), 'Authorization replay failed')
        samples.append(time.thread_time_ns() - start)
    bundle, msg, keys = cases[0]
    wrong = bytes([msg[0] ^ 1]) + msg[1:]
    require(not verify_bundle(verifier, bundle, wrong, keys, pk_len, sig_len), 'Wrong payment digest passed')
    require(not verify_bundle(verifier, bundle[:-1], msg, keys, pk_len, sig_len), 'Short bundle passed')
    return {'owner_transaction_pairs': sum(len(keys) for _, _, keys in cases), 'authorization_bytes': sum(len(bundle) for bundle, _, _ in cases), 'median_verify_thread_ns': statistics.median(samples)}


def record(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// release-slh-sweep-group-budget-v1'
    sizes = [str(rows[name]['authorization_bytes']) for name in LAYOUTS]
    section = '\n' + marker + '\n== How payment grouping changes the SLH-DSA witness budget\n\n'
    section += 'Four wallets each funded four payments across four transactions of equal input count. Each participating wallet signed the complete ordered payment fixture once per transaction. Each transaction carried a one-byte count and one public key and signature per participating wallet. '
    section += 'Grouping payments by wallet used ' + sizes[0] + ' bytes. Exchanging one payment between two wallets used ' + sizes[1] + ' bytes. Rotating one payment among three wallets used ' + sizes[2] + ' bytes. Including every wallet in every transaction used ' + sizes[3] + ' bytes. All four arrangements passed liboqs verification.\n\n'
    section += 'Z3 placed the 51,200-byte boundary at six owner–transaction pairs. Exactly five pairs cannot occur with these row and column totals. These figures cover newly signed authorization fields. Computing a full Bitcoin transaction weight also requires the transaction body and the framing for its spend path. Turn 972 separately measured a 55,552-byte literal floor for preserving selected words from sixteen existing signatures.\n'
    before = draft.read_bytes()
    addition = section.encode('utf-8')
    if marker.encode() in before:
        require(addition in before, 'Existing archive section differs from measured text')
        return 'already recorded'
    with tempfile.TemporaryDirectory() as dest:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(before + addition)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(dest) / 'proof.pdf')], check=True)
            shutil.copymode(draft, candidate)
            require(draft.read_bytes() == before, 'Archival draft changed during typesetting')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded and typeset'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    choices = ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')
    enabled = set(oqs.get_enabled_sig_mechanisms())
    alg = next((name for name in choices if name in enabled), None)
    require(alg is not None, 'Enrolled pure SHA2-128s mechanism unavailable')
    from contextlib import ExitStack
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(alg)) for _ in range(4)]
        keys = [signer.generate_keypair() for signer in signers]
        verifier = stack.enter_context(oqs.Signature(alg))
        pk_len = len(keys[0])
        sig_len = verifier.details['length_signature']
        require(len(set(keys)) == 4 and all(len(k) == 32 for k in keys) and sig_len == 7856, 'Unexpected enrolled parameters')
        rows = {name: measure(layout, signers, keys, verifier, pk_len, sig_len) for name, layout in LAYOUTS.items()}
    for name, expected_pairs in zip(LAYOUTS, (4, 6, 7, 16)):
        row = rows[name]
        require(row['owner_transaction_pairs'] == expected_pairs, 'Wrong authorization count')
        require(row['authorization_bytes'] == 4 + expected_pairs * (pk_len + sig_len), 'Wire measurement disagrees with model')
    proof = formal_budget(pk_len + sig_len)
    archive = record(rows) if args.record else 'verification only'
    print(json.dumps({'status': 'PASS', 'mechanism': alg, 'budget_bytes': BUDGET, 'rows': rows, 'z3': proof, 'archive': archive, 'cpu': cpu, 'timing_scope': 'Median of five single-core passes parsing and verifying all four authorization bundles with fixture digests and expected keys supplied.', 'scope': 'Prospective owner-shared signing comparator for the SIT-BIP-0103 sweep concept. Bitcoin transaction framing, per-deposit Schnorr checks, enrollment and work charges are excluded.'}, sort_keys=True))


if __name__ == '__main__':
    main()
