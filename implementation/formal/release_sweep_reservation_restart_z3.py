"""Check the transaction-ID reservation contract across signer restarts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
SOURCES = {
    'specs/drafts/sit_bip_0103_r6_descendant_gate.py': '435f320a8d5781a31dbeeb025db011b046f095e80096fb40caddeaa1b5c13b95',
    'implementation/crypto/sweep_signature_release_reservation.py': '8488768b9807a3ef0e55019c78f1ae0ebf267c0c104d41bddb0dfd3c3fc9b1dd',
}
REPLAYS = {
    'migration_destination_binding_z3.py': ('adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e', '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'),
    'release_0103_replacement_fee_z3.py': ('52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff', 'b2dc9b5ab880358541d18b097e292308b351185073bb45b02da88147e03fa903'),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify_sources_and_replays():
    for name, expected in SOURCES.items():
        if sha((ROOT / name).read_bytes()) != expected:
            raise ValueError(f'Published source changed: {name}')
    receipts = {}
    for name, (source_hash, stdout_hash) in REPLAYS.items():
        path = Path(__file__).with_name(name)
        if sha(path.read_bytes()) != source_hash:
            raise ValueError(f'Archived proof source changed: {name}')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, check=True, timeout=120)
        actual = sha(run.stdout)
        if actual != stdout_hash:
            raise ValueError(f'Archived proof output changed: {name}, sha256={actual}')
        receipts[name] = {'source_sha256': source_hash, 'stdout_sha256': actual}
    return receipts


TXID = z3.BitVecSort(256)
EMPTY = z3.K(TXID, z3.BoolVal(False))
INITIAL = (EMPTY, EMPTY, EMPTY)


def transition(state, action, txid):
    # enrolled[t] means at least one enrolled outpoint has funding txid t.
    # released[t] is an observer's permanent history, independent of device RAM.
    enrolled, reserved, released = state
    if action == 'enroll':
        return z3.Not(reserved[txid]), (z3.Store(enrolled, txid, True), reserved, released)
    if action == 'reserve':
        return z3.Not(enrolled[txid]), (enrolled, z3.Store(reserved, txid, True), released)
    if action == 'release':
        return reserved[txid], (enrolled, reserved, z3.Store(released, txid, True))
    if action == 'restart':
        # All uncommitted work is discarded. The model tracks only committed sets.
        return z3.BoolVal(True), state
    raise ValueError(action)


def invariant(state, txid):
    enrolled, reserved, released = state
    return z3.And(z3.Not(z3.And(enrolled[txid], reserved[txid])), z3.Implies(released[txid], reserved[txid]))


def check(name, constraints, expected):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == z3.sat else solver.reason_unknown() if result == z3.unknown else result
        raise ValueError(f'{name}: expected {expected}, got {result}: {detail}')
    return str(result)


def prove():
    candidate, observed = z3.BitVecs('candidate observed', 256)
    state = tuple(z3.Array(name, TXID, z3.BoolSort()) for name in ('enrolled', 'reserved', 'released'))
    results = {'initial': check('initial', [z3.Not(invariant(INITIAL, observed))], z3.unsat)}
    for action in ('enroll', 'reserve', 'release', 'restart'):
        enabled, after = transition(state, action, candidate)
        # Neither equality nor inequality between candidate and observed is assumed.
        results[action] = check(action, [invariant(state, observed), enabled, z3.Not(invariant(after, observed))], z3.unsat)
    enrolled, _, released = state
    results['released_funding_an_enrolled_output'] = check('consequence', [invariant(state, observed), released[observed], enrolled[observed]], z3.unsat)
    return results


def trace(events, extra=()):
    state = INITIAL
    conditions = list(extra)
    for action, txid in events:
        enabled, state = transition(state, action, txid)
        conditions.append(enabled)
    return state, conditions


def controls():
    a, b = z3.BitVecs('funding_a funding_b', 256)
    # Exercise the same transition function used for induction. Include success
    # paths so a device that simply refuses all work cannot satisfy this receipt.
    cases = {
        'reserve_restart_release': ([('reserve', a), ('restart', a), ('release', a)], [], z3.sat),
        'enroll_restart_reserve_same': ([('enroll', a), ('restart', a), ('reserve', a)], [], z3.unsat),
        'reserve_restart_enroll_same': ([('reserve', a), ('restart', a), ('enroll', a)], [], z3.unsat),
        'restart_without_commit_then_release': ([('restart', a), ('release', a)], [], z3.unsat),
        'independent_funding_ids': ([('enroll', a), ('reserve', b), ('restart', b), ('release', b)], [a != b], z3.sat),
    }
    results = {}
    for name, (events, extra, expected) in cases.items():
        _, conditions = trace(events, extra)
        results[name] = check(name, conditions, expected)
    # After a signature escaped, the set of enrolled outpoints can still be
    # identical to its initial value. Recovery must preserve the distinction.
    recovered, conditions = trace([('reserve', a), ('release', a), ('restart', a)])
    admit_fresh, _ = transition(INITIAL, 'enroll', a)
    admit_recovered, _ = transition(recovered, 'enroll', a)
    conditions.extend([recovered[0] == INITIAL[0], admit_fresh, z3.Not(admit_recovered)])
    results['same_enrollments_different_recovery_decisions'] = check('recovery distinction', conditions, z3.sat)
    return results


SECTION = '''// BEGIN release-sweep-reservation-restart-v1
== Sweep enrollment after a signer restart

Turn 467 checked whether a candidate transaction or one of its supplied parents created an enrolled deposit. Across the 720 tested orders, R6 kept the maximum fee at 10,280 sat. Its iterative ancestry review accepted 1,024 parents and returned `review work limit` at 1,025. Turn 469 tested the order of enrollment, reservation and ML-DSA signature release on one SQLite host.

The release proof models one signer with atomic commits. Enrollment checks the funding transaction ID across all output indexes. A signer can reserve an ID only while none of its outputs is enrolled. It can release a signature only after that reservation commits. Both committed sets survive restart. Under these assumptions, induction over the four operations proves that a transaction whose signature has been released can never fund an enrolled deposit on that signer.

Two recovered signers can have identical enrollment lists and owe different answers about the same deposit. A fresh signer can enroll it. A signer that previously reserved its funding transaction must refuse it, even if the reservation committed just before a crash and the caller received no signature. Recovery therefore needs evidence of prior reservations as well as the enrollment list. The proof concerns funding IDs on one signer. Fee arithmetic, restored copies of older device state, physical storage durability and Bitcoin Core settlement require separate evidence.
// END release-sweep-reservation-restart-v1
'''


def update_draft():
    original = DRAFT.read_bytes()
    section = SECTION.encode('utf-8')
    if original.count(section) == 1 and original.count(b'// BEGIN release-sweep-reservation-restart-v1') == 1:
        return 'already present'
    if b'release-sweep-reservation-restart-v1' in original:
        raise ValueError('Existing reservation section differs from the verified text')
    with tempfile.NamedTemporaryFile(prefix='.reservation-', suffix='.typ', dir=DRAFT.parent, delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(original + b'\n\n' + section)
        with tempfile.TemporaryDirectory(prefix='sitoshi-reservation-') as directory:
            pdf = Path(directory) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=120)
            with pdf.open('rb') as stream:
                if stream.read(5) != b'%PDF-':
                    raise ValueError('Private Typst build produced no PDF header')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Draft changed during private build')
        candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(candidate, DRAFT)
        return 'updated'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    report = {
        'schema': 'sitoshi/release/sweep-reservation-restart/1',
        'z3_version': z3.get_version_string(),
        'source_pins': SOURCES,
        'archived_proof_replays': verify_sources_and_replays(),
        'induction': prove(),
        'reachability_controls': controls(),
        'scope': 'One signer, serialized atomic transitions, permanent committed sets, restart at commit boundaries. The model abstracts transaction validation and storage implementation.',
        'public_release_requested': False,
    }
    report['private_draft'] = update_draft() if args.update_draft else 'read only'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
