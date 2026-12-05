"""Check the scope of the two-wallet S22 receipt and the ordering of signing calls.

Run without arguments for a read-only replay. --update-draft also compiles the
private Typst candidate and installs it only after all checks pass.
"""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation' / 'formal'
ARCHIVE = ROOT / 'benchmarks' / 'sweep_seed_restored_funding_origin.json'
DRAFT = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
WALLETS = ('s22alice', 's22bob')
PROOFS = {
    'migration_destination_binding_z3.py': (
        'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
        '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'),
    'release_0103_replacement_fee_z3.py': (
        '52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff',
        'b2dc9b5ab880358541d18b097e292308b351185073bb45b02da88147e03fa903'),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay_archived_proofs():
    checked = {}
    for name, (source_pin, output_pin) in PROOFS.items():
        path = FORMAL / name
        require(digest(path.read_bytes()) == source_pin, f'{name} source changed')
        run = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT,
                             check=True, stdout=subprocess.PIPE, timeout=90)
        actual = digest(run.stdout)
        require(actual == output_pin, f'{name} stdout differs from its release receipt')
        checked[name] = actual
    return checked


def find_trial_groups(value):
    if isinstance(value, dict):
        if {'external_funding', 'missing_origin', 'wrong_funding_bytes'} <= value.keys():
            yield value
        for child in value.values():
            yield from find_trial_groups(child)
    elif isinstance(value, list):
        for child in value:
            yield from find_trial_groups(child)


def check_core_archive():
    raw = ARCHIVE.read_bytes()
    groups = list(find_trial_groups(json.loads(raw)))
    require(len(groups) == 1, 'expected one Turn 487 trial group')
    trials = groups[0]
    owned = []
    for name, row in trials.items():
        if not isinstance(row, dict) or row.get('raw_history_bytes') != 560:
            continue
        inputs = row.get('inputs', [])
        if len(inputs) == 2 and all(item.get('decision') == 'self-funded deposit' for item in inputs):
            owned.append(name)
    require(bool(owned), 'missing the 560-byte self-funded receipt')
    cases = [('external_funding', 'eligible', 1, 427),
             ('missing_origin', 'missing transaction', 0, 248),
             ('wrong_funding_bytes', 'transaction ID mismatch', 0, 358)]
    cases.extend((name, 'self-funded deposit', 0, 560) for name in owned)
    receipt = {}
    for name, decision, calls, size in cases:
        row = trials[name]
        inputs = row['inputs']
        require(len(inputs) == 2 and all(item['decision'] == decision for item in inputs),
                f'{name} wallet decisions differ')
        require(row['signing_calls'] == dict.fromkeys(WALLETS, calls), f'{name} signing calls differ')
        require(row['raw_history_bytes'] == size, f'{name} transport size differs')
        if decision in ('eligible', 'self-funded deposit'):
            positions = {item['wallet']: item['owned_funding_vin'] for item in inputs}
            expected = {'s22alice': [0], 's22bob': [1]} if calls == 0 else dict.fromkeys(WALLETS, [])
            require(positions == expected, f'{name} ownership evidence differs')
        receipt[name] = {'decision': decision, 'calls': row['signing_calls'], 'history_bytes': size}
    return {'file_sha256_observed': digest(raw), 'checked_cases': receipt}


def check_order():
    # A review concerns one fixed unsigned transaction and its funding evidence.
    # Once a wallet finishes, its decision is final for this review. An unfinished
    # review may still refuse. Count calls, irrespective of later broadcast.
    alice_ok, bob_ok, alice_done, bob_done = z3.Bools('alice_ok bob_ok alice_done bob_done')
    alice_clear = z3.And(alice_done, alice_ok)
    bob_clear = z3.And(bob_done, bob_ok)
    pair_ready = z3.And(alice_clear, bob_clear)
    final_refusal = z3.Or(z3.Not(alice_ok), z3.Not(bob_ok))
    checks = {}

    def check(name, condition, expected):
        solver = z3.Solver()
        solver.add(condition)
        result = solver.check()
        require(result == expected, f'{name} returned {result}, expected {expected}')
        checks[name] = str(result)

    check('pair_ready_before_both_reviews_finish',
          z3.And(pair_ready, z3.Not(z3.And(alice_done, bob_done))), z3.unsat)
    check('pair_ready_with_eventual_refusal', z3.And(pair_ready, final_refusal), z3.unsat)
    check('both_finished_and_eligible_but_pair_blocked',
          z3.And(alice_done, bob_done, alice_ok, bob_ok, z3.Not(pair_ready)), z3.unsat)
    for name, clear, other_done, other_ok in (
            ('alice_first', alice_clear, bob_done, bob_ok),
            ('bob_first', bob_clear, alice_done, alice_ok)):
        check(name + '_local_call_before_later_refusal',
              z3.And(clear, z3.Not(other_done), z3.Not(other_ok)), z3.sat)
        check(name + '_same_local_clear_before_later_approval',
              z3.And(clear, z3.Not(other_done), other_ok), z3.sat)

    # Independent executable comparison. The serial coordinator stops on the
    # first refusal. The preflight coordinator reviews both before calling either.
    table = []
    for decisions in itertools.product((False, True), repeat=2):
        for order in ((0, 1), (1, 0)):
            serial = []
            for wallet in order:
                if not decisions[wallet]:
                    break
                serial.append(WALLETS[wallet])
            preflight = [WALLETS[i] for i in order] if all(decisions) else []
            require((serial != preflight) == (decisions[order[0]] and not decisions[order[1]]),
                    'unexpected signing-order distinction')
            table.append({'eligible': list(decisions), 'order': [WALLETS[i] for i in order],
                          'serial_calls': serial, 'preflight_calls': preflight})
    return {'solver': checks, 'modeled_call_traces': table}


SECTION = '''// release-editor: two-wallet-signing-order-v1
== When two restored wallets review a sweep

In Turn 487, both restored Taproot wallets cleared external funding after reviewing 427 bytes of transaction history. Each wallet made one signing call. In the 560-byte self-funded case, Alice recognized funding input 0 and Bob recognized input 1. Both withheld their signatures. Missing history and a transaction-ID mismatch also stopped both wallets before signing.

These four cases give the wallets matching decisions. They leave the order of signature release undetermined when the decisions differ. For a coordinator that promises zero signing calls if either wallet refuses, both reviews must clear the same fixed candidate before the first signing call, assuming each unfinished review can still refuse. A coordinator that signs immediately after a local approval can release one signature before the other wallet refuses. This difference concerns the first signature. Completing a two-signature spend still requires the second one.

Turn 485 held the R8 fixture to 10,280 sat under ordinary operation, stale-state restoration and seed-only restoration. Turn 489 streamed a 713,533-byte parent with 16,384 outputs and checked 16 referenced outputs. Peak traced Python heap was 9,134 bytes for streaming and 722,512 bytes for buffering in the two recorded largest-parent cases. Those figures describe host-side parent parsing. Physical signer memory and the integrated R8 ML-DSA release path remain open.
'''


def update_draft():
    original = DRAFT.read_bytes()
    addition = SECTION.encode('utf-8')
    marker = addition.splitlines()[0]
    if marker in original:
        require(original.count(marker) == 1 and addition in original, 'existing editorial section differs')
        return {'changed': False, 'sha256': digest(original)}
    candidate = original + b'\n\n' + addition
    fd, name = tempfile.mkstemp(prefix='.two-wallet-', suffix='.typ', dir=DRAFT.parent)
    path = Path(name)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(candidate)
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'private-preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)],
                           cwd=ROOT, check=True, timeout=120)
            with pdf.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'private compilation did not produce a PDF')
        shutil.copymode(DRAFT, path)
        require(DRAFT.read_bytes() == original, 'private draft changed during compilation')
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return {'changed': True, 'sha256': digest(candidate)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    result = {'schema': 'sitoshi/release/two-wallet-signing-order/1',
              'archived_proof_stdout_sha256': replay_archived_proofs(),
              'turn487_core_receipt': check_core_archive(),
              'signing_order': check_order(), 'z3_version': z3.get_version_string(),
              'scope': 'Fixed candidate and stable final reviews. Mixed decisions are modeled. Core observations are archive replays. Actual mixed-decision signing order requires an instrumented wallet run.'}
    if args.update_draft:
        result['private_draft'] = update_draft()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
