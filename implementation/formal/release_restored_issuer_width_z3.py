"""Check the issuer evidence behind a restored sweep's prior-size bound."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import And, Bool, BoolSort, ForAll, Function, If, Implies, Int, IntSort, Ints, Not, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BASE_SHA = 'b5c71816385824f5e46113a323a2471071a38b0a8c90107201b3555dc87fd155'
PUBLIC_SHA = 'a007549d3a7e4404e0aaf2657e11b811fb5f5e9bbe91a65c0a5ee16764a8d3a4'
RESTORE = 'implementation/crypto/sweep_restored_signature_width_evidence.py'
FEE = 'implementation/formal/release_0103_replacement_fee_z3.py'
NOTE = '''

== Recovering a co-signed sweep's size from backup

For the SIT-BIP-0102 R5.7-g4 prior-size calculation, a Taproot key-path signature using ALL contributes one more witness byte than a signature using DEFAULT. When the device relies on issuer history, it may count that byte for an input only if authenticated evidence covers every issuer that could have signed the relevant prior copy and establishes the longer encoding for each. One issuer's complete local history leaves the byte uncertain if another authorized issuer could have used DEFAULT. An uncredited byte still counts in the serialized transaction whenever it is present. R5.7-g4's missing-log rule continues to apply to older log formats.

Turn 643 decoded all 256 encodings for eight inputs and all 512 for nine inputs with Bitcoin Core 28. The eight-input fixture ranged from 514 to 516 vB and the nine-input fixture from 571 to 574 vB. Across 72 and 80 modeled recovery cases respectively, the largest conservative gaps were 2 and 3 vB. The fixtures establish serialized size. They do not establish which witness a peer received, authenticate a backup, or measure a replacement fee.

== Cost of checking a shared funding proof

In Turn 641, 64 individual funding proofs from one regtest block totaled 21,824 bytes, including when requested in one HTTP batch. A shared proof for the same deposits occupied 2,183 bytes. Bitcoin Core process CPU time on that run was approximately 39.25 ms for separate requests, 20.43 ms for the HTTP batch and 0.82 ms for the shared proof. These figures measure block-inclusion proof service. The SIT-BIP-0103 enrollment meter separately counts funding transaction bodies.
'''.encode('utf-8')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay(path):
    run = subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT, text=True, capture_output=True, timeout=150)
    require(run.returncode == 0, f'{path} failed\n{run.stderr[-2000:]}\n{run.stdout[-1000:]}')
    return run.stdout


def report_line(output, key):
    for line in reversed(output.splitlines()):
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if isinstance(row, dict) and key in row:
            return row
    raise RuntimeError(f'Missing repository result {key}')


def repository_checks():
    restore = report_line(replay(RESTORE), 'layouts')
    require(restore['result'] == 'PASS' and restore['core'] == '/Satoshi:28.0.0/', 'Core restore replay or version changed')
    fields = ('inputs', 'decoded_encodings', 'base_weight_wu', 'default_vsize', 'all_vsize', 'restore_cases', 'max_conservative_loss_vb', 'prefix_histories_overstated_by_each_shortcut')
    observed = sorted(tuple(row[key] for key in fields) for row in restore['layouts'])
    require(observed == [(8, 256, 2054, 514, 516, 72, 2, 7), (9, 512, 2284, 571, 574, 80, 3, 9)], 'Turn 643 fixture results changed')
    fee = report_line(replay(FEE), 'fixed_family_z3')
    require(fee['external_replay'] == 'implementation/formal/migration_destination_binding_z3.py', 'External migration replay missing')
    require(fee['fixed_family_z3']['one_sat_over'] == 'unsat' and fee['fixed_family_z3']['exact_cap_reachable'] == 'sat', 'SIT-BIP-0103 cap boundary changed')
    return {'core': restore['core'], 'restore_layouts': restore['layouts'], 'external_replay': fee['external_replay'], 'fixed_family_z3': fee['fixed_family_z3'], 'source_sha256': {p: digest((ROOT / p).read_bytes()) for p in (RESTORE, FEE, fee['external_replay'])}}


def width_proofs():
    results = {}

    def check(name, expected, *facts):
        solver = Solver()
        solver.set(timeout=5000)
        solver.add(*facts)
        outcome = solver.check()
        require(outcome == expected, f'{name}: expected {expected}, got {outcome}')
        results[name] = str(outcome)

    # All predicates refer to one input and the same set of possible prior copies.
    i, actual_issuer = Ints('issuer actual_issuer')
    authorized = Function('authorized', IntSort(), BoolSort())
    listed = Function('listed', IntSort(), BoolSort())
    always_long = Function('authenticated_long_only_history', IntSort(), BoolSort())
    long_signature = Bool('actual_signature_has_extra_byte')
    roster_complete = ForAll(i, Implies(authorized(i), listed(i)))
    all_listed_long = ForAll(i, Implies(listed(i), always_long(i)))
    truthful = Implies(always_long(actual_issuer), long_signature)
    facts = [authorized(actual_issuer), truthful, all_listed_long]
    check('complete_long_only_evidence_cannot_credit_default', unsat, *facts, roster_complete, Not(long_signature))
    check('complete_evidence_can_credit_all', sat, *facts, roster_complete, long_signature)
    check('stale_roster_can_miss_default', sat, *facts, actual_issuer == 1, authorized(0), listed(0), Not(listed(1)), Not(long_signature))

    credited, actual, n, base = Ints('credited actual inputs base_weight')
    credit_bit, actual_bit = Bool('credit_bit'), Bool('actual_bit')
    check('adding_a_sound_input_preserves_the_count_bound', unsat, credited >= 0, credited <= actual, Implies(credit_bit, actual_bit), credited + If(credit_bit, 1, 0) > actual + If(actual_bit, 1, 0))
    bounds = [base > 0, n >= 0, credited >= 0, credited <= actual, actual <= n]
    lower = (base + credited + 3) / 4
    decoded = (base + actual + 3) / 4
    check('restored_vsize_cannot_exceed_decoded_vsize', unsat, *bounds, lower > decoded)
    check('vsize_loss_bounded_by_uncertain_bytes', unsat, *bounds, decoded - lower > (actual - credited + 3) / 4)
    for inputs, weight, gap in [(8, 2054, 2), (9, 2284, 3)]:
        check(f'fixture_{inputs}_gap_reachable', sat, *bounds, n == inputs, base == weight, credited == 0, actual == n, decoded - lower == gap)
    return results


def archive(apply):
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.4.pdf'
    require(digest(public.read_bytes()) == PUBLIC_SHA, 'Public v0.4 checksum mismatch')
    before = DRAFT.read_bytes()
    base = before[:-len(NOTE)] if before.endswith(NOTE) else before
    require(digest(base) == BASE_SHA, 'Private draft moved since Turn 642. Reconcile before editing.')
    candidate = base + NOTE
    # The preceding private draft was rendered in Turn 642. This check renders
    # only the exact new Typst fragment. The public compiler has a separate gate.
    with tempfile.TemporaryDirectory() as tmp:
        section = Path(tmp) / 'section.typ'
        section.write_bytes(NOTE)
        pdf = section.with_suffix('.pdf')
        subprocess.run(['typst', 'compile', str(section), str(pdf)], check=True, timeout=30)
        require(pdf.read_bytes().startswith(b'%PDF-'), 'Typst section render missing')
    if apply and before != candidate:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
            name = Path(staged.name)
        try:
            name.write_bytes(candidate)
            shutil.copymode(DRAFT, name)
            require(DRAFT.read_bytes() == before, 'Private draft changed during verification')
            os.replace(name, DRAFT)
        finally:
            name.unlink(missing_ok=True)
    if apply:
        require(DRAFT.read_bytes() == candidate, 'Installed source differs from checked edit')
    return {'base_sha256': BASE_SHA, 'candidate_sha256': digest(candidate), 'installed': apply, 'render_scope': 'added private Typst sections', 'public_v04_sha256': PUBLIC_SHA}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    repo = repository_checks()
    proofs = width_proofs()
    record = archive(args.apply)
    print(json.dumps({'result': 'PASS', 'repository': repo, 'z3': proofs, 'archive': record}, sort_keys=True))
