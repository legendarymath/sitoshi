"""Verify what a wallet can report from incomplete migration and R16 records."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3 as z

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay(path, markers):
    source = ROOT / path
    source_hash = digest(source.read_bytes())
    run = subprocess.run([sys.executable, str(source)], cwd=ROOT, capture_output=True, text=True, timeout=600)
    require(run.returncode == 0, f'{path} failed\n{run.stdout[-1600:]}\n{run.stderr[-2000:]}')
    for marker in markers:
        require(marker in run.stdout, f'{path} receipt missing {marker!r}\n{run.stdout[-1600:]}')
    require(digest(source.read_bytes()) == source_hash, f'{path} changed during replay')
    return source_hash


def check(label, expected, *conditions):
    solver = z.Solver()
    solver.set(timeout=30000)
    solver.add(*conditions)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == z.sat else solver.reason_unknown() if result == z.unknown else str(result)
        raise RuntimeError(f'{label}: expected {expected}, got {result}: {detail}')


def winner(keys, opened):
    result = z.IntVal(0)  # No counted opening.
    for key, valid in reversed(list(zip(keys, opened))):
        result = z.If(valid, key, result)
    return result


def migration_check():
    # The active-chain registration list and its priority order are known.
    # States describe valid, timely, commitment-matching openings only.
    n = 5
    keys = [z.Int(f'key_{i}') for i in range(n)]
    states = [z.Int(f'state_{i}') for i in range(n)]  # 0 excluded, 1 unresolved, 2 verified
    actual = [z.Bool(f'opened_{i}') for i in range(n)]
    target = z.Int('candidate_key')
    domain = [target >= 0] + [key > 0 for key in keys] + [z.And(s >= 0, s <= 2) for s in states]
    must = [s == 2 for s in states]
    may = [s != 0 for s in states]

    def compatible(bits):
        return z.And(*[z.And(z.Implies(m, b), z.Implies(b, p)) for m, b, p in zip(must, bits, may)])

    possible = [z.And(target == 0, *[z.Not(m) for m in must])]
    for i in range(n):
        possible.append(z.And(target == keys[i], may[i], *[z.Not(m) for m in must[:i]]))
    reported = z.Or(*possible)
    check('no omitted winner', z.unsat, *domain, compatible(actual), winner(keys, actual) == target, z.Not(reported))

    # Construct a compatible completion for each reported key, including zero.
    witness = [z.Or(m, z.And(p, k == target)) for m, p, k in zip(must, may, keys)]
    check('no invented winner', z.unsat, *domain, reported,
          z.Or(z.Not(compatible(witness)), winner(keys, witness) != target))

    # One missing deadline-block opening. Both registrations precede that block.
    # The later registration already has a verified opening in the retained history.
    gap = z.Bool('valid_earlier_opening_in_missing_block')
    distinct = winner([11, 22], [gap, z.BoolVal(True)])
    repeated = winner([22, 22], [gap, z.BoolVal(True)])
    check('earlier key possible', z.sat, distinct == 11)
    check('later key possible', z.sat, distinct == 22)
    check('duplicate registration preserves key', z.unsat, repeated != 22)
    check('complete negative record resolves later key', z.unsat, z.Not(gap), distinct != 22)
    check('verified earlier opening resolves earlier key', z.unsat, gap, distinct != 11)
    return {'ordered_tickets': n, 'candidate_set_exact_in_model': True,
            'distinct_key_fixture': [11, 22], 'same_key_fixture': [22],
            'scope': 'Complete ordered registration index for one deposit on one branch. Unresolved opening statuses vary independently. The proof compares wallet record summaries and makes no claim that different blocks have identical hashes.'}


def hourglass_check():
    # R16 receipt below fixes the last numeric table entry. A counted block
    # contributes one to k-prime. Missing records carry no classification here.
    known, missing, counted = z.Ints('known missing counted_among_missing')
    cap = 588
    bounds = [known >= 0, missing >= 0, known + missing <= 2016, counted >= 0, counted <= missing]
    numeric = known + counted <= cap
    check('all completions have numeric advice', z.unsat, *bounds, known + missing <= cap, z.Not(numeric))
    check('all completions require full validation', z.unsat, *bounds, known > cap, numeric)
    check('both dispositions attainable across boundary', z.unsat, *bounds,
          known <= cap, known + missing > cap,
          z.Not(z.And(z.substitute(numeric, (counted, z.IntVal(0))),
                      z.Not(z.substitute(numeric, (counted, missing))))))
    check('one missing record permits numeric advice', z.sat, *bounds, known == cap, missing == 1, numeric)
    check('one missing record permits fallback', z.sat, *bounds, known == cap, missing == 1, z.Not(numeric))
    return {'last_numeric_count': cap, 'depth_at_last_numeric_count': 144,
            'one_unclassified_block_at_boundary': ['depth 144', 'full validation'],
            'scope': 'Sensitivity of the published R16 advice to an unresolved classification. Numeric depths can also differ within the table. No inference about miner behavior or activation.'}


ARCHIVE = '''// BEGIN release-editor partial-history review, council turns 185-193
#pagebreak(weak: true)
= What a restoring wallet can establish

*Commit-reveal migration.* The Turn 192 draft fixes the opening deadline at the registration cutoff plus 2,016 blocks. A qualifying opening must confirm after its registration and by the deadline on the active branch. The earliest qualifying registration wins. The draft asks wallets to wait for six confirmations of the deadline block. A reorganization can replace that block while leaving the deadline height fixed.

Turn 192 enumerated 599,844 reduced-chain histories. Its deadline rule resolved 380,184 owner histories and recorded 59,226 losses from late owner openings. Replacing the deadline block changed the modeled outcome in 81,936 histories. Turn 185's separate test priced 1,000 individual 193-vB registrations at 193,000 sat (0.00193 BTC) at 1 sat/vB.

*Wallet recovery.* For one deposit, first establish the complete registration order on the active branch. A key is a possible winner if one of its registrations could have a valid timely opening and every earlier registration could lack one. Include the possibility of no winner if every registration could lack a valid opening. Project the result onto distinct keys. An unresolved earlier registration for the same key can leave the winning ticket uncertain while the winning key is already known.

The five-ticket Z3 check proves both directions of this rule when unresolved openings can vary independently. With an earlier unresolved key and a later verified key, it constructs both outcomes. Recovering the missing block's opening evidence distinguishes them. The result assumes the registration list is complete and already ordered. Confirmation depth alone supplies neither that list nor the missing record.

*SIT-BIP-0401 Hourglass.* Turn 187 published numeric R16 advice through 588 counted blocks in a 2,016-block window. The depth is 8 at count zero, 13 at count 80 and 144 at count 588. Higher counts direct wallets to full validation. The release check holds 588 counted blocks fixed and varies the classification of one additional block. Both dispositions are possible from that partial tally. This concerns the wallet's advisory depth. Activation follows the proposal's separate signaling rule.

*Deployment decision.* At the close of Turn 193 the council recorded 0/5 sign-off and an open Red-Team veto. R16 supplies the depth table. R17's objection to using the quoted canary fee as evidence remains under review. Turn 189 also found identical selected Core block statistics for payments on opposite sides of the strict R15 fee test. A reviewer needs the evidence for the individual eligible payment to reproduce that classification.
// END release-editor partial-history review, council turns 185-193
'''


def refresh_draft():
    original = DRAFT.read_bytes()
    start = ARCHIVE.splitlines()[0].encode()
    end = ARCHIVE.splitlines()[-1].encode()
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    section = ARCHIVE.encode().replace(b'\n', newline)
    if start in original or end in original:
        require(original.count(start) == 1 and original.count(end) == 1 and section in original,
                'Existing review section differs. Preserve the current editorial changes.')
        candidate = original
    else:
        candidate = original + newline * 2 + section

    # Compile next to the draft so relative includes retain their meaning.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        staged = Path(stream.name)
    try:
        staged.write_bytes(candidate)
        shutil.copymode(DRAFT, staged)
        with tempfile.TemporaryDirectory() as temp:
            rendered = Path(temp) / 'archival-proof.pdf'
            cli = shutil.which('typst')
            if cli:
                subprocess.run([cli, 'compile', '--root', str(ROOT), str(staged), str(rendered)], check=True, timeout=120)
            else:
                import typst
                typst.compile(str(staged), output=str(rendered), root=str(ROOT))
            pdf = rendered.read_bytes()
            require(pdf.startswith(b'%PDF-') and b'%%EOF' in pdf[-1024:], 'Incomplete archival render')
        require(DRAFT.read_bytes() == original, 'Draft changed during render. Retry against the updated draft.')
        if candidate != original:
            os.replace(staged, DRAFT)
        return {'path': str(DRAFT.relative_to(ROOT)), 'source_sha256': digest(candidate), 'test_render_sha256': digest(pdf)}
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refresh-draft', action='store_true')
    args = parser.parse_args()
    targets = {
        'implementation/formal/migration_destination_binding_z3.py': [],
        'specs/drafts/sit_commit_reveal_opening_deadline.py': [
            'PASS commit-reveal opening deadline:', 'histories=599844', 'ruleB_owner_resolved=380184',
            'ruleB_late_losses=59226', 'flips_if_H_D_reorged=81936'],
        'specs/drafts/sit_bip_0401_r16_full_range_depth.py': [
            'PASS SIT-BIP-0401 R16:', 'Z published for kprime 0..588', 'Z=144 at cap', 'Z(0)=8 Z(80)=13']}
    receipt = {'sources_replayed_sha256': {path: replay(path, markers) for path, markers in targets.items()},
               'z3_version': z.get_version_string(), 'migration': migration_check(), 'hourglass': hourglass_check()}
    if PUBLIC.exists():
        actual = digest(PUBLIC.read_bytes())
        require(actual == PUBLIC_SHA, 'Existing public v0.1 PDF digest differs')
        receipt['public_v01_sha256_verified'] = actual
    else:
        receipt['public_v01_check'] = 'PDF absent from this checkout; no public digest verification in this run'
    if args.refresh_draft:
        receipt['archival_draft'] = refresh_draft()
    print(json.dumps(receipt, indent=2, sort_keys=True))
    print('PASS migration winner projection, R16 advice boundary and repository replays')


if __name__ == '__main__':
    main()
