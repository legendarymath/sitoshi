"""Check the R6.13 accounting invariant and optionally record it in the archival draft."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from z3 import If, Ints, Not, Solver, get_version_string, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
HEADING = '= R6.13 wallet approval across repeated signing requests'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def prove(name, domain, conclusion, examples):
    solver = Solver()
    solver.set(timeout=10000)
    solver.add(*domain)
    for description, conditions in examples.items():
        solver.push()
        solver.add(*conditions)
        result = solver.check()
        solver.pop()
        if result != sat:
            raise RuntimeError(f'{name}: could not reach {description}: {result}')
    solver.add(Not(conclusion))
    result = solver.check()
    if result != unsat:
        detail = solver.model() if result == sat else solver.reason_unknown()
        raise RuntimeError(f'{name}: {result}: {detail}')
    return {'counterexample_query': str(result), 'reachable_examples': list(examples)}


def ledger_proofs():
    # An outpoint can be spent once. Its live exposure is the largest amount
    # an outstanding authorization on that device could still expose on it.
    # 'elsewhere' stands for the sum on all other outpoints of that device.
    live, booked, elsewhere_live, elsewhere_booked, share, exposure = Ints(
        'live booked elsewhere_live elsewhere_booked share exposure')
    state = [live >= 0, live <= booked, elsewhere_live >= 0,
             elsewhere_live <= elsewhere_booked, elsewhere_booked + booked <= share]
    next_booked = If(exposure > booked, exposure, booked)
    next_live = If(exposure > live, exposure, live)
    proofs = {}
    proofs['empty_device'] = prove('empty device', [share >= 0], 0 <= share,
                                   {'unenrolled zero share': [share == 0]})
    proofs['authorize'] = prove(
        'atomic authorize and retain maximum',
        state + [exposure >= 0, elsewhere_booked + next_booked <= share],
        elsewhere_live + next_live <= elsewhere_booked + next_booked,
        {'first exposure at full share': [booked == 0, exposure == share, share > 0],
         'larger replacement with another live coin': [exposure > booked, elsewhere_live > 0],
         'smaller replacement': [exposure < booked, live == booked],
         'full commitment after earlier exposure': [exposure == 0, live > 0]})
    # The authorization guard is exactly the upper half of the new invariant.
    # A refused request emits no signature and leaves the prior state intact.
    proofs['refuse'] = prove('refuse', state + [exposure >= 0, elsewhere_booked + next_booked > share],
                             elsewhere_live + live <= share,
                             {'exhausted share': [elsewhere_booked + booked == share, exposure > booked]})
    # Retirement releases the booking only when the earlier authorizations
    # are no longer spendable. Confirmation depth is an external assumption.
    proofs['retire'] = prove('retire an extinguished liability', state + [live == 0],
                             elsewhere_live <= share,
                             {'nonzero booking released': [booked > 0, elsewhere_live > 0]})
    # During seed-only recovery, old liabilities can survive loss of the
    # stored ledger. Full-commitment signing introduces zero new exposure.
    # 'historic' denotes an upper bound in the proof, not recovered device data.
    historic, still_live = Ints('historic still_live')
    proofs['restore_restricted'] = prove('restricted recovery',
        [still_live >= 0, still_live <= historic, historic <= share, exposure == 0],
        still_live + exposure <= share,
        {'lost ledger with outstanding signatures': [still_live == historic, historic == share, share > 0]})
    # Fold over any finite collection of devices. Counting a common outpoint
    # on two devices is conservative. Shares are fixed while liabilities live.
    prior_live, prior_shares, device_live, device_share = Ints('prior_live prior_shares device_live device_share')
    proofs['device_sum_step'] = prove('append one enrolled device',
        [prior_live >= 0, prior_live <= prior_shares, device_live >= 0, device_live <= device_share],
        prior_live + device_live <= prior_shares + device_share,
        {'both shares exhausted': [prior_live == prior_shares, device_live == device_share, prior_live > 0, device_live > 0],
         'zero-share device': [device_share == 0]})
    budget = Ints('owner_budget')[0]
    proofs['owner_cap'] = prove('respect the owner budget',
        [prior_live >= 0, prior_live <= prior_shares, prior_shares <= budget], prior_live <= budget,
        {'owner cap reached': [prior_live == budget, budget > 0]})
    return proofs


def replay(path, marker=None):
    script = ROOT / path
    result = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True, timeout=90)
    if result.returncode or (marker and marker not in result.stdout):
        diagnostic = (result.stdout + result.stderr)[-2500:].decode(errors='replace')
        raise RuntimeError(f'{path} failed replay or omitted its expected receipt: {diagnostic}')
    return {'source_sha256': sha(script.read_bytes()), 'stdout_sha256': sha(result.stdout), 'exit': result.returncode}


SECTION = '''= R6.13 wallet approval across repeated signing requests

An enrolled device reserves the largest exposure it has authorized on each outpoint. Signing the same coin for a smaller amount leaves its earlier reservation in place. A larger amount consumes only the increase. The signer must record that increase durably and atomically before releasing the signature. Turn 329 exercised 25 policy vectors, with 13 signatures authorized and 12 requests refused.

The release proof checks one arbitrary signing step with Z3. It represents every other coin by the sum of its reservations. Starting from an empty ledger, each permitted step keeps outstanding exposure within the device share. Summing those shares bounds the owner's exposure across any finite sequence of requests and any finite number of enrolled devices. This argument assumes the signer computes each request's exposure correctly and that shares with outstanding liabilities cannot be reassigned.

Retirement assumes earlier signatures on the spent coin can no longer take effect. R6.13 uses six confirmations under its stated reorganization assumption. During seed-only recovery, the proof continues to count prior authorizations. The restricted signer adds zero exposure until the required recovery sweep reaches retirement depth. Device persistence and chain finality are assumptions of the accounting proof.

Turn 337 checked a separate part of recovery. The software providers reproduced both keys from NIST's published primitive seed inputs for 25 ML-DSA-44 cases and 10 SLH-DSA-SHA2-128s cases. Those tests cover key generation. They give no evidence that a restored device recovered its outstanding approvals.
'''


def update_draft():
    original = DRAFT.read_bytes()
    source = original.decode('utf-8').replace('\r\n', '\n')
    if HEADING in source:
        if SECTION.rstrip() not in source:
            raise RuntimeError('The draft already has an edited section with this heading. Preserve the editor’s text.')
        return {'changed': False, 'source_sha256': sha(original)}
    newline = '\r\n' if b'\r\n' in original else '\n'
    updated = original + (newline * 2 + SECTION.replace('\n', newline)).encode('utf-8')
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
            out.write(updated)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=60)
            preview = pdf.read_bytes()
            if not preview.startswith(b'%PDF-'):
                raise RuntimeError('Missing private compilation output')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('The archival draft changed during compilation. Retry against the current version.')
        candidate.chmod(DRAFT.stat().st_mode & 0o777)
        os.replace(candidate, DRAFT)
        return {'changed': True, 'source_sha256': sha(updated), 'private_pdf_sha256': sha(preview)}
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    receipt = {'z3_version': get_version_string(), 'accounting_proofs': ledger_proofs()}
    checks = {'specs/drafts/sit_bip_0002_r613_outpoint_exposure_ledger.py': b'PASS R6.13:',
              'implementation/formal/migration_destination_binding_z3.py': None,
              'implementation/formal/release_block_weight_archive_replay.py': None}
    receipt['repository_replay'] = {path: replay(path, marker) for path, marker in checks.items()}
    if args.update_draft:
        receipt['draft'] = update_draft()
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
