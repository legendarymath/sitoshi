"""Check what the Core 28 receipts establish about the Hourglass version marker."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import And, Int, Not, Or, Solver, get_version_string, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
TITLE = '== Hourglass deployment evidence on Bitcoin Core 28'
ENTRY = '''

== Hourglass deployment evidence on Bitcoin Core 28

For a withdrawal designated as tagged, the proposed marker requires transaction version 4. Turn 116 measured standard mempool admission for versions 1, 2 and 3. Core rejected version 4 with the reason “version” and subsequently accepted a version 4 spend in a block. Turn 117 independently admitted and mined its version 2 withdrawal. These measurements concern the recorded Core 28 configuration.

The marker therefore has two different deployment consequences. A wallet that adopts it loses the standard admission path observed on that build. A miner using the old rules can still confirm the tested version 2 payment, which fails the proposed marker. A model that starts with payments already marked version 4 can establish a filtering property for those payments. It cannot establish compatibility for the full set of payments an old miner can confirm. These receipts provide no estimate of miner adoption or fork frequency. The deployment veto stays open.

Changing a signed payment also affects its descendants. In Turns 119 and 120, changing the parent version changed its transaction ID. In the two-key recovery fixture, the saved child required both the new outpoint and a fresh signature from the recovery signer.

== Wallet approval transport and first key disclosure

Turn 121 tested one Taproot key-path PSBT with a separately enrolled PQ key per profile. For both ML-DSA-44 and SLH-DSA-SHA2-128s, the wallet observed both approvals when the PQ carrier came first in the merge. The opposite order failed that wallet check. In the SLH case the PQ-first merge added 7,871 binary PSBT bytes and finalization added zero transaction bytes. The finalized witness contained one 64-byte item. The wallet must check its required approvals while it still has the PSBT.

Turn 122 reproduced the SIT-BIP-0002 reference benchmark and passed the first-disclosure bounds. The R7 reference weighs 2,658 WU. Each distinct ML-DSA key used in a transaction adds 1,315 witness bytes for its first disclosure relative to a reference. The published 1,503-reference count uses a 3,995,672 WU comparison budget and prices every input as a reference. A wallet estimating a batch must count first disclosures separately in each transaction.
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def marker_checks():
    # Fixed observations from the supplied receipts. Unknown versions and other
    # Core configurations stay outside the domain. The fixtures designate the
    # deposit as tagged. Core did not execute a patched Hourglass validator.
    version = Int('version')
    measured = Or(*[version == n for n in (1, 2, 3, 4)])
    standard = Or(*[version == n for n in (1, 2, 3)])
    marker = version == 4
    # Positive block observations only. This is not Core's block-validity rule.
    observed_in_block = Or(version == 2, version == 4)
    cases = [
        ('standard_and_passes_marker', And(standard, marker), unsat),
        ('mined_v2_standard_and_fails_marker', And(version == 2, observed_in_block, standard, Not(marker)), sat),
        ('mined_v4_passes_marker_and_fails_standard', And(version == 4, observed_in_block, marker, Not(standard)), sat),
        ('marked_observed_block_payment_fails_marker', And(observed_in_block, marker, Not(marker)), unsat),
    ]
    results = {}
    for label, condition, expected in cases:
        solver = Solver()
        solver.add(measured, condition)
        actual = solver.check()
        require(actual == expected, f'{label}: expected {expected}, got {actual}')
        row = {'result': str(actual)}
        if actual == sat:
            row['version'] = solver.model().eval(version).as_long()
        results[label] = row
    return results


def replay(directory, relative_path):
    run = subprocess.run([sys.executable, str(directory / relative_path)], cwd=directory,
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
    require(run.returncode == 0, f'{relative_path} failed:\n{run.stdout[-3000:]}')
    return run.stdout


def json_documents(output):
    decoder = json.JSONDecoder()
    lines = output.splitlines(keepends=True)
    offset = 0
    for line in lines:
        if line.startswith(('{', '[')):
            try:
                value, _ = decoder.raw_decode(output, offset)
            except ValueError:
                pass
            else:
                yield value
        offset += len(line)


def repository_replays():
    # Older editorial harnesses can render drafts or write benchmark receipts.
    # Keep all replay outputs private to this run.
    with tempfile.TemporaryDirectory() as tmp:
        workspace = Path(tmp)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / name, workspace / name, ignore=shutil.ignore_patterns('__pycache__'))
        migration = replay(workspace, 'implementation/formal/migration_destination_binding_z3.py')
        rows = next((v for v in json_documents(migration) if isinstance(v, list) and v and all(isinstance(r, dict) and 'bind_every_spend' in r for r in v)), None)
        require(rows is not None, 'Missing migration destination-binding receipt')
        observed = {(r['bind_every_spend'], r['query'], r['result']) for r in rows
                    if r.get('wait_blocks') == 12 and r.get('key_recovery_delay_blocks') == 0}
        expected = {(False, 'committed_destination', 'sat'), (False, 'different_destination', 'sat'),
                    (True, 'committed_destination', 'sat'), (True, 'different_destination', 'unsat')}
        require(observed == expected, 'External migration replay differs from the recorded four controls')
        hourglass = replay(workspace, 'implementation/formal/release_hourglass_discrete_fee_quote_z3.py')
        result = next((v for v in json_documents(hourglass) if isinstance(v, dict) and 'wallet_fixture' in v), None)
        require(result is not None, 'Missing original Hourglass fee receipt')
        fees = result['wallet_fixture']['strict_fee_by_number_of_capacities']
        require(fees == {'11751': 84, '12251': 166}, f'Hourglass fee distribution changed: {fees}')
        require(result['public_v01_sha256'] == PUBLIC_SHA, 'Replay public digest changed')
        return {'migration_controls': len(observed), 'hourglass_capacity_counts_by_fee_sat': fees}


def render(candidate, output):
    compiler = shutil.which('typst')
    if compiler:
        subprocess.run([compiler, 'compile', '--root', str(ROOT), str(candidate), str(output)], check=True, timeout=90)
    else:
        import typst
        typst.compile(str(candidate), output=str(output), root=str(ROOT))
    require(output.read_bytes().startswith(b'%PDF-'), 'Typst did not produce a PDF')


def archive(record):
    original = SOURCE.read_bytes()
    prior = original.decode('utf-8')
    normalized = prior.replace('\r\n', '\n')
    if TITLE in normalized:
        require(normalized.count(TITLE) == 1 and ENTRY.strip() in normalized, 'Existing archival entry differs')
        candidate_bytes = original
    else:
        newline = '\r\n' if b'\r\n' in original else '\n'
        candidate_bytes = original + ENTRY.replace('\n', newline).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=SOURCE.parent, prefix='release_marker_', suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(candidate_bytes)
        with tempfile.TemporaryDirectory() as tmp:
            render(candidate, Path(tmp) / 'draft.pdf')
        require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'Public v0.1 digest mismatch')
        require(SOURCE.read_bytes() == original, 'Archival source changed during render. Retry on the new source.')
        if record and candidate_bytes != original:
            shutil.copymode(SOURCE, candidate)
            os.replace(candidate, SOURCE)
        if record:
            require(SOURCE.read_bytes() == candidate_bytes, 'Recorded source differs from rendered source')
        return {'rendered_source_sha256': hashlib.sha256(candidate_bytes).hexdigest(), 'recorded': record}
    finally:
        if candidate.exists():
            candidate.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='Record the archival entry after verification and rendering')
    args = parser.parse_args()
    checks = marker_checks()
    replays = repository_replays()
    result = {'z3_version': get_version_string(), 'core_observation_turns': [116, 117],
              'marker_scope': checks, 'replays': replays, 'archive': archive(args.record),
              'public_v01_sha256': PUBLIC_SHA}
    print(json.dumps(result, indent=2))
    print('PASS marker scope, migration and Hourglass replays, public digest and archival render')


if __name__ == '__main__':
    main()
