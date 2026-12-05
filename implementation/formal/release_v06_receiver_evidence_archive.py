"""Reconcile the frozen sweep evidence in a private build before updating the draft."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
RELEASES = Path('specs/releases')
PUBLIC_NAME = 'Sitoshi-PQ-BTC-v0.5.pdf'
PUBLIC_HASH = 'a2b4eecabc563b9d50d2738589db2390c55da209c84bac4a76f4d4de0c53ec85'
PROOF = Path('implementation/formal/release_absolute_fee_cap_representability_z3.py')
LABEL = 'sit-v06-receiver-evidence-t755'
NOTE = '''

= Sweep fees at the receiving node <sit-v06-receiver-evidence-t755>

*Candidate for v0.6.* The signer checks the fee of the signed replacement against its absolute satoshi cap. The receiving node separately decides whether it can accept those bytes against its current chain and mempool.

*Amount approved by the signer.* In Turn 752, all 11 signed-child journal vectors and all 6 absolute-cap vectors passed. For the same-size replacement with the wallet's child present, the signer submitted 3,442 sat at the cap. It withheld 3,443 sat even though Core 28 would admit that transaction. For the growing replacement in Turn 747, the receiver admitted 3,672 sat and the signer quoted 4,862 sat. Turn 750 separately signed and submitted a 4,000 sat replacement within that interval.

*Identity and time of the read.* Turn 754 used two local TLS gateways and one honest Core backend. The selected gateway received both child lookups. The other received only the control ping. At the same block tip, inserting the signed 2,000 sat child advanced the mempool sequence from 2 to 3. The authenticated answer describes the receiver at the time of the read.

*Cost of reading the sequence.* In Turn 753 the two sequence responses together occupied 396, 1,470, 4,686 and 8,974 response-body bytes with 2, 10, 34 and 66 mempool transactions respectively. At 66 transactions, the two lists contained 8,448 bytes of hexadecimal transaction IDs. These sizes exclude HTTP headers, TLS framing and the separate tip and package reads.

*Effect of a chain change.* In Turn 755 the same signed replacement and saved PSBT gave a fee of 6,000 sat throughout. At height 103 the first branch had already spent one input and Core returned `missing-inputs`. Its sibling left both inputs available and Core admitted the replacement in its admission test. Returning to the first branch restored the original refusal. The saved amounts support fee recovery. A fresh admission decision requires the receiver's current state.
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def public_checksum():
    folder = ROOT / RELEASES
    digest = hashlib.sha256((folder / PUBLIC_NAME).read_bytes()).hexdigest()
    entries = (folder / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    matching = []
    for entry in entries:
        match = re.fullmatch(r'\s*([a-fA-F0-9]{64})\s+\*?(.+?)\s*', entry)
        if match and Path(match.group(2)).name == PUBLIC_NAME:
            matching.append(match.group(1).lower())
    require(matching == [PUBLIC_HASH] and digest == PUBLIC_HASH, 'Public v0.5 PDF and checksum manifest must agree')
    return digest


def replay_formal(stage):
    # The prior release checker can edit its draft. Give it a disposable copy.
    completed = subprocess.run([sys.executable, '-B', str(stage / PROOF)], cwd=stage,
                               stdout=subprocess.PIPE, text=True, check=True, timeout=300)
    reports = []
    for line in completed.stdout.splitlines():
        if line.lstrip().startswith('{'):
            try:
                record = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(record, dict) and 'sweep_fee_cap_proofs' in record:
                reports.append(record)
    require(len(reports) == 1, 'Expected the structured Turn 748 proof report')
    report = reports[0]
    require(report['result'] == 'PASS' and report['public_v05_sha256'] == PUBLIC_HASH, 'Fee-cap replay or public hash failed')
    external = report['external_migration_replay']
    require(external['file'] == 'migration_destination_binding_z3.py' and external['checked_results'] == 9,
            'External migration replay incomplete')
    rows = report['sweep_fee_cap_proofs']
    require(sorted((r['inputs'], r['vbytes'], r['example_cap_sat']) for r in rows) == [(2, 169, 846), (40, 2354, 11771)],
            'Unexpected signed sweep shapes')
    for row in rows:
        for rounding in ('floor', 'ceiling'):
            require(row['rounds'][rounding]['inverse_interval_counterexample'] == 'unsat', 'Fee-cap equivalence failed')
    return external, rows


def check_receiver_bytes():
    # The measured counts and response lengths come from Turn 753. Use the
    # smallest observation to calibrate the envelope and hold the others out.
    fixtures = [(2, 1, 396), (10, 2, 1470), (34, 2, 4686), (66, 2, 8974)]
    fixed = None
    rows = []
    for count, sequence_digits, observed_pair in fixtures:
        txids = [hashlib.sha256(i.to_bytes(4, 'big')).hexdigest() for i in range(count)]
        encoded = json.dumps(txids, separators=(',', ':')).encode('ascii')
        if fixed is None:
            fixed = observed_pair // 2 - len(encoded) - sequence_digits
        calculated = 2 * (fixed + len(encoded) + sequence_digits)
        require(calculated == observed_pair, f'Response-body size disagrees at {count} transactions')
        rows.append({'mempool_transactions': count, 'observed_pair_bytes': observed_pair,
                     'calculated_pair_bytes': calculated, 'txid_text_bytes_in_pair': 2 * sum(map(len, txids))})
    require(rows[-1]['txid_text_bytes_in_pair'] == 8448, 'Transaction-ID byte count disagrees with the archive')
    return rows


def install_draft(original, candidate):
    target = ROOT / DRAFT
    if target.read_bytes() != original:
        raise RuntimeError('The live draft changed during verification. Retry against the updated draft.')
    if candidate == original:
        return 'already current'
    with tempfile.NamedTemporaryFile(dir=target.parent, prefix='.receiver-archive-', delete=False) as handle:
        tmp = Path(handle.name)
    try:
        tmp.write_bytes(candidate)
        shutil.copymode(target, tmp)
        require(target.read_bytes() == original, 'Concurrent draft edit before installation')
        os.replace(tmp, target)
    finally:
        tmp.unlink(missing_ok=True)
    return 'updated'


def main():
    digest = public_checksum()
    original = (ROOT / DRAFT).read_bytes()
    note = NOTE.encode('utf-8')
    if LABEL.encode('ascii') in original:
        require(original.count(note) == 1 and original.count(LABEL.encode('ascii')) == 1,
                'Existing archive section differs. Preserve the editorial change for review.')
        candidate = original
    else:
        candidate = original + note
    sizes = check_receiver_bytes()
    with tempfile.TemporaryDirectory(prefix='sitoshi-release-evidence-') as directory:
        stage = Path(directory)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / name, stage / name, ignore=shutil.ignore_patterns('__pycache__'))
        external, sweep = replay_formal(stage)
        # Discard the historical proof runner's private draft edits. Test the
        # exact candidate bytes that will be installed in the live tree.
        (stage / DRAFT).write_bytes(candidate)
        result = subprocess.run(['typst', 'query', '--root', str(stage), str(stage / DRAFT), '<' + LABEL + '>'],
                                cwd=stage, capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise RuntimeError(result.stderr)
        headings = json.loads(result.stdout)
        require(len(headings) == 1 and headings[0].get('func') == 'heading', 'Archival heading missing from evaluated Typst source')
    require(public_checksum() == digest, 'Public v0.5 changed during verification')
    state = install_draft(original, candidate)
    print(json.dumps({'result': 'PASS', 'external_migration': external, 'sitoshi_sweep_shapes': len(sweep),
                      'turn_753_serialization_reconciliation': sizes, 'draft': state, 'public_v05_sha256': digest,
                      'scope': 'Formal scripts replayed. Receiver byte counts independently reconciled. Core and TLS observations attributed to their original RunPod turns.'}))


if __name__ == '__main__':
    main()
