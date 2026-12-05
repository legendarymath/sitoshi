"""Reproduce the sponsored-commitment evidence and stage its archival record."""

import argparse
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
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
RESTORE = ROOT / 'implementation/regtest/dormant_sponsored_commit_restore.py'
RETENTION = ROOT / 'implementation/formal/release_confirmation_depth_retention_z3.py'
HEADING = '== Dormant migration funding and recovery records'
SECTION = '''== Dormant migration funding and recovery records

A dormant holder needs to preserve both the coin and the secrecy of its public key until reveal. Turn 834 tested these conditions separately on Bitcoin Core 28. Spending the protected P2WPKH coin to fund the commitment consumed the outpoint, and Core rejected the original transfer with `missing-inputs`. Using a second coin locked to the same key preserved the outpoint and the transfer mined, but the commitment witness disclosed the protected public key. Using a second coin locked to a fresh key allowed the transfer to mine and kept the protected key out of the commitment witness. Each commitment weighed 609 WU in that run. The test covered disclosure in this witness. Earlier key exposure and safety during reveal remain open questions.

A sponsor can pay the commitment fee. In Turn 833 the restored owner wallet discovered the commitment that paid 1,000 sat to a fresh owner address. That transaction weighed 740 WU and paid a 372 sat fee. The commitment with only sponsor change alongside its data output weighed 616 WU and paid a 310 sat fee. The wallet scan missed it. With the saved transaction, its matching inclusion proof and the opening material, the owner verified either commitment. Exchanging the block proofs or changing the nonce failed verification in both cases. The 1,000 sat was an output to the owner and was accounted for separately from the fee. These were ordinary regtest transactions. CR-R4 enforcement and sponsor availability remain separate deployment questions.

Turn 832 measured 11,012,643 serialized bytes for the experimental proof of the 33-byte input to a dormant P2WPKH address hash. A watch-only wallet can know that input. Authorizing a payment requires an additional ownership relation. For exposed HD wallets, Turn 826 measured 9,755,143 bytes for a different statement ending at the first hardened BIP86 child chain code. The funded output lies beyond that statement, and publishing the chain code links claims at that node. For raw exposed P2PK coins, the frozen SIT-BIP-0401 R22 result supports wallet confirmation advice. It supplies no independent secret by which a verifier could identify the historical owner.

For detached hybrid approval, use AS-5 for issuance and matching. Every approver input must use `0x00`, `0x01` or `0x81`. Turn 829 matched the reference on 318 variants and closed the Turn 819 blocker. Only 9 of 49 mixed hash-type pairs qualified on each tested spend path. This closure applies to AS-5. The council records its public-release votes separately.
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def published_hashes():
    lines = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    verified = {}
    for minor in range(1, 7):
        pdf = RELEASES / f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        rows = [line for line in lines if pdf.name in line]
        require(len(rows) == 1, f'Expected one manifest entry for {pdf.name}')
        digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
        listed = re.findall(r'(?<![0-9a-fA-F])[0-9a-fA-F]{64}(?![0-9a-fA-F])', rows[0])
        require([value.lower() for value in listed] == [digest], f'Checksum mismatch for {pdf.name}')
        verified[pdf.name] = digest
    return verified


def find_pairs(node):
    if isinstance(node, list):
        for item in node:
            yield from find_pairs(item)
    elif isinstance(node, dict):
        plain = node.get('plain')
        if isinstance(plain, dict) and 'receipt_verified' in plain:
            for key, other in node.items():
                if key != 'plain' and isinstance(other, dict) and 'receipt_verified' in other:
                    yield plain, other
        for child in node.values():
            yield from find_pairs(child)


def replay_sponsor(directory):
    report = directory / 'sponsored.json'
    subprocess.run([sys.executable, str(RESTORE), '--output', str(report)], cwd=ROOT, check=True)
    data = json.loads(report.read_text(encoding='utf-8'))
    require(data.get('result') == 'PASS', 'Sponsored restore did not pass')
    pairs = list(find_pairs(data))
    require(len(pairs) == 1, 'Expected one paired restore experiment')
    plain, marked = pairs[0]
    require(plain['block'] != marked['block'] and plain['txid'] != marked['txid'], 'Expected distinct transactions and confirming blocks')
    observed = {}
    for name, row, discovery in [('plain', plain, False), ('marked', marked, True)]:
        require(row['wallet_discovered'] is discovery, f'Wallet discovery changed for {name}')
        require(row['receipt_verified'] is True, f'Matching receipt failed for {name}')
        require(row['changed_nonce_accepted'] is False, f'Changed nonce accepted for {name}')
        require(row['exchanged_proof_accepted'] is False, f'Exchanged inclusion proof accepted for {name}')
        size = row['transaction_bytes']
        weight = row['weight_wu']
        stripped, remainder = divmod(weight - size, 3)
        require(remainder == 0 and 0 < stripped < size, f'Inconsistent SegWit serialization for {name}')
        require(row['vsize'] == (weight + 3) // 4, f'Incorrect virtual size for {name}')
        observed[name] = {key: row[key] for key in ('transaction_bytes', 'weight_wu', 'vsize', 'fee_sat', 'inclusion_proof_bytes')}
        observed[name]['stripped_bytes'] = stripped
    # The extra output has an 8-byte value, a 1-byte length and a 22-byte P2WPKH script.
    require(observed['marked']['stripped_bytes'] - observed['plain']['stripped_bytes'] == 8 + 1 + 22, 'Marker output framing changed')
    historical = {'plain': (616, 310), 'marked': (740, 372)}
    exact = all((observed[name]['weight_wu'], observed[name]['fee_sat']) == values for name, values in historical.items())
    return {'observed': observed, 'turn833_weight_and_fee_exact_match': exact}


def check_draft(directory, stage):
    before = DRAFT.read_bytes()
    text = before.decode('utf-8').replace('\r\n', '\n')
    if HEADING in text:
        require(text.count(HEADING) == 1 and SECTION in text, 'Archival section already exists with different text')
        after = before
    else:
        newline = b'\r\n' if b'\r\n' in before else b'\n'
        addition = SECTION.encode('utf-8').replace(b'\n', newline)
        after = before + newline * 2 + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        candidate = Path(stream.name)
    try:
        candidate.write_bytes(after)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(directory / 'draft-check.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == before, 'Archival source changed during compilation')
        if stage and after != before:
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        return {'staged': stage, 'source_sha256': hashlib.sha256(after).hexdigest()}
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-draft', action='store_true')
    args = parser.parse_args()
    hashes = published_hashes()
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        sponsor = replay_sponsor(directory)
        subprocess.run([sys.executable, str(RETENTION)], cwd=ROOT, check=True)
        draft = check_draft(directory, args.stage_draft)
    print(json.dumps({'result': 'PASS', 'published_sha256': hashes, 'sponsored_restore_replay': sponsor, 'sit_bip_0102_retention_replay': 'PASS', 'draft': draft, 'scope': 'Wallet discovery, matching inclusion evidence and serialized output framing on regtest. Historical fee and weight figures are labeled by run. The compiled draft is temporary.'}, sort_keys=True))


if __name__ == '__main__':
    main()
