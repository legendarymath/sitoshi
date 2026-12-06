"""Replay stock Falcon framing and certify payment byte thresholds for the v0.8 draft."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
WIRE_LIMIT = 50_000
AVAILABLE_WU = 4_000_000 - 4_000
V07_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
BEGIN = '// BEGIN release-v08-payment-savings-and-evidence'
END = '// END release-v08-payment-savings-and-evidence'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact_size(value):
    if value < 253:
        return bytes([value])
    if value <= 65_535:
        return b'\xfd' + value.to_bytes(2, 'little')
    raise ValueError('witness item exceeds this fixture range')


def replay_stock_falcon():
    total = 0
    prefix_sizes = {}
    for index in range(64):
        message = hashlib.sha256(b'Sitoshi release framing replay\x00' + index.to_bytes(4, 'big')).digest()
        with oqs.Signature('Falcon-padded-512') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message)
        with oqs.Signature('Falcon-padded-512') as verifier:
            require(verifier.verify(message, sig, pk), 'fresh Falcon payment failed verification')
            require(not verifier.verify(message + b'\x00', sig, pk), 'changed payment verified')
        require((len(pk), len(sig)) == (897, 666), 'unexpected stock Falcon encoding')
        witness = compact_size(2) + compact_size(len(pk)) + pk + compact_size(len(sig)) + sig
        total += len(witness)
        if index + 1 in (16, 64):
            prefix_sizes[index + 1] = total
    require(prefix_sizes == {16: 25_120, 64: 100_480}, 'Turn 1545 stock framing differs')
    return prefix_sizes


def costs(payments, transactions, sqi, saved):
    # One 41-byte stripped input and one 43-byte output per payment. Each
    # transaction has 10 other stripped bytes and two witness marker/flag bytes.
    stripped = 84 * payments + 10 * transactions
    auth = 286 * sqi + 1549 * (payments - sqi) - saved
    wire = stripped + 2 * transactions + auth
    raw_weight = wire + 3 * stripped
    return wire, raw_weight, raw_weight + 77_584 * sqi


def check_baselines():
    # Rows are payments, transactions, SQIsign count, and the three measured costs.
    rows = [
        (64, 64, 44, (49_708, 67_756, 3_481_452)),
        (64, 1, 44, (48_952, 65_110, 3_478_806)),
        (68, 68, 49, (49_973, 69_149, 3_870_765)),
        (69, 39, 50, (49_995, 68_553, 3_947_753)),
        (69, 40, 50, (50_007, 68_595, 3_947_795)),
    ]
    for payments, transactions, sqi, expected in rows:
        require(costs(payments, transactions, sqi, 0) == expected, f'fixture drift at {(payments, transactions, sqi)}')
    return len(rows)


def certify_threshold(payments, min_transactions, max_transactions, expected):
    # Credit every saved Falcon signature byte with one wire byte and one WU.
    # Allow the entire fixed signature field as a savings budget. This gives a
    # codec every advantage for the lower bound and makes no security assumption.
    sqi, txs, saved = z3.Ints('sqi txs saved')
    wire, _, charge = costs(payments, txs, sqi, saved)
    base = [sqi >= 0, sqi <= payments, txs >= min_transactions, txs <= max_transactions,
            saved >= 0, saved <= 666 * (payments - sqi), wire < WIRE_LIMIT, charge <= AVAILABLE_WU]
    solver = z3.Solver()
    solver.add(*base)
    solver.push()
    solver.add(saved < expected)
    require(solver.check() == z3.unsat, f'smaller saving feasible or undecided at {payments}')
    solver.pop()
    solver.add(saved == expected, sqi == 50, txs == min_transactions)
    require(solver.check() == z3.sat, f'missing boundary witness at {payments}')
    # Cross-check Z3 by enumerating all signer counts and legal group counts.
    # At these sizes both transaction count fields always occupy one byte.
    minimum = None
    for groups in range(min_transactions, max_transactions + 1):
        for count in range(payments + 1):
            ordinary, _, charged = costs(payments, groups, count, 0)
            needed = max(0, ordinary - (WIRE_LIMIT - 1), charged - AVAILABLE_WU)
            if needed <= 666 * (payments - count):
                minimum = needed if minimum is None else min(minimum, needed)
    require(minimum == expected, 'integer enumeration and solver disagree')
    wire_at, _, charge_at = costs(payments, min_transactions, 50, expected)
    return dict(payments=payments, transactions_at_boundary=min_transactions, sqisign=50,
                falcon=payments - 50, minimum_saved_B=expected, wire_B=wire_at,
                hypothetical_charged_WU=charge_at, smaller_saving='unsat', boundary='sat')


def check_release_manifest():
    expected = {f'Sitoshi-PQ-BTC-v0.{i}.pdf' for i in range(1, 8)}
    hashes = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, filename = line.split(maxsplit=1)
        name = Path(filename.lstrip('*')).name
        if name in expected:
            require(name not in hashes, f'duplicate manifest entry for {name}')
            actual = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
            require(actual == digest.lower(), f'manifest mismatch for {name}')
            hashes[name] = actual
    require(set(hashes) == expected, 'incomplete published release history')
    require(hashes['Sitoshi-PQ-BTC-v0.7.pdf'] == V07_HASH, 'public v0.7 differs from the council digest')
    return hashes


def section(rows):
    body = '''== First-use payment capacity and SR-1 review through Turn 1546

Turn 1539 measured 49,708 wire bytes for 64 separately broadcast payments with 44 SQIsign signers and 20 triplet-packed Falcon keys. Bitcoin Core reported 67,756 WU. The proposed R6.27 verification charge raised the modeled total to 3,481,452 WU. SQIsign remains unregistered. The packed Falcon encoding remains experimental.

Turn 1546 established the grouping boundary with 4,000 WU reserved and a strict 50,000-byte wire ceiling. The 68-payment separate fixture occupied 49,973 B and 3,870,765 charged WU. With 69 payments, 50 SQIsign signers and 19 Falcon signers, 39 transactions occupied 49,995 B and 3,947,753 charged WU. A fortieth transaction raised the size to 50,007 B. Seventy payments exceeded at least one budget for every grouping at the tested encodings.

=== What a smaller Falcon signature must save

The following calculation retains the triplet-packed public key, SQIsign surcharge, payment outputs and transaction framing. It credits each saved Falcon signature byte with one wire byte and one charged WU and assumes no additional verification charge. Z3 minimized total savings over every signer mix in each layout. Integer enumeration independently checked each minimum.

#table(columns: 5, [Payments], [Transactions at minimum], [SQIsign / Falcon], [Saving needed], [Wire bytes])
'''
    cells = []
    for row in rows:
        cells.append(f"[{row['payments']}], [{row['transactions_at_boundary']}], [{row['sqisign']} / {row['falcon']}], [{row['minimum_saved_B']:,} B], [{row['wire_B']:,}]")
    body = body.replace('[Wire bytes])', '[Wire bytes],\n' + ',\n'.join(cells) + ')')
    body += '''

The 70-payment grouped calculation permits every transaction count from 1 through 70. The table gives arithmetic targets for a candidate encoder. Establishing that an encoder reaches a target requires complete signed payments and measured decoder work.

Turn 1545 measured 100,480 B for the stock first-use witness stacks of 64 independent Falcon signers, 99,845 B after trimming, and 99,403 B with integer coefficient coding. Median decode-and-verify thread times for the panel were 2.5791, 2.6940 and 3.9596 ms, respectively. The release check independently signed and verified 64 fresh payments, rejected each changed message, and reproduced the stock witness total. The measured savings on those 64 keys do not establish the savings on the 19 or 20 Falcon keys in a boundary payment set.

=== Algorithm admission and recovery defaults

At Turn 1542 the installed ML-DSA-44, Falcon-padded-512 and SLH-DSA-128s implementations rejected all 4,936,800, 1,358,640 and 2,003,280 single-byte substitutions, respectively. They also rejected 32,768, 32,768 and 4,096 sampled two-byte substitutions. The single-byte panels covered eight ML-DSA signatures, eight Falcon signatures and one SLH-DSA signature. SQIsign accepted eight of 102,000 single-byte substitutions across two signatures. Admission evidence is specific to the tested implementations and encodings.

Turn 1544 withdrew the SR1-F29c veto on SIT-BIP-0501 after the R7.19.5 replay. Solo recovery is the v0.8 draft default. Across four FRI parameter sets, the captured kernel source selected solo for all 12 owners in each set. R7.19.5d bases opt-in batch admission on the wallet's driver table. The modeled hypervisor with a fixed vmgenid still exposed all 12 owners in the reported residual case. SIT-BIP-0501 remains under review. The earlier statement carrying the SR1-F29c veto forward to Turn 1546 is superseded by the verified Turn 1544 decision.
'''
    return (BEGIN + '\n' + body.strip() + '\n' + END + '\n').encode('utf-8')


def update_archive(block):
    old = DRAFT.read_bytes()
    begin, end = BEGIN.encode(), END.encode()
    if begin in old or end in old:
        require(old.count(begin) == old.count(end) == 1 and block in old, 'existing evidence section differs')
        candidate = old
    else:
        candidate = old.rstrip(b'\r\n') + b'\n\n' + block
    # Keep the candidate next to the source so relative Typst includes resolve.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.payment-evidence-', suffix='.typ', delete=False) as f:
        temporary = Path(f.name)
    try:
        temporary.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as scratch:
            pdf = Path(scratch) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temporary), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Typst output missing PDF header')
        require(DRAFT.read_bytes() == old, 'archival source changed during verification')
        if candidate != old:
            shutil.copymode(DRAFT, temporary)
            os.replace(temporary, DRAFT)
            return 'compiled and recorded'
        return 'existing section matched and compiled'
    finally:
        temporary.unlink(missing_ok=True)


def main():
    stock = replay_stock_falcon()
    fixtures = check_baselines()
    rows = [certify_threshold(69, 69, 69, 356), certify_threshold(70, 1, 70, 1173),
            certify_threshold(70, 70, 70, 2001)]
    hashes = check_release_manifest()
    block = section(rows)
    archive = update_archive(block)
    print(json.dumps(dict(status='PASS', stock_witness_B=stock, matched_cost_fixtures=fixtures,
                          thresholds=rows, archive=archive, section_sha256=hashlib.sha256(block).hexdigest(),
                          public_release_sha256=hashes, z3_version=z3.get_version_string()), sort_keys=True))


if __name__ == '__main__':
    main()
