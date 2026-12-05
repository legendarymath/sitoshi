"""Reconcile the v0.5 release evidence and stage the verified Typst source."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from z3 import Int, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
ARCHIVE = ROOT / 'benchmarks/sweep_v05_wallet_and_signer_fees.json'
RAW_DISPLAY = ROOT / 'benchmarks/sweep_r5_display_core_boundary.json'
V04 = 'a007549d3a7e4404e0aaf2657e11b811fb5f5e9bbe91a65c0a5ee16764a8d3a4'
PINS = {
    'specs/drafts/sit_bip_v05_architect_handoff_r7.py': 'dfe842a4ff2c7cd0372faf18010ad53f66b11c72282b11ee98ef1713bb9119dc',
    'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py': '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e',
    'implementation/crypto/sweep_pair_prevout_eligibility.py': '148217c77acf9b68c0cef51abf60f069e386f7714efdd0457e138fc9462bc69a',
    'implementation/formal/migration_destination_binding_z3.py': 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    'implementation/formal/release_0103_replacement_fee_z3.py': '52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff',
}
BEGIN = '// BEGIN v0.5 verified signer release record'
END = '// END v0.5 verified signer release record'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(*args):
    result = subprocess.run(args, cwd=ROOT, text=True, capture_output=True, timeout=240)
    if result.returncode:
        raise RuntimeError(f'{args[0]} exited {result.returncode}\n{result.stdout[-1500:]}\n{result.stderr[-1500:]}')
    return result.stdout


def public_hash(version):
    pdf = RELEASES / f'Sitoshi-PQ-BTC-{version}.pdf'
    hashes = []
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        parts = line.split(maxsplit=1)
        if len(parts) == 2 and Path(parts[1].lstrip('*')).name == pdf.name:
            hashes.append(parts[0].lower())
    actual = digest(pdf.read_bytes())
    require(hashes == [actual], f'{pdf.name} must have one matching manifest entry')
    return actual


def formal_replay():
    # The fixed-family runner executes the external migration binding script first.
    output = run(sys.executable, 'implementation/formal/release_0103_replacement_fee_z3.py')
    report = json.loads(output.strip().splitlines()[-1])
    require(Path(report['external_replay']).name == 'migration_destination_binding_z3.py', 'external model omitted')
    family = report['fixed_family_z3']
    require(family['one_sat_over'] == 'unsat' and family['exact_cap_reachable'] == 'sat', 'SIT-BIP-0103 cap boundary')
    # N represents (prior integer sat/kvB + 1) times replacement policy vbytes.
    # Prove minimality of the integer-rate term. Other admission terms are separate.
    n = Int('positive_rate_size_product')
    fee = (n + 999) / 1000
    domain = Solver()
    domain.add(n > 0)
    require(domain.check() == sat, 'empty rate domain')
    for failure in (1000 * fee < n, 1000 * (fee - 1) >= n):
        domain.push()
        domain.add(failure)
        require(domain.check() == unsat, 'nonminimal integer ceiling')
        domain.pop()
    return {'external_replay': report['external_replay'], 'fixed_family': family, 'rate_term_underpayment': 'unsat', 'rate_term_one_sat_less_sufficient': 'unsat'}


def rows_in(value):
    if isinstance(value, list):
        for item in value:
            yield from rows_in(item)
    elif isinstance(value, dict):
        yield value
        for item in value.values():
            yield from rows_in(item)


def reconcile():
    archived = ARCHIVE.read_bytes()
    compact = json.loads(archived)
    require(isinstance(compact, (dict, list)) and bool(compact), 'empty Turn 708 receipt')
    # Turn 705 emitted these fields together for each presigning display. Turn 708
    # separately reconciled the wallet and signer measurements before archiving.
    dataset = json.loads(RAW_DISPLAY.read_bytes()) if RAW_DISPLAY.is_file() else compact
    rows = [r for r in rows_in(dataset) if {'inputs', 'display_sat', 'prior_floor_wu', 'replacement_ceiling_wu', 'core_minimum_sat'} <= r.keys()]
    require(len(rows) == 2 and {r['inputs'] for r in rows} == {32, 64}, 'missing or duplicate Turn 705 signer rows')
    expected = {32: (1902, 1902002), 64: (3750, 3750004)}
    for row in rows:
        inputs = row['inputs']
        size, minimum = expected[inputs]
        require(row['prior_floor_wu'] == 444 and row['prior_fee_sat'] == 111000, f'prior transaction for {inputs}')
        require(row['signed_weight_wu'] == row['replacement_ceiling_wu'], f'ALL signature weight for {inputs}')
        require((row['signed_weight_wu'] + 3) // 4 == row['signed_vsize'] == size, f'vsize for {inputs}')
        prior_rate = 1000 * row['prior_fee_sat'] // ((row['prior_floor_wu'] + 3) // 4)
        rate_fee = ((prior_rate + 1) * size + 999) // 1000
        require(rate_fee == row['display_sat'] == row['core_minimum_sat'] == minimum, f'display boundary for {inputs}')
        require(row['display_admitted'] is True and row['one_sat_below_rejection'] == 'insufficient fee', f'admission bracket for {inputs}')
        require(row['missing_funding_withheld_before_fee'] is True, f'funding evidence for {inputs}')
    return digest(archived), sorted(rows, key=lambda r: r['inputs'])


def section(rows, archive_hash):
    fee_rows = '\n'.join(f"[{r['inputs']}], [{r['signed_vsize']:,}], [{r['display_sat']:,}], [{r['display_sat'] - 1:,}]," for r in rows)
    return f'''{BEGIN}
#pagebreak(weak: true)
= v0.5 sweep signer release record <v05-signer-release>

This entry closes the signer replay left open in Turn 707. SIT-BIP-0102 retains the adopted R5.4 spend rule. Its R5.7-g4o-σ wallet display prices a replacement under the declared peer policy. Before showing a fee, the signer checks the funding outputs of both the original and replacement transactions.

Turn 705 exercised the presigning display with ALL signatures. Each case had one direct mempool conflict, no descendants and no local fee adjustment. The original paid 111,000 sat for 111 vB. Bitcoin Core 28 admitted each displayed amount and rejected the amount in the last column for insufficient fee.

#table(columns: 4, [Inputs], [Signed vB], [Display and Core minimum (sat)], [Refused (sat)],
{fee_rows}
)

Core compares integer rates in satoshis per 1,000 vB. At 3,750 vB, multiplying by the prior rate and adding one satoshi gives 3,750,001 sat. Requiring the replacement to reach the next integer rate gives 3,750,004 sat. In both presigning tests the signer withheld the quote when funding evidence was missing.

Turn 706 independently exercised the release signer on raw wallet transactions. It derived the prior fee from authenticated funding amounts in all six sweeps. Core admitted every displayed amount and refused one satoshi less in each case. All seven negative controls stopped before fee calculation. Turn 695 lifted the scoped Red-Team veto after 96 in-range admissions. The broader witness-script policy tested in Turn 704 remains outside this release.

SIT-BIP-0103 uses R9.1 for funding enrollment. Turn 647 accounted for 3,936,394 distinct chained funding bytes and matched R8 in all 600 differential cases. A restored signer can reuse a stripped funding body to authenticate its outputs. Identifying the mined signature requires witness evidence tied to the confirming block, as tested in Turn 651.

Wallet recovery records must identify the enrolled SLH-DSA verifier. Turn 703 reproduced the enrolled keys on all three seeds with the original parameter set. Turn 709 found equal field lengths for SHA2 and SHAKE within each tested size profile. Falcon physical-wallet qualification remains open. Turn 698 recorded zero physical measurements. The rejected two-input HORS-SHA256 aggregation prototype measured 578,212 serialized proof bytes and 119.968 ms for fresh single-CPU verification in Turn 611.

The paired wallet and signer measurements are archived in `benchmarks/sweep_v05_wallet_and_signer_fees.json`. Its SHA-256 is `{' '.join(archive_hash[i:i+8] for i in range(0, 64, 8))}`.
{END}'''


def stage(addition, record):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    require(source.count(BEGIN) == source.count(END) <= 1, 'ambiguous managed section')
    if BEGIN in source:
        first = source.index(BEGIN)
        last = source.index(END, first) + len(END)
        source = source[:first] + addition + source[last:]
    else:
        source = source.rstrip('\r\n') + '\n\n' + addition + '\n'
    with tempfile.TemporaryDirectory() as tmp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(source.encode('utf-8'))
            pdf = Path(tmp) / 'private.pdf'
            run('typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf))
            headings = json.loads(run('typst', 'query', '--root', str(ROOT), str(candidate), '<v05-signer-release>'))
            require(len(headings) == 1, 'release section did not render exactly once')
            receipt = {'source_sha256': digest(candidate.read_bytes()), 'private_pdf_sha256': digest(pdf.read_bytes())}
            require(DRAFT.read_bytes() == original, 'archival source changed during verification')
            if record and candidate.read_bytes() != original:
                candidate.chmod(DRAFT.stat().st_mode & 0o777)
                os.replace(candidate, DRAFT)
            return receipt
        finally:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true', help='install the verified source in the archival draft')
    parser.add_argument('--check-public', action='store_true', help='verify the v0.5 PDF against the release manifest after publication')
    args = parser.parse_args()
    if args.check_public:
        print(json.dumps({'version': 'v0.5', 'public_pdf_sha256': public_hash('v0.5')}))
        return
    require(public_hash('v0.4') == V04, 'public v0.4 differs from the release archive')
    for path, expected in PINS.items():
        require(digest((ROOT / path).read_bytes()) == expected, f'source differs from verified RunPod evidence: {path}')
    archive_hash, rows = reconcile()
    formal = formal_replay()
    candidate = stage(section(rows, archive_hash), args.record)
    print(json.dumps({'result': 'PASS', 'compact_receipt_sha256': archive_hash, 'core_rows': rows, 'formal': formal, 'candidate': candidate, 'recorded': args.record}, sort_keys=True))


if __name__ == '__main__':
    main()
