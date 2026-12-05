"""Replay pinned release evidence and compare two private builds of the archival source."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
V01 = Path('specs/releases/Sitoshi-PQ-BTC-v0.1.pdf')
V01_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION = 'migration_destination_binding_z3.py'
FIRST_USE = 'first_use_input_budget_z3.py'
PROOF_SHA = {
    MIGRATION: 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    FIRST_USE: '92b1a84dc4df9c2a4f3b75f4096142945464659f2f38c5cf0a2e7447e143019b',
}
MARKER = '// Release evidence through council turn 273: migration fee units'
SECTION = '''// Release evidence through council turn 273: migration fee units
== What the migration fee evidence covers

The Turn 271 wallet model gives a minimum committed reserve of 14,335,151 sat for a 100 BTC coin at 99% congestion. Its exact integer calculation rounds the quotient up to 14,335,086 sat and adds 65 sat once. The model admits a profitable eviction one satoshi below the minimum. This threshold depends on the modeled package and congestion assumptions.

Turn 272 measured a different quantity. Bitcoin Core 28.0 regtest mined a classical P2WPKH fixture with a 135 vB parent and a 65 vB child. The parent paid zero and the child paid 12,600 sat. For those signed sizes the reserve covers a wallet quote of 63,000 sat per 1,000 vB. Rounding the required fee up at 63,001 gives 12,601 sat. The fixture establishes package admission and the mined fee for these transactions. PQ opening validation and competing-child relay remain separate questions.

At Turn 273 the council had four approvals. The native tapleaf component receipt covered 11 distinct signature records and reported zero independent transaction verdicts. The outstanding native checks cover three valid and eight invalid spends, Taproot authentication, transaction-derived digests, and rejection of all 23 digest mutations. Exact digest equality also checks the spend-type field that mutation verdicts alone could miss.
'''


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(argv, cwd, env=None):
    result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, timeout=180)
    if result.returncode:
        raise RuntimeError(f'{argv[0]} exited {result.returncode}\n' + (result.stdout + result.stderr).decode(errors='replace')[-3000:])
    return result.stdout.decode('utf-8')


def replay(name, matches):
    path = ROOT / 'implementation/formal' / name
    check(sha(path.read_bytes()) == PROOF_SHA[name], f'Source differs from the Turn 267 receipt: {name}')
    output = run([sys.executable, str(path)], ROOT)
    decoder = json.JSONDecoder()
    for offset, char in enumerate(output):
        if char not in '[{' or (offset and output[offset - 1] != '\n'):
            continue
        try:
            value, _ = decoder.raw_decode(output, offset)
        except json.JSONDecodeError:
            continue
        if matches(value):
            return value
    raise RuntimeError(f'Missing expected structured proof result in {name}\n{output[-1500:]}')


def wire_item(payload):
    size = len(payload)
    if size < 253:
        return bytes([size]) + payload
    check(size <= 65535, 'Fixture exceeds its two-byte CompactSize range')
    return b'\xfd' + size.to_bytes(2, 'little') + payload


def evidence():
    rows = replay(MIGRATION, lambda value: isinstance(value, list) and any(isinstance(row, dict) and row.get('query') == 'different_destination' for row in value))
    bound = [row['result'] for row in rows if row.get('bind_every_spend') is True and row.get('query') == 'different_destination']
    check(bound and all(result == 'unsat' for result in bound), 'Destination-binding proof disagrees with the archive')
    receipt = replay(FIRST_USE, lambda value: isinstance(value, dict) and 'first_use' in value and 'weight_saved_WU' in value)
    # Serialize the earlier eight-input witness fixture. Later tapleaf framing has its own charges.
    key, signature = wire_item(bytes(1312)), wire_item(bytes(2420))
    disclosure = bytes([2]) + key + signature
    omitted = bytes([1]) + signature
    mixed = 4 * len(disclosure) + 4 * len(omitted)
    saved = 8 * len(disclosure) - mixed
    check(mixed == receipt['first_use']['input_witness_total_B'] == 24652, 'First-use witness byte mismatch')
    check(saved == receipt['weight_saved_WU'] == 5260, 'First-use weight saving mismatch')
    # Replay the two published fee calculations using integer units throughout.
    numerator = 2060 * (100 * 100_000_000) * 100
    denominator = 144 * (100 - 99) * 997940
    quotient = (numerator + denominator - 1) // denominator
    check(quotient == 14335086 and quotient + 65 == 14335151, 'Turn 271 reserve mismatch')
    package_vb = 135 + 65
    paid_sat = 12600
    rate = paid_sat * 1000 // package_vb
    quoted = [(package_vb * k + 999) // 1000 for k in (rate, rate + 1)]
    check(rate == 63000 and quoted == [12600, 12601], 'Turn 272 quote boundary mismatch')
    return {'proof_sources': PROOF_SHA, 'destination_binding': bound, 'first_use_witness_B': mixed, 'saved_WU': saved, 'modeled_reserve_sat': quotient + 65, 'archived_regtest_quote_sat_per_kvb': rate, 'required_fee_sat_at_boundary_and_next': quoted}


def amend(original):
    section = SECTION.encode('utf-8')
    count = original.count(MARKER.encode('ascii'))
    if count:
        check(count == 1 and section in original, 'Existing archival entry differs. Review it before replacing text.')
        return original
    return original + b'\n\n' + section


def builds(candidate, work):
    # Keep the canonical entry filename and relative imports in the private source tree.
    source = work / 'source'
    for directory in ('specs', 'benchmarks', 'implementation'):
        shutil.copytree(ROOT / directory, source / directory, ignore=shutil.ignore_patterns('__pycache__', '.venv', 'target'))
    (source / DRAFT).write_bytes(candidate)
    env = dict(os.environ, SOURCE_DATE_EPOCH='946684800', TZ='UTC')
    options = ['--root', str(source)]
    if '--creation-timestamp' in run(['typst', 'compile', '--help'], source):
        options.extend(['--creation-timestamp', env['SOURCE_DATE_EPOCH']])
    outputs = []
    for label in ('first', 'second'):
        directory = work / label
        directory.mkdir()
        pdf = directory / 'candidate.pdf'
        run(['typst', 'compile', *options, str(source / DRAFT), str(pdf)], source, env)
        data = pdf.read_bytes()
        check(data.startswith(b'%PDF-') and data.rstrip().endswith(b'%%EOF'), f'Incomplete {label} render')
        outputs.append(data)
    check(outputs[0] == outputs[1], f'Private builds differ: {sha(outputs[0])} and {sha(outputs[1])}')
    return {'typst': run(['typst', '--version'], source).strip(), 'source_date_epoch': env['SOURCE_DATE_EPOCH'], 'source_sha256': sha(candidate), 'private_pdf_bytes': len(outputs[0]), 'private_pdf_sha256': sha(outputs[0]), 'identical_builds': 2}


def install(path, original, candidate):
    if candidate == original:
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        staged = Path(stream.name)
    try:
        staged.write_bytes(candidate)
        shutil.copymode(path, staged)
        check(path.read_bytes() == original, 'Live draft changed during verification. Retry against the new source.')
        os.replace(staged, path)
    finally:
        if staged.exists():
            staged.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--install-draft', action='store_true')
    args = parser.parse_args()
    check(sha((ROOT / V01).read_bytes()) == V01_SHA, 'Public v0.1 PDF digest mismatch')
    path = ROOT / DRAFT
    original = path.read_bytes()
    candidate = amend(original)
    report = evidence()
    with tempfile.TemporaryDirectory(prefix='sitoshi-private-build-') as directory:
        report.update(builds(candidate, Path(directory)))
    if args.install_draft:
        install(path, original, candidate)
        check(path.read_bytes() == candidate, 'Installed draft does not match the verified source')
    report.update({'public_v01_sha256': V01_SHA, 'candidate_installed': path.read_bytes() == candidate})
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
