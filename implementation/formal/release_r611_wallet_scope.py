"""Replay the published R6.11 receipt and archive its wallet meaning. Run with --update-draft to install the checked Typst text."""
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

from z3 import Ints, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
CORPUS = 'specs/drafts/sit_bip_0002_r611_cell_vectors.py'
WALLET_AUDIT = 'implementation/redteam/r610_hash_type_value_at_risk.py'
MIGRATION = 'implementation/formal/migration_destination_binding_z3.py'
FIRST_USE = 'implementation/formal/first_use_input_budget_z3.py'
WEIGHT = 'implementation/formal/release_block_weight_archive_replay.py'
PINS = {
    CORPUS: 'bb7b0ae757bf87faae9cc93bbe9ea359a05cd872d7724a7360eba07235d9a95e',
    WALLET_AUDIT: 'b147e34abe7d8bfe583ba2347eb2baa82b3aa24deae4e76734b68346e81216af',
    MIGRATION: 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    FIRST_USE: '92b1a84dc4df9c2a4f3b75f4096142945464659f2f38c5cf0a2e7447e143019b',
    WEIGHT: '31fa8672f4541dc6d7d7d2ab798d80d18b0bf91ebac48f8874c519661c4ca476',
}
MODES = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
MARKER = '// release-editor: R6.11 checkpoint after turn 297'
SECTION = '''// release-editor: R6.11 checkpoint after turn 297
= Signing scope and native verification at Turn 297

R6.11 retains annex support. Turn 295 published a base digest for each of seven hash types with and without an annex. Its 77 PQ cases comprise 14 base cases, 18 mutations expected to preserve verification and 45 mutations expected to fail. Bitcoin Core 28 mined all 14 corresponding key-path controls and refused both mis-signed controls. These Core results establish the classical control. Independent native verification of the published PQ spend cases remained the release gate at this checkpoint.

Turn 294 separately timed transaction parsing, PQ digest construction and ML-DSA-44 verification on its own fixture. The reported series ranged from 17.422 to 18.696 microseconds per call, with the signature and public key reused and no shared sighash cache. Those timings measure that implementation on the pod.

== What the signer can authorize

A wallet must verify the spent amounts and scripts before calculating a fee. It must also tell the owner which recipients and amounts this signature binds. The following guidance concerns the assurance from one signature. Other required signatures can impose additional constraints.

- `DEFAULT` (0x00) and `ALL` (0x01) bind every input and output. With authenticated prevouts the signer can approve the exact transaction fee.
- `NONE` (0x02) fixes the inputs and leaves every output open. `SINGLE` (0x03) fixes the inputs and binds only the output at the signed input's index. A displayed change output elsewhere has no protection from that signature.
- `ANYONECANPAY|ALL` (0x81) fixes the signed input and every output. Other inputs can change the final fee. Turn 297 observed fees of 0, 40,000 and 140,000 sat across its fixture variants.
- `ANYONECANPAY|NONE` (0x82) binds no output. A payment wallet should refuse this mode by default. In Turn 297's 1,000,000-sat input fixture, 999,800 sat could go to an unapproved recipient. The resulting loss of reviewed value was 980,000 sat.
- `ANYONECANPAY|SINGLE` (0x83) binds the signed input and its matched output. Before signing, check the matched script and amount against the owner's authorization and require explicit approval for any input value above that amount. In Turn 297 the separate 280,000-sat change output was unprotected.

The same recipient and fee rules apply in both annex states. These are wallet authorization rules. The proposed consensus digest retains all seven hash types.
'''


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=600, check=False)
    output = result.stdout.decode('utf-8', errors='replace')
    if result.returncode:
        raise RuntimeError(f'{args[0]} {args[1]} exited {result.returncode}\n{output[-3000:]}')
    return output


def check_scope():
    # Compare two valid amount sheets for one signed input. Equal authenticated
    # prevouts have equal values. Matching output indices already exist here.
    own, other_a, other_b, matched_a, matched_b, rest_a, rest_b = Ints(
        'own other_a other_b matched_a matched_b rest_a rest_b')
    fee_a = own + other_a - matched_a - rest_a
    fee_b = own + other_b - matched_b - rest_b
    counts = {}
    exact_fee = []
    for mode in MODES:
        commits_inputs = not bool(mode & 0x80)
        base = mode & 3
        commits_matched = base != 2
        commits_other_outputs = base in (0, 1)
        s = Solver()
        s.add(*[x >= 0 for x in (own, other_a, other_b, matched_a, matched_b, rest_a, rest_b, fee_a, fee_b)])
        if commits_inputs:
            s.add(other_a == other_b)
        if commits_matched:
            s.add(matched_a == matched_b)
        if commits_other_outputs:
            s.add(rest_a == rest_b)
        if s.check() != sat:
            raise ValueError('inconsistent amount-sheet constraints')
        s.add(fee_a != fee_b)
        result = s.check()
        expected = unsat if mode in (0, 1) else sat
        if result != expected:
            raise ValueError(f'fee scope mismatch for {mode:#04x}: {result}')
        if result == unsat:
            exact_fee.append(f'0x{mode:02x}')
        for annex in (0, 1):
            # One positive base case. Own amount always commits. The published
            # annex-present cells also include a mutation of the annex contents.
            invalid = 1 + int(commits_inputs) + int(commits_matched) + int(commits_other_outputs) + annex
            counts[f'0x{mode:02x}/annex={annex}'] = {'valid': 5 + annex - invalid, 'invalid': invalid}
    return counts, exact_fee


def check_corpus(output, expected_cells):
    footer = re.search(r'^PASS R6\.11: Core mined 14/14 key-path cells, refused 2/2 mis-signed; PQ corpus 77 vectors \(32 valid\) over 14 cells; digest layer ([0-9a-f]+)\s*$', output, re.M)
    if not footer or not footer.group(1).startswith('417dbc119bad27b7'):
        raise ValueError('Core control or published digest-layer fingerprint differs from Turn 295')
    decoder = json.JSONDecoder()
    for start in re.finditer(r'^\s*(?=\{)', output, re.M):
        try:
            report, _ = decoder.raw_decode(output, start.end())
        except ValueError:
            continue
        if report.get('source_sha256') != PINS[CORPUS]:
            continue
        if (report.get('vectors'), report.get('valid'), report.get('uncommitted_mutations_valid')) != (77, 32, 18):
            raise ValueError('signed corpus totals changed')
        if expected_cells not in report.values():
            raise ValueError('per-cell accept/reject counts disagree with the independent scope calculation')
        return footer.group(1)
    raise ValueError('missing pinned R6.11 JSON receipt')


def install(draft, before, after):
    if before == after:
        return
    with tempfile.NamedTemporaryFile(dir=draft.parent, delete=False) as stream:
        staged = Path(stream.name)
        stream.write(after)
    try:
        shutil.copymode(draft, staged)
        if draft.read_bytes() != before:
            raise RuntimeError('draft changed during verification; retry against the newer draft')
        os.replace(staged, draft)
    finally:
        if staged.exists():
            staged.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    before = (ROOT / DRAFT).read_bytes()
    section = SECTION.encode('utf-8')
    if MARKER.encode() in before and section not in before:
        raise ValueError('checkpoint was edited; preserve the editorial change for review')
    after = before if section in before else before + b'\n\n' + section
    cells, exact_fee = check_scope()
    with tempfile.TemporaryDirectory(prefix='sitoshi-r611-release-') as temp:
        work = Path(temp)
        for tree in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / tree, work / tree, ignore=shutil.ignore_patterns('__pycache__', '.git'))
        for name, pin in PINS.items():
            if sha((work / name).read_bytes()) != pin:
                raise ValueError(f'source differs from archived receipt: {name}')
        env = dict(os.environ, PYTHONHASHSEED='0', SOURCE_DATE_EPOCH='0')
        evidence = {}
        for name in (MIGRATION, FIRST_USE, WEIGHT, CORPUS):
            output = run([sys.executable, name], work, env)
            evidence[name] = sha(output.encode())
            if name == CORPUS:
                fingerprint = check_corpus(output, cells)
        (work / DRAFT).write_bytes(after)
        pdf_hashes = []
        for label in ('a', 'b'):
            pdf = work / f'private-{label}.pdf'
            run(['typst', 'compile', '--root', str(work), str(work / DRAFT), str(pdf)], work, env)
            data = pdf.read_bytes()
            if not data.startswith(b'%PDF-'):
                raise ValueError('missing private PDF')
            pdf_hashes.append(sha(data))
        if pdf_hashes[0] != pdf_hashes[1]:
            raise ValueError('private PDF builds differ')
        if args.update_draft:
            install(ROOT / DRAFT, before, after)
        print(json.dumps({'r611_digest_layer_fingerprint': fingerprint, 'expected_pq_verdicts': cells,
                          'modes_binding_exact_fee': exact_fee, 'source_sha256': PINS,
                          'replay_stdout_sha256': evidence, 'private_pdf_sha256': pdf_hashes[0],
                          'draft_sha256': sha(after), 'draft_update_requested': args.update_draft}, sort_keys=True))


if __name__ == '__main__':
    main()
