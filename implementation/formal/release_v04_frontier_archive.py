"""Replay the v0.4 archival checks. --update-draft installs the checked Typst section."""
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
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BEGIN = '// BEGIN v0.4 council evidence through turn 419'
END = '// END v0.4 council evidence through turn 419'
SECTION = '''= Sweep authorization and verification costs

This candidate archive records the council evidence through Turn 419. The public specification at that checkpoint was v0.3. Its adopted SIT-BIP-0002 R6.20 verifier matched the frozen corpus on 51 accepted spends and 100 rejected spends, including the rejection reasons (Turn 359).

== What the two signers verified

SIT-BIP-0102 commits the deposit opening layout used by a consolidation sweep. The frozen R5 gate accepted 14 spends and rejected 35. An independent ML-DSA-44 verifier checked 81 distinct verification inputs in Turn 399. These counts measure different things. A spend can lead to multiple signature checks.

SIT-BIP-0103 combines per-deposit Schnorr keys with a shared ML-DSA sweep approval. Its R1 host-signer gate recorded 9 approvals and 13 refusals under the R6.12 fee-cap policy (Turn 401). In Turn 403 two wallets merged their approvals in either order. Both orders produced a 443-byte PSBT and the mined payment paid a 2,000 sat fee.

Restoration changes the scope of that fee cap. Turn 411 found that a sealed ledger with a monotonic counter refused rollback on one signer. Two independently initialized devices nevertheless approved 20,560 sat against a 10,280 sat wallet cap. The Red-Team veto remains open until restored signers enforce the shared allowance before releasing spend approvals in the integrated signing paths.

== One fee allowance across restored signers

The candidate rule assigns an authenticated allowance to each enrolled outpoint. A spend can allocate at most the sum of its input allowances between its fee and the allowances carried by its change outputs. Each output receives its own share, identified by outpoint even when scripts repeat. A newly added deposit in the tested rollover receives zero additional allowance.

Turn 416 mined a 2,000 sat parent fee and split the remaining allowance into 2,899 sat and 5,381 sat for two outputs paying the same script. The parent, its two children and a grandchild paid 10,280 sat altogether. These were native key-path transactions with detached ML-DSA approvals for wallet review.

Turn 418 checked the conservation step with Z3. In one compatible spend history an outpoint can be consumed only once. Charging a fee and replacing consumed allowances with their output shares therefore preserves the upper bound on fees already paid plus allowance still available. The fixture reaches 10,280 sat through siblings and a grandchild, a join, or a replacement. Reaching 10,281 sat is unsatisfiable. The proof assumes authenticated allowances and actual outpoint exclusivity. It does not establish that a physical signer authenticates that data or applies the rule before signing.

== Restoration evidence and transport cost

Turn 417 authenticated eight inputs funded by one parent using a 4,489-byte inline PSBT or an 843-byte unsigned PSBT and stripped-parent package, measured in total. With eight distinct parents the corresponding totals were 2,065 and 1,506 bytes. The saving depends on how many inputs share a funding transaction.

Turn 419 measured a different part of the restoration exchange. At depth 64, stripped ancestor history occupied 8,768 bytes and the immediate parent plus a signed allowance receipt occupied 2,565 bytes. Both figures exclude the child transaction, enrollment and transport framing. The receipt assumes that every replica holding the dedicated receipt key applies the same issuance rule. The fixture used synthetic stripped transactions and one immutable funding root.

== Cross-input proof and hardware verdicts

The two-input HORS/FRI prototype serialized a 578,212-byte proof. Its transaction weighed 578,933 WU. With the measured framing, Turn 392 found that a proof of at most 3,769 bytes could match the 4,488 WU tree sweep. A proof of at most 399,279 bytes could meet the standard transaction weight limit. The council rejected this encoding.

Historical Falcon remains under review. Turn 369 measured 3,500 signatures on one x86-64 core. Turn 397 verified three host self-test signatures and received zero board measurements. Physical signer memory, latency, side-channel qualification and FN-DSA interoperability remain open.

== Community evidence and release decision

Turn 409 calibrated block weight against Bitcoin Core 28 regtest. None of the five flagged T-005 summaries passed the numeric screen for an admissible block exceeding the council work threshold. Three flagged T-002 summaries still need the rule revision, the ratio definition and an identifiable case. These results leave case-level review open. At Turn 419 the council had two of the five required release approvals and an open Red-Team veto.
'''


def replay(name):
    script = FORMAL / name
    env = os.environ.copy()
    env.pop('PYTHONOPTIMIZE', None)
    try:
        run = subprocess.run([sys.executable, '-B', str(script)], cwd=ROOT, env=env,
                             capture_output=True, text=True, timeout=35)
    except subprocess.TimeoutExpired as error:
        raise RuntimeError(f'{name} exceeded its 35-second replay budget') from error
    if run.returncode or not run.stdout.strip():
        raise RuntimeError(f'{name} exit {run.returncode}\n{run.stdout[-1600:]}\n{run.stderr[-1600:]}')
    return run.stdout


def check_conservation(output):
    result = json.loads(output)
    if result.get('schema') != 'sitoshi/release/split-change-conservation/1' or result.get('unit') != 'satoshi':
        raise ValueError('Unexpected conservation receipt schema or unit')
    expected = {
        'induction': {'compatible_spend_step_failure': 'unsat', 'output_partition_step_failure': 'unsat',
                      'partial_spend_with_carry_possible': 'sat', 'root_base_failure': 'unsat'},
        'turn_416_branch_checks': {'compatible_fee_at_least_10281': 'unsat', 'joined_spend_reaches_cap': 'sat',
                                   'replacement_reaches_cap': 'sat', 'siblings_and_grandchild_reach_cap': 'sat'}}
    for group, checks in expected.items():
        for key, verdict in checks.items():
            if result[group].get(key) != verdict:
                raise ValueError(f'{group}.{key} must be {verdict}')
    return result


def candidate(before):
    text = before.decode('utf-8')
    newline = '\r\n' if '\r\n' in text else '\n'
    block = (BEGIN + '\n' + SECTION.rstrip() + '\n' + END).replace('\n', newline)
    if BEGIN not in text and END not in text:
        return before + (newline * 2 + block + newline).encode('utf-8')
    if text.count(BEGIN) == text.count(END) == text.count(block) == 1:
        return before
    raise ValueError('An existing evidence section differs from the checked text; preserve it for editorial review')


def check_typesetting():
    with tempfile.TemporaryDirectory() as folder:
        src = Path(folder) / 'sweep-evidence.typ'
        pdf = src.with_suffix('.pdf')
        src.write_text(SECTION, encoding='utf-8')
        subprocess.run(['typst', 'compile', str(src), str(pdf)], cwd=folder, check=True, timeout=18)
        if not pdf.read_bytes().startswith(b'%PDF-'):
            raise ValueError('Private evidence section did not produce a PDF')


def install(before, after):
    if before == after:
        return
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, delete=False) as out:
        tmp = Path(out.name)
    try:
        tmp.write_bytes(after)
        shutil.copymode(DRAFT, tmp)
        if DRAFT.read_bytes() != before:
            raise RuntimeError('Draft changed during verification; retry with the current source')
        os.replace(tmp, DRAFT)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    before = DRAFT.read_bytes()
    after = candidate(before)
    names = ('release_split_change_conservation_z3.py', 'release_stark_proof_size_frontier_z3.py',
             'release_block_weight_archive_replay.py')
    receipts = {}
    for name in names:
        output = replay(name)
        if name == names[0]:
            check_conservation(output)
        receipts[name] = {'source_sha256': hashlib.sha256((FORMAL / name).read_bytes()).hexdigest(),
                          'stdout_sha256': hashlib.sha256(output.encode()).hexdigest()}
        print(f'PASS {name}', flush=True)
    check_typesetting()
    if args.update_draft:
        install(before, after)
        if DRAFT.read_bytes() != after:
            raise RuntimeError('Installed draft failed byte-for-byte readback')
    print(json.dumps({'schema': 'sitoshi/release/v04-frontier-archive/1', 'replays': receipts,
                      'typst_check': 'standalone evidence section', 'draft_updated': args.update_draft and before != after,
                      'draft_contains_checked_section': candidate(DRAFT.read_bytes()) == DRAFT.read_bytes(),
                      'source_sha256_before': hashlib.sha256(before).hexdigest(),
                      'source_sha256_after': hashlib.sha256(DRAFT.read_bytes()).hexdigest(),
                      'public_release_requested': False}, sort_keys=True))


if __name__ == '__main__':
    main()
