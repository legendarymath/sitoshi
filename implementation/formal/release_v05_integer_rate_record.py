"""Verify the strict integer feerate boundary and record its scope in the private draft."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import Ints, Solver, Xor, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
SIGMA = ROOT / 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
SIGMA_HASH = '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e'
BEGIN = b'// BEGIN release-editor integer-rate record T698'
END = b'// END release-editor integer-rate record T698'
LABEL = 'sitoshi-t698-release-paragraph'
NOTES = (
    'Public v0.4 adopts R5.4 for SIT-BIP-0102 and R8 for SIT-BIP-0103. The v0.5 candidate selects R9.1 for SIT-BIP-0103. Turn 647 enrolled 3,936,394 distinct chained funding bytes and matched R8 in 600 differential cases. Turn 651 established that identifying the mined signature also requires witness evidence tied to the confirming block.',
    'Turn 695 lifted the Red-Team veto for the SIT-BIP-0102 R5.7-g4o-sigma display at the declared default setting of 20 bytes per sigop. Turn 691 recorded 96 admissions in 96 in-range checks and withheld the display in all eight P2WSH cases. A quote for the default setting failed in 16 of 24 cases on the peer configured for 40 bytes per sigop.',
    'Core 28 compares integer fee rates in satoshis per 1,000 virtual bytes. If the original rate is r and the replacement policy size is v, the least fee that clears the strict rate comparison is ceil((r + 1) * v / 1000) satoshis. Absolute fee and incremental relay requirements also apply. Turn 685 measured 1,902,002 sat at 1,902 vB and 3,750,004 sat at 3,750 vB. At the latter boundary the strict-ratio calculation gave 3,750,001 sat.',
    'The release signer still needs an end-to-end replay. Both transactions must pass funding-output authentication before a fee appears. The replay must capture the amount actually displayed for the large eligible Taproot pair and check it against Core admission. Turn 692 withheld all 72 ineligible helper fixtures. Turn 696 tested funding evidence from Core wallet PSBTs. Neither receipt records the amount shown by the release signer for the large pair.',
    'The rejected two-input HORS-SHA256 STARK prototype measured 578,212 serialized proof bytes and 119.968 ms for fresh single-CPU verification in Turn 611. Turn 462 measured 582,174 WU for its transaction. The catalog field still lists the earlier 45,000-byte estimate. Falcon-padded-512 remains under review for physical wallets. Turn 698 verified software test signatures with synthetic timers and stack samples and recorded zero physical measurements.'
)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, timeout=60):
    result = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f'{args[0]} exited {result.returncode}\n{result.stdout[-2000:]}\n{result.stderr[-3000:]}')
    return result.stdout


def prove(name, assumptions, counterexample):
    solver = Solver()
    solver.set(timeout=8000)
    solver.add(*assumptions, counterexample)
    result = solver.check()
    check(result == unsat, f'{name}: expected unsat, got {result}')


def fee_boundary():
    target, fee, old_rate = Ints('target fee old_rate')
    # target is the required integer rate times the replacement policy size.
    # This first proof leaves their product unrestricted and uses integer division.
    prove('integer ceiling for every positive target', [target > 0, fee >= 0],
          Xor(1000 * fee >= target, fee >= (target + 999) / 1000))
    sizes = (1, 999, 1000, 1001, 1902, 3750)
    for size in sizes:
        prove(f'Core rate comparison at {size} vB', [old_rate >= 0, fee >= 0],
              Xor((1000 * fee) / size > old_rate,
                  fee >= ((old_rate + 1) * size + 999) / 1000))
    # Use the old integer rate as input. These arithmetic checks are independent
    # of the measured Core admissions and of the release signer's display code.
    rate = 1_000_000
    rows = []
    for size, observed_fee in ((1902, 1902002), (3750, 3750004)):
        boundary = ((rate + 1) * size + 999) // 1000
        ratio_only = rate * size // 1000 + 1
        check(boundary == observed_fee, f'archived boundary at {size} vB')
        check(1000 * (boundary - 1) // size <= rate < 1000 * boundary // size,
              f'one-satoshi transition at {size} vB')
        check(1000 * ratio_only // size == rate, f'ratio control at {size} vB')
        rows.append(dict(policy_vbytes=size, minimum_rate_rule_sat=boundary,
                         strict_ratio_sat=ratio_only, prior_sat_per_kvb=rate))
    return rows


def replay_existing():
    results = {}
    for name in ('migration_race_z3.py', 'release_0103_replacement_fee_z3.py'):
        script = ROOT / 'implementation/formal' / name
        output = run([sys.executable, str(script)])
        check(output.strip(), f'empty replay output from {name}')
        results[name] = dict(exit_code=0, source_sha256=digest(script), output_tail=output.strip()[-500:])
    return results


def public_receipt():
    directory = ROOT / 'specs/releases'
    pdf = directory / 'Sitoshi-PQ-BTC-v0.4.pdf'
    ledger = (directory / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    hashes = [word.lower() for line in ledger.splitlines() if pdf.name in line
              for word in line.split() if len(word) == 64 and all(c in '0123456789abcdefABCDEF' for c in word)]
    check(len(hashes) == 1 and hashes[0].startswith('a007549d3a7e'), 'missing or conflicting v0.4 checksum')
    if not pdf.is_file():
        return dict(manifest_sha256=hashes[0], artifact_readback='PDF absent from this checkout')
    check(digest(pdf) == hashes[0], 'public v0.4 PDF differs from its manifest')
    return dict(manifest_sha256=hashes[0], artifact_readback='matched')


def candidate(original):
    # Keep every pre-existing byte outside this editor-owned appendix.
    lines = [BEGIN.decode(), '#pagebreak(weak: true)', '= Private v0.5 release evidence', '#[',
             f'  #let entry(s) = [#metadata(s)<{LABEL}>#par(s)]']
    lines.extend('  #entry(' + json.dumps(note, ensure_ascii=False) + ')' for note in NOTES)
    lines.extend([']', END.decode()])
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    section = newline.join(line.encode('utf-8') for line in lines)
    if BEGIN not in original and END not in original:
        return original + newline + newline + section + newline
    check(original.count(BEGIN) == original.count(END) == 1, 'ambiguous release section markers')
    start, stop = original.index(BEGIN), original.index(END)
    check(start < stop, 'release section markers out of order')
    return original[:start] + section + original[stop + len(END):]


def verify_archive(record):
    original = DRAFT.read_bytes()
    proposed = candidate(original)
    check(candidate(proposed) == proposed, 'archive update is not idempotent')
    with tempfile.TemporaryDirectory() as work:
        pdf = Path(work) / 'private.pdf'
        # A sibling source preserves relative imports and asset paths.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            stage = Path(handle.name)
        try:
            stage.write_bytes(proposed)
            run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)])
            check(pdf.read_bytes().startswith(b'%PDF-'), 'private compile produced no PDF')
            # entry(s) typesets and labels the same string. Read the labeled values
            # directly, preserving paragraph order and all punctuation.
            values = json.loads(run(['typst', 'query', '--root', str(ROOT), '--field', 'value',
                                     str(stage), f'<{LABEL}>']))
            check(values == list(NOTES), f'Typst release paragraph mismatch: {values!r}')
            artifact_hash = digest(pdf)
            check(DRAFT.read_bytes() == original, 'draft changed during private build')
            if record and proposed != original:
                shutil.copymode(DRAFT, stage)
                os.replace(stage, DRAFT)
            return dict(private_build_sha256=artifact_hash, queried_paragraphs=len(values),
                        recorded=record, candidate_source_sha256=hashlib.sha256(proposed).hexdigest())
        finally:
            stage.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='install the checked private draft')
    args = parser.parse_args()
    check(digest(SIGMA) == SIGMA_HASH, 'frozen sigma differs from the Turn 695 veto-lift scope')
    rows = fee_boundary()
    replays = replay_existing()
    public = public_receipt()
    archive = verify_archive(args.record)
    print(json.dumps(dict(result='PASS', fee_boundaries=rows, formal_replays=replays,
                          public_v04=public, private_archive=archive, release_signer_replay='pending',
                          verify_cmd='python3 implementation/formal/release_v05_integer_rate_record.py'), sort_keys=True))


if __name__ == '__main__':
    main()
