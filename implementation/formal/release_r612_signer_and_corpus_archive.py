"""Replay the R6.12 release evidence and update the archival Typst source."""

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
SIGNER = 'specs/drafts/sit_bip_0002_r612_signer_hash_type_policy.py'
ADEQUACY = 'implementation/redteam/r611_corpus_mutation_adequacy.py'
TURN_304_SOURCE = '7ac50f76e95a09e1d164256559c548317fda9417e78a4491083ef4859a1c6f25'
REPLAYS = (
    'implementation/formal/migration_destination_binding_z3.py',
    'implementation/formal/first_use_input_budget_z3.py',
    'implementation/formal/release_block_weight_archive_replay.py',
    SIGNER,
)
MARKER = '// Council archival entry for turns 303 and 304'
ENTRY = '''// Council archival entry for turns 303 and 304
= What a PQ signer authorizes

SIT-BIP-0002 R6.12 preserves the seven R6.10 hash types and both annex states. For each signature, the wallet starts with the value of the signing input and credits only approved outputs that the signature commits. ALL credits the approved outputs, SINGLE credits the approved output at the matching index, and NONE credits zero. The wallet may sign only when the value left uncommitted is within the owner's approved cap. NONE also requires explicit acknowledgement that the input value may be released. SINGLE requires a matching output.

An ordinary exact-fee approval uses DEFAULT or ALL without ANYONECANPAY after the wallet checks the input amounts and outputs. For a separately approved ANYONECANPAY|SINGLE payment, the signer checks the funding coin, the matched output's amount and script, and the maximum value left unallocated. The final transaction fee can still change. In the Turn 303 fixture, ANYONECANPAY|SINGLE left 280,000 sat uncommitted. ANYONECANPAY|NONE left the full 1,000,000 sat uncommitted.

Turn 303 returned unsatisfiable for all 28 queries seeking an exposure above the modeled bound. All three controls using the former fee-only interpretation were satisfiable. The executable draft also checked 14 signer vectors and 14 annex comparisons.

== What the signed transaction corpus establishes

Turn 304 independently derived the R6.11 labels from field commitments and digest equality. Its liboqs ML-DSA-44 replay agreed on all 77 model cases across 14 hash-type and annex combinations. The expected outcomes are 32 accepts and 45 rejects. Of the 63 mutations, 45 changed a committed field and 18 changed an uncommitted field. For each mutation, the Red-Team constructed a faulty verifier caught by that case alone. The individual necessity result applies to those modeled faults.

Turn 299 separately reproduced 12 held-out digests in C++ after using two DEFAULT cases to reconstruct fixture fields. Bitcoin Core 28 mined the 14 classical key-path controls and refused both deliberately mis-signed controls in Turn 295. The outstanding SIT-BIP-0002 adoption check is the independent native spend decision for each published transaction and witness, including all 18 mutations whose signatures should remain valid.
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(args, directory, env):
    result = subprocess.run(args, cwd=directory, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=600, check=False)
    if result.returncode:
        detail = (result.stdout[-2000:] + result.stderr[-4000:]).decode(errors='replace')
        raise RuntimeError(f'{args[0]} failed ({result.returncode})\n{detail}')
    return result.stdout


def candidate(original):
    text = original.decode('utf-8')
    if MARKER in text:
        if text.count(MARKER) != 1 or ENTRY not in text:
            raise ValueError('The archival entry has been edited. Preserve it for review.')
        return original
    return original + b'\n\n' + ENTRY.encode('utf-8')


def install(source, original, updated):
    with tempfile.NamedTemporaryFile(dir=source.parent, delete=False) as staged:
        path = Path(staged.name)
    try:
        path.write_bytes(updated)
        shutil.copymode(source, path)
        if source.read_bytes() != original:
            raise RuntimeError('The draft changed during verification. Replay against its new contents.')
        os.replace(path, source)
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true', help='install the privately compiled draft')
    args = parser.parse_args()
    original = (ROOT / DRAFT).read_bytes()
    updated = candidate(original)
    env = dict(os.environ, SOURCE_DATE_EPOCH='946684800', PYTHONDONTWRITEBYTECODE='1')
    env.pop('PYTHONOPTIMIZE', None)
    records = {}
    with tempfile.TemporaryDirectory(prefix='sitoshi-r612-') as temp:
        work = Path(temp)
        for name in ('implementation', 'benchmarks', 'specs'):
            shutil.copytree(ROOT / name, work / name, ignore=shutil.ignore_patterns('__pycache__'))
        if digest((work / ADEQUACY).read_bytes()) != TURN_304_SOURCE:
            raise ValueError('Red-Team source differs from the published Turn 304 receipt')
        for script in REPLAYS:
            source_hash = digest((work / script).read_bytes())
            output = run([sys.executable, script], work, env)
            if script == SIGNER:
                evidence = (b'28 bound proofs unsat', b'3 controls sat', b'14 vectors',
                            b'14 annex checks', b'0x82=1000000', b'0x83=280000')
                passed = [line for line in output.splitlines() if line.startswith(b'PASS R6.12:')]
                if len(passed) != 1 or any(item not in passed[0] for item in evidence):
                    raise ValueError('The signer replay does not support the archival figures')
            records[script] = {'source_sha256': source_hash, 'stdout_sha256': digest(output)}
        (work / DRAFT).write_bytes(updated)
        hashes = []
        for name in ('private-a.pdf', 'private-b.pdf'):
            run(['typst', 'compile', '--root', str(work), str(DRAFT), name], work, env)
            pdf = (work / name).read_bytes()
            if not pdf.startswith(b'%PDF-'):
                raise ValueError('Private build produced no PDF header')
            hashes.append(digest(pdf))
        if hashes[0] != hashes[1]:
            raise ValueError('Private PDF hashes differ')
    if args.apply:
        install(ROOT / DRAFT, original, updated)
    print(json.dumps({'replays': records, 'turn_304_archived_source_sha256': TURN_304_SOURCE,
                      'draft_sha256': digest(updated), 'private_pdf_sha256': hashes[0],
                      'draft_installed': args.apply, 'native_spend_replay_performed': False},
                     sort_keys=True))


if __name__ == '__main__':
    main()
