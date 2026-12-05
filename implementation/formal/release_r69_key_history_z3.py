"""Replay release evidence and check R6.9 witness shape for an arbitrary PQ input prefix."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
FORMAL = Path('implementation/formal')
STARK = Path('implementation/crypto/stark_pq_agg_proto.py')
PINS = {
    FORMAL / 'migration_destination_binding_z3.py': 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    FORMAL / 'release_oversize_accounting_z3.py': '956a024be58c2b2c47c39f5d4f3f299d4db8fa1db469404d786c3e5626af9a62',
    STARK: 'e634701e8d7f03de3b3aced657321aca541355e2104d68f751a4b7cae9918b13',
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(command, cwd):
    result = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=600, env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'})
    if result.returncode:
        diagnostic = (result.stdout[-1500:] + b'\n' + result.stderr[-3000:]).decode(errors='replace')
        raise RuntimeError(f'{command} exited {result.returncode}\n{diagnostic}')
    return result.stdout


def check_key_history():
    # A key identity represents the authenticated (algorithm, key commitment) pair.
    # The set model remembers presence. The independent index model retains first use.
    key_sort = z3.DeclareSort('AuthenticatedIdentity')
    key, probe = z3.Consts('key probe', key_sort)
    length = z3.Int('accepted_prefix_length')
    seen = z3.Array('seen', key_sort, z3.BoolSort())
    first = z3.Array('first', key_sort, z3.IntSort())
    empty_seen = z3.K(key_sort, z3.BoolVal(False))
    empty_first = z3.K(key_sort, z3.IntVal(-1))
    results = {}

    def check(name, expected, *formula):
        solver = z3.Solver()
        solver.add(*formula)
        observed = solver.check()
        if observed != expected:
            raise RuntimeError(f'{name} expected {expected}, got {observed}')
        results[name] = str(observed)

    def agrees(flags, indices, identity, count):
        index = indices[identity]
        return z3.And(z3.Or(index == -1, z3.And(index >= 0, index < count)),
                      flags[identity] == (index >= 0))

    check('empty_transaction', z3.unsat, z3.Not(agrees(empty_seen, empty_first, probe, 0)))
    induction = [length >= 0, agrees(seen, first, key, length), agrees(seen, first, probe, length)]
    seen_after = z3.Store(seen, key, True)
    first_after = z3.If(first[key] == -1, z3.Store(first, key, length), first)
    check('arbitrary_next_input', z3.unsat, *induction,
          z3.Not(agrees(seen_after, first_after, probe, length + 1)))
    carries_key = z3.Bool('carries_key')
    set_accepts = carries_key == z3.Not(seen[key])
    index_accepts = carries_key == (first[key] == -1)
    check('wire_shape_disagreement', z3.unsat, *induction, set_accepts != index_accepts)
    check('first_index_preserved_on_reuse', z3.unsat, *induction, seen[key],
          first_after[key] != first[key])
    check('interleaved_identity_preserved', z3.unsat, *induction, probe != key,
          first_after[probe] != first[probe])
    check('reachable_disclosure', z3.sat, seen == empty_seen, first == empty_first,
          length == 0, *induction, carries_key, set_accepts, index_accepts)
    check('reachable_reference', z3.sat, seen == z3.Store(empty_seen, key, True),
          first == z3.Store(empty_first, key, 0), length == 1, *induction,
          z3.Not(carries_key), set_accepts, index_accepts)
    return results


def replay():
    receipts = {}
    for path, expected in PINS.items():
        actual = digest((ROOT / path).read_bytes())
        if actual != expected:
            raise RuntimeError(f'{path} has SHA-256 {actual}; expected archived source {expected}')
        receipts[str(path)] = {'source_sha256': actual}
    for path in PINS:
        if path == STARK:
            continue
        output = run([sys.executable, str(ROOT / path)], ROOT)
        receipts[str(path)]['stdout_sha256'] = digest(output)

    # Run the benchmark in a disposable tree. Its fresh verifier must have access
    # to the same implementation as the prover, without changing tracked fixtures.
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        shutil.copytree(ROOT / STARK.parent, scratch / STARK.parent,
                        ignore=shutil.ignore_patterns('__pycache__'))
        output = run([sys.executable, str(scratch / STARK)], scratch)
    report = output.decode()
    pattern = r'(\d+) input\(s\): proof (\d+) B, framed delta \+(\d+) B, fresh verify ([\d.]+) ms'
    rows = []
    for count, size, delta, elapsed in re.findall(pattern, report):
        rows.append({'inputs': int(count), 'proof_bytes': int(size), 'added_witness_bytes': int(delta),
                     'fresh_verify_ms': float(elapsed)})
    sizes = [(r['inputs'], r['proof_bytes'], r['added_witness_bytes']) for r in rows]
    if ('PASS HORS-SHA256 FRI standalone replay' not in report or
            sizes != [(1, 527844, 527334), (2, 578212, 577187)] or
            not all(0 < r['fresh_verify_ms'] < float('inf') for r in rows)):
        raise RuntimeError(f'STARK replay differs from Turn 241\n{report[-2400:]}')
    receipts[str(STARK)].update(stdout_sha256=digest(output), rows=rows)
    return receipts


MARKER = '// release-editor: v02-evidence-turn244'
SECTION = '''
= Release evidence through council turn 244

The council recorded two of five approvals for v0.2 at this checkpoint. The public specification is v0.1. The following decisions supersede earlier draft status entries for the same items.

== Wallet confirmation advice

SIT-BIP-0401 R22 is adopted as informative wallet advice. A wallet combines the depth from the 2,016-block window with the largest short-window depth observed over the last 288 tips. The short window covers 144 blocks. A table entry requiring full validation takes precedence. Turns 235 and 237 reproduced the 288-block hold and Turn 239 lifted the Red-Team veto within the tested threat model.

At a 10% non-validating share, the worst tested duty cycle had a mean plus two standard errors of 0.0004437 per year against a 0.001 budget. The single-switch result was 0.000005514. Honest median depth was 17 confirmations. A 10% griefer kept advice elevated for 26.8% of tips. A sudden switch at 20% reached 0.001891 per year and remains a disclosed residual.

== Authenticated PQ witnesses and charged weight

SIT-BIP-0002 R6.9 authenticates the leaf before PQ verification. For a fixed sequence of authenticated inputs, the first use of each algorithm and key commitment carries the public key. Each later use references that earlier disclosure. The release proof compares a set of previously seen identities with a map storing each identity's first input index. Induction establishes agreement on the permitted presence of the key field for any prefix length. This result concerns witness shape. Signature bytes, signing-digest construction and cryptographic authentication are outside the induction.

Turn 242 exercised 11 Python vectors and rejected seven changes that added or removed a key. Its depth-zero ML-DSA-44 disclosure weighed and was charged 3,973 WU. A reference weighed 2,658 WU and was charged 3,256 WU, saving 1,315 relay bytes and 717 charged WU. The fixture used a stand-in signing digest. The native verifier submissions at turns 236 and 240 reverted. Native acceptance of the vectors remains open.

Turn 239 checked reference floors of 3,256 WU for ML-DSA-44, 1,446 WU for padded Falcon and 6,721 WU for SHA2-128s. Z3 excluded a mix above 1.2 times the modeled check-work baseline within the 4,000,000-unit limit. Using the smaller single-algorithm minima admitted 595 SHA2-128s checks and one ML-DSA check at 3,996,895 WU and 1.200573 times baseline. The bound applies to normalized check work. Wall-clock verification depends on the implementation and host.

== Aggregate and direct witness measurements

Turn 241 measured an experimental HORS-SHA256 proof with a fresh verifier process. One input produced 527,844 proof bytes, added 527,334 framed witness bytes over direct HORS signatures and took 76.957 ms to verify. Two separately keyed inputs produced 578,212 proof bytes, added 577,187 framed witness bytes and took 123.053 ms. Both encodings carry the owner tables. The release replay checks both byte differences exactly and records fresh timings separately. These observations replace the 45,000-byte planning estimate for this fixture. Production soundness and the crossover for SLH-DSA remain open.

Turn 238 separately measured 71,037 witness bytes for nine directly signed SHA2-128s inputs. Under that experiment's framing, a 70,717-byte aggregate payload would save one witness byte. The HORS measurements use a different signature scheme and batch size.

== Signer memory and migration scope

Turn 243 measured caller-owned storage for the expanded signing key, public key, 32-byte digest and signature output together. ML-DSA-44 used 6,324 bytes, padded Falcon-512 used 2,876 and SHA2-128s used 7,984. In a 32,768-byte arena these leave 26,444, 29,892 and 24,784 bytes respectively. Turn 233 separately constrained the host thread stack. Total device RAM and physical signing latency remain open for target wallets.

Commit-reveal migration remains under review with the C+2016 deadline. Turn 244's hashed-key model gives priority to the earliest unexpired commitment for the secret-derived tag. Its ownership result depends on the key remaining hidden until disclosure. Previously exposed keys require separate treatment. The modeled reveal margins were 12 blocks at 30% censoring share and 20 blocks at 50% for a miss probability at most one in a million. These are model assumptions and outputs for the migration review.
'''


def render_draft(update):
    original = DRAFT.read_bytes()
    addition = ('\n' + MARKER + '\n' + SECTION.strip() + '\n').encode()
    if MARKER.encode() in original and addition not in original:
        raise RuntimeError('Existing release section differs; preserve it for editorial reconciliation')
    candidate = original if addition in original else original + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        source = Path(handle.name)
        handle.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'review.pdf'
            run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], ROOT)
            if not pdf.read_bytes().startswith(b'%PDF-'):
                raise RuntimeError('Private render did not produce a PDF')
        if update and candidate != original:
            if DRAFT.read_bytes() != original:
                raise RuntimeError('Draft changed during render; retry with the new draft')
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
        return {'candidate_sha256': digest(candidate), 'recorded_in_draft': DRAFT.read_bytes() == candidate}
    finally:
        if source.exists():
            source.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    history = check_key_history()
    receipts = replay()
    draft = render_draft(args.update_draft)
    print(json.dumps({'r69_key_history': history, 'replays': receipts, 'private_render': draft,
                      'z3': z3.get_version_string()}, indent=2, sort_keys=True))
    print('PASS R6.9 key-history induction, external and original proof replays, STARK byte receipts and private render')


if __name__ == '__main__':
    main()
