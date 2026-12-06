import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
RELEASES = ROOT / 'specs/releases'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = RELEASES / 'Sitoshi-PQ-BTC-v1.0.pdf'
PUBLIC_SHA = '1b0739b52294bc610c8695f001d8cf6a7c6bc62ee52580f81f8518fd8c4611d3'
BLOCK = 4_000_000
REPORTED = 810_000
# Each row gives the historical reference count, its original ceiling charge,
# and the adopted W3.3 charge. The reference is signature work on the host.
ROWS = {'ML-DSA-44': (1024, 3256, 3256), 'Falcon': (2306, 1446, 1446), 'SLH-DSA': (496, 6721, 7859)}
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def public_copy():
    digest = hashlib.sha256(PDF.read_bytes()).hexdigest()
    require(digest == PUBLIC_SHA, f'Public PDF hash mismatch: {digest}')
    manifest = RELEASES / 'SHA256SUMS.txt'
    result = {'file': PDF.name, 'sha256': digest, 'manifest': 'entry unresolved'}
    if not manifest.exists():
        result['manifest'] = 'file missing'
        return result
    raw = manifest.read_bytes()
    encoding = 'utf-16' if raw.startswith((b'\xff\xfe', b'\xfe\xff')) else 'utf-8-sig'
    lines = raw.decode(encoding).splitlines()
    name = re.compile(r'(?<![\w.-])' + re.escape(PDF.name) + r'(?![\w.-])')
    hashes = re.compile(r'(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])', re.I)
    matching = [line for line in lines if name.search(line)]
    result['matching_lines'] = matching
    result['manifest_sha256'] = hashlib.sha256(raw).hexdigest()
    if not matching:
        return result
    # Recognize either field order and BSD-style wrappers. Ambiguous lines
    # cannot establish the binding. A conflicting digest is a hard failure.
    for line in matching:
        if line.lower().count('.pdf') != 1:
            return result
    fields = [[item.lower() for item in hashes.findall(line)] for line in matching]
    require(all(value == digest for row in fields for value in row), f'Conflicting manifest entry: {matching!r}')
    if all(row == [digest] for row in fields):
        result['manifest'] = 'matched'
    return result


def check_model():
    scale = math.lcm(*(row[0] for row in ROWS.values()))
    counts = z3.Ints('ml falcon slh')
    work = 0
    charge = 0
    for n, (reference, old_charge, current_charge) in zip(counts, ROWS.values()):
        denominator = 6 * reference
        require((5 * BLOCK + denominator - 1) // denominator == old_charge, 'Historical ceiling mismatch')
        work += n * (scale // reference)
        charge += n * current_charge
    solver = z3.Solver()
    solver.add(*(n >= 0 for n in counts))
    solver.add(charge <= REPORTED)
    # A feasible nonempty workload checks that the premises are consistent.
    solver.push()
    solver.add(*[n == 1 for n in counts])
    require(solver.check() == z3.sat, 'Positive control failed')
    solver.pop()
    solver.add(1000 * work >= 243 * scale)
    answer = solver.check()
    require(answer == z3.unsat, f'Conditional work bound: {answer}')
    return {'counterexample': str(answer), 'positive_control': 'sat', 'charged_budget_wu': REPORTED,
            'reference_counts': {name: row[0] for name, row in ROWS.items()},
            'scope': 'Additive signature work under historical host references. Shard accounting and whole-node CPU remain unverified.'}


def payment_capacity():
    # Turn 1940's Core output supplies remaining WU and the weight with one
    # extra payment. Recover each payment weight by subtraction. Both blocks
    # have an 80-byte header, a three-byte transaction count and a 612-WU coinbase.
    framing = 4 * (80 + 3) + 612
    rows = {}
    for scheme, remaining, with_next, expected_count in (
        ('MAYO-2', 1756, 4_001_794, 1126), ('Falcon-padded-512', 1760, 4_000_188, 2052)
    ):
        weight = BLOCK - remaining
        per_payment = with_next - weight
        count, remainder = divmod(weight - framing, per_payment)
        require(remainder == 0 and count == expected_count, f'{scheme} payment framing mismatch')
        require(253 <= count + 1 <= 65535 and weight <= BLOCK < with_next, 'Capacity boundary mismatch')
        rows[scheme] = {'payments': count, 'payment_wu': per_payment, 'block_wu': weight, 'with_next_wu': with_next}
    return rows


def replay_formal():
    passed = []
    for filename, expected in REPLAYS.items():
        path = Path(__file__).with_name(filename)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        require(digest == expected, f'Source changed since Turn 1938: {filename} {digest}')
        proc = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT, capture_output=True, text=True, timeout=60)
        require(proc.returncode == 0, f'{filename} failed: {(proc.stdout + proc.stderr)[-1800:]}')
        passed.append({'script': filename, 'source_sha256': digest, 'exit_code': proc.returncode})
    return passed


NOTE = '''// release-editor: post-v1-shard460-falcon16-payment-capacity
== Post-v1.0 evidence on verification work and wallet recovery

The W3.3 charges are 3,256 WU for ML-DSA-44, 1,446 WU for Falcon and 7,859 WU for SLH-DSA-128s. In the historical host calibration, one reference block represents 1,024 ML-DSA checks, 2,306 Falcon checks or 496 SLH-DSA checks. Adding each check's fraction of its reference block, Z3 excludes every mix that fits 810,000 charged WU and reaches 0.243 reference blocks of signature work. Applying this bound to T-005 shard 460 requires a Core disposition identifying both the weight charged by the submission and the work in its numerator and denominator.

Turn 1940 mined 1,126 independent MAYO-2 payments at 3,550 WU each and 2,052 Falcon-padded-512 payments at 1,948 WU each. The blocks weighed 3,998,244 and 3,998,240 WU respectively. One more payment would have raised them to 4,001,794 and 4,000,188 WU. Core measured serialized weight and liboqs checked the signatures. MAYO-2 consensus pricing remains open.

Turn 1941 restored 16 Falcon-padded-512 keypairs from 48 enrollment bytes apiece. A separately compiled PQClean generator reproduced all 897 public-key bytes and all 1,281 secret-key bytes on each fixture. Fresh stock signers authorized the original payment digests and verification rejected the changed digests. This tests the two recorded builds on x86-64. Compatibility with future generators, signer RAM on target devices, physical leakage and FN-DSA conformance remain open.
'''


def record():
    original = DRAFT.read_bytes()
    fragment = NOTE.encode('utf-8')
    marker = fragment.splitlines()[0]
    if marker in original:
        require(original.count(marker) == 1 and fragment in original, 'Existing archival section differs')
        return 'already recorded'
    candidate = original.rstrip(b'\r\n') + b'\n\n' + fragment
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        source = Path(handle.name)
        handle.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as temp:
            preview = Path(temp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(preview)], cwd=ROOT, check=True, timeout=90)
            with preview.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'Typst output missing PDF header')
        require(DRAFT.read_bytes() == original, 'Draft changed during compilation')
        os.chmod(source, DRAFT.stat().st_mode & 0o777)
        os.replace(source, DRAFT)
    finally:
        source.unlink(missing_ok=True)
    return 'recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public = public_copy()
    print(json.dumps({'public_copy': public}), flush=True)
    report = {'model': check_model(), 'capacity_replay': payment_capacity(), 'formal_replays': replay_formal(),
              'z3': z3.get_version_string(), 'shard_460': 'Core disposition pending', 'publication': 'HOLD'}
    report['archive'] = record() if args.record else 'read only'
    report['archive_sha256'] = hashlib.sha256(DRAFT.read_bytes()).hexdigest()
    report['public_copy'] = public
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
