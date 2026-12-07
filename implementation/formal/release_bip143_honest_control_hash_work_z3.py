"""Bound two BIP143 hash components of the R6.5 honest reference workload."""

import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
MANIFEST_CHECK = ROOT / 'specs/drafts/sit_bip_0002_honest_control_signature_manifest.py'
BLOCK = 'fe65f6234e10dcde9cf8c49094d3ec35e430514f12f26ac0c591d5b77bc6a126'
MANIFEST = 'be4310d91b89679268503e014384e320d99e96bac104ff27aa23b3b07fed1ccf'
MARKER = '// R65-BIP143-HONEST-CONTROL-HASH-WORK-1'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def replay_signature_manifest():
    run = subprocess.run([sys.executable, str(MANIFEST_CHECK)], cwd=ROOT,
                         stdout=subprocess.PIPE, text=True, check=True)
    decoder = json.JSONDecoder()
    receipts = []
    for match in re.finditer(r'(?m)^\s*\{', run.stdout):
        try:
            obj, _ = decoder.raw_decode(run.stdout[match.start():].lstrip())
        except ValueError:
            continue
        if obj.get('status') == 'honest_control_signatures_verified':
            receipts.append(obj)
    require(len(receipts) == 1, 'expected one verified T2671 signature receipt')
    receipt = receipts[0]
    expected = {'block_sha256': BLOCK, 'manifest_sha256': MANIFEST,
                'bip141_WU': 8744, 'payments': 10, 'verified_signatures': 16,
                'distinct_pubkeys': 8, 'sighash_bytes': [1]}
    for field, value in expected.items():
        require(receipt.get(field) == value, f'T2671 replay differs in {field}')
    return expected


def counted_hash256(data, counter):
    # Build the padding lengths independently of the SMT cost table. hashlib
    # adds this padding itself when calculating the digest.
    for _ in range(2):
        padding = b'\x80' + bytes((-len(data) - 9) % 64)
        padded_size = len(data + padding + (8 * len(data)).to_bytes(8, 'big'))
        require(padded_size % 64 == 0, 'misaligned SHA-256 padding')
        counter[0] += padded_size // 64
        data = hashlib.sha256(data).digest()
    return data


def replay_partition(widths):
    per_input = [0]
    per_payment = [0]
    for tx_index, width in enumerate(widths):
        outpoints = bytearray()
        sequences = bytearray()
        for index in range(width):
            tag = bytes([tx_index, index])
            outpoints.extend(hashlib.sha256(tag).digest() + index.to_bytes(4, 'little'))
            sequences.extend((0xfffffffd - index).to_bytes(4, 'little'))
        fields = (bytes(outpoints), bytes(sequences))
        cached = tuple(counted_hash256(field, per_payment) for field in fields)
        for _ in range(width):
            direct = tuple(counted_hash256(field, per_input) for field in fields)
            require(direct == cached, 'shared BIP143 component digest mismatch')
    return per_input[0] - per_payment[0]


def exact_frontier(payments, inputs):
    max_width = inputs - payments + 1
    observed = {}
    for widths in itertools.combinations_with_replacement(range(1, max_width + 1), payments):
        if sum(widths) == inputs:
            observed[widths] = replay_partition(widths)
    require(observed, 'empty input-partition set')
    low, high = min(observed.values()), max(observed.values())

    # Independent representation: multiplicities of payment widths. Each
    # SHA256d message of L bytes uses ceil((L+9)/64) inner blocks and one outer.
    solver = z3.Solver()
    counts = [z3.Int(f'payments_of_width_{w}') for w in range(1, max_width + 1)]
    widths = range(1, max_width + 1)
    solver.add(*(c >= 0 for c in counts), z3.Sum(counts) == payments)
    solver.add(z3.Sum([w*c for w, c in zip(widths, counts)]) == inputs)
    def cost(length):
        return (length + 72) // 64 + 1
    saved = z3.Sum([c * ((w - 1) * (cost(36*w) + cost(4*w)))
                    for w, c in zip(widths, counts)])
    values = set(observed.values())
    solver.push()
    solver.add(z3.And(*[saved != value for value in sorted(values)]))
    require(solver.check() == z3.unsat, 'SMT found an unobserved compression count')
    solver.pop()
    for value in sorted(values):
        solver.push()
        solver.add(saved == value)
        require(solver.check() == z3.sat, 'enumerated saving has no SMT witness')
        solver.pop()
    return {'partitions_checked': len(observed), 'attainable_savings': sorted(values),
            'min': low, 'max': high,
            'min_widths': next(k for k, v in observed.items() if v == low),
            'max_widths': next(k for k, v in observed.items() if v == high)}


def verify_public_files():
    listed = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        digest, relative = line.split(maxsplit=1)
        name = Path(relative.lstrip('*')).name
        require(name not in listed and re.fullmatch('[0-9a-fA-F]{64}', digest),
                'invalid or duplicate public checksum entry')
        listed[name] = digest.lower()
    require(set(listed) == {p.name for p in RELEASES.glob('*.pdf')}, 'PDF inventory mismatch')
    for name, expected in listed.items():
        require(hashlib.sha256((RELEASES / name).read_bytes()).hexdigest() == expected,
                f'public checksum mismatch for {name}')
    require(listed['Sitoshi-PQ-BTC-v1.3.pdf'].startswith('857942bd84ac'), 'unexpected v1.3 identity')
    return len(listed)


def archive(frontier):
    section = f'''{MARKER}
== BIP143 hash reuse in the R6.5 honest control

Turn 2671 traced all 16 signed inputs in the 8,744-WU control to their funded outputs. The 10 payments used eight distinct public keys. All signatures selected SIGHASH_ALL. The replay checks the SHA-256 digests of both the serialized block and the signature manifest against the Turn 2671 receipt.

BIP143 commits each signature to the transaction's outpoints and sequences. Within a payment, the two corresponding hashes are identical for every input. A verifier can compute each once. With one 36-byte outpoint and one 4-byte sequence per input, the number of SHA-256 compression calls depends on how the 16 inputs are distributed across the 10 payments.

Across all {frontier['partitions_checked']} unordered distributions compatible with those counts, computing both hashes once per payment saves between {frontier['min']} and {frontier['max']} compression calls compared with recomputing both for each input. The verifier replayed both strategies on deterministic byte strings for each distribution. Z3 checked the entire set of attainable savings using payment-width multiplicities. The endpoints describe the range permitted by the published counts. Assigning one exact value to the archived block requires its per-payment input widths.

The count covers only `hashPrevouts` and `hashSequence`. It excludes output hashing, the final signature digest, ECDSA verification and node overhead. The five T-005 reports still require linked candidate and honest timings before the council can use them to adjudicate the R6.5 work limit.
'''
    before = DRAFT.read_bytes()
    old = before.decode('utf-8')
    if MARKER in old:
        require(old.count(MARKER) == 1 and section in old, 'archival section has diverged')
        return 'already archived'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.hash-work-', suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(before + b'\n\n' + section.encode('utf-8'))
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'missing draft rendering')
        require(DRAFT.read_bytes() == before, 'draft changed during verification')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'draft compiled and section archived'


def main():
    receipt = replay_signature_manifest()
    frontier = exact_frontier(receipt['payments'], receipt['verified_signatures'])
    hashes = verify_public_files()
    result = archive(frontier)
    print(json.dumps({'status': 'passed', 'honest_control': receipt, 'compression_calls_saved': frontier,
                      'public_pdfs_hash_checked': hashes, 'archive': result,
                      'scope': 'Two BIP143 hashes. Partition bounds only. No CPU timing or T-005 ratio.'}))


if __name__ == '__main__':
    main()
