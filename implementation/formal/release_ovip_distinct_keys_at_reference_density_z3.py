"""Check the disclosure cost of key diversity in the SIT-BIP-0002 reference model."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
F3 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f3_literal_charge_table.py'
F4 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f4_outlier_covering_freeze.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
BLOCK = 4_000_000
FIRST = 321_441
F3_REF = 782
F4_REF = 1_146
MARK = '// release-ovip-distinct-keys-at-reference-density'


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_public_copy():
    require(digest(PDF) == PUBLIC_HASH, 'Public v1.3 digest mismatch')
    lines = (PDF.parent / 'SHA256SUMS.txt').read_text().splitlines()
    matches = [line.split() for line in lines if line.split() and Path(line.split()[-1].lstrip('*')).name == PDF.name]
    require(len(matches) == 1 and matches[0][0] == PUBLIC_HASH, 'Public v1.3 manifest mismatch')


def replay_f3():
    proc = subprocess.run([sys.executable, str(F3)], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
    lines = [line for line in proc.stdout.splitlines() if line.startswith('PASS:') and 'F3_LITERAL_TABLE_CONSENSUS_READY' in line]
    require(proc.returncode == 0 and len(lines) == 1, proc.stdout[-3000:])
    require('26/26' in lines[0] and '106 vectors' in lines[0], lines[0])
    return lines[0]


def compact_size(n):
    if n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little')
    raise ValueError(n)


def check_items(suite, expected):
    message = b'Sitoshi distinct-key disclosure receipt v1'
    with oqs.Signature(suite) as signer, oqs.Signature(suite) as verifier:
        key = signer.generate_keypair()
        signature = signer.sign(message)
        require(verifier.verify(message, signature, key), suite + ' verification failed')
        require(not verifier.verify(message + b'!', signature, key), suite + ' message control failed')
    items = b''.join(compact_size(len(item)) + item for item in (signature, key))
    sizes = (len(key), len(signature), len(items))
    require(sizes == expected, (suite, sizes, expected))
    return dict(zip(('key_B', 'signature_B', 'two_prefixed_items_B'), sizes))


def expect(result, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    actual = solver.check()
    require(actual == result, f'Z3 expected {result}, observed {actual}: {solver.sexpr()}')


def reference_bounds(price):
    # k counts distinct keys that are actually referenced. d also includes duplicate
    # disclosures. Projecting transaction locality gives d >= k for the whole block.
    k, d, r = z3.Ints('distinct_keys disclosures reference_checks')
    charge = d * FIRST + r * price
    model = [k >= 1, d >= k, r >= k, charge <= BLOCK]
    largest_k = BLOCK // (FIRST + price)
    expect(z3.unsat, *model, k > largest_k)
    rows = []
    for keys in range(1, largest_k + 1):
        upper = (BLOCK - keys * FIRST) // price
        expect(z3.sat, *model, k == keys, d == keys, r == upper)
        expect(z3.unsat, *model, k == keys, r > upper)
        rows.append({'distinct_referenced_keys': keys, 'maximum_reference_checks_in_model': upper})
    fixed_refs = 1000
    limit = min(fixed_refs, (BLOCK - fixed_refs * price) // FIRST)
    expect(z3.sat, *model, r == fixed_refs, k == limit)
    expect(z3.unsat, *model, r >= fixed_refs, k > limit)
    # Removing disclosure locality must invalidate the exclusion. This catches
    # a proof that rejects the ninth key for an unrelated reason.
    expect(z3.sat, k == limit + 1, r == fixed_refs, r >= k, d == 0, charge <= BLOCK)
    return {'ref_WU': price, 'at_1000_refs': {'max_keys_in_model': limit, 'charge_at_limit_WU': limit * FIRST + fixed_refs * price, 'minimum_charge_one_more_WU': (limit + 1) * FIRST + fixed_refs * price}, 'frontier': rows}


def archive(f3, f4):
    old = DRAFT.read_bytes()
    before = f3['at_1000_refs']
    after = f4['at_1000_refs']
    section = f'''{MARK}
== Distinct OV-Ip keys in a block using transaction-scoped references

Every transaction that references an OV-Ip key must disclose that key locally. A block with $k$ distinct referenced keys therefore pays for at least $k$ disclosures. Repeating a disclosure in another transaction adds to that cost.

Turn 2334 tested 321,441 WU per OV-Ip disclosure and 1,146 WU per reference. At 1,000 reference checks, {after['max_keys_in_model']} distinct keys cost at least {after['charge_at_limit_WU']:,} WU. One more key raises the minimum to {after['minimum_charge_one_more_WU']:,} WU, above the 4,000,000 WU ceiling. At F3's earlier price of 782 WU per reference, the corresponding arithmetic maximum was {before['max_keys_in_model']} keys. These upper bounds omit transaction overhead and other block contents. Constructing and validating a full block at the boundary requires a separate receipt.

This bound describes distinct wire keys. Cache occupancy and verification time require measurement. Turn 2334 closed one of two timing runs and returned `F4_RAISE_REQUIRED` for OV-Is. The proposed price table remains under review.
'''
    addition = section.encode()
    if MARK.encode() in old:
        require(old.count(MARK.encode()) == 1 and addition in old, 'Existing archive section differs')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        candidate = Path(directory) / DRAFT.name
        # Keep the candidate alongside the real draft while compiling so all
        # relative Typst imports and images resolve from the original directory.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release_ovip_', suffix='.typ', delete=False) as staged:
            staged.write(old + b'\n\n' + addition)
            staged_path = Path(staged.name)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged_path), str(candidate.with_suffix('.pdf'))], cwd=ROOT, check=True, timeout=120)
            require(DRAFT.read_bytes() == old, 'Archive changed while preview compiled')
            os.chmod(staged_path, DRAFT.stat().st_mode & 0o777)
            os.replace(staged_path, DRAFT)
        finally:
            staged_path.unlink(missing_ok=True)
    return 'updated'


def main():
    check_public_copy()
    replay = replay_f3()
    items = {'OV-Ip': check_items('OV-Ip', (321300, 135, FIRST)), 'ML-DSA-44': check_items('ML-DSA-44', (1312, 2420, 3738))}
    # Prices come from the published T2325 and T2334 receipts. Only F3's
    # deterministic gate is replayed here. F4's timing outcome stays archived.
    f3 = reference_bounds(F3_REF)
    f4 = reference_bounds(F4_REF)
    require([row['at_1000_refs']['max_keys_in_model'] for row in (f3, f4)] == [10, 8], 'Archived-price control failed')
    report = {'status': 'PASS', 'public_v13_sha256': PUBLIC_HASH, 'z3': z3.get_version_string(), 'F3_replay': replay, 'source_sha256': {p.name: digest(p) for p in (F3, F4)}, 'live_signature_items': items, 'F3': f3, 'F4_candidate': f4, 'archived_T2334_token': 'F4_RAISE_REQUIRED', 'scope': 'Necessary block-wide item-charge bounds. SAT witnesses are integer counts. Timing, cache residency and full-block realizability are outside the model.'}
    report['draft'] = archive(f3, f4)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
