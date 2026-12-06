"""Check the joint signature, payment-weight and two-erasure relay budgets.

The relay model uses fixed-length GF(256) parity. For decoding, each missing
public key and signature is a free byte vector of its suite's field lengths.
The decoder knows the positions, suites and surviving vectors. It does not
use commitments, short IDs, key generation or signature validity as equations.
The fixed base exchange is the one measured at T2303. This is a lower bound
on this repair format. Only the T2303 composition has a wire replay here cited.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PDF_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
N = 256
BYTE_LIMIT = 50_000
WU_LIMIT = 4_000_000
BASE = 1_861
T2303_SIDECAR = 47_861
SUITES = ('QRUOV-1q31L3-aes', 'QRUOV-1q127L3-aes', 'MAYO-2')
TITLE = '== Two missing payments in a mixed QRUOV relay'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_profiles():
    sizes = []
    for name in SUITES:
        with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
            digest = hashlib.sha256(('Sitoshi release profile ' + name).encode()).digest()
            key = signer.generate_keypair()
            signature = signer.sign(digest)
            require(verifier.verify(digest, signature, key), name + ' verification failed')
            require(not verifier.verify(bytes(b ^ 1 for b in digest), signature, key), name + ' digest binding failed')
            actual = (len(key), len(signature))
            declared = (signer.details['length_public_key'], signer.details['length_signature'])
            require(actual == declared, name + ' fixed field lengths changed')
            sizes.append(actual)
    require(sizes == [(23641, 157), (24256, 200), (2928, 239)], 'T2301 named profile sizes changed')
    return sizes


def prove_bounds(sizes):
    fields = [pk + sig for pk, sig in sizes]
    # T2304 independently recovered this common per-payment overhead from T2299.
    weights = [width + 339 for width in fields]
    sigs = [sig for _, sig in sizes]
    def total(counts, units):
        return sum(count * unit for count, unit in zip(counts, units))

    require(total((149, 0, 107), weights) == 3971555, 'T2299 q31 payment replay')
    require(total((0, 149, 107), weights) == 4069597, 'T2299 q127 payment replay')
    require(total((149, 0, 107), sigs) == 48966, 'T2301 q31 signature replay')
    require(total((0, 149, 107), sigs) == 55373, 'T2301 q127 signature replay')
    require(BASE + T2303_SIDECAR == 49722, 'T2303 wire accounting')

    a, b, m = counts = z3.Ints('q31 q127 mayo2')
    original = [a >= 0, b >= 0, m >= 0, a + b + m == N,
                total(counts, sigs) <= BYTE_LIMIT, total(counts, weights) <= WU_LIMIT]
    # Rank-nullity: after fixing survivors, the missing pair has u+v free
    # byte coordinates. A linear repair map to fewer coordinates has a kernel.
    # Apply that necessary inequality only when the pair can actually occur.
    pair_rules = []
    for i in range(len(fields)):
        for j in range(i, len(fields)):
            occurs = counts[i] >= 2 if i == j else z3.And(counts[i] >= 1, counts[j] >= 1)
            pair_rules.append(z3.Implies(occurs, BASE + fields[i] + fields[j] <= BYTE_LIMIT))
    joint = original + pair_rules
    proofs = {}
    def query(label, constraints, want):
        solver = z3.Solver()
        solver.add(*constraints)
        got = solver.check()
        require(got == want, f'{label}: expected {want}, got {got}')
        proofs[label] = str(got)

    query('original_24_q127_witness', original + [a == 125, b == 24], z3.sat)
    query('original_more_than_24_q127', original + [b > 24], z3.unsat)
    query('joint_any_q127', joint + [b >= 1], z3.unsat)
    query('joint_q31_outside_interval', joint + [z3.Or(a < 137, a > 150)], z3.unsat)
    query('joint_low_endpoint', joint + [a == 137], z3.sat)
    query('joint_high_endpoint', joint + [a == 150], z3.sat)
    query('measured_q31_mix', joint + [a == 149, m == 107], z3.sat)

    # Independent oracle: take the two widest occupied records in descending
    # order. This also handles a singleton from the widest suite.
    survivors = []
    original_count = 0
    for q31 in range(N + 1):
        for q127 in range(N - q31 + 1):
            batch = (q31, q127, N - q31 - q127)
            if total(batch, sigs) > BYTE_LIMIT or total(batch, weights) > WU_LIMIT:
                continue
            original_count += 1
            largest = sorted((width for count, width in zip(batch, fields)
                              for _ in range(min(2, count))), reverse=True)[:2]
            if BASE + sum(largest) <= BYTE_LIMIT:
                survivors.append(batch)
    require(original_count == 183, 'T2304 enumeration disagrees')
    require(survivors == [(k, 0, N - k) for k in range(137, 151)], 'joint enumeration disagrees')
    mixed_floor = BASE + fields[0] + fields[1]
    require(mixed_floor == 50115 and BASE + 2 * fields[1] == 50773, 'pair byte accounting')
    require(BASE + 2 * fields[0] <= BASE + T2303_SIDECAR <= BYTE_LIMIT, 'measured q31 control outside bounds')
    return {'profiles_pk_sig_B': dict(zip(SUITES, sizes)), 'old_budget_compositions': original_count,
            'joint_necessary_budget_compositions': len(survivors), 'joint_q31_range': [137, 150],
            'joint_max_q127': 0, 'q31_q127_floor_B': mixed_floor,
            'largest_base_for_q31_q127_B': BYTE_LIMIT - fields[0] - fields[1],
            'T2303_measured_total_B': BASE + T2303_SIDECAR, 'proofs': proofs}


def archive(report):
    entry = f'''{TITLE}

Turn 2303 reconstructed the 149 q31-AES and 107 MAYO-2 payment block in one flight using {report['T2303_measured_total_B']:,} bytes. The base exchange used 1,861 bytes. The two repair records and their framing used another 47,861 bytes.

Consider the same base exchange and fixed-length linear parity over the public-key and signature fields. The receiver knows which two payments are missing and decodes their fields as arbitrary bytes. A q31-AES record contains 23,798 field bytes and a q127-AES record contains 24,456. Recovering both requires at least their combined length in independent parity bytes, since a linear map with fewer output coordinates has a nonzero kernel. Together with the base exchange, this pair requires {report['q31_q127_floor_B']:,} bytes before repair framing. A relay using this format would need a base exchange of at most {report['largest_base_for_q31_q127_B']:,} bytes even with zero repair framing.

Turn 2304 admitted 183 compositions under the 50,000 signature-byte and 4,000,000 payment-WU limits. Adding the necessary two-erasure bound leaves 14 compositions. Each uses 137 through 150 q31-AES payments, zero q127-AES payments and MAYO-2 for the balance of 256. These endpoints describe a payment-weight and parity lower-bound calculation. Whole-block overhead and actual relay framing still require a wire measurement for each new layout. The Turn 2303 replay supplies that measurement for the 149/107 layout. The calculation assumes the measured base size and treats commitments as integrity checks during reconstruction. Candidate algorithm pricing remains subject to RT-Q3D.
'''
    before = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in before else '\n'
    section = entry.replace('\n', newline).encode('utf-8')
    if TITLE.encode() in before:
        require(before.count(TITLE.encode()) == 1 and section in before, 'existing archive section differs')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as scratch:
        candidate = Path(scratch) / 'candidate.typ'
        # Keep the source beside the real draft to preserve relative Typst imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            source = Path(stream.name)
        try:
            candidate.write_bytes(before + newline.encode() * 2 + section)
            os.replace(candidate, source)
            preview = Path(scratch) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(preview)], check=True)
            require(preview.read_bytes()[:5] == b'%PDF-', 'draft preview missing')
            require(DRAFT.read_bytes() == before, 'draft changed during verification')
            os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PDF.read_bytes()).hexdigest() == PDF_SHA, 'public v1.3 digest mismatch')
    report = prove_bounds(read_profiles())
    report['draft'] = archive(report) if args.archive else 'check only'
    report.update(status='PASS', public_v13_sha256=PDF_SHA, z3=z3.get_version_string(),
                  scope='Live named profile lengths and signatures, archived Core wire base, fixed-length linear field repair. SAT witnesses are arithmetic compositions.')
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
