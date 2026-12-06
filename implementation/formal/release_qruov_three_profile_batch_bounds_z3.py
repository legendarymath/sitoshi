"""Bound the profile composition of T2299-style independent first spends.

Default execution is read-only. --record also compiles and updates the archival
Typst draft. Receipt constants below are transcribed from T2299 and T2301.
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
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
Q31 = 'QRUOV-1q31L3-aes'
Q127 = 'QRUOV-1q127L3-aes'
MAYO = 'MAYO-2'
FALCON = 'Falcon-padded-512'
ML = 'ML-DSA-44'
N = 256
SIG_LIMIT = 50_000
BLOCK_LIMIT = 4_000_000
# T2299 payment sums exclude the block envelope and coinbase.
MIX_WU = {Q31: 3_971_555, Q127: 4_069_597}
CONTROL_WU = {FALCON: 487_424, ML: 1_042_688}
# T2301 totals for the same counts, measured separately from Core.
MIX_FIELDS = {Q31: (3_835_805, 48_966), Q127: (3_927_440, 55_373)}
# Minimum stripped size of a transaction with one input and one output.
# Version, input count, outpoint, script length, sequence, output count,
# value, script length, locktime. Both scripts may be empty for this bound.
MIN_BASE_WU = 4 * sum((4, 1, 36, 1, 4, 1, 8, 1, 4))
BEGIN = '// BEGIN release-qruov-three-profile-bounds'
END = '// END release-qruov-three-profile-bounds'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def profile_sizes():
    sizes = {}
    for name in (Q31, Q127, MAYO, FALCON, ML):
        with oqs.Signature(name) as suite:
            sizes[name] = (int(suite.details['length_public_key']),
                           int(suite.details['length_signature']))
    for name, expected in MIX_FIELDS.items():
        fields = tuple(149 * x + 107 * y for x, y in zip(sizes[name], sizes[MAYO]))
        require(fields == expected, f'{name} live sizes disagree with T2301: {fields}')
    return sizes


def check_solver(label, constraints, expected):
    solver = z3.Solver()
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, f'{label}: expected {expected}, got {actual}')
    return solver


def fixture_overheads(sizes):
    # With a fixed transaction layout per suite, each payment of that suite
    # contributes the same integer overhead above its key and signature.
    # Solve for the three overheads rather than assuming they are equal.
    extra = {name: z3.Int('extra_' + str(i)) for i, name in enumerate((Q31, Q127, MAYO))}
    constraints = [value >= MIN_BASE_WU for value in extra.values()]
    for name, total in MIX_WU.items():
        constraints.append(149 * (sum(sizes[name]) + extra[name]) +
                           107 * (sum(sizes[MAYO]) + extra[MAYO]) == total)
    model = check_solver('fixed-layout receipt solution', constraints, z3.sat).model()
    values = {name: model.eval(value).as_long() for name, value in extra.items()}
    differs = z3.Or(*[extra[name] != values[name] for name in extra])
    check_solver('second fixed-layout solution', constraints + [differs], z3.unsat)
    for name, total in CONTROL_WU.items():
        # Both control signatures cross the 253-byte CompactSize boundary.
        # Their signature length prefix uses two additional bytes.
        require(sizes[name][1] >= 253 and sizes[Q31][1] < 253, name)
        predicted = N * (sum(sizes[name]) + values[Q31] + 2)
        require(predicted == total, f'{name} control: {predicted} vs {total}')
    return values


def frontier(sizes, overhead):
    names = (Q31, Q127, MAYO)
    sig = [sizes[name][1] for name in names]
    weight = [sum(sizes[name]) + overhead[name] for name in names]

    def dot(values, counts):
        return sum(x * y for x, y in zip(values, counts))

    # Enumerate all integer compositions independently of the symbolic proof.
    feasible = []
    for a in range(N + 1):
        for b in range(N - a + 1):
            counts = (a, b, N - a - b)
            if dot(sig, counts) <= SIG_LIMIT and dot(weight, counts) <= BLOCK_LIMIT:
                feasible.append(counts)
    require(feasible, 'empty composition frontier')
    lowest = min(row[0] for row in feasible)
    highest = max(row[1] for row in feasible)
    a, b, c = z3.Ints('q31_count q127_count mayo_count')
    counts = (a, b, c)
    constraints = [a >= 0, b >= 0, c >= 0, a + b + c == N,
                   dot(sig, counts) <= SIG_LIMIT, dot(weight, counts) <= BLOCK_LIMIT]
    check_solver('fewer q31 payments', constraints + [a < lowest], z3.unsat)
    check_solver('more q127 payments', constraints + [b > highest], z3.unsat)

    def witness(row):
        check_solver('boundary composition', constraints + [x == y for x, y in zip(counts, row)], z3.sat)
        return {'q31': row[0], 'q127': row[1], 'mayo2': row[2],
                'signature_B': dot(sig, row), 'payment_WU': dot(weight, row)}

    # Report each extremum with its own witness even if they coincide.
    low_row = min((r for r in feasible if r[0] == lowest), key=lambda r: dot(weight, r))
    high_row = min((r for r in feasible if r[1] == highest), key=lambda r: dot(weight, r))
    return {'min_q31': lowest, 'max_q127': highest, 'feasible_compositions': len(feasible),
            'min_q31_witness': witness(low_row), 'max_q127_witness': witness(high_row)}


def section(fixed, stripped):
    w = fixed['min_q31_witness']
    return '\n'.join((BEGIN,
        '= QRUOV parameter choices in independent first spends',
        '',
        'Turn 2299 tested 149 QRUOV payments and 107 MAYO-2 payments. With q31-AES, the payments occupied 3,971,555 WU. Bitcoin Core reconstructed the block. Under the 50,000-byte relay budget, any two missing transactions fit and the most favorable fourteen fit. With q127-AES, the payments alone occupied 4,069,597 WU. Turn 2301 measured 48,966 and 55,373 signature bytes for those respective mixes.',
        '',
        f'For 256 separate first spends drawn from q31-AES, q127-AES and MAYO-2, the fixed Turn 2299 transaction layouts require at least {fixed["min_q31"]} q31 payments to meet both accounting limits. At most {fixed["max_q127"]} q127 payments fit. One composition attaining the q31 minimum uses {w["q31"]} q31, {w["q127"]} q127 and {w["mayo2"]} MAYO-2 payments. Its signatures occupy {w["signature_B"]:,} bytes and its payments occupy {w["payment_WU"]:,} WU. Enumeration and Z3 independently checked the integer boundaries.',
        '',
        f'Each signature counts at its full encoded length. Each payment discloses its own public key. Even allowing just {MIN_BASE_WU} WU per transaction beyond those two fields gives a necessary minimum of {stripped["min_q31"]} q31 payments. The 50,000-byte test counts only signatures. A wire claim requires framing and cache accounting. Block admission also requires coinbase, block overhead and the applicable work charge.',
        '',
        'The SIT-BIP-0002 pricing receipt covers q127-AES. The q31-AES relay result supplies no CPU price for q31. RT-Q3D remains open in the Turn 2301 record after three E1 dense-block cap crossings for the OV-Ip family. The frozen ML-DSA-44 and SLH-DSA controls held in that test.',
        END))


def record(block):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in text else '\n'
    block = block.replace('\n', newline)
    require(text.count(BEGIN) == text.count(END) <= 1, 'ambiguous archive markers')
    if BEGIN in text:
        left = text.index(BEGIN)
        right = text.index(END, left) + len(END)
        updated = text[:left] + block + text[right:]
    else:
        updated = text + newline * 2 + block + newline
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        pdf = Path(tmp) / 'check.pdf'
        with tempfile.NamedTemporaryFile(suffix='.typ', dir=DRAFT.parent, delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(updated.encode('utf-8'))
            candidate.chmod(DRAFT.stat().st_mode & 0o777)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=150)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private draft compile failed')
            require(digest(PUBLIC) == PUBLIC_SHA, 'public release hash mismatch')
            require(DRAFT.read_bytes() == original, 'draft changed during compilation')
            if updated != text:
                os.replace(candidate, DRAFT)
                return 'updated'
            return 'already recorded'
        finally:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC) == PUBLIC_SHA, 'unexpected public v1.3 digest')
    sizes = profile_sizes()
    overhead = fixture_overheads(sizes)
    fixed = frontier(sizes, overhead)
    stripped = frontier(sizes, dict.fromkeys(overhead, MIN_BASE_WU))
    require(stripped['min_q31'] <= fixed['min_q31'], 'relaxed q31 bound exceeds fixture bound')
    require(stripped['max_q127'] >= fixed['max_q127'], 'relaxed q127 ceiling below fixture ceiling')
    draft = record(section(fixed, stripped)) if args.record else 'read-only replay'
    print(json.dumps({'status': 'PASS', 'draft': draft, 'z3': z3.get_version_string(),
                      'public_v1.3_sha256': PUBLIC_SHA, 'live_profile_sizes': sizes,
                      'fixed_layout_extra_WU': overhead, 'fixed_layout': fixed,
                      'minimum_stripped_layout_relaxation': stripped,
                      'receipt_inputs': ['T2299 Core payment sums', 'T2301 mixed field totals'],
                      'scope': 'Independent disclosures, one payment per transaction. Signature payload and serialized payment weight only. New compositions are arithmetic witnesses.'}, sort_keys=True))


if __name__ == '__main__':
    main()
