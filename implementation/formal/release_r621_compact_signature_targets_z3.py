"""Certify signature and CPU targets for the Turn 58 framing and Turn 1330 host model."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
BLOCK_WU = 4_000_000
ANCHOR_CHECKS = 1024
ANCHOR_NS = 17_902
HONEST_NS = ANCHOR_CHECKS * ANCHOR_NS
V07_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
# These are the reported R6.21 host floors. R6.20 consensus constants are separate.
HOST_FLOORS = {
    'ML-DSA-44': 3256, 'MAYO-2': 3886, 'Falcon-padded-512': 6585,
    'Falcon-512': 6604, 'MAYO-1': 7713, 'SLH-DSA-SHA2-128s': 76680,
    'CROSS-rsdpg-128-small': 83381, 'CROSS-rsdp-128-small': 130887,
    'SQIsign-smallest': 705291, 'FAEST-128s': 3881983,
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def check(expected, label, *conditions):
    solver = z3.Solver()
    solver.set(timeout=20000)
    solver.add(*conditions)
    result = solver.check()
    require(result == expected, f'{label}: expected {expected}, got {result}')


def compact_size(n):
    if not 0 <= n <= 0xffffffffffffffff:
        raise ValueError(n)
    if n < 253:
        return 1
    if n <= 65535:
        return 3
    if n <= 0xffffffff:
        return 5
    return 9


def item_bytes(n):
    return n + compact_size(n)


def host_charge(ns):
    denominator = 6 * HONEST_NS
    return (5 * BLOCK_WU * ns + denominator - 1) // denominator


def verify_baselines():
    # Derive the fixed WU independently from the two reported input layouts.
    ref_fixed = 2658 - item_bytes(2420)
    first_fixed = 3973 - item_bytes(2420) - item_bytes(1312)
    require(ref_fixed == first_fixed == 235, 'Turn 58 framing mismatch')
    require(host_charge(ANCHOR_NS) == HOST_FLOORS['ML-DSA-44'], 'anchor floor')
    for checks, expected in [(1024, 3256), (2306, 1446), (496, 6721)]:
        require((5 * BLOCK_WU + 6 * checks - 1) // (6 * checks) == expected,
                'frozen floor replay')
    return ref_fixed


def certify_target(fixed, key_bytes, gain):
    # A reference and a disclosure each compete with ML-DSA in the SAME layout.
    baseline = max(2658 if key_bytes is None else 3973, host_charge(ANCHOR_NS))
    cap = baseline // gain
    overhead = fixed + (0 if key_bytes is None else item_bytes(key_bytes))
    time_limit = (6 * HONEST_NS * cap) // (5 * BLOCK_WU)
    ns = z3.Int('verify_ns')
    sig = z3.Int('signature_item_payload_bytes')
    # cap is below 65536 for every row, so a fitting item only needs widths 1 or 3.
    require(cap < 65536, 'CompactSize domain')
    prefix = z3.If(sig < 253, 1, 3)
    fits = [sig >= 1, sig <= cap, ns >= 1,
            gain * (overhead + sig + prefix) <= baseline,
            5 * BLOCK_WU * ns <= 6 * HONEST_NS * cap]
    feasible = [n for n in range(1, cap + 1) if overhead + item_bytes(n) <= cap]
    row = dict(layout='reference' if key_bytes is None else 'first-use',
               key_bytes=key_bytes, gain=gain, ml_dsa_charged_wu=baseline,
               cap_wu=cap, max_signature_bytes=None, max_verify_ns=None)
    if not feasible:
        check(z3.unsat, 'even a one-byte payload does not fit', *fits)
        return row
    limit = feasible[-1]
    check(z3.sat, 'both maxima fit together', *fits, sig == limit, ns == time_limit)
    check(z3.unsat, 'larger signature', *fits, sig > limit)
    check(z3.unsat, 'slower check', *fits, ns > time_limit)
    require(host_charge(time_limit) <= cap < host_charge(time_limit + 1), 'CPU boundary')
    require(overhead + item_bytes(limit) <= cap < overhead + item_bytes(limit + 1),
            'framing boundary')
    row.update(max_signature_bytes=limit, max_verify_ns=time_limit)
    return row


def certify_mixed_budget():
    # A latency assigned to floor C obeys 5 W t <= 6 H t_anchor C. Use the largest
    # integer t consistent with each C. This accounts for rounding in the safe direction.
    # Nonnegative real counts relax integral block counts, strengthening the certificate.
    counts = [z3.Real(f'count_{i}') for i in range(len(HOST_FLOORS))]
    floors = list(HOST_FLOORS.values())
    upper_ns = [(6 * HONEST_NS * floor) // (5 * BLOCK_WU) for floor in floors]
    weight = z3.Sum([n * floor for n, floor in zip(counts, floors)])
    cpu = z3.Sum([n * t for n, t in zip(counts, upper_ns)])
    check(z3.unsat, 'mixed checks exceed modeled 1.2x budget',
          *(n >= 0 for n in counts), weight <= BLOCK_WU, 5 * cpu > 6 * HONEST_NS)
    # Positive control checks that a broken debit can actually trigger the test.
    n = z3.Int('unpriced_anchor_checks')
    check(z3.sat, 'underpriced anchor control', n >= 0, n * 2658 <= BLOCK_WU,
          5 * n * ANCHOR_NS > 6 * HONEST_NS)


def verify_public_files():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    hashes = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        digest = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
        lines = [line for line in manifest if name in line]
        require(len(lines) == 1 and digest in re.findall(r'(?i)\b[0-9a-f]{64}\b', lines[0].lower()),
                f'manifest mismatch for {name}')
        hashes[name] = digest
    require(hashes['Sitoshi-PQ-BTC-v0.7.pdf'] == V07_SHA, 'unexpected v0.7 PDF')
    return hashes


def archive_section(rows):
    lines = [
        '// BEGIN release-r621-compact-signature-targets',
        '== What a smaller signature must save',
        'Turn 58 measured 2,658 WU for an ML-DSA-44 reference input and 3,973 WU for first use. Removing the CompactSize-prefixed signature from the reference input leaves 235 WU. Removing both the signature and public-key items from the first-use input gives the same 235 WU. The comparison below holds those remaining bytes fixed. Signature lengths include every byte inside the signature item.',
        'Turn 1330 measured the ML-DSA-44 median at 17,902 ns. With 1,024 anchor checks per honest block, the reference input pays 3,256 WU and the first-use input pays 3,973 WU. Each row compares the candidate with ML-DSA-44 in the same layout. Both the byte limit and the single-check CPU limit must hold.',
        '#table(columns: (auto, auto, auto, auto, auto), table.header([Input], [Gain], [WU cap], [Max. sig. bytes], [Max. verify ns]),',
    ]
    for row in rows:
        label = 'Reference' if row['key_bytes'] is None else f"First use, {row['key_bytes']} B key"
        size = row['max_signature_bytes']
        cost = row['max_verify_ns']
        size_text = 'No fit' if size is None else str(size)
        cost_text = '—' if cost is None else str(cost)
        lines.append(f"[{label}], [{row['gain']}×], [{row['cap_wu']}], [{size_text}], [{cost_text}],")
    lines.extend([
        ')',
        'The first-use key lengths are sizing examples. A no-fit row exhausts its byte budget even with a one-byte signature. Z3 checked that every reported pair of maxima fits together and that adding one byte or one nanosecond exceeds the corresponding limit.',
        'For all ten Turn 1330 floors, Z3 also checked mixed blocks against the 1.2× modeled signature-work budget. The calculation assumes additive work and an upper bound on each check consistent with its assigned floor. The host measurements used medians. A deployment decision still needs worst-case timings across implementations and processors. Frozen R6.20 remains the adopted rule.',
        '// END release-r621-compact-signature-targets',
    ])
    return '\n'.join(lines) + '\n'


def update_draft(section):
    original = DRAFT.read_bytes()
    encoded = section.encode('utf-8')
    marker = b'// BEGIN release-r621-compact-signature-targets'
    if marker in original:
        require(original.count(marker) == 1 and encoded in original, 'existing section differs')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        # Keep the candidate beside the real draft so Typst resolves relative imports identically.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
        try:
            candidate.write_bytes(original + b'\n\n' + encoded)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(directory) / 'draft-check.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'draft changed while compiling')
            os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    fixed = verify_baselines()
    rows = [certify_target(fixed, key, gain) for key in (None, 32, 83, 897, 1312)
            for gain in (3, 10)]
    certify_mixed_budget()
    hashes = verify_public_files()
    archive = update_draft(archive_section(rows)) if args.archive else 'check only'
    print(json.dumps(dict(status='PASS', z3=z3.get_version_string(), targets=rows,
                          mixed_host_floor_count=len(HOST_FLOORS), mixed_overrun='unsat',
                          underpriced_control='sat', public_hashes=hashes, archive=archive,
                          scope='Turn 58 fixed framing and Turn 1330 median-anchored CPU model'),
                     sort_keys=True))


if __name__ == '__main__':
    main()
