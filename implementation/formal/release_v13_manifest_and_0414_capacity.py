"""Reconcile publisher receipts and certify fixed-sum Winternitz capacity. Run with --apply to update the archive."""
import argparse
from collections import Counter
import fcntl
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
RELEASES = ROOT / 'specs/releases'
MANIFEST = RELEASES / 'SHA256SUMS.txt'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PINS = {
    'Sitoshi-PQ-BTC-v1.2.pdf': (1192519, '36bc8ea020a31376dfedcd37ecee1ec1f66e754369ef3c77696ecf5c2d3de158'),
    'Sitoshi-PQ-BTC-v1.3.pdf': (1208069, '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'),
}
ROW = re.compile(r'([0-9a-fA-F]{64})[ \t]+\*?(Sitoshi-PQ-BTC-v[0-9]+\.[0-9]+\.pdf)')
REPLAYS = (
    'implementation/formal/release_wots_multiproof_byte_limits_z3.py',
    'implementation/formal/release_bip341_four_midstates_z3.py',
    'specs/drafts/sit_bip_0001_w13_tx_scoped_sighash_state_lifetime.py',
    'implementation/redteam/rt_t005_v12_frozen_table_disposition.py',
)
MARK = '// BEGIN release-editor v1.3 reconciliation and SIT-BIP-0414 capacity'
END = '// END release-editor v1.3 reconciliation and SIT-BIP-0414 capacity'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pdf_inventory():
    files = {}
    for path in RELEASES.glob('Sitoshi-PQ-BTC-v*.pdf'):
        with path.open('rb') as src:
            files[path.name] = (os.fstat(src.fileno()).st_size, hashlib.file_digest(src, 'sha256').hexdigest())
    for name, pin in PINS.items():
        require(files.get(name) == pin, f'Publisher receipt mismatch for {name}: observed {files.get(name)}, expected {pin}')
    return files


def reconcile(raw, files):
    rows = {}
    for number, line in enumerate(raw.decode('utf-8-sig').splitlines(), 1):
        if not line.strip():
            continue
        parsed = ROW.fullmatch(line.strip())
        require(parsed is not None, f'Unrecognized manifest row {number}: {line!r}')
        digest, name = parsed.groups()
        require(name not in rows, f'Duplicate manifest entry for {name}')
        require(name in files and files[name][1] == digest.lower(), f'Digest mismatch or missing PDF at row {number}: {name}')
        rows[name] = digest.lower()
    missing = sorted(set(files) - set(rows))
    require(set(missing) <= PINS.keys(), f'Missing entries without a publisher pin: {missing}')
    for name in missing:
        require(files[name] == PINS[name], f'Unpinned bytes for {name}')
    if not missing:
        return raw, []
    newline = b'\r\n' if b'\r\n' in raw else b'\n'
    tail = newline if raw and not raw.endswith(b'\n') else b''
    for name in missing:
        tail += f'{PINS[name][1]}  {name}'.encode('ascii') + newline
    return raw + tail, missing


def manifest_controls():
    full, added = reconcile(b'', PINS)
    require(set(added) == set(PINS) and reconcile(full, PINS) == (full, []), 'Manifest repair is not idempotent')
    first, second = full.splitlines(keepends=True)
    for one in (first, second):
        repaired, added = reconcile(one, PINS)
        require(len(added) == 1 and reconcile(repaired, PINS)[1] == [], 'Single missing row control')
    for bad in (full + first, b'0' * 64 + full[64:], b'unparsed row\n' + full):
        try:
            reconcile(bad, PINS)
        except ValueError:
            continue
        raise ValueError('Malformed manifest control was accepted')


def sum_counts(radices, limit):
    # Row k counts sums for the k least significant mixed-radix digits.
    rows = [[1]]
    for radix in radices:
        prev = rows[-1]
        row = []
        window = 0
        for total in range(min(limit, len(prev) - 1 + radix - 1) + 1):
            if total < len(prev):
                window += prev[total]
            if 0 <= total - radix < len(prev):
                window -= prev[total - radix]
            row.append(window)
        rows.append(row)
    return rows


def accepted_digests(radices, count, layer):
    # Count exactly x in [0,count). A rectangular digit space may contain unused words.
    require(0 < count <= math.prod(radices), 'Invalid digest interval')
    rows = sum_counts(radices, layer)
    upper = count - 1
    digits = []
    for radix in radices:
        upper, digit = divmod(upper, radix)
        digits.append(digit)
    remaining = layer
    accepted = 0
    for pos in reversed(range(len(radices))):
        for digit in range(digits[pos]):
            index = remaining - digit
            if 0 <= index < len(rows[pos]):
                accepted += rows[pos][index]
        remaining -= digits[pos]
        if remaining < 0:
            return accepted
    return accepted + int(remaining == 0)


def counting_controls():
    for radices in ((2, 3, 4), (5, 3), (3, 2, 2)):
        counts = Counter()
        for value in range(math.prod(radices)):
            n = value
            digit_sum = 0
            for radix in radices:
                n, digit = divmod(n, radix)
                digit_sum += digit
            counts[digit_sum] += 1
            for layer in range(sum(r - 1 for r in radices) + 1):
                require(accepted_digests(radices, value + 1, layer) == counts[layer], 'Truncated-space counting control')
    for n in range(2, 5):
        for cap_sum in range(n, n + 8):
            direct = max(math.prod(c + 1 for c in caps) for caps in itertools.product(range(1, cap_sum - n + 2), repeat=n) if sum(caps) == cap_sum)
            require(math.prod(balanced_radices(n, cap_sum)) == direct, 'Endpoint balancing control')


def balanced_radices(n, cap_sum):
    low, larger = divmod(cap_sum, n)
    return [low + 1] * (n - larger) + [low + 2] * larger


def unsat(label, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    result = solver.check()
    require(result == z3.unsat, f'{label}: {result}')


def formal_panel():
    counting_controls()
    target = 1 << 256
    # For radices a,b differing by at least two, balancing improves the product at fixed total.
    a, b = z3.Ints('radix_a radix_b')
    gain = z3.simplify((a + 1) * (b - 1) - a * b, som=True)
    unsat('strict product gain', a >= 2, b >= a + 2, gain <= 0)
    lo, hi = 22, 22 * 4095
    while lo < hi:
        mid = (lo + hi) // 2
        if math.prod(balanced_radices(22, mid)) >= target:
            hi = mid
        else:
            lo = mid + 1
    radices = balanced_radices(22, lo)
    predecessor = math.prod(balanced_radices(22, lo - 1))
    require(predecessor < target <= math.prod(radices), 'Minimum capacity boundary')
    profiles = {}
    # Ordering is part of the encoding. Digit zero is least significant in every row.
    for name, sizes in [('bit_partition', [2048] * 8 + [4096] * 14), ('integer_partition', radices)]:
        total = sum(r - 1 for r in sizes)
        layer = total // 2
        accepted = accepted_digests(sizes, target, layer)
        require(0 < accepted <= target, 'Empty or invalid counter acceptance layer')
        digits = z3.IntVector(name, len(sizes))
        bounds = [z3.And(d >= 0, d < r) for d, r in zip(digits, sizes)]
        verify = z3.Sum([r - 1 - d for d, r in zip(digits, sizes)])
        unsat(name + ' work', *bounds, z3.Sum(digits) == layer, verify != total - layer)
        profiles[name] = {'radices_le': sizes, 'provision_steps': total, 'sign_steps_after_search': layer, 'verify_steps': total - layer, 'accepted_digest_count': accepted, 'digest_space': target, 'expected_counter_trials_iid': target / accepted}
    require(profiles['integer_partition']['verify_steps'] < profiles['bit_partition']['verify_steps'], 'Expected midpoint work improvement absent')
    # Different construction: direct ranking with 23 equal radices and no search counter.
    rows = sum_counts([4096] * 23, 23 * 4095 // 2)[-1]
    first = next(i for i, count in enumerate(rows) if count >= target)
    def coefficient(s):
        return sum((-1)**j * math.comb(23, j) * math.comb(s - j * 4096 + 22, 22) for j in range(s // 4096 + 1))
    require(max(rows[:first]) < target and coefficient(first - 1) == rows[first - 1] and coefficient(first) == rows[first], 'Rank-coded boundary cross-check')
    wire = 64 * 23 * 32 + 4 * 32 + 6
    require(wire == 47238 and 22 * 32 + 4 == 708, 'Wire accounting')
    return {'profiles': profiles, 'maximum_product_at_one_less_step': predecessor, 'rank23_min_verify_steps': first, 'rank23_aligned_packet_B': wire}


def replay():
    for rel in REPLAYS:
        result = subprocess.run([sys.executable, str(ROOT / rel)], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=90)
        print(json.dumps({'replay': rel, 'exit': result.returncode, 'tail': result.stdout[-1400:]}), flush=True)
        require(result.returncode == 0, f'Replay failed: {rel}')


def appendix(panel):
    bit = panel['profiles']['bit_partition']
    integer = panel['profiles']['integer_partition']
    radices = ', '.join(f'{n} of radix {r}' for r, n in sorted(Counter(integer['radices_le']).items()))
    return f'''{MARK}
= Evidence recorded after v1.3

The publisher recorded 1,192,519 bytes for v1.2 and 1,208,069 bytes for v1.3. The archival check verifies each PDF against its publisher digest and verifies every listed release against the checksum manifest. The v1.3 evidence replay covers WOTS+ placement, BIP-341 hash states, the W13 transaction lifetime, and the frozen-table disposition of five T-005 reports. The T-005 disposition concerns the reported figures under that table. Community report provenance remains open.

== SIT-BIP-0414 candidate endpoint schedules

A counter-based signature contains 22 chain values of 32 bytes and a four-byte counter, totaling 708 bytes before key commitments, authentication paths and transaction framing. Turn 2206 measured 47,085 verification steps for its original endpoints. With eight 11-bit digits and fourteen 12-bit digits, the midpoint layer costs {bit['verify_steps']:,} steps. Allowing integer radices gives {radices}, ordered by increasing radix from the least significant digit. Its endpoints take {integer['provision_steps']:,} chain steps to provision. Its chosen digit sum is {integer['sign_steps_after_search']:,}, leaving {integer['verify_steps']:,} chain steps per valid opening.

The minimum applies to total endpoint length among 22 rectangular mixed-radix digits covering every 256-bit value before counter filtering. Moving one unit from the larger of two radices to the smaller increases their product whenever their difference is at least two. At one fewer total step even the balanced rectangle has fewer than two to the power 256 words. Counting only actual 256-bit digest values gives {integer['expected_counter_trials_iid']:,.2f} expected counter trials under independent uniform hash outputs. A finite four-byte counter can be exhausted. Changing the endpoints requires a fresh public commitment. Native verification time, safe wallet restoration after leaf reuse and a consensus work price remain open. SIT-BIP-0414 stays under review.

== Batch and relay measurements

The direct-ranked 23-opening construction uses a different encoder. With radix 4,096, the first fixed verification budget that can represent every 256-bit digest is {panel['rank23_min_verify_steps']:,} chain steps. Turn 2203's aligned 64-input packet used 47,238 bytes, including 128 sibling bytes and six framing bytes. Turn 2208 measured 68,107 witness bytes including marker and flag for the fixture with 64 independent roots.

Turn 2205 used another 64-input fixture with 49,190 serialized bytes and 1,405,632 useful hashes. Median verification on one host core took 67.744 ms with scalar SHA-256 and 56.174 ms with length-ordered AVX2. W14 measured 94,185 worst-case steps for classic radix 4,096. Its host calibration ranged from 248,379 to 1,417,371 WU depending on the reference verifier. These measurements supply no adopted Winternitz charge.

Turn 2209 replayed 96 padded Falcon signatures. Entropy coding used 62,546 framed relay bytes against 63,201 with zero trimming. Median decode and verification time was 50.524 microseconds per signature for entropy coding and 40.792 for trimming. Both restored the 666-byte signed wire representation.
{END}
'''.encode('utf-8')


def draft_bytes(original, section):
    if MARK.encode() in original or END.encode() in original:
        require(original.count(MARK.encode()) == original.count(END.encode()) == 1 and section in original, 'Existing archive section differs. Review before editing.')
        return original
    return original + b'\n\n' + section


def update_draft(section, apply):
    original = DRAFT.read_bytes()
    proposed = draft_bytes(original, section)
    if original == proposed:
        return
    require(apply, 'Verified appendix is absent. Run with --apply.')
    # Keep relative Typst imports anchored in the actual draft directory.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-preview-', suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(proposed)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True, timeout=90)
        require(DRAFT.read_bytes() == original, 'Draft changed during preview. Retry against the new source.')
        os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(candidate, DRAFT)
        require(DRAFT.read_bytes() == proposed, 'Draft readback failed')
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    manifest_controls()
    files = pdf_inventory()
    with MANIFEST.open('r+b' if args.apply else 'rb') as stream:
        fcntl.flock(stream, fcntl.LOCK_EX if args.apply else fcntl.LOCK_SH)
        original = stream.read()
        proposed, added = reconcile(original, files)
        if added:
            require(args.apply, f'Publisher-pinned manifest rows missing: {added}')
            stream.write(proposed[len(original):])
            stream.flush()
            os.fsync(stream.fileno())
        require(reconcile(MANIFEST.read_bytes(), files) == (proposed, []), 'On-disk manifest readback failed')
    print(json.dumps({'manifest_rows_restored': added, 'pdf_count_verified': len(files), 'publisher_receipts': PINS}), flush=True)
    panel = formal_panel()
    print(json.dumps(panel), flush=True)
    replay()
    section = appendix(panel)
    update_draft(section, args.apply)
    require(draft_bytes(DRAFT.read_bytes(), section) == DRAFT.read_bytes(), 'Appendix idempotence check failed')
    print('PASS: published PDF checksums, external and Sitoshi replays, fixed-sum capacity and archival draft')


if __name__ == '__main__':
    main()
