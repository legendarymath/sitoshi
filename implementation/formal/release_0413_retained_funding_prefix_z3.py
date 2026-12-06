"""Check seed-scan reachability on a retained chain prefix. Run with --record to archive."""
import argparse
from collections import deque
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import inf
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MARKER = '// release-0413-retained-funding-prefix-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def prove(label, counterexample):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(counterexample)
    result = solver.check()
    require(result == z3.unsat, f'{label}: {result}, expected unsat')
    return str(result)


def retained_prefixes(first_heights, gap):
    """Entry e is the least prefix height sufficient to probe epoch e, starting at 0.

    None means no historical funding. The result is infinity for an empty funding
    window. Each epoch enters and leaves the deque at most once. Heights need not
    increase in epoch order. The empty requirement at the start has height zero.
    """
    require(gap > 0, 'scan gap must be positive')
    minima = deque()
    required = 0
    result = [required]
    for epoch, first in enumerate(first_heights):
        height = inf if first is None else first
        require(height >= 0, 'negative funding height')
        while minima and minima[0][0] <= epoch - gap:
            minima.popleft()
        while minima and minima[-1][1] >= height:
            minima.pop()
        minima.append((epoch, height))
        if epoch + 1 >= gap:
            required = max(required, minima[0][1])
        result.append(required)
    return result


def direct_scan(first_heights, gap, tip):
    visited = [0]
    misses = 0
    for epoch, first in enumerate(first_heights):
        misses = 0 if first is not None and first <= tip else misses + 1
        if misses == gap:
            break
        visited.append(epoch + 1)
    return visited


def check_concrete_scans():
    comparisons = 0
    for heights in product((None, 0, 2, 4), repeat=6):
        for gap in (1, 2, 3, 5):
            required = retained_prefixes(heights, gap)
            for tip in range(5):
                predicted = [e for e, height in enumerate(required) if height <= tip]
                require(predicted == direct_scan(heights, gap, tip), 'prefix/scan mismatch')
                comparisons += 1
    return comparisons


def check_symbolic_scans():
    n = 12
    tip = z3.Int('retained_height')
    heights = z3.IntVector('first_funding_height', n)
    present = [z3.Bool(f'funding_exists_{i}') for i in range(n)]
    hits = [z3.And(present[i], heights[i] <= tip) for i in range(n)]
    domain = z3.And(tip >= 0, *[height >= 0 for height in heights])
    checks = {}
    for gap in (1, 3, 5):
        # Sequential wallet stops permanently when the last permitted miss occurs.
        running = z3.BoolVal(True)
        misses = z3.IntVal(0)
        mismatches = []
        windows = []
        for e in range(1, n + 1):
            misses = z3.If(hits[e - 1], 0, misses + 1)
            running = z3.And(running, misses < gap)
            if e >= gap:
                windows.append(z3.Or(*hits[e - gap:e]))
            reaches = z3.And(*windows) if windows else z3.BoolVal(True)
            mismatches.append(running != reaches)
        checks[f'scan_windows_gap_{gap}'] = prove('scan versus windows', z3.And(domain, z3.Or(*mismatches)))
    # Thresholding minimum and maximum commutes with the window OR and prefix AND.
    # A missing height may be represented by any value above the retained tip.
    a, b = z3.Ints('height_a height_b')
    checks['minimum_threshold'] = prove('minimum', (z3.If(a <= b, a, b) <= tip) != z3.Or(a <= tip, b <= tip))
    checks['maximum_threshold'] = prove('maximum', (z3.If(a >= b, a, b) <= tip) != z3.And(a <= tip, b <= tip))
    return checks


def check_fallbacks():
    # FIPS 205 SHA2-128s uses n=16, FORS (k=14,a=12), h=63, d=7 and WOTS len=35.
    n, layers = 16, 7
    prefix = n * (1 + 14 * (12 + 1))
    layer_bytes = n * (35 + 9)
    slh_bytes = prefix + layers * layer_bytes
    layer = z3.Int('hypertree_layer')
    start = prefix + layer * layer_bytes
    end = start + layer_bytes
    layout = prove('SLH hypertree offsets', z3.And(layer >= 0, layer < layers, z3.Or(start < prefix, end > slh_bytes, z3.And(layer == layers - 1, end != slh_bytes))))
    # FIPS 204 ML-DSA-44 has a 32-byte challenge, four 576-byte z polynomials,
    # 80 hint-position bytes and four cumulative hint counts.
    profiles = [
        (('ML-DSA-44',), 32 + 4 * 320, 32 + 4 * 576 + 80 + 4),
        (('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'), 2 * n, slh_bytes),
    ]
    enabled = set(oqs.get_enabled_sig_mechanisms())
    rows = []
    message = b'Sitoshi release evidence / stateless fallback framing / v1'
    for aliases, pk_size, sig_size in profiles:
        name = next((alias for alias in aliases if alias in enabled), None)
        require(name is not None, f'missing standard algorithm: {aliases}')
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            signature = signer.sign(message)
        with oqs.Signature(name) as verifier:
            require(verifier.verify(message, signature, pk), f'{name} verification failed')
            require(not verifier.verify(message + b'.', signature, pk), f'{name} message binding control failed')
        require((len(pk), len(signature)) == (pk_size, sig_size), f'{name} wire length differs')
        rows.append({'scheme': name, 'pk_bytes': len(pk), 'sig_bytes': len(signature)})
    return rows, layout


def replay_floor_arithmetic():
    # Replay Turn 1411's normalized floor model. Actual Bitcoin header work is integer-valued.
    rows = []
    for growth, expected in ((1, 28), (5, 140), (10, 280)):
        count = z3.Int(f'floor_headers_g{growth}')
        proof = prove('seven-current-block cutoff', z3.And(count >= 0, (count >= expected) != (count >= 7 * 4 * growth)))
        rows.append({'growth': growth, 'minimum_headers_for_seven_current_blocks': expected, 'seven_header_work': str(Fraction(7, 4 * growth)), '144_header_work': str(Fraction(144, 4 * growth)), 'cutoff_proof': proof})
    return rows


def archive(report):
    original = DRAFT.read_bytes()
    mldsa, slh = report['fallbacks']
    section = f'''\n{MARKER}
== Seed recovery after funding leaves the chain

Turn 1414 tested an R8.7 funding transaction identified by txid with 144 headers. Turn 1417 audited the earlier seven-header description. At fivefold difficulty growth, Turn 1411's normalized floor gives 0.35 current blocks of work for seven floor headers and 7.2 for 144. At tenfold growth the same 144 headers give 3.6. These quantities measure header work. Whether funding survives on the chain used for recovery is a separate condition.

For one known lineage, start discovery at epoch zero and stop after three consecutive epochs with no funding history. To probe epoch $e$, every complete window of three earlier epochs must contain at least one funded epoch. Record the earliest funding block height for each epoch on the branch being examined. In each three-epoch window take the smallest such height, then take the largest of those minima across the windows preceding $e$. That height is the earliest retained chain prefix sufficient to probe $e$. An unfunded window gives no finite prefix on that branch. The first three epochs require no prior funding. Probing an epoch and finding a payment there are separate events.

Z3 checked all target positions through epoch 12 with scan gaps of 1, 3 and 5. An independent sequential scanner matched the height calculation in {report['concrete_scan_comparisons']} comparisons. The calculation includes historical funding that has since been spent. It assumes the correct lineage and complete funding history on the examined prefix. New funding on a replacement suffix can make additional epochs discoverable. Receipt authentication, seed-only discovery of the lineage itself, and the Red-Team sign-off remain open.

A fresh liboqs key signed the same fixture message under each stateless fallback. Independent verifier contexts accepted both signatures. ML-DSA-44 used a {mldsa['pk_bytes']}-byte key and a {mldsa['sig_bytes']}-byte signature. SLH-DSA-SHA2-128s used a {slh['pk_bytes']}-byte key and a {slh['sig_bytes']}-byte signature. These figures cover the raw fields.
'''.encode()
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and section in original, 'archived evidence differs')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(original + section)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True, timeout=120)
            with pdf.open('rb') as handle:
                require(handle.read(5) == b'%PDF-', 'private build missing PDF header')
        require(DRAFT.read_bytes() == original, 'archival draft changed during verification')
        shutil.copymode(DRAFT, candidate)
        candidate.replace(DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'recorded after private build'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_SHA, 'public v0.7 digest differs')
    checks = check_symbolic_scans()
    comparisons = check_concrete_scans()
    fallbacks, checks['slh_hypertree_offsets'] = check_fallbacks()
    report = {'z3_version': z3.get_version_string(), 'z3': checks, 'concrete_scan_comparisons': comparisons, 'floor_replay': replay_floor_arithmetic(), 'fallbacks': fallbacks, 'v07_sha256': digest}
    if args.record:
        report['archive'] = archive(report)
    report['status'] = 'PASS'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
