"""Verify the integer fee boundary and privately compile the release evidence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
REPLAY = ROOT / 'implementation/formal/release_block_weight_archive_replay.py'
MARKER = '// release-editor: core28-r57-and-pq-verification-receipts'
NOTE = MARKER + '''
== Sweep replacement fees on Bitcoin Core 28

Public v0.4 adopts SIT-BIP-0102 R5.4. The R5.7-g3 wallet display is frozen for independent Red-Team replay as a v0.5 candidate. It quotes a fee for the peer policy and conflict history under review. A recipient can spend its output independently, so a wallet that cannot observe those descendants must label its bump count as conditional.

Turn 592 submitted 12 replacements across four standard Taproot key-path histories on Core 28, with minimum and incremental relay rates both set to 1,000 sat/kvB. The same-size control required 1,378 sat. With two disjoint earlier copies, Core refused 890 sat and the quote was 1,060 sat. With a 3,330-sat child on the held copy, the quote rose to 4,282 sat. In the direct-conflict fee-rate case, Core refused 1,117 sat and admitted 1,118 sat. The integer-rate model matched all 12 submissions. These transactions used DEFAULT signatures.

For a direct conflict paying `p` sat at `u` vB, Core compares the integer rate `floor(1000*p/u)` in sat/kvB. At a replacement size of `V` vB, the first fee above that rate is `ceil((floor(1000*p/u) + 1)*V/1000)` sat. Apply the strongest direct-conflict rate requirement together with the relay floor and the total fees of the evicted transactions plus the incremental relay fee. Each evicted transaction contributes its fee once. This calculation covers the fee comparisons. Other admission rules still apply.

== CPU cost of verifying PQ signatures

Turn 587 gave four workers the same 96 signature checks. With transactions containing 69, 9, 9 and 9 checks, the median verification stage took 11.100 ms with one task per transaction and 4.362 ms with at most six checks per task. For four transactions of 24 checks each, the corresponding medians were 3.963 and 3.939 ms.

Turn 594 separately timed signature reuse on one pinned CPU. Each block trial had 48 inputs across ML-DSA-44, padded Falcon-512 and SLH-DSA. Cache lookups included hashing the key, signature and signing digest. The table gives medians in milliseconds over eight paired trials per coverage level. The combined columns include mempool admission and block verification in the same trial.

#table(columns: (auto, auto, auto, auto, auto),
  [Prior inputs], [Block, direct], [Block, cache], [Combined, direct], [Combined, cache],
  [0], [7.734], [7.865], [7.734], [7.865],
  [24], [7.732], [4.017], [11.588], [7.926],
  [48], [7.731], [0.125], [15.466], [7.996],
)

With all 48 inputs already verified, the cached block stage took 0.125 ms and the combined median was 7.996 ms. With an empty cache, the direct block stage was faster. These host timings cover signature verification after keys and digests are available.
'''


def prove(name, assumptions, violation, results):
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(*assumptions, violation)
    result = solver.check()
    if result != z3.unsat:
        detail = solver.model() if result == z3.sat else solver.reason_unknown()
        raise RuntimeError(f'{name}: {result} {detail}')
    results[name] = str(result)


def fee_proofs():
    results = {}
    size, remainder, gap = z3.Ints('size remainder gap')
    domain = [size > 0, remainder >= 0, remainder < size, gap >= 0]
    # Let q be the replacement's whole sat/kvB rate and k the prior rate + 1.
    # Dividing 1000*fee by size leaves this remainder. Split q-k into its
    # nonnegative case (gap) and its negative case (-1-gap).
    prove('q >= k implies 1000*fee >= k*size', domain,
          gap * size + remainder < 0, results)
    prove('q < k implies 1000*fee < k*size', domain,
          -(gap * size) - (size - remainder) >= 0, results)

    # target stands for k*size. Proving the rounding step for every positive
    # integer target covers every possible prior rate and replacement size.
    target, fee, floor_fee, evicted, increment = z3.Ints(
        'target fee floor_fee evicted increment')
    rate_fee = (target + 999) / 1000
    prove('integer quote is equivalent to clearing the rate comparison',
          [target > 0, fee >= 0],
          z3.Xor(fee >= rate_fee, 1000 * fee >= target), results)
    prove('one satoshi below the quoted rate fee always fails', [target > 0],
          1000 * (rate_fee - 1) >= target, results)
    package_fee = evicted + increment
    other_floor = z3.If(floor_fee >= package_fee, floor_fee, package_fee)
    quote = z3.If(other_floor >= rate_fee, other_floor, rate_fee)
    limits = [target > 0, floor_fee >= 0, evicted >= 0, increment >= 0]
    passes = z3.And(fee >= floor_fee, fee >= package_fee, 1000 * fee >= target)
    prove('joint quote is exactly the first fee passing all three comparisons',
          limits + [fee >= 0], z3.Xor(fee >= quote, passes), results)
    return results


def private_build(archive):
    prior = DRAFT.read_bytes()
    note = NOTE.encode('utf-8')
    marker_count = prior.count(MARKER.encode('ascii'))
    if marker_count and (marker_count != 1 or note not in prior):
        raise RuntimeError('An existing archival section needs reconciliation')
    candidate = prior if marker_count else prior + b'\n\n' + note
    # Keep the candidate beside the draft so relative Typst imports resolve.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        path = Path(tmp.name)
    try:
        path.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as staging:
            pdf = Path(staging) / 'review.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)],
                           check=True, cwd=ROOT)
            data = pdf.read_bytes()
            if not data.startswith(b'%PDF-') or b'%%EOF' not in data[-1024:]:
                raise RuntimeError('Private build did not produce a complete PDF')
        if DRAFT.read_bytes() != prior:
            raise RuntimeError('Archival source changed during the private build')
        if archive and prior != candidate:
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
        return {'source_sha256': hashlib.sha256(candidate).hexdigest(),
                'private_pdf_sha256': hashlib.sha256(data).hexdigest(),
                'archive_contains_verified_source': DRAFT.read_bytes() == candidate}
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = fee_proofs()
    # The existing receipt regenerates block weights and replays formal checks
    # for an external proposal and an original Sitoshi design in isolation.
    subprocess.run([sys.executable, str(REPLAY)], cwd=ROOT, check=True)
    build = private_build(args.archive)
    if args.archive and not build['archive_contains_verified_source']:
        raise RuntimeError('Archived source differs from the privately compiled source')
    print(json.dumps({'result': 'PASS', 'z3': proofs, 'build': build,
                      'benchmark_replay': REPLAY.name,
                      'historical_core_source': 'Turn 592',
                      'historical_timing_sources': [587, 594],
                      'new_core_sessions': 0, 'new_timing_samples': 0}, sort_keys=True))


if __name__ == '__main__':
    main()
