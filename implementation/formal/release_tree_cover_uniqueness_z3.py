"""Verify the indexed tree-cover rule and optionally render the archival draft."""
import argparse
import hashlib
import json
import os
from functools import lru_cache
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MARK = '// release-editor: indexed-tree-cover-uniqueness-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def local_rules(parent_covered, take_left, take_right):
    # A covered parent already supplies both children. Two selected siblings merge.
    return z3.And(z3.Not(z3.And(parent_covered, take_left)),
                  z3.Not(z3.And(parent_covered, take_right)),
                  z3.Not(z3.And(take_left, take_right)))


def prove_step(name, assumptions, failure):
    solver = z3.Solver()
    solver.add(assumptions, failure)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')
    return str(result)


def prove_tree_induction():
    # Covered means supplied by a selected node at this position or above it.
    parent, take_l, take_r = z3.Bools('parent take_l take_r')
    left, right = z3.Or(parent, take_l), z3.Or(parent, take_r)
    inverse_fails = z3.Or(parent != z3.And(left, right),
                          take_l != z3.And(left, z3.Not(parent)),
                          take_r != z3.And(right, z3.Not(parent)))
    uniqueness = prove_step('inverse', local_rules(parent, take_l, take_r), inverse_fails)

    # Conversely, every pair of child coverage bits admits that assignment.
    left, right = z3.Bools('arbitrary_left arbitrary_right')
    parent = z3.And(left, right)
    take_l = z3.And(left, z3.Not(parent))
    take_r = z3.And(right, z3.Not(parent))
    forward_fails = z3.Or(z3.Not(local_rules(parent, take_l, take_r)),
                          z3.Or(parent, take_l) != left,
                          z3.Or(parent, take_r) != right)
    existence = prove_step('construction', z3.BoolVal(True), forward_fails)
    # Starting with prescribed leaf bits, the inverse fixes each successive level.
    # At the root, selection equals coverage because the root has no ancestor.
    return {'nonunique_local_inverse': uniqueness, 'failed_local_construction': existence}


@lru_cache(maxsize=None)
def best_partition(height, mask):
    """Return minimum payload bytes, number of minimizers, number of partitions."""
    if mask == 0:
        return 0, 1, 1
    if height == 0:
        return 33, 1, 1
    half_width = 1 << (height - 1)
    left = best_partition(height - 1, mask & ((1 << half_width) - 1))
    right = best_partition(height - 1, mask >> half_width)
    split_bytes = left[0] + right[0]
    split_ways = left[1] * right[1]
    total_ways = left[2] * right[2]
    if mask != (1 << (2 * half_width)) - 1:
        return split_bytes, split_ways, total_ways
    minimum = min(34, split_bytes)
    minimizers = int(34 == minimum) + (split_ways if split_bytes == minimum else 0)
    return minimum, minimizers, total_ways + 1


def maximal_cover_bytes(mask, width):
    # Independently scan aligned intervals from left to right. At each occupied
    # leaf, take the widest full interval starting there and skip over its leaves.
    index = 0
    cost = 0
    while index < width:
        if not (mask & (1 << index)):
            index += 1
            continue
        size = 1
        while index % (2 * size) == 0 and index + 2 * size <= width:
            candidate = ((1 << (2 * size)) - 1) << index
            if mask & candidate != candidate:
                break
            size *= 2
        cost += 33 if size == 1 else 34
        index += size
    return cost


def verify_payload_model():
    width = 16
    for mask in range(1 << width):
        minimum, count, _ = best_partition(4, mask)
        require(count == 1 and minimum == maximal_cover_bytes(mask, width),
                f'partition mismatch at leaf mask {mask:#06x}')
    size, count, partitions = best_partition(4, (1 << width) - 1)
    require((size, count, partitions) == (34, 1, 677), 'Turn 70 full-tree fixture')
    return {'subsets_checked': 1 << width, 'full_tree_partitions': partitions,
            'full_tree_minimum_opening_B': size, 'full_tree_minimizers': count}


def replay_external():
    path = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    env = os.environ.copy()
    env.pop('PYTHONOPTIMIZE', None)
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
    if result.returncode:
        raise RuntimeError((result.stdout + result.stderr).decode(errors='replace'))
    return {'script': path.name, 'exit_code': result.returncode,
            'stdout_sha256': digest(result.stdout)}


SECTION = '''
// release-editor: indexed-tree-cover-uniqueness-v1
== Tree openings for fragmented deposits

SIT-BIP-0102 can specify a unique layout for any set of occupied leaves in a fixed binary deposit tree. Each deposit must bind its tree and leaf position. Each selected node covers its entire interval, intervals are disjoint, and two selected siblings must merge. Emit nodes in increasing first-leaf order and assign one encoding to each node type.

The Z3 induction step recovers parent coverage from child coverage. Both children are covered exactly when their parent is covered. A child is selected exactly when it is covered and its parent is uncovered. Starting with the prescribed leaf set determines every selected node up to the root. Conversely, this construction works for every leaf set, including deposits separated by gaps.

In the Turn 70 opening-payload model, a singleton occupies 33 bytes and an internal opening occupies 34 bytes. An independent minimum-cost calculation agreed with the maximal-interval layout for all 65,536 subsets of 16 leaves. Every subset had one cheapest partition. The fully occupied tree had 677 legal partitions before sibling merging. These byte counts cover the opening payload alone.

For complete 256-deposit transactions, Turn 71 verified savings of 7,897 to 8,159 WU across all 256 starting offsets under the Turn 56 framing. Turn 70 separately verified that signing the ordered layout protected its ML-DSA fixture. Applying either protection to the Turn 56 encoder still requires a receipt for the actual encoder, its deposit bindings and its signed bytes. The Red-Team veto remains open.

== Signer transport and recovery receipts

Turn 69 confirmed a four-input SIT-BIP-0103 sweep at 1,134 WU with a 1,000-sat fee. In the four-distinct-parent fixture, the standard PSBT and the compact signer package each occupied 1,709 bytes. The 2,420-byte ML-DSA approval was detached. This receipt covers signer transport and regtest confirmation. Consensus enforcement of the shared approval remains open.

Turn 72 independently reconstructed the enrolled SLH-DSA-SHA2-128s public key and the 64-byte signing key from 48 ordered backup bytes. A fresh 7,856-byte signature verified. Changing only the secret PRF field preserved the enrolled public key and produced another verifying signature. Recovery checks that promise byte-exact restoration therefore need to authenticate that field as well. Target-device signing latency remains open.
'''


def render_and_update():
    original = DRAFT.read_bytes()
    require(original.count(MARK.encode()) <= 1, 'duplicate archive marker')
    newline = '\r\n' if b'\r\n' in original else '\n'
    section = SECTION.replace('\n', newline).encode('utf-8')
    if MARK.encode() in original:
        require(section.strip() in original, 'archive section changed; review before editing')
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n') + newline.encode() + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'draft.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                               check=True, timeout=90)
                rendered = pdf.read_bytes()
            else:
                import typst
                rendered = typst.compile(str(staged), root=str(ROOT))
            require(rendered.startswith(b'%PDF-'), 'archive render failed')
        require(DRAFT.read_bytes() == original, 'draft changed during verification')
        if candidate != original:
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
        return digest(candidate)
    finally:
        if staged.exists():
            staged.unlink()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    receipt = {'z3_version': z3.get_version_string(), 'induction': prove_tree_induction(),
               'payload_model': verify_payload_model(), 'external_replay': replay_external(),
               'public_v01_sha256': digest(PUBLIC.read_bytes())}
    require(receipt['public_v01_sha256'] == PUBLIC_SHA, 'public v0.1 checksum mismatch')
    if args.update_draft:
        receipt['archival_typst_sha256'] = render_and_update()
    print(json.dumps(receipt, indent=2))
    print('PASS indexed-cover induction, minimum payload comparison and migration proof replay')


if __name__ == '__main__':
    main()
