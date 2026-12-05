"""Verify RB-3 height-bucket undo against full active-chain history."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from z3 import And, Bool, If, Ints, Not, Or, Solver, unsat

ROOT = Path(__file__).resolve().parents[2]
MIN_AGE, MAX_AGE = 144, 2016


def prove_transition():
    # Prove membership for an arbitrary (digest, inclusion height) pair.
    # b is the height of the block being connected. Before connection the
    # index serves candidate b. After connection it serves candidate b+1.
    b, h, exposure = Ints('block height first_on_chain_exposure')
    old_hit = Bool('digest_in_old_chain_block_at_h')
    new_hit = Bool('digest_in_connecting_block')
    exposed = Bool('on_chain_exposure_exists')
    before = And(0 <= h, h < b, b - h <= MAX_AGE, old_hit)
    expired = And(before, h == b - MAX_AGE)
    after = Or(And(before, h != b - MAX_AGE), And(h == b, new_hit))
    full_after = And(0 <= h, h <= b, b + 1 - h <= MAX_AGE,
                     If(h == b, new_hit, old_hit))
    restored = Or(And(after, h != b), expired)
    opening_filter = And(b - h >= MIN_AGE, Or(Not(exposed), h < exposure))
    full_opening = And(0 <= h, h < b, old_hit, b - h <= MAX_AGE, opening_filter)
    properties = {
        'connect_equals_full_history': after == full_after,
        'disconnect_restores_exact_membership': restored == before,
        'restored_opening_equals_full_history': And(restored, opening_filter) == full_opening,
    }
    for name, condition in properties.items():
        solver = Solver()
        solver.add(b >= 0, Not(condition))
        result = solver.check()
        if result != unsat:
            raise RuntimeError(f'{name}: {result}')
    return {name: 'unsat' for name in properties}


def replay_branches():
    # The oracle retains every connected block. The candidate index stores
    # nonempty live buckets and one expiry receipt per connected block.
    chain, undo, live = [], [], {}
    counts = {'connects': 0, 'disconnects': 0, 'nonempty_buckets_restored': 0}

    def compare():
        candidate = len(chain)
        full = {h: entries for h, (_, entries) in enumerate(chain)
                if entries and candidate - h <= MAX_AGE}
        if live != full:
            raise AssertionError(f'live index differs at candidate {candidate}')

    def connect(branch):
        b = len(chain)
        block_id = (branch, b)
        entries = set()
        if b % 71 == 0:
            entries.add('recurring digest')
        if b % 53 == 0:
            entries.add(f'{branch}/{b}')
        frozen = frozenset(entries)
        undo.append((block_id, live.pop(b - MAX_AGE, frozenset())))
        if frozen:
            live[b] = frozen
        chain.append((block_id, frozen))
        counts['connects'] += 1
        compare()

    def disconnect():
        old_id, _ = chain.pop()
        receipt_id, expired = undo.pop()
        if old_id != receipt_id:
            raise AssertionError('undo belongs to another block')
        b = len(chain)
        live.pop(b, None)
        if expired:
            live[b - MAX_AGE] = expired
            counts['nonempty_buckets_restored'] += 1
        counts['disconnects'] += 1
        compare()

    for _ in range(MAX_AGE + 215):
        connect('original')
    for _ in range(210):
        disconnect()
    for _ in range(290):
        connect('replacement')
    while chain:
        disconnect()
    if undo or live or counts['nonempty_buckets_restored'] == 0:
        raise AssertionError('incomplete rollback coverage')
    return counts


def replay_frame_benchmark():
    path = ROOT / 'implementation/formal/release_pq_frame_overhead_z3.py'
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, check=True, timeout=180)
    receipt = json.loads(next(line for line in reversed(run.stdout.splitlines())
                              if line.lstrip().startswith('{')))
    fields = ('verified_frame_bytes', 'turn_938_count',
              'largest_uniform_extra_bytes_preserving_count', 'count_at_one_more_byte_per_input')
    expected = {'ML-DSA-44': [3739, 2, 357, 1], 'Falcon-padded-512': [1570, 5, 68, 4],
                'SQIsign-p324-3': [286, 28, 6, 27]}
    observed = {name: [receipt['schemes'][name][key] for key in fields] for name in expected}
    if receipt['budget_bytes'] != 8192 or observed != expected:
        raise AssertionError(f'Turn 944 frame replay differs: {observed}')
    return observed


SECTION = '''
== Reserve-opening index after a chain reorganization

SIT-BIP-0412 R2 remains under review. In Turn 947 the pruned and full-history fixtures agreed at disconnect depth 1 and disagreed at depths 2 through 6. The recovery rule below uses undo data for each disconnected block.

At candidate height `b`, consult entries aged 144 through 2,016 blocks inclusive. If an on-chain exposure exists, require the entry height to precede it strictly. After validating block `b`, save its expiring bucket at height `b - 2016` in that block's undo record, remove the bucket from the live index, and insert the new block's entries. On disconnect, remove height `b` and restore the saved bucket. Equal digests at distinct heights keep separate memberships. The exposure index must also follow the active branch.

The Z3 proof compares membership for an arbitrary digest and height after a connect and after its inverse. The executable replay compares every intermediate index with retained active-chain history, including on a replacement branch. Repeated disconnects rely on complete, correctly associated undo records. A node missing required undo must recover the index from validated history before using it for an opening decision. Durable storage and recovery in Bitcoin Core remain to be tested.

Off-chain disclosure remains a separate limit on wallet eligibility. Turn 947 recorded 4,000 accepted commitments in its off-chain-exposure fixture. A wallet that has publicly announced a funding key cannot infer that the key stayed private from an empty on-chain exposure index.

== Compact signature evidence through Turn 945

For a signed 16-input fixture, Turn 943 compared reusable keys at every distinct-key count from 1 through 16. Padded Falcon-512, MAYO-2 and SQIsign-p324-3 each weighed less than ML-DSA-44 at every count under both tested encodings. Each comparison used the same encoding on both sides. Turn 939 required 16 one-time keys for the fixture's 16 distinct digests.

Turn 945 recovered all 32 original ML-DSA-44 signatures after ranking their hint positions. The standard witness item occupied 2,423 bytes. Ranked items occupied 2,372 to 2,389 bytes, with a median saving of 41 bytes. Ranked decoding plus verification added a paired median of 357,706.5 ns on the measured Python/liboqs host. The adopted R6.20 encoding remains the baseline.
'''


def update_archive():
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    addition = SECTION.encode('utf-8')
    if addition in original:
        return {'changed': False, 'sha256': hashlib.sha256(original).hexdigest()}
    if SECTION.splitlines()[1].encode('utf-8') in original:
        raise RuntimeError('archive heading already exists with different text')
    candidate = original.rstrip(b'\r\n') + b'\n' + addition
    # A sibling source preserves relative imports. Publish only the verified
    # source. The typeset PDF is a temporary draft artifact.
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as stream:
        staging = Path(stream.name)
    try:
        staging.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staging),
                            str(Path(scratch) / 'draft.pdf')], cwd=ROOT, check=True, timeout=180)
        if draft.read_bytes() != original:
            raise RuntimeError('archival draft changed during typesetting')
        staging.chmod(stat.S_IMODE(draft.stat().st_mode))
        os.replace(staging, draft)
    finally:
        staging.unlink(missing_ok=True)
    return {'changed': True, 'sha256': hashlib.sha256(candidate).hexdigest()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    report = {'rb3_z3': prove_transition(), 'branch_replay': replay_branches(),
              'turn_944_replay': replay_frame_benchmark(), 'public_release': False}
    if args.update_archive:
        report['archive'] = update_archive()
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
