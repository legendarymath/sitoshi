"""Check XK-1 active-chain index rollback against a fresh scan after a fork."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import And, Bool, If, Int, Or, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
R4 = Path('specs/drafts/sit_bip_dormant_recovery_xonly_exposure_r4.py')
HANDOFF = Path('implementation/formal/release_exact_journal_handoff_z3.py')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MISSING = -1
LABEL = '<release-xk1-disconnect-rebuild>'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def formal_checks():
    # One arbitrary index key suffices because an update never reads another key.
    h, prior = Int('height'), Int('prior_first_height')
    seen, replacement = Bool('seen_in_old_tip'), Bool('seen_in_replacement')
    premise = And(h >= 0, Or(prior == MISSING, And(prior >= 0, prior < h)))

    def connect(value, present):
        return If(And(present, value == MISSING), h, value)

    def disconnect(value, present):
        return If(And(present, value == h), MISSING, value)

    tip = connect(prior, seen)
    restored = disconnect(tip, seen)
    obligations = {
        'disconnect_restores_prefix': restored == prior,
        'repeated_observation_in_same_block_is_idempotent': connect(tip, seen) == tip,
        'earlier_height_survives_reobservation': Or(prior == MISSING, tip == prior),
        'replacement_matches_connection_to_clean_prefix': connect(restored, replacement) == connect(prior, replacement),
    }
    results = {}
    for name, claim in obligations.items():
        solver = Solver()
        solver.add(premise, ~claim)
        result = solver.check()
        require(result == unsat, f'{name}: {result}, expected unsat')
        results[name] = str(result)
    for name, state in {
        'first_seen_at_genesis': And(h == 0, seen, tip == 0, restored == MISSING),
        'old_key_repeated_on_both_branches': And(prior >= 0, seen, replacement, restored == prior),
    }.items():
        solver = Solver()
        solver.add(premise, state)
        result = solver.check()
        require(result == sat, f'{name}: {result}, expected sat')
        results[name] = str(result)
    return results


def fresh_scan(chain):
    # Independent oracle reads the entire canonical history in height order.
    first = {}
    for height, block in enumerate(chain):
        for key in block:
            first.setdefault(key, height)
    return first


def attach(index, height, block):
    for key in set(block).difference(index):
        index[key] = height


def detach(index, height, block):
    for key in set(block):
        if index[key] == height:
            del index[key]


def differential_rebuild():
    # Labels stand for already-extracted XK-1 keys. Include repeated keys within
    # a block, reversed order, keys shared between heights, and empty blocks.
    blocks = ((), ('a',), ('b',), ('a', 'a'), ('a', 'b'), ('b', 'a'), ('b', 'c'))
    suffixes = [s for depth in range(3) for s in itertools.product(blocks, repeat=depth)]
    prefixes = ((), (('a', 'a'),), ((), ('b', 'a'), ('c',)))
    pairs = 0
    for prefix in prefixes:
        for old in suffixes:
            old_chain = prefix + old
            index = fresh_scan(old_chain)
            for height in reversed(range(len(prefix), len(old_chain))):
                detach(index, height, old_chain[height])
                require(index == fresh_scan(old_chain[:height]), f'disconnect mismatch at {height}: {old_chain!r}')
            for new in suffixes:
                branch_index = index.copy()
                branch = prefix
                for block in new:
                    attach(branch_index, len(branch), block)
                    branch += (block,)
                    require(branch_index == fresh_scan(branch), f'connect mismatch: {branch!r}')
                require(branch_index == fresh_scan(prefix + new), 'final index differs from rebuild')
                pairs += 1
    return pairs


def replay_sources():
    # Older release verifiers may stage archival text. Run them on private copies.
    records = {}
    with tempfile.TemporaryDirectory() as temp:
        tree = Path(temp)
        for name in ('implementation', 'specs', 'benchmarks', 'site/data'):
            shutil.copytree(ROOT / name, tree / name, ignore=shutil.ignore_patterns('__pycache__'))
        for path in (R4, HANDOFF):
            digest = hashlib.sha256((tree / path).read_bytes()).hexdigest()
            run = subprocess.run([sys.executable, '-B', str(path)], cwd=tree, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
            require(run.returncode == 0, f'{path} exited {run.returncode}\n{run.stdout[-4000:]}')
            if path == R4:
                summary = next((line for line in run.stdout.splitlines() if line.startswith('PASS DR-1 R4 XK-1:')), '')
                for field in ('11 vectors x 8 offsets', 'R2 63 / CK-1 21 / XK-1 0 of 88', 'unexposed owner 8/8'):
                    require(field in summary, f'R4 result missing {field!r}\n{run.stdout[-2000:]}')
            records[path.as_posix()] = {'sha256': digest, 'exit_code': run.returncode}
    return records


def archive(pairs):
    section = f'''== Dormant recovery after a chain reorganization {LABEL}

DR-1 R4 records the earliest active-chain height at which an indexed key appeared. Turn 868 tested eleven exposure vectors at eight return offsets. XK-1 admitted zero late attacker commitments in those 88 cases. The unexposed owner recovered at all eight offsets.

On disconnect, revisit the keys indexed from the departing tip. Delete an entry only when its stored first height equals the departing height. A key observed at an earlier height keeps that height, even if it occurs repeatedly in the departing block. Process disconnects from tip to fork and connect replacement blocks in ascending order.

Z3 verified that one disconnect restores the prior value for an arbitrary key and height. Applying that result successively restores the index at the fork. An independent full scan agreed with the incremental index across {pairs:,} modeled branch pairs. The check assumes complete, identical key extraction on connection and disconnection and compares states after whole-block updates. Parser coverage and crash recovery require separate tests.

A branch change can remove a key from the active-chain index after someone has already seen it. Wallets must retain their disclosure history across that change. The separate SIT-BIP-0102 replay checks retirement of an old journal copy after durable handoff. It supplies no confirmation depth for deleting the last copy.
'''
    original = DRAFT.read_bytes()
    separator = '\r\n' if b'\r\n' in original else '\n'
    encoded = section.replace('\n', separator).encode('utf-8')
    if LABEL.encode() in original:
        require(original.count(LABEL.encode()) == 1 and encoded in original, 'existing archival section differs')
        candidate = original
    else:
        candidate = original + (separator * 2).encode() + encoded
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], cwd=ROOT, check=True, timeout=120)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private build produced no PDF header')
        require(DRAFT.read_bytes() == original, 'archival draft changed during private build')
        if candidate == original:
            return 'existing section verified by private compile'
        shutil.copymode(DRAFT, staged)
        os.replace(staged, DRAFT)
        return 'updated after private compile'
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = formal_checks()
    pairs = differential_rebuild()
    sources = replay_sources()
    record = {'schema': 'sitoshi/xk1-disconnect-rebuild/1', 'branch_pairs': pairs, 'z3': proofs, 'replays': sources, 'scope': 'Whole-block updates on extracted index keys. Physical storage, off-chain disclosures and parser completeness are outside the index proof.'}
    if args.archive:
        record['archive'] = archive(pairs)
    record['result'] = 'PASS'
    print(json.dumps(record, sort_keys=True))


if __name__ == '__main__':
    main()
