"""Verify funding certificates for an R8 wallet with retained signed transactions."""
import argparse
import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
from functools import lru_cache
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
TARGET = Fraction(1, 1000000)
N = 64
M = 16
MARK = '// release-editor: 0413-replayable-funding-cut-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=None)
def race(depth):
    # Equal-work catch-up counts as success. Exact negative-binomial race tail
    # for q=3/10, expressed as twice a binomial tail at 2d-1 trials.
    require(depth >= 1, 'depth must be positive')
    trials = 2 * depth - 1
    numerator = sum(math.comb(trials, k) * 3**k * 7**(trials-k)
                    for k in range(depth, trials + 1))
    return Fraction(2 * numerator, 10**trials)


def race_oracle(depth):
    # Sum over private blocks mined before the honest chain reaches d.
    q = Fraction(3, 10)
    p = 1 - q
    below = [math.comb(depth+k-1, k) * p**depth * q**k for k in range(depth)]
    return 1 - sum(below) + sum(mass * (q/p)**(depth-k)
                                for k, mass in enumerate(below))


def funding_costs(d):
    # One earlier transaction has 64 distinct outputs. Each funds a different
    # wallet-exclusive child. One separate 16-input wallet-exclusive merge
    # creates 64 distinct anchors. Each payment references one child and one
    # merge output. Depths are measured at a common signing checkpoint.
    children = [race(d+i) for i in range(1, N+1)]
    owner_source = race(d+N+1)
    anchor_merge = race(d)
    anchor_sources = [race(d+i) for i in range(1, M+1)]
    return {'direct': sum(children) + anchor_merge,
            'external_sources': owner_source + sum(anchor_sources),
            'minimum_cut': min(owner_source, sum(children)) + min(anchor_merge, sum(anchor_sources)),
            'mixed': owner_source + anchor_merge}


def thresholds():
    answer = {}
    for d in range(1, 202):
        costs = funding_costs(d)
        for name in ('direct', 'external_sources', 'minimum_cut'):
            if name in answer or costs[name] > TARGET:
                continue
            previous = funding_costs(d-1)[name] if d > 1 else None
            require(previous is not None and previous > TARGET, 'missing failing predecessor')
            answer[name] = {'minimum_base_depth': d, 'bound': str(costs[name]),
                            'one_block_earlier': str(previous)}
        if len(answer) == 3:
            break
    require(len(answer) == 3, 'threshold search exhausted')
    d = answer['minimum_cut']['minimum_base_depth']
    require(funding_costs(d)['minimum_cut'] == funding_costs(d)['mixed'], 'unexpected best cut')
    require(all(race(k) > race(k+1) for k in range(1, d+N+2)), 'race monotonicity')
    for k in {1, 2, d-1, d, d+1, d+N+1}:
        require(race(k) == race_oracle(k), 'race oracle mismatch')
    return answer


def check_formula():
    # A guard means this funding identity is directly assumed stable. Any
    # other identity can be used only if every parent is stable and the wallet
    # can replay the exact signed transaction. Terminal sources have no such
    # replay guarantee. A shared transaction is charged once per certificate.
    source = z3.Bool('guard_owner_source')
    kids = z3.Bools(' '.join('guard_child_%d' % i for i in range(N)))
    merge = z3.Bool('guard_anchor_merge')
    parents = z3.Bools(' '.join('guard_anchor_source_%d' % i for i in range(M)))
    replay = z3.Bools(' '.join('can_replay_child_%d' % i for i in range(N)))
    replay_merge = z3.Bool('can_replay_anchor_merge')
    children_stable = [z3.Or(g, z3.And(source, r)) for g, r in zip(kids, replay)]
    merge_stable = z3.Or(merge, z3.And(replay_merge, *parents))
    complete = z3.And(*children_stable, merge_stable)
    cut = z3.And(z3.Or(source, z3.And(*kids)), z3.Or(merge, z3.And(*parents)))
    all_replay = z3.And(*replay, replay_merge)

    def verdict(expected, *clauses):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*clauses)
        result = solver.check()
        require(result == expected, 'funding obligation returned ' + str(result))
        return str(result)

    return {
        'different_from_cut_characterization': verdict(z3.unsat, all_replay, complete != cut),
        'mixed_cut_leaves_payment_uncovered': verdict(z3.unsat, all_replay, source, merge, z3.Not(complete)),
        'missing_signed_child_can_leave_output_uncovered': verdict(z3.sat, source, merge, z3.Not(replay[0]), z3.Not(kids[0]), z3.Not(complete)),
        'one_missing_merge_input_can_leave_anchor_uncovered': verdict(z3.sat, all_replay, source, z3.Not(merge), z3.Not(parents[0]), *parents[1:], z3.Not(complete))}


def check_minimum_by_enumeration():
    # Independent exhaustive check on a reduced graph. Walk upstream from
    # each requested output and stop at selected transaction identities.
    graph = {'c0': ('o',), 'c1': ('o',), 'c2': ('o',), 'm': ('a0', 'a1')}
    nodes = ('o', 'c0', 'c1', 'c2', 'm', 'a0', 'a1')
    outputs = ('c0', 'c1', 'c2', 'm')
    def covered(node, selected):
        return node in selected or (node in graph and all(covered(p, selected) for p in graph[node]))
    for offset in range(1, 24):
        weights = {name: 1 + ((offset * (i+2)**2 + i) % 29) for i, name in enumerate(nodes)}
        best = sum(weights.values())
        for mask in range(1 << len(nodes)):
            selected = {node for i, node in enumerate(nodes) if mask & (1 << i)}
            if all(covered(node, selected) for node in outputs):
                best = min(best, sum(weights[node] for node in selected))
        formula = min(weights['o'], sum(weights[n] for n in outputs[:3])) + min(weights['m'], weights['a0'] + weights['a1'])
        require(best == formula, 'enumerated cut differs')


def replay_repository():
    # The previous formal script can update an archival draft. Run it against
    # disposable copies so that its writes cannot replace the current draft.
    with tempfile.TemporaryDirectory(prefix='sitoshi-funding-replay-') as temp:
        copy = Path(temp)
        for directory in ('specs', 'implementation', 'benchmarks'):
            shutil.copytree(ROOT / directory, copy / directory, ignore=shutil.ignore_patterns('__pycache__', 'target', '.git', '.venv'))
        script = copy / 'implementation/formal/release_slh_public_root_cache_minimum_z3.py'
        run = subprocess.run([sys.executable, str(script)], cwd=copy, capture_output=True, text=True, timeout=300)
        require(run.returncode == 0, 'Turn 1029 replay failed: ' + (run.stderr + run.stdout)[-2000:])
        result = None
        for i, char in enumerate(run.stdout):
            if char != '{':
                continue
            try:
                obj, _ = json.JSONDecoder().raw_decode(run.stdout[i:])
            except ValueError:
                continue
            if isinstance(obj, dict) and 'minimum_roots_for_31' in obj:
                result = obj
                break
        require(result is not None and result.get('status') == 'PASS', 'missing passing Turn 1029 receipt')
        require(result['minimum_roots_for_31'] == 16 and result['positions_per_placement'] == 512, 'SLH tree replay')
        fees = result['sit_bip_0412']
        require([fees[k] for k in ('two_default_wu', 'mixed_wu', 'two_explicit_wu')] == [460, 461, 462], 'SIT-BIP-0412 weight replay')
        return {'slh_minimum_public_roots': 16, 'slh_leaf_positions': 512, 'sit_bip_0412': fees}


def write_archive(depths, prior):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    text = original.decode('utf-8')
    direct, external, mixed = (depths[name]['minimum_base_depth'] for name in ('direct', 'external_sources', 'minimum_cut'))
    section = '\n'.join([MARK, '=== Funding ancestry across 64 one-time payments', '',
        'At a single signing checkpoint, the test wallet holds 64 owner outputs and 64 anchor outputs. An earlier transaction funds 64 separately signed owner transactions. A separate transaction spends 16 inputs and supplies all 64 anchors. Each owner transaction and the anchor transaction can be reconstructed from retained signed bytes. The wallet controls their inputs exclusively and avoids conflicting spends.', '',
        f'At competing hash share 0.30 and portfolio target one in a million, counting the 65 directly referenced transactions requires a minimum base depth of {direct} blocks. Counting all 17 external funding transactions requires {external}. Choosing where to stop along each funding path requires {mixed}. The anchor transaction has this base depth. The owner transactions are one to 64 blocks older, their shared source is 65 blocks older, and the 16 anchor sources are one to 16 blocks older.', '',
        'Z3 checked the funding dependencies. The minimum applies to additive, transaction-indexed certificates for this graph. Each charged transaction must have the stated marginal race bound. Shared blocks may allow a tighter joint bound. Replay preserves the identity of a signed transaction conditional on its inputs surviving and eventual reinclusion. Relay time, permanent censorship, backup loss and independent Red-Team clearance remain open.', '',
        f'The independent Turn 1029 replay recovered {prior["slh_minimum_public_roots"]} immutable SLH-DSA public roots for a worst-case allowance of 31 regenerated sibling leaves across 512 positions. The SIT-BIP-0412 sponsor increments were 460 WU for two default Taproot signatures, 461 WU for a mixed pair and 462 WU for two explicit signatures. Turn 1024 mined both explicit sponsor orders. This replay checked the weight accounting.', '',
        'The public release is v0.7. SIT-BIP-0413 R8 remains under review.'])
    if MARK in text:
        require(text.count(MARK) == 1 and section in text, 'existing archival entry differs')
        return 'already recorded'
    candidate = original + ('\n\n' + section + '\n').encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
        source = Path(handle.name)
        handle.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as temp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(temp) / 'check.pdf')], cwd=ROOT, check=True, timeout=180)
        require(draft.read_bytes() == original, 'archival source changed during typesetting')
        shutil.copymode(draft, source)
        os.replace(source, draft)
    finally:
        source.unlink(missing_ok=True)
    return 'typeset and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == PUBLIC_HASH, 'public v0.7 digest mismatch')
    checks = check_formula()
    check_minimum_by_enumeration()
    depths = thresholds()
    prior = replay_repository()
    archive = write_archive(depths, prior) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'archive': archive, 'public_v07_sha256': PUBLIC_HASH,
                      'payments': N, 'funding_outputs': 2*N, 'direct_funding_transactions': N+1,
                      'q': '3/10', 'target': str(TARGET), 'depths': depths, 'z3': checks,
                      'repository_replay': prior, 'scope': 'Exact transaction-indexed sum bounds at one checkpoint. Assumes the specified marginal race law, exclusive inputs, exact durable replay and eventual inclusion. No relay timing or probability of backup loss is measured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
