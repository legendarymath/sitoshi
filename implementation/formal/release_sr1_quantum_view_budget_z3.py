"""Check the SR-1 view budget using the honest profile measured at Turn 1146."""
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
FORMAL = Path('implementation/formal')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASE = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}
GATES = 110353
BLOCK_WU = 4000000
TARGET_BITS = 112
HONEST_RECEIPTS = {224: 3140293, 384: 5383333, 440: 6168397}
MARKER = '// release-sr1-quantum-view-budget-v1'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay_formal_models(scratch):
    # Older release scripts can render or annotate their working draft.
    checkout = scratch / 'replay'
    for directory in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / directory, checkout / directory,
                        ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
    receipts = {}
    for name, expected in REPLAYS.items():
        script = checkout / FORMAL / name
        if sha(script) != expected:
            raise ValueError(f'Replay source differs from Turn 1147: {name}')
        result = subprocess.run([sys.executable, str(script)], cwd=checkout,
                                capture_output=True, text=True, timeout=240)
        if result.returncode:
            raise RuntimeError(f'{name} failed\n{result.stdout[-1500:]}\n{result.stderr[-1500:]}')
        receipts[name] = {'source_sha256': expected, 'exit_code': result.returncode,
                          'stdout_tail': result.stdout.strip()[-350:]}
    return receipts


def query(expected, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    result = solver.check()
    if result != expected:
        raise ValueError(f'Expected {expected}, got {result} for {conditions}')
    return str(result)


def clears_work_target(rounds):
    # Square the idealized Grover work factor before comparing exact integers.
    return 3 ** rounds >= 2 ** (rounds + 2 * TARGET_BITS)


def view_budget():
    rounds = 0
    while not clears_work_target(rounds):
        rounds += 1
    assert rounds == 383 and not clears_work_target(rounds - 1)
    view_bytes = (GATES + 7) // 8
    assert view_bytes == 13795
    # Check the third archived size against a line fitted to the first two.
    delta, remainder = divmod(HONEST_RECEIPTS[384] - HONEST_RECEIPTS[224], 384 - 224)
    intercept = HONEST_RECEIPTS[224] - delta * 224
    assert remainder == 0 and delta * 440 + intercept == HONEST_RECEIPTS[440]

    per_round_bytes = rounds * view_bytes
    packed_bytes = (rounds * GATES + 7) // 8
    r, wire, bits = z3.Ints('repetitions serialized_bytes view_bits_per_repetition')
    results = {}
    for label, cap in [('one_block', BLOCK_WU), ('sub_30000_bytes', 29999)]:
        # Grant all weight to witness bytes and pack across every round.
        # This is an optimistic necessary condition even for a headerless proof.
        available = 8 * cap
        max_bits = available // rounds
        max_unmodified_rounds = available // GATES
        results[label] = {
            'byte_cap': cap, 'max_uniform_view_bits_at_target': max_bits,
            'minimum_bits_removed_per_uniform_view': GATES - max_bits,
            'max_current_views': max_unmodified_rounds,
            'current_view_at_or_above_target': query(z3.unsat, r >= rounds,
                wire >= 0, wire <= cap, 8 * wire >= r * GATES),
            'current_views_at_last_fitting_count': query(z3.sat,
                r == max_unmodified_rounds, wire >= 0, wire <= cap, 8 * wire >= r * GATES),
            'one_more_current_view': query(z3.unsat, r == max_unmodified_rounds + 1,
                wire >= 0, wire <= cap, 8 * wire >= r * GATES),
            'uniform_width_at_boundary': query(z3.sat, bits == max_bits,
                rounds * bits <= available),
            'larger_uniform_width': query(z3.unsat, bits > max_bits,
                rounds * bits <= available),
        }
    assert packed_bytes == 5283150 and per_round_bytes == 5283485
    assert results['one_block']['max_current_views'] == 289
    return {'minimum_model_rounds': rounds, 'view_bytes_separately_packed': per_round_bytes,
            'view_bytes_globally_packed': packed_bytes, 'budgets': results,
            'turn_1146_honest_bytes': HONEST_RECEIPTS,
            'observed_slope_bytes': delta, 'observed_intercept_bytes': intercept}


def update_archive(report, scratch):
    block = report['budgets']['one_block']
    small = report['budgets']['sub_30000_bytes']
    section = f'''{MARKER}
== SR-1 recovery proof size at the quantum work target

Turn 1146 measured honest proofs of 3,140,293 bytes at 224 repetitions, 5,383,333 bytes at 384, and 6,168,397 bytes at 440. Its reduced-round tests triggered the SR1-Q1 veto. The council keeps SIT-BIP-0501 under review.

The three-party model gives a cheating probability of two thirds per independent repetition. In the idealized square-root search model, 383 is the first repetition count for which three to the power of the count reaches two to the power of the count plus 224 (with the addition inside the exponent). This calculation sets a parameter floor. A security argument for the full Fiat–Shamir protocol still has to account for its challenge sampler, oracle queries and reduction losses.

The tested circuit has 110,353 AND gates and transmits one view bit per gate per repetition. At 383 repetitions, byte-aligning each view consumes {report['view_bytes_separately_packed']:,} bytes. Packing every view into one continuous stream still consumes {report['view_bytes_globally_packed']:,} bytes before seeds, commitments or transaction data. Even assigning every block weight unit to a witness byte fits only {block['max_current_views']} complete current views.

At this repetition count, an equal-width replacement view could use at most {block['max_uniform_view_bits_at_target']:,} bits per repetition to fit the entire block. That requires saving at least {block['minimum_bits_removed_per_uniform_view']:,} bits per repetition. To fit strictly below 30,000 bytes, the allowance falls to {small['max_uniform_view_bits_at_target']} bits per repetition with all framing free. These limits apply to literal view transmission for this circuit. A different proof system or an encoding that reconstructs view bits requires its own measurement and soundness analysis.
'''
    original = DRAFT.read_bytes()
    existing = original.decode('utf-8').replace('\r\n', '\n')
    if MARKER in existing:
        if existing.count(MARKER) != 1 or section not in existing:
            raise ValueError('Conflicting archival entry')
        return 'already present'
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    addition = ('\n\n' + section).encode('utf-8').replace(b'\n', newline)
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(original + addition)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                        str(scratch / 'archive-preview.pdf')], cwd=ROOT, check=True, timeout=180)
        shutil.copymode(DRAFT, candidate)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Archival draft changed during verification')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    manifest = (RELEASE.parent / 'SHA256SUMS.txt').read_text(encoding='utf-8')
    assert sha(RELEASE) == PUBLIC_HASH
    assert any(PUBLIC_HASH in line and RELEASE.name in line for line in manifest.splitlines())
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        report = view_budget()
        replays = replay_formal_models(scratch)
        draft = update_archive(report, scratch)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'view_budget': report,
                      'formal_replays': replays, 'draft': draft, 'v07_sha256': PUBLIC_HASH,
                      'source_sha256': sha(Path(__file__))}, sort_keys=True))


if __name__ == '__main__':
    main()
