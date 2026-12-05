"""Check the two fee inequalities a signer can quote from size and prior-fee bounds."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import And, Bool, If, Implies, Ints, Not, Or, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LABEL = '<sit-0102-r56-joint-fee-quote>'
# Transcribed from the Turn 577 RunPod summary, in first-wallet/second-wallet order.
OBSERVED_VB = {'DEFAULT/DEFAULT': 801, 'DEFAULT/ALL': 804,
               'ALL/DEFAULT': 802, 'ALL/ALL': 805}


def prove(name, constraints, expected):
    solver = Solver()
    solver.add(*constraints)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == sat else solver.reason_unknown()
        raise AssertionError(f'{name}: expected {expected}, got {result}: {detail}')
    return str(result)


def check_bound(floor_rate):
    # Rates are integral sat/vB in these fixtures. The incremental rate is 1 sat/vB.
    size, upper, prior, peak, fee, held = Ints('size upper prior peak fee held')
    conflict_possible = Bool('conflict_possible')
    conflict_present = Bool('conflict_present')
    domain = [size > 0, size <= upper, prior >= 0, prior <= peak, fee >= 0,
              Implies(conflict_present, conflict_possible)]
    floor = floor_rate * upper
    worst = If(And(conflict_possible, peak + upper > floor), peak + upper, floor)
    passes = And(fee >= floor_rate * size, Implies(conflict_present, fee - prior >= size))
    checks = {
        'quote covers every allowed completion and peer history': prove(
            'sufficiency', domain + [fee >= worst, Not(passes)], unsat),
        'a lower quote fails at the jointly attainable endpoints': prove(
            'necessity', domain + [size == upper, prior == peak,
                                   conflict_present == conflict_possible, fee < worst, passes], unsat),
        'both inequalities can hold exactly at the quote': prove(
            'endpoint feasible', domain + [conflict_present, size == upper, prior == peak,
                                          peak == (floor_rate - 1) * upper, fee == worst,
                                          fee == floor, fee - prior == size, passes], sat),
    }
    # A previously admitted scheduled version can itself become the next conflict.
    # A step at least as large as the maximum signed vsize covers that case too.
    step, index, first = Ints('step index first')
    scheduled = first + index * step
    checks['earlier admitted schedule entry preserves the increment'] = prove(
        'schedule spacing', domain + [step >= upper, first >= 0, index >= 1,
                                      held >= 0, held <= scheduled - step,
                                      Or(scheduled - held < size, scheduled < floor_rate * size),
                                      scheduled >= worst], unsat)
    return checks


def fixture_readback():
    # Turn 576 reconstructed 3,204 WU with all DEFAULT signatures. Each ALL adds one WU.
    sizes = {}
    for first in ('DEFAULT', 'ALL'):
        for second in ('DEFAULT', 'ALL'):
            weight = 3204 + (3 if first == 'ALL' else 0) + (10 if second == 'ALL' else 0)
            sizes[f'{first}/{second}'] = (weight + 3) // 4
    if sizes != OBSERVED_VB:
        raise AssertionError(f'Turn 577 size mismatch: {sizes}')
    # Turn 574 H2 is a separate 1,597-vB fixture at a 1 sat/vB floor and increment.
    prior = 3997
    admitted = []
    for candidate in (4796, 6393, 7990, 9587):
        if candidate >= 1597 and candidate - prior >= 1597:
            admitted.append(candidate)
            prior = candidate
    if admitted != [6393, 7990, 9587]:
        raise AssertionError(f'Turn 574 H2 fee schedule mismatch: {admitted}')
    return sizes, admitted


def archive(section, install):
    original = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if LABEL.encode() in original:
        if original.count(LABEL.encode()) != 1 or addition not in original:
            raise ValueError('Existing archival section differs from the verified text')
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n') + b'\n\n' + addition + b'\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(output)], check=True)
            query = subprocess.check_output(['typst', 'query', '--root', str(ROOT), str(staged), LABEL], text=True)
            headings = json.loads(query)
            if len(headings) != 1 or headings[0].get('func') != 'heading':
                raise AssertionError('Private build did not expose the archival heading')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Archival draft changed during verification; rerun against the new draft')
        if install and candidate != original:
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
            return 'added after private compile'
        return 'already archived' if candidate == original else 'private compile only'
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    sizes, admitted = fixture_readback()
    checks = {rate: check_bound(rate) for rate in (1, 5)}
    # Run existing verification entry points. The archive replay covers the external
    # and Sitoshi-original formal controls and regenerates the block-weight benchmark.
    for script in ('implementation/formal/release_block_weight_archive_replay.py',
                   'specs/drafts/sit_bip_0102_r56_relay_package_screen.py'):
        subprocess.run([sys.executable, str(ROOT / script)], cwd=ROOT, check=True)
    fees = [5 * sizes[modes] for modes in OBSERVED_VB]
    section = f'''== Signed size and the fee already held by a peer {LABEL}

SIT-BIP-0102 R5.4 is the published v0.4 rule. The following evidence concerns the R5.6 candidate. In Turn 577, one wallet signed three Taproot inputs and another signed ten. In DEFAULT/DEFAULT, DEFAULT/ALL, ALL/DEFAULT and ALL/ALL order, Core measured {', '.join(map(str, sizes.values()))} vB. At 5 sat/vB the corresponding minimum fees were {', '.join(map(str, fees))} sat. Turn 577 tested both signing orders. Turn 576 supplies the 3,204 WU all-DEFAULT baseline used to reconstruct these sizes.

For the integer rates tested here, let U be the largest permitted signed size in vB and m the specified fee floor in sat/vB. The standalone fee check requires m times U sat. If a peer may hold a conflicting version paying up to P sat, a 1 sat/vB incremental rate also requires P plus U sat. The larger amount covers both fee checks. It is the smallest amount that covers every case when the largest size and the largest prior fee can occur together. The prior bound must cover the versions that peer could actually hold. A signer with incomplete history can show the largest replaceable prior fee, equal to the candidate fee minus U sat.

Turn 574 tested a separate 1,597-vB sequence. After a peer held the 3,997-sat version, the 4,796-sat candidate offered a 799-sat increase. The three later scheduled fees met the tested inequalities. A count of scheduled fees above the standalone floor therefore needs a separate statement about the prior version. These calculations cover the standalone floor and incremental fee for one conflict. Full admission also depends on the peer's other relay checks. Independent replay of the integrated signer display remains open.'''
    action = archive(section, args.archive)
    print(json.dumps({'result': 'PASS', 'archive': action, 'proofs': checks,
                      'turn_577_reconstructed_vb': sizes, 'turn_574_h2_qualifying_sat': admitted,
                      'core_evidence': 'historical Turns 574 and 577; no new Core sessions',
                      'scope': 'two fee inequalities, one conflict, specified integral rates'}, sort_keys=True))


if __name__ == '__main__':
    main()
