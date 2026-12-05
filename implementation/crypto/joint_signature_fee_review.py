"""Check when retained R6.10 signatures bind the exact transaction fee.

The wallet knows the authentic spent outputs. Each retained signature must
remain valid for its reviewed input. Another party may supply fresh approvals
for inputs outside that guarantee. This checks signed field coverage. Chain
admission, alternate spending paths and signer custody are separate questions.
"""

import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys

import z3


ROOT = Path(__file__).resolve().parents[2]
FIELD_TEST = ROOT / 'implementation/formal/redteam_r610_digest_domain_z3.py'
FIELD_TEST_SHA256 = 'fecde7591d6a1c312ff71836b18423fe1bda5c5f78c71ed5f53479c709418736'
MODES = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)


def require(ok, detail):
    if not ok:
        raise RuntimeError(str(detail))


def cell(mode, annex):
    return f'0x{mode:02x}/annex={annex}'


def dictionaries(node):
    if isinstance(node, dict):
        yield node
        for child in node.values():
            yield from dictionaries(child)
    elif isinstance(node, list):
        for child in node:
            yield from dictionaries(child)


def replay_field_tests():
    digest = hashlib.sha256(FIELD_TEST.read_bytes()).hexdigest()
    require(digest == FIELD_TEST_SHA256, 'Turn 289 source changed. Review its field tests before updating the pin.')
    run = subprocess.run([sys.executable, str(FIELD_TEST)], cwd=ROOT, text=True,
                         capture_output=True, timeout=300)
    require(run.returncode == 0, run.stderr[-2000:] or run.stdout[-2000:])
    cells = {cell(mode, annex) for mode in MODES for annex in (0, 1)}
    decoder = json.JSONDecoder()
    for index, char in enumerate(run.stdout):
        if char != '{':
            continue
        try:
            obj, _ = decoder.raw_decode(run.stdout, index)
        except ValueError:
            continue
        for table in dictionaries(obj):
            if not cells.issubset(table):
                continue
            if not all(isinstance(table[key], list) and all(isinstance(field, str) for field in table[key]) for key in cells):
                continue
            # Identify the table of mutations that preserved the digest. The
            # two controls have opposite behavior on both fee-related fields.
            controls = {'other_amount', 'add_output'}
            if controls.issubset(table[cell(0x82, 0)]) and controls.isdisjoint(table[cell(0, 0)]):
                return table
    raise RuntimeError('Pinned replay did not emit its 14-cell unchanged-field table')


def fee_coverage(table):
    coverage = {}
    for mode in MODES:
        expected = (not bool(mode & 0x80), mode in (0, 1, 0x81))
        for annex in (0, 1):
            unchanged = table[cell(mode, annex)]
            # Probes distinguish the published signing modes. The full-input
            # rule binds the ordered prevouts and their authenticated amounts.
            # The full-output rule binds the complete serialized output list.
            observed = ('other_amount' not in unchanged, 'add_output' not in unchanged)
            require(observed == expected, (cell(mode, annex), observed, expected))
        coverage[mode] = expected
    return coverage


def prove_total_bound(fixed_inputs, fixed_outputs):
    # Arbitrary nonnegative integer totals overapproximate every valid spend.
    # UNSAT rules out a changed fee even with arbitrary unreviewed changes.
    old_in, old_out, new_in, new_out = z3.Ints('old_in old_out new_in new_out')
    solver = z3.Solver()
    solver.add(old_in >= old_out, old_out >= 0, new_in >= new_out, new_out >= 0)
    if fixed_inputs:
        solver.add(old_in == new_in)
    if fixed_outputs:
        solver.add(old_out == new_out)
    solver.add(old_in - old_out != new_in - new_out)
    result = solver.check()
    require(result in (z3.sat, z3.unsat), result)
    return result == z3.unsat


def append_control(modes, fixed_inputs, fixed_outputs):
    # Two reviewed inputs and two matched outputs keep every SINGLE index
    # valid. Appending at the tail preserves those indices and their outputs.
    # These are amount/field fixtures, not signed or relayed transactions.
    inputs = [9000, 7000]
    outputs = [5000, 6000]
    before = sum(inputs) - sum(outputs)
    if not fixed_inputs:
        require(all(mode & 0x80 for mode in modes), modes)
        inputs.append(1000)
        operation = 'append funded input'
    elif not fixed_outputs:
        require(all((mode & 3) in (2, 3) for mode in modes), modes)
        outputs.append(1000)
        operation = 'append output'
    else:
        return None
    after = sum(inputs) - sum(outputs)
    require(after >= 0 and after != before, (modes, before, after))
    return {'operation': operation, 'reviewed_fee_sat': before, 'revised_fee_sat': after}


def main():
    coverage = fee_coverage(replay_field_tests())
    proofs = {flags: prove_total_bound(*flags) for flags in itertools.product((False, True), repeat=2)}
    jointly_exact = []
    needs_both = []
    results = {}
    for first, second in itertools.product(MODES, repeat=2):
        left, right = coverage[first], coverage[second]
        flags = (left[0] or right[0], left[1] or right[1])
        pair = f'0x{first:02x}+0x{second:02x}'
        exact = proofs[flags]
        control = append_control((first, second), *flags)
        require(exact == (control is None), pair)
        record = {'both_retained_exact': exact, 'first_alone_exact': proofs[left],
                  'second_alone_exact': proofs[right]}
        if control is not None:
            record['both_retained_fee_change'] = control
        if exact:
            jointly_exact.append(pair)
        if exact and not proofs[left] and not proofs[right]:
            needs_both.append(pair)
            record['first_alone_fee_change'] = append_control((first,), *left)
            record['second_alone_fee_change'] = append_control((second,), *right)
        results[pair] = record
    expected_joint_only = {'0x02+0x81', '0x03+0x81', '0x81+0x02', '0x81+0x03'}
    require(set(needs_both) == expected_joint_only, needs_both)
    require(len(results) == 49 and len(jointly_exact) == 28, jointly_exact)
    print(json.dumps({'field_test_sha256': FIELD_TEST_SHA256, 'z3': z3.get_version_string(),
                      'ordered_pairs': len(results), 'both_retained_exact': len(jointly_exact),
                      'exact_only_together': needs_both, 'pairs': results}, sort_keys=True))


if __name__ == '__main__':
    main()
