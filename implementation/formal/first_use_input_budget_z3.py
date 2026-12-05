"""Check whether the Turn 9 wire fixtures fund the Turn 10 per-input debit.

Run without arguments for a read-only replay. --update-draft also compiles
and installs the archival text. The public PDF is never an output of this file.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
# Bitcoin Core decoder output in Turn 9, in size, weight, vsize order.
CORE_RECEIPTS = {'full_key_per_input': (30283, 31390, 7848),
                 'first_use_key': (25023, 26130, 6533)}
KEY_LABELS = (0, 1, 0, 2, 1, 3, 2, 0)
PK, SIG = 1312, 2420
BONUS = 50
DEBIT = PK + SIG
BEGIN = '// BEGIN release-editor first-use budget audit'
END = '// END release-editor first-use budget audit'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prefix_width(length):
    if length < 253:
        return 1
    if length <= 0xffff:
        return 3
    if length <= 0xffffffff:
        return 5
    return 9


def check(solver, formula, expected, label):
    solver.push()
    solver.add(formula)
    result = solver.check()
    solver.pop()
    require(result == expected, f'{label}: expected {expected}, got {result}')
    return str(result)


def audit_encoding(mode):
    size, weight, vsize = CORE_RECEIPTS[mode]
    # BIP141 weight = 3 * stripped size + total size. The segwit marker and
    # flag consume two bytes outside the individual input witness stacks.
    stripped, remainder = divmod(weight - size, 3)
    require(remainder == 0 and 0 < stripped < size, 'inconsistent stripped size')
    require((weight + 3) // 4 == vsize, 'inconsistent Core vsize')
    witness_total = size - stripped - 2
    carries_key = [mode == 'full_key_per_input' or key not in KEY_LABELS[:i]
                   for i, key in enumerate(KEY_LABELS)]
    framed_key = prefix_width(PK) + PK
    framed_sig = prefix_width(SIG) + SIG
    # Every input needs at least its witness-count prefix and a signature.
    # The first input for each key also needs the framed key. Let Z3 place
    # any remaining witness bytes on any input before testing affordability.
    minimum = [1 + framed_sig + (framed_key if present else 0)
               for present in carries_key]
    widths = [z3.Int(f'{mode}_witness_{i}') for i in range(len(KEY_LABELS))]
    solver = z3.Solver()
    solver.add(z3.Sum(widths) == witness_total)
    solver.add(*[width >= floor for width, floor in zip(widths, minimum)])
    queries = {'receipt_feasible': check(solver, True, z3.sat, 'wire receipt')}
    budgets = [width + BONUS for width in widths]
    queries['any_input_below_50_unit_control'] = check(
        solver, z3.Or(*[budget < 50 for budget in budgets]), z3.unsat, 'accounting control')
    queries['any_key_carrying_input_underfunded'] = check(
        solver, z3.Or(*[b < DEBIT for b, present in zip(budgets, carries_key) if present]),
        z3.unsat, 'key-carrying inputs')
    queries['all_inputs_can_fund_full_debit'] = check(
        solver, z3.And(*[b >= DEBIT for b in budgets]),
        z3.sat if all(carries_key) else z3.unsat, 'per-input debit')
    if not all(carries_key):
        queries['any_key_omitting_input_can_fund_full_debit'] = check(
            solver, z3.Or(*[b >= DEBIT for b, present in zip(budgets, carries_key) if not present]),
            z3.unsat, 'repeat inputs')
    require(sum(minimum) == witness_total, 'receipt has bytes beyond minimum item framing')
    return {'stripped_B': stripped, 'input_witness_total_B': witness_total,
            'available_units_by_input': [floor + BONUS for floor in minimum],
            'full_debit_per_check': DEBIT, 'carried_keys': sum(carries_key),
            'queries': queries}


def audit():
    full = audit_encoding('full_key_per_input')
    first = audit_encoding('first_use_key')
    require(full['stripped_B'] == first['stripped_B'], 'base serialization length changed')
    omitted = full['carried_keys'] - first['carried_keys']
    saved = CORE_RECEIPTS['full_key_per_input'][1] - CORE_RECEIPTS['first_use_key'][1]
    require(saved == omitted * (prefix_width(PK) + PK) == 5260, 'weight replay mismatch')
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'v0.1 digest mismatch')
    return {'z3_version': z3.get_version_string(), 'source': 'Turn 9 interleaved Core decoder receipts',
            'full': full, 'first_use': first, 'weight_saved_WU': saved,
            'verified_v01_sha256': PUBLIC_SHA}


def archival_section(result):
    first = result['first_use']
    repeat_budget = min(first['available_units_by_input'])
    full_budget = max(first['available_units_by_input'])
    return f'''{BEGIN}
= First-use ML-DSA disclosure and the per-input budget

SIT-BIP-0301 lets a later input refer to an ML-DSA-44 key disclosed earlier in the same transaction. Each input still supplies a signature. In the Turn 9 interleaved fixture, Bitcoin Core decoded eight inputs spending four distinct key commitments. Weight fell from 31,390 to 26,130 WU. The difference of {result['weight_saved_WU']:,} WU accounts for four omitted 1,312-byte keys and their length prefixes. Python enforced the candidate spending rule and liboqs verified all eight signatures in each encoding.

SIT-BIP-0002 proposes charging the length of the key plus the length of the signature at each PQ check. For ML-DSA-44 this gives {DEBIT:,} units. We tested composition on the assumption that a verifier can resolve an earlier key and still charges that full price to the current input. Each input receives its own serialized witness length plus {BONUS} units.

The formal replay recovers the stripped transaction length from Core’s size and weight, removes the SegWit marker and flag, and allows the solver to assign every available witness byte subject to the required item lengths. Both wire receipts are feasible. Inputs that disclose a key have {full_budget:,} units each. Each input that omits a key has {repeat_budget:,} units, leaving a shortfall of {DEBIT - repeat_budget:,} units for its signature check. The solver found no allocation of the recorded bytes that funds even one of those four checks. The separate 50-unit accounting control fits every input.

This result applies to the Turn 9 serialized fixtures. A complete leaf, control block and any other witness fields change the per-input allowance. Integration requires a specified key-reference encoding, a budget rule, and a replay on the resulting full spends. The 5,260 WU saving describes the tested serialization. Candidate validation latency remains unmeasured.

The Turn 10 standalone leaf model matched all 33 expected outcomes. It used a fixed signing digest and a Schnorr stub. Turn 8 separately modeled 1,071 repriced ML-DSA checks per block at 19.1 ms, 2,573 variable-length Falcon checks at 94.5 ms, and 507 SLH-DSA-SHA2-128s checks at 218.8 ms. These times multiply model counts by measured verification times. The Falcon result uses a different encoding from the 666-byte padded interoperability vectors.

Council disposition at this audit was 0/5 sign-off with an open Red-Team veto. Public v0.1 remains the release of record.
{END}'''


def update_draft(section):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    require(text.count(BEGIN) == text.count(END) <= 1, 'ambiguous archival section markers')
    if BEGIN in text:
        start, finish = text.index(BEGIN), text.index(END)
        require(start < finish, 'reversed archival section markers')
        candidate = text[:start] + section + text[finish + len(END):]
    else:
        candidate = text.rstrip('\r\n') + '\n\n' + section + '\n'
    with tempfile.TemporaryDirectory() as tmp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            source = Path(handle.name)
        try:
            source.write_bytes(candidate.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source),
                            str(Path(tmp) / 'private-proof.pdf')], check=True, cwd=ROOT)
            require(DRAFT.read_bytes() == original, 'archival draft changed during compile')
            if source.read_bytes() != original:
                shutil.copymode(DRAFT, source)
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return hashlib.sha256(DRAFT.read_bytes()).hexdigest()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    report = audit()
    if args.update_draft:
        report['privately_compiled_draft_sha256'] = update_draft(archival_section(report))
    print(json.dumps(report, indent=2))
