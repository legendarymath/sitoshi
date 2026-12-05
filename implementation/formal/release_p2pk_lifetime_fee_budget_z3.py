"""Replay the P2PK fee fixture and prove a conditional lifetime funding bound."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from z3 import If, Ints, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
PAYMENT = 'implementation/crypto/legacy_p2pk_withdrawal_fee_capacity.py'
COMMIT = 'implementation/formal/release_dormant_commit_fee_key_scope_z3.py'
R23 = 'specs/drafts/sit_bip_0401_r23_dust_floor_completion.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PRINCIPAL = 5_000_000_000
CAP = 12_500
COMPLETION = 2_240
FIXTURE_FEE = 156_000
BEGIN = '// BEGIN release-editor P2PK lifetime fee evidence'
END = '// END release-editor P2PK lifetime fee evidence'


def execute(path, *args):
    proc = subprocess.run([sys.executable, str(ROOT / path), *map(str, args)], cwd=ROOT, capture_output=True, text=True, timeout=150)
    if proc.returncode:
        raise RuntimeError(f'{path} exited {proc.returncode}\n{proc.stdout[-2000:]}\n{proc.stderr[-2000:]}')
    return proc.stdout


def documents(output):
    # The benchmark may follow its JSON report with a human-readable PASS line.
    decoder = json.JSONDecoder()
    lines = output.splitlines(keepends=True)
    i = 0
    while i < len(lines):
        if lines[i].lstrip().startswith(('{', '[')):
            tail = ''.join(lines[i:]).lstrip()
            try:
                doc, end = decoder.raw_decode(tail)
            except json.JSONDecodeError:
                pass
            else:
                yield doc
                i += max(1, len(tail[:end].splitlines()))
                continue
        i += 1


def fee_records(node, path='$'):
    if isinstance(node, dict):
        if type(node.get('fee_sat')) is int and node['fee_sat'] == FIXTURE_FEE:
            yield {'path': path, 'fee_sat': node['fee_sat'], 'fields': sorted(node)}
        for key, value in node.items():
            yield from fee_records(value, f'{path}.{key}')
    elif isinstance(node, list):
        for index, value in enumerate(node):
            yield from fee_records(value, f'{path}[{index}]')


def replay_fee():
    with tempfile.TemporaryDirectory() as temp:
        report = Path(temp) / 'payment.json'
        source = (ROOT / PAYMENT).read_text(encoding='utf-8')
        args = ['--output', report] if '--output' in source else []
        stdout = execute(PAYMENT, *args)
        docs = [json.loads(report.read_text(encoding='utf-8'))] if report.is_file() else list(documents(stdout))
        hits = [hit for doc in docs for hit in fee_records(doc)]
        if not hits:
            raise RuntimeError(f'Turn 845 replay produced no integer fee_sat of {FIXTURE_FEE}. Output tail: {stdout[-1800:]}')
        return hits


def check(name, constraints, expected):
    solver = Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    observed = solver.check()
    if observed != expected:
        detail = solver.model() if observed == sat else solver.reason_unknown() if str(observed) == 'unknown' else observed
        raise RuntimeError(f'{name}: expected {expected}, obtained {observed}, detail {detail}')
    return str(observed)


def prove(fee):
    n, last_fee, total_fee, balance, debit = Ints('n last_fee total_fee balance debit')
    count = (PRINCIPAL + CAP - 1) // CAP
    before_final = (count - 1) * fee
    # n counts separate transactions for this one lineage. External funds pay fees.
    model = [n >= 1, n * CAP >= PRINCIPAL, last_fee >= 0, total_fee == (n - 1) * fee + last_fee]
    obligations = {
        'r23_completion_can_exceed_this_cap': check('completion ceiling', [balance > 0, debit >= 0, debit <= If(balance <= COMPLETION, balance, CAP), debit > CAP], unsat),
        'fewer_transactions_can_deliver_all_principal': check('transaction count', [*model, n < count], unsat),
        'fees_below_floor_plus_actual_final_fee': check('fee floor', [*model, total_fee < before_final + last_fee], unsat),
        'equal_installments_realize_exact_count_and_fee_identity': check('fixed schedule witness', [*model, n * CAP == PRINCIPAL, last_fee == fee, total_fee == before_final + fee], sat),
        'positive_smaller_final_fee_fits_the_model': check('independent final fee', [*model, n == count, last_fee > 0, last_fee < fee, total_fee < count * fee], sat)
    }
    return {'principal_sat': PRINCIPAL, 'cap_sat': CAP, 'continuation_fee_sat': fee, 'minimum_withdrawals': count, 'continuation_transactions_at_minimum': count - 1, 'fee_floor_excluding_final_sat': before_final, 'equal_fee_total_at_minimum_sat': count * fee, 'z3': obligations}


def stage_draft(result):
    count = result['minimum_withdrawals']
    fee = result['continuation_fee_sat']
    floor = result['fee_floor_excluding_final_sat']
    section = '\n'.join([BEGIN, '== Fee funding for a dormant 50 BTC P2PK output', '',
        f'Turn 845 delivered {CAP:,} sat from one protected output at a target of 500 sat/vB. A separate coin paid {fee:,} sat. The release check reproduced that fee in the benchmark report.', '',
        f'Consider an owner moving all 50 BTC from this single lineage. Assume one withdrawal per transaction, a constant {CAP:,} sat cap, and the Turn 845 sponsor fee for every transaction that leaves protected change. The owner needs at least {count:,} withdrawals. At least {count - 1:,} transactions precede the final withdrawal, so the sponsor needs at least {floor:,} sat plus the actual final fee. At the minimum transaction count, paying the same fee on the last withdrawal brings the total to {result["equal_fee_total_at_minimum_sat"]:,} sat. The final transaction can omit the protected change output. Its fee remains unmeasured in this replay.', '',
        f'Turn 856 tested the R23 completion allowance for balances up to {COMPLETION:,} sat. That allowance is below the cap in this example, so it cannot shorten this schedule. The fee bound depends on the assumed transaction layout and sustained fee expense. It gives no estimate of future block prices or confirmation times. R22 remains the adopted rule and R23 remains under review.', END])
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    if BEGIN in text or END in text:
        if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(END) < text.index(BEGIN):
            raise RuntimeError('Draft evidence markers are ambiguous')
        start = text.index(BEGIN)
        stop = text.index(END) + len(END)
        candidate = text[:start] + section + text[stop:]
    else:
        candidate = text + '\n\n' + section + '\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as file:
        path = Path(file.name)
    try:
        path.write_bytes(candidate.encode('utf-8'))
        path.chmod(DRAFT.stat().st_mode)
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], cwd=ROOT, check=True, timeout=150)
            with pdf.open('rb') as stream:
                if stream.read(5) != b'%PDF-':
                    raise RuntimeError('Draft compilation produced no PDF header')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Archival draft changed during compilation')
        if candidate != text:
            os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return hashlib.sha256(DRAFT.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-draft', action='store_true')
    args = parser.parse_args()
    records = replay_fee()
    result = prove(records[0]['fee_sat'])
    replays = {}
    for script in (COMMIT, R23):
        execute(script)
        replays[script] = {'exit_code': 0, 'source_sha256': hashlib.sha256((ROOT / script).read_bytes()).hexdigest()}
    result.update({'result': 'PASS', 'schema': 'sitoshi/p2pk-lifetime-fee-budget/1', 'benchmark': PAYMENT, 'benchmark_sha256': hashlib.sha256((ROOT / PAYMENT).read_bytes()).hexdigest(), 'matching_fee_records': records, 'formal_replays': replays, 'scope': 'Single lineage, fixed cap and separate fee funding. The replay checks a recorded fee. Repeating that fee is a scenario assumption. The last fee is a nonnegative variable.'})
    if args.stage_draft:
        result['archival_draft_sha256'] = stage_draft(result)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
