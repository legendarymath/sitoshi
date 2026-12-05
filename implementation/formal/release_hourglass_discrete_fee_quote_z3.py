"""Verify the strict winning fee for two full-allowance R6 wallet spends."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION = 'implementation/formal/migration_destination_binding_z3.py'
MIGRATION_SHA = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'
R6 = 'specs/drafts/sit_bip_0401_r6_deployment.py'
SMALL, WALLET, SMALL_FEE = 155, 2321, 7750
UNIT, UNIT_FEE, STOCK = 250, 500, 48
CAPS = range(10000, 10250)
MARKER = '// release-hourglass-discrete-fee-quote-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(args, cwd, data=None):
    result = subprocess.run(args, input=data, cwd=cwd, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=300)
    if result.returncode:
        raise RuntimeError(f'{args[0]} failed: {(result.stderr or result.stdout)[-3000:].decode(errors="replace")}')
    return result.stdout


def fields(obj, key):
    if isinstance(obj, dict):
        if key in obj:
            yield obj[key]
        for child in obj.values():
            yield from fields(child, key)
    elif isinstance(obj, list):
        for child in obj:
            yield from fields(child, key)


def replay(stage):
    for rel in ('implementation', 'specs/drafts', 'benchmarks'):
        shutil.copytree(ROOT / rel, stage / rel, ignore=shutil.ignore_patterns('__pycache__'))
    migration = run(['python3', '-B', MIGRATION], stage)
    require(digest(migration) == MIGRATION_SHA, 'External destination-binding proof differs from its archived stdout')
    output = run(['python3', '-B', R6], stage).decode()
    decoder = json.JSONDecoder()
    for i, char in enumerate(output):
        if char != '{':
            continue
        try:
            obj, _ = decoder.raw_decode(output[i:])
        except ValueError:
            continue
        if obj.get('revision') == 'R6' and obj.get('proposal') == 'sit-bip-0401-exposed-key-rate-limit':
            break
    else:
        raise RuntimeError('Missing R6 benchmark receipt')
    quotes = sorted(set(fields(obj, 'net_value_required_sat')))
    require({12083, 116051}.issubset(quotes), 'R6 reference fee thresholds changed')
    require(obj['z3']['net_value_threshold_fails_to_win'] == 'unsat', 'R6 reference fee proof changed')
    return {'migration_stdout_sha256': digest(migration), 'r6_reference_fees_sat': quotes}


def best_fill(cap, spend_size):
    # Equal-sized independent transactions make enumeration by count exhaustive.
    return max(n * UNIT_FEE for n in range(STOCK + 1) if spend_size + n * UNIT <= cap)


def verify_quotes():
    histogram = Counter()
    witnesses = {}
    for cap in CAPS:
        incumbent = SMALL_FEE + best_fill(cap, SMALL)
        wallet_fill = best_fill(cap, WALLET)
        fee = incumbent - wallet_fill + 1
        require(fee + wallet_fill > incumbent and fee - 1 + wallet_fill == incumbent, 'Strict fee boundary failed')
        histogram[fee] += 1
        witnesses.setdefault(fee, cap)
    low, high = min(histogram), max(histogram)
    require(low < high and sum(histogram.values()) == len(CAPS), 'Fixture failed to distinguish fee boundaries')
    # Encode two independently maximal feasible fills. A miner compares total fees
    # for templates constrained to include each alternative. Both use the full flow cap.
    base = f'''(set-logic QF_LIA)
(declare-const c Int)
(declare-const a Int)
(declare-const w Int)
(declare-const fee Int)
(assert (and (<= {CAPS.start} c) (< c {CAPS.stop})))
'''
    for var, size in [('a', SMALL), ('w', WALLET)]:
        base += f'''(assert (and (<= 0 {var}) (<= {var} {STOCK})
 (<= (+ {size} (* {UNIT} {var})) c)
 (or (= {var} {STOCK}) (> (+ {size} (* {UNIT} (+ {var} 1))) c))))
'''
    base += f'''(define-fun threshold () Int (+ {SMALL_FEE + 1} (* {UNIT_FEE} (- a w))))
(define-fun wallet_wins () Bool (> (+ fee (* {UNIT_FEE} w)) (+ {SMALL_FEE} (* {UNIT_FEE} a))))
'''
    questions = {
        'strict_win_differs_from_threshold': ('(distinct wallet_wins (>= fee threshold))', 'unsat'),
        'unlisted_threshold': ('(and ' + ' '.join(f'(distinct threshold {q})' for q in sorted(histogram)) + ')', 'unsat')
    }
    for quote, cap in sorted(witnesses.items()):
        questions[f'quote_{quote}_at_capacity_{cap}'] = (f'(and (= c {cap}) (= threshold {quote}))', 'sat')
    script = base + ''.join(f'(push)\n(assert {expr})\n(check-sat)\n(pop)\n' for expr, _ in questions.values())
    answers = run(['z3', '-in', '-smt2'], ROOT, script.encode()).decode().split()
    require(answers == [expected for _, expected in questions.values()], f'Z3 results differ: {answers}')
    return {'strict_fee_by_number_of_capacities': dict(sorted(histogram.items())),
            'example_capacity_vB_by_fee_sat': witnesses, 'z3': dict(zip(questions, answers))}


def render_and_record(section, record):
    before = DRAFT.read_bytes()
    current = before.decode('utf-8').replace('\r\n', '\n')
    if MARKER in current:
        require(current.count(MARKER) == 1 and section in current, 'Existing archival fee section differs')
        candidate = before
    else:
        candidate = before + ('\n\n' + section + '\n').encode()
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        staged = Path(tmp) / 'archive.typ'
        # Keep the staged source beside the draft so relative Typst includes resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            sibling = Path(stream.name)
            stream.write(candidate)
        try:
            pdf = staged.with_suffix('.pdf')
            if shutil.which('typst'):
                run(['typst', 'compile', '--root', str(ROOT), str(sibling), str(pdf)], ROOT)
            else:
                import typst
                pdf.write_bytes(typst.compile(str(sibling), root=str(ROOT)))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Archival render did not produce a PDF')
            require(DRAFT.read_bytes() == before, 'Archival draft changed during verification')
            if record and before != candidate:
                shutil.copymode(DRAFT, sibling)
                os.replace(sibling, DRAFT)
        finally:
            if sibling.exists():
                sibling.unlink()
    return digest(candidate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'Public v0.1 digest mismatch')
    with tempfile.TemporaryDirectory() as tmp:
        receipts = replay(Path(tmp))
    result = verify_quotes()
    counts = result['strict_fee_by_number_of_capacities']
    rows = ' '.join(f'The wallet needs {fee:,} sat at {number} capacities.' for fee, number in counts.items())
    section = f'''{MARKER}
== Hourglass wallet fees with whole transactions

Turn 109's R6 model prices each displaced vbyte at a constant marginal rate. At 2 sat/vB, its 2,321 vB wallet needs 12,083 sat to earn strictly more for the miner than the 155 vB alternative paying 7,750 sat. Each spend consumes the full tagged-flow allowance.

In the discrete fixture the miner chooses between these same spends and has 48 independent untagged transactions available, each occupying 250 vB and paying 500 sat. Free capacity before selection ranges from 10,000 through 10,249 vB. {rows} One sat below each threshold gives equal template revenue. Enumeration covers every capacity and Z3 verifies the set of thresholds against two maximal feasible fills. These figures apply to a miner comparing the two tagged spends at the stated residual capacities. They describe template revenue and imply no confirmation deadline.'''
    archive = render_and_record(section, args.record)
    print(json.dumps({'replays': receipts, 'wallet_fixture': result, 'public_v01_sha256': PUBLIC_SHA,
                      'rendered_source_sha256': archive, 'record_requested': args.record}, indent=2))
    print('PASS repository replays, strict fee thresholds, public digest and archival render')


if __name__ == '__main__':
    main()
