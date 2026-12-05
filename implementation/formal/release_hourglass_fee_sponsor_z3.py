"""Check fee incidence under SIT-BIP-0401 R3. Pass --record to update the archival Typst draft."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CAP = 100_000_000
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION_HASH = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay_receipts(work):
    # Prior scripts can emit benchmark files. Give them their own checkout paths.
    for directory in ('implementation', 'specs/drafts', 'benchmarks'):
        shutil.copytree(ROOT / directory, work / directory, ignore=shutil.ignore_patterns('__pycache__'))

    def run(relative):
        return subprocess.check_output([sys.executable, str(work / relative)], cwd=work, timeout=150)

    migration = run('implementation/formal/migration_destination_binding_z3.py')
    encodings = {'raw': migration, 'trimmed': migration.strip(), 'one_final_lf': migration.strip() + b'\n'}
    match = next((name for name, data in encodings.items() if digest(data) == MIGRATION_HASH), None)
    require(match is not None, 'External destination-binding output differs from the Turn 94 receipt')
    output = run('specs/drafts/sit_bip_0401_r3_block_aggregate_cap.py').decode()
    decoder = json.JSONDecoder()
    r3 = None
    for offset, char in enumerate(output):
        if char != '{':
            continue
        try:
            candidate, _ = decoder.raw_decode(output, offset)
        except ValueError:
            continue
        if isinstance(candidate, dict) and 'turn85_p2tr_keypath' in candidate and 'z3' in candidate:
            r3 = candidate
            break
    require(r3 is not None, 'Missing R3 benchmark record')
    wallet = {}
    for balance, short, enough in ((2, 1, 2), (50, 49, 50)):
        for blocks, expected in ((short, 'unsat'), (enough, 'sat')):
            key = f'wallet_{balance}BTC_drained_in_{blocks}_blocks'
            wallet[key] = r3['z3'][key]
            require(wallet[key] == expected, 'R3 wallet replay changed: ' + key)
    require(r3['turn85_p2tr_keypath']['inputs'] == 17388 and r3['turn85_p2tr_keypath']['r3_valid'] is True and r3['turn85_p2tr_keypath']['flow_sat'] == 0, 'R3 witness-scope benchmark changed')
    return {'migration_stdout_sha256': MIGRATION_HASH, 'migration_digest_encoding': match, 'r3_wallet_queries': wallet, 'r3_witness_inputs_at_zero_flow': 17388}


def check_fee_rule():
    # t and c are tagged input and tagged same-script change. The recipient
    # and sponsor change use untagged scripts. All amounts are integer sats.
    declarations = '\n'.join(f'(declare-const {name} Int)' for name in ('t', 'c', 'gross', 'back', 'pay', 'fee', 'prior'))
    model = declarations + f'''
(define-fun pos ((x Int)) Int (ite (> x 0) x 0))
(define-fun room () Int (- {CAP} prior))
(define-fun net () Int (- gross back))
(define-fun debit () Int (pos (- t c)))
(define-fun fits () Bool (<= debit room))
(define-fun minimum () Int (pos (- (+ pay fee) room)))
(assert (and (>= t 0) (>= c 0) (>= gross back) (>= back 0) (>= pay 0) (>= fee 0) (>= prior 0) (>= room 0)))
(assert (= (+ t gross) (+ c pay back fee)))
'''
    cases = [
        ('value_conserving_payment_exists', 'true', 'sat'),
        ('debit_formula_disagrees', '(distinct debit (pos (- (+ pay fee) net)))', 'unsat'),
        ('net_sponsor_threshold_disagrees', '(distinct fits (>= net minimum))', 'unsat'),
        ('fully_used_block_can_accept_zero_debit', '(and (= room 0) (> pay 0) (> fee 0) (= net (+ pay fee)) fits)', 'sat'),
    ]
    rows = []
    for gross, back in ((0, 0), (10000, 9001), (10000, 9000)):
        fee = 1000
        tagged_in = 2 * CAP
        tagged_change = tagged_in + gross - CAP - back - fee
        debit = max(0, tagged_in - tagged_change)
        fits = debit <= CAP
        fixture = f'(and (= prior 0) (= t {tagged_in}) (= gross {gross}) (= back {back}) (= pay {CAP}) (= fee {fee}))'
        expected = f'(and (= c {tagged_change}) (= debit {debit}) {"fits" if fits else "(not fits)"})'
        name = f'sponsor_net_{gross - back}'
        cases.append((name + '_reachable', fixture, 'sat'))
        cases.append((name + '_different_result', f'(and {fixture} (not {expected}))', 'unsat'))
        rows.append({'sponsor_input_sat': gross, 'sponsor_change_sat': back, 'tagged_change_sat': tagged_change, 'debit_sat': debit, 'fits': fits})
    query = model + '\n'.join(f'(push)\n(assert {expr})\n(check-sat)\n(pop)' for _, expr, _ in cases)
    result = subprocess.run(['z3', '-in', '-smt2'], input=query, capture_output=True, text=True, timeout=30, check=True)
    answers = result.stdout.split()
    require(answers == [expected for _, _, expected in cases], 'Z3 result mismatch: ' + result.stdout)
    return {'z3_version': subprocess.check_output(['z3', '-version'], text=True).strip(), 'queries': dict(zip((name for name, _, _ in cases), answers)), 'fixtures': rows}


def record_draft(work, rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    marker = '// release_hourglass_fee_sponsor_z3'
    section = f'''{marker}
== Hourglass R3 fees at the withdrawal limit

R3 sums each transaction's positive decrease in tagged value. For a wallet payment to an untagged recipient, let the sponsor's contribution equal its untagged inputs less its untagged change. The wallet returns its tagged change to the eligible script. Conservation of satoshis gives a debit equal to the payment plus the fee minus the sponsor's contribution, floored at zero. The transaction fits when that debit fits in the block's remaining allowance.

With the full 100,000,000 sat allowance available, a 1 BTC payment carrying a 1,000 sat fee debits {rows[0]['debit_sat']:,} sat if the tagged wallet pays alone. A 10,000 sat sponsor input that receives 9,001 sat back leaves a debit of {rows[1]['debit_sat']:,} sat, one sat over the limit. Returning 9,000 sat leaves a debit of {rows[2]['debit_sat']:,} sat and the payment fits exactly. These are fixed-fee transaction fixtures. A wallet applying the rule must use the fee of the transaction that includes the sponsor input and change.

The integer proof covers ordinary value-conserving payments with nonnegative net sponsorship and the output roles specified above. The R3 replay also reproduced the two-block and fifty-block wallet schedules. Bitcoin Core tag persistence and Red-Team review remain open.
'''
    payload = section.encode()
    if marker.encode() in before:
        require(payload in before, 'Existing archival section differs from this receipt')
    after = before if payload in before else before.rstrip(b'\r\n') + b'\n\n' + payload
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as stream:
        candidate = Path(stream.name)
    try:
        candidate.write_bytes(after)
        pdf = work / 'archival-preview.pdf'
        if shutil.which('typst'):
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True, timeout=90)
        else:
            import typst
            typst.compile(str(candidate), output=str(pdf), root=str(ROOT))
        require(pdf.read_bytes().startswith(b'%PDF-'), 'Missing archival preview')
        require(draft.read_bytes() == before, 'Archival source changed during verification')
        if after != before:
            shutil.copymode(draft, candidate)
            os.replace(candidate, draft)
    finally:
        if candidate.exists():
            candidate.unlink()
    return digest(after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
    require(digest(public.read_bytes()) == PUBLIC_HASH, 'Public v0.1 digest mismatch')
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        receipt = {'public_v01_sha256': PUBLIC_HASH, 'replays': replay_receipts(work), 'fee_proof': check_fee_rule()}
        if args.record:
            receipt['archival_typst_sha256'] = record_draft(work, receipt['fee_proof']['fixtures'])
    print(json.dumps(receipt, indent=2))
    print('PASS R3 fee incidence, exact sponsor boundary and repository replays')


if __name__ == '__main__':
    main()
