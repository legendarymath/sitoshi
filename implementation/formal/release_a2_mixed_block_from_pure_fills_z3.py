"""Verify the archived A2 block figures and replay the OP_CAT payment receipt.

Run without arguments for a read-only check. --archive also compiles and installs
an idempotent addition to the archival Typst source after both checks pass.
"""
import argparse
import hashlib
import json
import os
from fractions import Fraction as F
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
PAYMENT = ROOT / 'implementation/crypto/op_cat_lamport_payment_witness.py'
BLOCK = 4_000_000
CAP = F(6, 5)
CARRIER = 2_563_861
RESERVE = F(768, 1000)
# Turn 2120 printed normalized whole-block work to six decimal places.
# Allow a full unit in the last printed place in both directions.
PRINT_UNIT = F(1, 1_000_000)
A2 = {'Falcon': (1471, '1.199399'), 'FE-1': (1641, '1.199182'),
      'ML-DSA-44': (3845, '1.198886'), 'SLH-DSA-128s': (21758, '1.193975')}
MARK = '// release-a2-pure-fills-and-op-cat-replay-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rational(value):
    return z3.RealVal(f'{value.numerator}/{value.denominator}')


def upper_decimal(value, places=9):
    scale = 10 ** places
    units = -((-value.numerator * scale) // value.denominator)
    return f'{units // scale}.{units % scale:0{places}d}'


def verify_mixtures():
    prices = [p for p, _ in A2.values()]
    counts = [BLOCK // p for p in prices]
    per_check = [(F(printed) + PRINT_UNIT) / n
                 for (_, printed), n in zip(A2.values(), counts)]
    density = max(w / p for w, p in zip(per_check, prices))
    rows = {}
    for name, price, count, work in zip(A2, prices, counts, per_check):
        require(count * price <= BLOCK < (count + 1) * price, name)
        rows[name] = {'charge_WU': price, 'pure_check_count': count,
                      'unfilled_WU': BLOCK - count * price,
                      'normalized_work_per_check_upper_exact': str(work)}
    require(2 * CARRIER > BLOCK, 'carrier multiplicity')
    results = {}
    for carriers in (0, 1):
        budget = BLOCK - carriers * CARRIER
        fixed_work = carriers * RESERVE
        bound = fixed_work + budget * density
        xs = [z3.Real(f'checks_{carriers}_{i}') for i in range(len(prices))]
        solver = z3.Solver()
        solver.add(*(x >= 0 for x in xs))
        solver.add(sum(p * x for p, x in zip(prices, xs)) <= budget)
        total = rational(fixed_work) + sum(rational(w) * x for w, x in zip(per_check, xs))
        # SAT at the relaxed boundary checks that the feasible set is populated
        # and that the bound agrees with the independently encoded solver model.
        for condition, expected in ((total > rational(CAP), z3.unsat),
                                    (total > rational(bound), z3.unsat),
                                    (total == rational(bound), z3.sat)):
            solver.push()
            solver.add(condition)
            outcome = solver.check()
            require(outcome == expected, f'{carriers} carriers: {outcome}, expected {expected}')
            solver.pop()
        require(bound < CAP, 'rounded receipt leaves insufficient headroom')
        results[str(carriers)] = {'signature_budget_WU': budget, 'upper_exact': str(bound),
                                  'upper_rounded_up': upper_decimal(bound),
                                  'above_cap': 'unsat', 'relaxed_boundary': 'sat'}
    return {'pure_fills': rows, 'carrier_counts': results}


def payment_receipt(stdout):
    decoder = json.JSONDecoder()
    for offset, char in enumerate(stdout):
        if char != '{':
            continue
        try:
            record, _ = decoder.raw_decode(stdout, offset)
        except ValueError:
            continue
        if isinstance(record, dict) and 'serialized_witness_B' in record and 'stateless_comparator' in record:
            return record
    raise RuntimeError('OP_CAT fixture did not emit its payment receipt')


def replay_payment():
    before = sha(PAYMENT)
    proc = subprocess.run([sys.executable, str(PAYMENT)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
    require(proc.returncode == 0, 'OP_CAT replay failed: ' + proc.stderr[-1500:])
    receipt = payment_receipt(proc.stdout)
    require(receipt.get('status') == 'PASS' and sha(PAYMENT) == before, 'payment replay integrity')
    stripped = receipt['stripped_tx_B']
    witness = receipt['serialized_witness_B']
    # Marker and flag are outside the serialized witness stack and count once.
    weight = 4 * stripped + 2 + witness
    expected = (82, 29572, 259, 29902, 7856)
    observed = (stripped, witness, receipt['witness_item_count'], receipt['transaction_weight_WU'],
                receipt['stateless_comparator']['signature_B'])
    require(observed == expected and weight == observed[3], f'Turn 2121 mismatch: {observed}')
    return {'source_sha256': before, 'stripped_B': stripped, 'witness_B': witness,
            'witness_items': observed[2], 'independent_weight_WU': weight,
            'detached_SLH_signature_B': observed[4]}


def section(proof, payment):
    bounds = proof['carrier_counts']
    return f'''{MARK}
== Mixed verification work under the Turn 2120 calibration

Turn 2120 proposed charges of 1,471 WU for padded Falcon-512, 1,641 WU for FE-1, 3,845 WU for ML-DSA-44 and 21,758 WU for SLH-DSA-128s. In the same order, its four single-scheme blocks used 1.199399, 1.199182, 1.198886 and 1.193975 times honest work. Each block leaves a different number of weight units unused.

The release check adds 0.000001 to each printed work figure and divides by the integer number of checks that fit at that price. Using these per-check allowances, Z3 bounds any mixture by {bounds['0']['upper_rounded_up']} times honest work. One SR-1 carrier reserves 0.768 of honest work and costs at least 2,563,861 WU. The resulting mixed-block bound is {bounds['1']['upper_rounded_up']}. Both bounds round upward and allow fractional signature counts. They assume additive work at the Turn 2120 calibration. Turn 2117 used a separate prediction model for sibling-thread load. The council still has to settle the calibration for v1.2.

== Reproducing the proposed OP_CAT payment

The Turn 2121 fixture reproduced {payment['witness_items']} witness items in {payment['witness_B']:,} bytes. The stripped transaction occupies {payment['stripped_B']} bytes. Counting the SegWit marker and flag once gives {payment['independent_weight_WU']:,} WU. The detached SLH-DSA signature on the same digest occupies {payment['detached_SLH_signature_B']:,} bytes. That comparison omits the SLH transaction envelope. The OP_CAT fixture exercises a proposed script path in a restricted interpreter. The Taproot key path, vault recovery and wallet rollback remain open.
'''


def archive(addition):
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    block = addition.replace('\n', newline).encode()
    if MARK.encode() in original:
        require(original.count(MARK.encode()) == 1 and block in original, 'existing archive section differs')
        return 'already verified in draft'
    candidate = original + (newline * 2).encode() + block
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        staging = Path(f.name)
        f.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as out:
            pdf = Path(out) / 'check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staging), str(pdf)],
                           cwd=ROOT, check=True, timeout=180)
            with pdf.open('rb') as f:
                require(f.read(5) == b'%PDF-', 'private draft compile')
        shutil.copymode(DRAFT, staging)
        require(DRAFT.read_bytes() == original, 'draft changed during compilation; rerun against current draft')
        require(sha(PUBLIC) == PUBLIC_SHA, 'public v1.1 digest changed')
        os.replace(staging, DRAFT)
    finally:
        staging.unlink(missing_ok=True)
    return 'appended after private compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(sha(PUBLIC) == PUBLIC_SHA, 'public v1.1 digest mismatch')
    proof = verify_mixtures()
    payment = replay_payment()
    archive_status = archive(section(proof, payment)) if args.archive else 'read-only check'
    print(json.dumps({'status': 'PASS', 'turn_2120_conditional_proof': proof,
                      'turn_2121_replay': payment, 'fresh_CPU_timings': False,
                      'archive': archive_status, 'public_v1_1_sha256': PUBLIC_SHA}, sort_keys=True))


if __name__ == '__main__':
    main()
