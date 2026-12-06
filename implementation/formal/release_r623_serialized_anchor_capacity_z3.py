"""Check the SLH work anchor under two funding patterns and two packing policies.

The constructed witnesses contain input counts and serialized weight components.
They establish capacity in the stated framing model. They do not execute Script,
measure CPU time, or establish relay acceptance. Run with --update-draft to add
verified results to the archival Typst source after a successful compile check.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import If, Ints, Solver, get_version_string, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
V07 = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
V07_DIGEST = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAY = ROOT / 'implementation/formal/release_r622_distinct_key_disclosure_z3.py'
BLOCK = 4_000_000
STANDARD = 400_000
REFERENCE = 8094  # Turn 1351, including the stripped input.
KEY_BYTES = 32
MARK = '// release-r623-serialized-anchor-capacity-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact_size(n):
    if n < 253:
        return 1
    if n <= 65535:
        return 3
    if n <= 0xffffffff:
        return 5
    return 9


def output_size(script_bytes):
    return 8 + compact_size(script_bytes) + script_bytes


DISCLOSURE = compact_size(KEY_BYTES) + KEY_BYTES
P2TR = output_size(34)


def coinbase_weight():
    # One four-byte BIP34 scriptSig, one P2TR payout, one witness commitment.
    coinbase_input = 36 + 1 + 4 + 4
    stripped = 4 + 1 + coinbase_input + 1 + P2TR + output_size(38) + 4
    return 4 * stripped + 2 + 1 + 1 + 32


def payment_weight(inputs, first_only):
    # One witness transaction and one P2TR output. Reference slots are tx-local.
    framing = 4 * (4 + compact_size(inputs) + 1 + P2TR + 4) + 2
    disclosures = inputs if first_only else 1
    return framing + REFERENCE * inputs + DISCLOSURE * disclosures


def named_layout(inputs, first_only, standard):
    per_tx_cap = STANDARD if standard else BLOCK
    maximum_inputs = max(n for n in range(1, BLOCK // REFERENCE + 1)
                         if payment_weight(n, first_only) <= per_tx_cap)
    full, tail = divmod(inputs, maximum_inputs)
    groups = [maximum_inputs] * full
    if tail:
        groups.append(tail)
    payments = [payment_weight(n, first_only) for n in groups]
    envelope = 4 * (80 + compact_size(1 + len(groups))) + coinbase_weight()
    return {'input_counts': groups, 'payment_WU': payments,
            'block_envelope_WU': envelope, 'total_WU': envelope + sum(payments)}


def prove_capacity(first_only, standard):
    upper = BLOCK // (REFERENCE + (DISCLOSURE if first_only else 0))
    for count in range(upper, 0, -1):
        witness = named_layout(count, first_only, standard)
        if witness['total_WU'] <= BLOCK:
            break
    else:
        raise ValueError('No feasible payment')

    # Every layout obeys these lower bounds. A relaxation suffices to rule out
    # *all* larger layouts, including uneven partitions unlike our witness.
    n, txs, wide = Ints('input_count payment_transactions wide_input_counts')
    solver = Solver()
    solver.add(n > count, txs >= 1, txs <= n, wide >= 0, wide <= txs)
    solver.add(n <= BLOCK // REFERENCE)
    # A narrow transaction holds at most 252 inputs. A wide one costs at least
    # eight extra WU for CompactSize. Using the entire block as its input cap
    # weakens the bound and therefore preserves the soundness of unsat.
    solver.add(n <= 252 * (txs - wide) + (BLOCK // REFERENCE) * wide)
    if standard:
        solver.add(wide == 0, n <= (STANDARD // REFERENCE) * txs)
    framing = payment_weight(1, False) - REFERENCE - DISCLOSURE
    key_items = n if first_only else txs
    block_envelope = coinbase_weight() + 4 * 80 + If(txs + 1 < 253, 4, 12)
    solver.add(block_envelope + framing * txs + 8 * wide
               + REFERENCE * n + DISCLOSURE * key_items <= BLOCK)
    result = solver.check()
    require(result == unsat, f'Unresolved upper bound at {count}: {result}')
    require(sum(witness['input_counts']) == count, 'Packing lost inputs')
    return {'maximum': count, 'larger_layout': str(result), **witness}


def json_reports(output):
    # The upstream script can print library messages before its JSON. Read each
    # complete object, including pretty-printed reports, without a PASS sentinel.
    decoder = json.JSONDecoder()
    pos = 0
    while True:
        start = output.find('{', pos)
        if start < 0:
            return
        try:
            report, consumed = decoder.raw_decode(output[start:])
        except ValueError:
            pos = start + 1
            continue
        yield report
        pos = start + consumed


def payment_sections(node):
    if isinstance(node, dict):
        payments = node.get('payments')
        if isinstance(payments, dict) and {'ML_R622', 'ML_v07'} <= payments.keys():
            yield payments
        for value in node.values():
            yield from payment_sections(value)
    elif isinstance(node, list):
        for value in node:
            yield from payment_sections(value)


def replay_payments():
    result = subprocess.run([sys.executable, str(REPLAY)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, check=True, timeout=180)
    sections = [section for obj in json_reports(result.stdout)
                for section in payment_sections(obj)]
    require(len(sections) == 1, 'Expected one complete Turn 1345 payment table')
    table = sections[0]
    expected = {'ML_R622': (3, 94719, 29711, 96034, 32642),
                'ML_v07': (5, 113495, 35573, 114212, 38504)}
    for name, (last, base, candidate, next_base, next_candidate) in expected.items():
        schedule = table[name]
        require(schedule['z3_disagreement'] == 'unsat', name + ' replay Z3 result')
        require(schedule['largest_key_count_at_3x'] == last, name + ' threshold')
        rows = {r['keys']: (r['baseline_WU'], r['candidate_WU'])
                for r in schedule['boundary']}
        require(rows[last] == (base, candidate), name + ' last qualifying payment')
        require(rows[last + 1] == (next_base, next_candidate), name + ' next payment')
        require(base >= 3 * candidate and next_base < 3 * next_candidate,
                name + ' threefold inequality')
    return {name: table[name]['largest_key_count_at_3x'] for name in expected}


def archive_text(results, thresholds):
    rows = []
    for policy, label in [('block', 'Block weight only'), ('standard', '400,000 WU per payment transaction')]:
        for mode, funding in [('first', 'Every input discloses'), ('shared', 'One disclosure per transaction')]:
            case = results[policy + '_' + mode]
            rows.append(f'  [{label}], [{funding}], [{case["maximum"]}], [{case["total_WU"]:,}],')
    return '\n'.join([
        MARK, '= SLH-DSA block capacity and the R6.23 work anchor', '',
        'R6.23 timed 496 SLH-DSA checks. Turn 1351 counted 8,094 WU for each reference input. The table gives the maximum number of checks for a specified payment layout. Each payment transaction has one P2TR output. A first disclosure adds a 32-byte key and its one-byte length. In the shared-key rows, distinct funded inputs use a key disclosed within their own transaction.', '',
        '#table(columns: (1.3fr, 1.4fr, auto, auto),',
        '  table.header([Payment weight limit], [Key disclosure], [Checks], [Block WU]),',
        *rows, ')', '',
        'Block weight includes the header, transaction count and a coinbase with a four-byte height script, P2TR payout, witness commitment and 32-byte witness reserved value. Each maximum has an explicit input partition. Z3 excluded every larger partition under the same assumptions. The 400,000 WU rows apply the transaction weight limit alone. Script execution, relay admission and CPU time require separate tests.', '',
        f'Turn 1345 also reproduced on the Core pod. For 32 inputs paying 33 P2TR outputs, MAYO-2 retained a threefold charged-weight saving through {thresholds["ML_R622"]} distinct keys against R6.22 ML-DSA-44 and through {thresholds["ML_v07"]} against v0.7 ML-DSA-44. In each comparison, the next distinct key took the payment below threefold.', '',
        'The council retains the adopted R6.20 carrier. R6.23 pricing and consumer-CPU validation remain under review.', ''])


def update_draft(fragment):
    before = DRAFT.read_bytes()
    addition = fragment.encode('utf-8')
    if MARK.encode() in before:
        require(addition in before, 'Existing archival section differs from verified text')
        return 'already present'
    # Compile the proposed source beside the original so relative includes work.
    # The temporary PDF is discarded. Only the draft source is installed.
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(before + b'\n\n' + addition)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(out) / 'draft-check.pdf')], cwd=ROOT, check=True)
            shutil.copymode(DRAFT, candidate)
            require(DRAFT.read_bytes() == before, 'Draft changed during compile check')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated after compile check'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(V07.read_bytes()).hexdigest()
    require(digest == V07_DIGEST, 'Published v0.7 digest mismatch')
    require(payment_weight(253, True) - payment_weight(252, True)
            == REFERENCE + DISCLOSURE + 8, 'CompactSize transition')
    require(coinbase_weight() == 616, 'Coinbase fixture framing')
    require(BLOCK // REFERENCE == 494 and BLOCK // (REFERENCE + DISCLOSURE) == 492,
            'Turn 1351 input-only capacities')
    thresholds = replay_payments()
    results = {policy + '_' + mode: prove_capacity(mode == 'first', policy == 'standard')
               for policy in ('block', 'standard') for mode in ('first', 'shared')}
    archive = update_draft(archive_text(results, thresholds)) if args.update_draft else 'check only'
    print(json.dumps({'status': 'PASS', 'v07_sha256': digest, 'z3': get_version_string(),
                      'turn1345_source_sha256': hashlib.sha256(REPLAY.read_bytes()).hexdigest(),
                      'payment_key_thresholds': thresholds, 'SLH_capacity': results,
                      'archive': archive}, sort_keys=True))


if __name__ == '__main__':
    main()
