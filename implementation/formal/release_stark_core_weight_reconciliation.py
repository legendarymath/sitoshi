"""Reconcile the Core 28 carrier receipt with the fixed-frame packing model."""
import argparse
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
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
DATASET = ROOT / 'benchmarks/stark_two_stage_relay.json'
BEGIN = '// BEGIN release-editor STARK Core carrier reconciliation'
END = '// END release-editor STARK Core carrier reconciliation'
BLOCK_WU = 4_000_000

# These two complete rows are visible in the Turn 462 RunPod stdout excerpt.
# The excerpt cuts off the label of another row. Do not infer its encoding.
PUBLISHED = {
    'raw': {'transaction_bytes': 581769, 'weight_wu': 582174, 'vsize': 145544,
            'payload_bytes': 578212, 'fee_sat': 291088, 'allowed': False,
            'reject_reason': 'tx-size', 'payload_sha256':
            'e4f9d1bba4aa022db03f4a241a944f614aeac2e980d938ea15590d2b3bfb075e'},
    'empty': {'transaction_bytes': 217, 'weight_wu': 622, 'vsize': 156,
              'payload_bytes': 0, 'fee_sat': 312, 'allowed': True,
              'reject_reason': None, 'payload_sha256':
              'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'},
}
REPLAYS = {
    'migration_destination_binding_z3.py': (
        'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
        '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'),
    'release_0103_replacement_fee_z3.py': (
        '52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff',
        'b2dc9b5ab880358541d18b097e292308b351185073bb45b02da88147e03fa903'),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def row_groups(value):
    if isinstance(value, dict):
        if all(isinstance(value.get(k), dict) and 'weight_wu' in value[k] for k in PUBLISHED):
            yield value
        else:
            for child in value.values():
                yield from row_groups(child)
    elif isinstance(value, list):
        for child in value:
            yield from row_groups(child)


def read_rows():
    if not DATASET.is_file():
        return PUBLISHED, {'source': 'Turn 462 RunPod stdout excerpt', 'rows': sorted(PUBLISHED)}
    data = DATASET.read_bytes()
    groups = list(row_groups(json.loads(data)))
    require(len(groups) == 1, 'Cannot uniquely identify the Core carrier table in the saved benchmark')
    rows = {k: v for k, v in groups[0].items() if isinstance(v, dict) and 'weight_wu' in v}
    for name, expected in PUBLISHED.items():
        for field, value in expected.items():
            require(field in rows[name] and rows[name][field] == value, f'Archive mismatch: {name}.{field}')
    return rows, {'source': str(DATASET.relative_to(ROOT)), 'sha256': sha(data), 'rows': sorted(rows)}


def replay_archived_proofs():
    results = {}
    for name, (source_hash, output_hash) in REPLAYS.items():
        script = FORMAL / name
        require(sha(script.read_bytes()) == source_hash, f'Archived source changed: {name}')
        proc = subprocess.run([sys.executable, str(script)], cwd=ROOT, stdout=subprocess.PIPE,
                              check=True, timeout=90)
        require(sha(proc.stdout) == output_hash, f'Archived proof output changed: {name}')
        results[name] = {'source_sha256': source_hash, 'stdout_sha256': output_hash}
    return results


def account(name, row):
    total = row['transaction_bytes']
    weight = row['weight_wu']
    payload = row['payload_bytes']
    require(all(type(x) is int for x in (total, weight, payload)), f'Non-integer measurement: {name}')
    base, remainder = divmod(weight - total, 3)
    require(remainder == 0 and 0 < base <= total and 0 <= payload <= total - base,
            f'Inconsistent BIP141 byte counts: {name}')
    require(row['vsize'] == (weight + 3) // 4, f'Virtual size mismatch: {name}')
    require(type(row['allowed']) is bool, f'Missing Core policy decision: {name}')
    require(row['allowed'] or isinstance(row['reject_reason'], str), f'Missing refusal reason: {name}')
    count, spare = divmod(BLOCK_WU, weight)
    n = z3.Int('transaction_count')
    solver = z3.Solver()
    solver.add(n >= 0, n * weight <= BLOCK_WU)
    require(solver.check(n == count) == z3.sat, f'Floor infeasible: {name}')
    require(solver.check(n > count) == z3.unsat, f'Floor too low: {name}')
    return {'payload_bytes': payload, 'stripped_bytes': base, 'witness_bytes': total - base,
            'weight_wu': weight, 'nonpayload_wu': weight - payload, 'tx_upper_bound': count,
            'remaining_wu_before_block_overhead': spare, 'allowed': row['allowed'],
            'reject_reason': row['reject_reason']}


def reconcile(rows):
    accounts = {name: account(name, row) for name, row in rows.items()}
    raw, empty = accounts['raw'], accounts['empty']
    require(raw['stripped_bytes'] == empty['stripped_bytes'] == 135, 'Control has a different base size')
    for name in PUBLISHED:
        require(rows[name]['fee_sat'] == 2 * rows[name]['vsize'], f'Fee-rate mismatch: {name}')
    framing = raw['witness_bytes'] - empty['witness_bytes'] - raw['payload_bytes']
    modeled_weight = raw['payload_bytes'] + 721  # Turn 464 fixed-frame assumption.
    delta = raw['weight_wu'] - modeled_weight
    require(framing == 3340 and delta == empty['weight_wu'] + framing - 721 == 3241,
            'Raw carrier framing does not reconcile')
    require(BLOCK_WU // modeled_weight == raw['tx_upper_bound'] == 6, 'Raw packing count changed')
    require(raw['remaining_wu_before_block_overhead'] == 506956, 'Raw block remainder changed')
    return accounts, {'additional_witness_framing_bytes_vs_empty': framing,
                      'turn464_modeled_raw_wu': modeled_weight, 'core_minus_model_raw_wu': delta,
                      'six_carrier_remainder_delta_wu': 6 * delta}


def draft_section(accounts, source):
    table = ['#table(columns: 4, [Encoding], [Proof bytes], [Transaction WU], [Core policy],']
    for name, row in sorted(accounts.items()):
        decision = 'accepted' if row['allowed'] else row['reject_reason']
        table.append('  raw(%s), [%s], [%s], raw(%s),' % (
            json.dumps(name), format(row['payload_bytes'], ','), format(row['weight_wu'], ','),
            json.dumps(decision)))
    table.append(')')
    return '\n'.join([BEGIN, '== What Bitcoin Core weighed in the two-input STARK trial',
        'Turn 462 tested carrier admission on Core 28. Both the raw-proof transaction and the empty control paid 2 sat/vB. Each had 135 stripped bytes. The raw transaction added 578,212 proof bytes and 3,340 other witness bytes to the empty control. Core reported `tx-size` for the raw transaction and admitted the control.',
        '', 'The table uses ' + ('the saved Turn 462 benchmark.' if source.get('sha256') else 'the two fully identified rows in the Turn 462 RunPod excerpt.'),
        '', *table, '',
        'Turn 464 modeled 721 WU of fixed framing. Its raw transaction weighed 578,933 WU in that model. The serialized Core carrier weighed 582,174 WU. Six identical raw carriers leave 506,956 WU for the block header, transaction count, coinbase and other transactions. The fixed-frame model leaves 526,402 WU. Seven measured carriers exceed the block limit. These are weight bounds. Turn 462 tested mempool admission and did not mine a block of six carriers or execute a consensus STARK verifier.',
        '', 'The measured two-input prototype retains its rejected verdict. The independent sweep veto also remains open. Turn 461 proved fee conservation within one enrolled cohort. Turn 463 recorded 328,960 sat in approvals against an intended 10,280-sat allowance across enrollments. The council still requires the revised signer rule, bounded ancestry review and integrated Core replay for SIT-BIP-0102 and SIT-BIP-0103.', END])


def update_private_draft(section):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    require(text.count(BEGIN) == text.count(END) and text.count(BEGIN) <= 1, 'Ambiguous draft markers')
    newline = '\r\n' if '\r\n' in text else '\n'
    section = section.replace('\n', newline)
    if BEGIN in text:
        start = text.index(BEGIN)
        stop = text.index(END, start) + len(END)
        candidate = text[:start] + section + text[stop:]
    else:
        candidate = text + newline * 2 + section + newline
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as folder:
        # Keep the candidate source beside the real draft for relative Typst imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.core-weight-', suffix='.typ', delete=False) as out:
            tmp = Path(out.name)
        try:
            tmp.write_bytes(candidate.encode('utf-8'))
            pdf = Path(folder) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp), str(pdf)],
                           cwd=ROOT, check=True, timeout=120)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Private render failed')
            require(DRAFT.read_bytes() == original, 'Draft changed during private build')
            if candidate == text:
                return 'already current'
            shutil.copymode(DRAFT, tmp)
            os.replace(tmp, DRAFT)
            return 'updated'
        finally:
            tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    rows, source = read_rows()
    accounts, comparison = reconcile(rows)
    replays = replay_archived_proofs()
    private = update_private_draft(draft_section(accounts, source)) if args.update_draft else 'check only'
    print(json.dumps({'schema': 'sitoshi/release/stark-core-weight-reconciliation/1',
                      'core_measurements': source, 'accounts': accounts, 'comparison': comparison,
                      'z3_version': z3.get_version_string(), 'archived_proof_replays': replays,
                      'private_draft': private, 'public_release_requested': False,
                      'scope': 'Reconciles archived Core measurements. Packing includes transaction weight only.'},
                     sort_keys=True))


if __name__ == '__main__':
    main()
