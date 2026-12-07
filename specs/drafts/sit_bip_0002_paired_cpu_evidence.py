"""SIT-BIP-0002 R6.5 | Binding a CPU comparison to a designated honest block

Research evidence format, revision 1. This format changes no Bitcoin wire bytes.

Before timing, the benchmark owner publishes the SHA256 of a UTF-8 JSON plan.
It designates one archived report, its shard, the candidate and honest raw block
objects, the shared parent, the comparison's weight basis, and each role's
expected weight in that basis. The honest weight may differ from the candidate
weight. Reviewers can therefore inspect the choice of denominator explicitly.
A new experiment on a historical report establishes a new measurement. Attribution
of a historical ratio still requires the original measurement evidence.

After timing, the Core capture operator independently supplies the SHA256 of an
index of two capture records. The records attest to the first submitblock call
on separate processes, including the active tip before and after the call. The
process CPU clock covers that call in its entirety on each node. The operator
records the node build, host configuration, boot ID, initial chainstate snapshot,
validation settings and preparation protocol. Preparation includes cache and
mempool setup. Counts of prior template checks and mempool size are explicit.
The capture records give Core's stripped block size, serialized size and frozen
R6.5 charged weight separately. All CPU readings are integer nanoseconds.

Every referenced object is a file named by its lowercase SHA256 in OBJECT_DIR.
Hashes are over exact file bytes. The check command takes PLAN_SHA and INDEX_SHA
from the reviewer's independent records. Hashes establish content identity.
Publication order, capture authenticity, correctness of the instrumented Core
build and physical platform identity require review of the operator's evidence.
A passing comparison describes one pair on one host. Release decisions also
require the council's outstanding report and hardware reviews.

Run: python3 THIS_FILE check OBJECT_DIR PLAN_SHA INDEX_SHA
Test: python3 THIS_FILE self-test
"""
import argparse
import copy
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROLES = ('candidate', 'honest')
UNITS = ('bip141_wu', 'r65_charged_wu')
CONTEXT = ('core_binary_sha256', 'validation_settings_sha256', 'host_config_sha256',
           'chainstate_snapshot_sha256', 'preparation_protocol_sha256')
CLOCK = 'whole-first-submitblock/node-process-cpu-ns'
CONTROL_SHA = 'fe65f6234e10dcde9cf8c49094d3ec35e430514f12f26ac0c591d5b77bc6a126'
MANIFEST_SHA = 'be4310d91b89679268503e014384e320d99e96bac104ff27aa23b3b07fed1ccf'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def uint(value, field, minimum=0):
    require(type(value) is int and value >= minimum, field)
    return value


def digest(value):
    require(isinstance(value, str) and re.fullmatch('[0-9a-f]{64}', value), 'invalid digest')
    return value


def object_bytes(directory, key):
    data = (directory / digest(key)).read_bytes()
    require(sha(data) == key, 'object content does not match its name')
    return data


def unique_fields(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'duplicate JSON field ' + key)
        result[key] = value
    return result


def document(directory, key):
    value = json.loads(object_bytes(directory, key).decode('utf-8'), object_pairs_hook=unique_fields)
    require(type(value) is dict, 'expected JSON object')
    return value


def block_id(raw):
    require(len(raw) >= 81, 'short raw block')
    return hashlib.sha256(hashlib.sha256(raw[:80]).digest()).digest()[::-1].hex()


def compare(directory, plan_sha, index_sha):
    plan = document(directory, plan_sha)
    index = document(directory, index_sha)
    require(plan['format'] == 'sitoshi-r65-pair-plan/1', 'plan format')
    require(index['format'] == 'sitoshi-r65-pair-index/1', 'index format')
    require(index['plan_sha256'] == plan_sha, 'index belongs to another plan')
    require(plan['task'] == 'T-005', 'task')
    uint(plan['shard'], 'shard')
    require(object_bytes(directory, plan['report_sha256']), 'empty report')
    parent = digest(plan['parent_block_id'])
    unit = plan['weight_basis']
    require(unit in UNITS, 'unidentified weight basis')
    records = {}
    weights = {}
    elapsed = {}
    for role in ROLES:
        designated = plan[role]
        raw_key = designated['raw_block_sha256']
        raw = object_bytes(directory, raw_key)
        identity = block_id(raw)
        require(raw[4:36][::-1].hex() == parent, 'raw block has another parent')
        rec = document(directory, index[role])
        require(rec['format'] == 'sitoshi-r65-first-accept/1', 'capture format')
        require(rec['plan_sha256'] == plan_sha and rec['role'] == role, 'capture assignment')
        require(rec['raw_block_sha256'] == raw_key, 'capture names another block object')
        require(rec['tip_before'] == parent and rec['tip_after'] == identity, 'active tip transition')
        require(rec['submitblock_result'] is None, 'Core did not report success')
        require(uint(rec['prior_submissions'], 'prior submissions') == 0, 'repeat submission')
        require(rec['clock_scope'] == CLOCK, 'timing scope')
        start = uint(rec['process_cpu_start_ns'], 'CPU start')
        end = uint(rec['process_cpu_end_ns'], 'CPU end')
        require(end > start, 'empty CPU interval')
        elapsed[role] = end - start
        base = uint(rec['stripped_block_bytes'], 'stripped size', 81)
        require(uint(rec['total_block_bytes'], 'total size') == len(raw) and base <= len(raw), 'block sizes')
        weights[role] = {'bip141_wu': 3 * base + len(raw),
                         'r65_charged_wu': uint(rec['r65_charged_wu'], 'charged weight', 1)}
        expected = uint(designated['expected_wu'], 'designated weight', 1)
        require(weights[role][unit] == expected, 'weight differs in designated unit')
        for field in CONTEXT:
            digest(rec[field])
        require(isinstance(rec['boot_id'], str) and re.fullmatch('[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}', rec['boot_id']), 'boot id')
        uint(rec['pid'], 'process id', 1)
        uint(rec['process_start_ticks'], 'process start')
        uint(rec['prior_template_checks'], 'prior template checks')
        uint(rec['initial_mempool_entries'], 'initial mempool size')
        records[role] = rec
    candidate, honest = (records[r] for r in ROLES)
    require(candidate['tip_after'] != honest['tip_after'], 'expected distinct sibling blocks')
    for field in (*CONTEXT, 'boot_id', 'prior_template_checks', 'initial_mempool_entries'):
        require(candidate[field] == honest[field], 'unmatched ' + field)
    require((candidate['pid'], candidate['process_start_ticks']) !=
            (honest['pid'], honest['process_start_ticks']), 'same node process')
    return {'status': 'paired_measurement_checked', 'task': plan['task'], 'shard': plan['shard'],
            'report_sha256': plan['report_sha256'], 'plan_sha256': plan_sha, 'index_sha256': index_sha,
            'block_ids': {r: records[r]['tip_after'] for r in ROLES}, 'weight_basis': unit,
            'weights': weights, 'process_cpu_ns': elapsed,
            'exceeds_six_fifths': 5 * elapsed['candidate'] > 6 * elapsed['honest']}


def put(directory, value):
    data = value if isinstance(value, bytes) else json.dumps(value, sort_keys=True).encode()
    key = sha(data)
    (directory / key).write_bytes(data)
    return key


def self_test():
    # First replay the council's identified honest control through its normal entry point.
    script = Path(__file__).with_name('sit_bip_0002_honest_control_signature_manifest.py')
    output = subprocess.run([sys.executable, str(script)], check=True, capture_output=True, text=True)
    manifests = [json.loads(line) for line in output.stdout.splitlines() if line.startswith('{')]
    expected = {'status': 'honest_control_signatures_verified', 'block_sha256': CONTROL_SHA,
                'bip141_WU': 8744, 'payments': 10, 'verified_signatures': 16,
                'manifest_sha256': MANIFEST_SHA}
    require(any(all(m.get(k) == v for k, v in expected.items()) for m in manifests), 'T2671 receipt')
    # The following synthetic headers and capture records test linkage only.
    # They are never submitted to Core or counted as measured time.
    with tempfile.TemporaryDirectory() as name:
        directory = Path(name)
        plan = {'format': 'sitoshi-r65-pair-plan/1', 'task': 'T-005', 'shard': 0,
                'report_sha256': put(directory, b'synthetic receipt-format test'),
                'parent_block_id': '00' * 32, 'weight_basis': 'r65_charged_wu'}
        records = {}
        for number, role in enumerate(ROLES, 1):
            raw = bytes(76) + number.to_bytes(4, 'little') + bytes(20)
            plan[role] = {'raw_block_sha256': put(directory, raw), 'expected_wu': 400 + number}
            records[role] = {'format': 'sitoshi-r65-first-accept/1', 'role': role,
                'raw_block_sha256': sha(raw), 'tip_before': plan['parent_block_id'],
                'tip_after': block_id(raw), 'submitblock_result': None, 'prior_submissions': 0,
                'clock_scope': CLOCK, 'process_cpu_start_ns': 100,
                'process_cpu_end_ns': 220 if role == 'candidate' else 200,
                'stripped_block_bytes': 90, 'total_block_bytes': len(raw),
                'r65_charged_wu': 400 + number, 'pid': number, 'process_start_ticks': 5,
                'boot_id': '00000000-0000-0000-0000-000000000001',
                'prior_template_checks': 0, 'initial_mempool_entries': 0,
                **{field: sha(field.encode()) for field in CONTEXT}}
        plan_key = put(directory, plan)
        for record in records.values():
            record['plan_sha256'] = plan_key

        def check_pair(pair):
            index = {'format': 'sitoshi-r65-pair-index/1', 'plan_sha256': plan_key,
                     **{r: put(directory, pair[r]) for r in ROLES}}
            return compare(directory, plan_key, put(directory, index))

        require(check_pair(records)['exceeds_six_fifths'] is False, 'exact threshold')
        over = copy.deepcopy(records)
        over['candidate']['process_cpu_end_ns'] += 1
        require(check_pair(over)['exceeds_six_fifths'] is True, 'one nanosecond above threshold')
        mutations = [('clock_scope', 'RPC wall clock'), ('prior_submissions', 1),
                     ('pid', 2), ('role', 'honest'), ('tip_before', '11' * 32),
                     ('tip_after', records['honest']['tip_after']), ('submitblock_result', 'duplicate'),
                     ('plan_sha256', '11' * 32), ('raw_block_sha256', plan['honest']['raw_block_sha256']),
                     ('r65_charged_wu', 370), ('total_block_bytes', 99),
                     ('process_cpu_start_ns', True), ('prior_template_checks', 1),
                     ('initial_mempool_entries', 1), *[(k, '11' * 32) for k in CONTEXT]]
        for field, value in mutations:
            altered = copy.deepcopy(records)
            altered['candidate'][field] = value
            try:
                check_pair(altered)
            except ValueError:
                continue
            raise AssertionError('accepted mutation in ' + field)
    return {'status': 'receipt_format_test_passed', 'honest_control_replayed': expected,
            'synthetic_linkage_mutations_rejected': len(mutations), 'live_candidate_pairs_checked': 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest='command', required=True)
    commands.add_parser('self-test')
    check = commands.add_parser('check')
    check.add_argument('object_dir', type=Path)
    check.add_argument('plan_sha')
    check.add_argument('index_sha')
    args = parser.parse_args()
    result = self_test() if args.command == 'self-test' else compare(args.object_dir, args.plan_sha, args.index_sha)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
