"""Map published blind inputs to the exact corpus replayed natively in Turn 347.

Run from any directory. The report credits complete JSON records, retaining every
field and duplicate occurrence. It does not infer a verdict for a changed row.
"""

import argparse
from collections import defaultdict, deque
import gzip
import hashlib
import json
import os
from pathlib import Path
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BENCH = ROOT / 'benchmarks'
RECEIPT = BENCH / 'sit_bip_0002_native_replay_receipt.json'
REPORT = BENCH / 'sit_bip_0002_r618_native_coverage.json'
RECEIPT_PIN = 'baf7f898c07cfe36f356b0fb66910de0672a81adaf29089a32597d34d48899ae'
PINS = {
    138: 'e6443d5b8e766e74adeae29e7c8c001590b703c6ade6087f54de3430cef62d09',
    141: 'c91c9ac0bae187b92ef362a81e401c82e66152e6d2da58e0473452fb530f243a',
    149: '72487f2a12c2ef60b637896ff7e3a74bb0d2368edf6b208cc4b2e5cd7240ed34',
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'), allow_nan=False).encode('utf-8')


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f'duplicate JSON key {key!r}')
        result[key] = value
    return result


def read_bytes(path):
    if path.suffix == '.gz':
        with gzip.open(path, 'rb') as stream:
            return stream.read()
    return path.read_bytes()


def input_files():
    for directory in (ROOT / 'specs' / 'drafts', BENCH, ROOT / 'implementation' / 'redteam'):
        for path in sorted(directory.rglob('*')):
            name = path.name.lower()
            if 'answer' in name or not name.endswith(('.json', '.json.gz')):
                continue
            if any(term in name for term in ('input', 'blind', 'gate', 'corpus')) and path.is_file():
                yield path


def unpack(document, count):
    # A wrapper may carry version metadata. Only a complete array of records
    # or an ID-keyed table of records can supply the requested gate.
    candidates = []

    def visit(value, location):
        if isinstance(value, list):
            if len(value) == count and all(isinstance(row, dict) and row for row in value):
                candidates.append((location, value))
        elif isinstance(value, dict):
            if len(value) == count and all(isinstance(row, dict) and row for row in value.values()):
                rows = [{'map_key': key, 'map_value': row} for key, row in value.items()]
                candidates.append((location, rows))
            else:
                for key, child in value.items():
                    if isinstance(child, (list, dict)):
                        visit(child, location + [key])

    visit(document, [])
    if len(candidates) != 1:
        raise ValueError(f'expected one {count}-record blind input table, found {len(candidates)}')
    return candidates[0]


def locate(explicit):
    wanted = {pin: count for count, pin in PINS.items()}
    found = {}

    def inspect(path, required_count=None):
        raw = read_bytes(path)
        pin = digest(raw)
        if required_count is not None and pin != PINS[required_count]:
            raise ValueError(f'{path}: SHA-256 does not match the published {required_count}-row pin')
        count = wanted.get(pin)
        if count is not None and count not in found:
            document = json.loads(raw, object_pairs_hook=unique_keys)
            location, rows = unpack(document, count)
            found[count] = (location, rows)

    for count, path in explicit.items():
        if path is not None:
            inspect(path, count)
    for path in input_files():
        if len(found) == len(PINS):
            break
        inspect(path)
    missing = sorted({138, 141} - found.keys())
    if missing:
        raise FileNotFoundError(f'missing pinned blind input files for {missing}; pass --inputs-N with their paths')
    return found


def compare(native_rows, target_rows):
    # Compare the actual encodings for equality. The hash is a lookup aid for
    # readers of the report. A repeated target row must consume another source occurrence.
    available = defaultdict(deque)
    for index, row in enumerate(native_rows):
        available[canonical(row)].append(index)
    matches = []
    pending = []
    for index, row in enumerate(target_rows):
        record = canonical(row)
        entry = {'target_index': index, 'record_sha256': digest(record)}
        if available[record]:
            entry['native_input_index'] = available[record].popleft()
            matches.append(entry)
        else:
            pending.append(entry)
    return {
        'identical_native_records': len(matches),
        'records_without_exact_native_match': len(pending),
        'matches': matches,
        'pending': pending,
    }


def self_test():
    first = {'tx': 'aa', 'prevouts': ['bb'], 'index': 0}
    second = dict(first, index=1)
    reordered = {'index': 0, 'prevouts': ['bb'], 'tx': 'aa'}
    target = [second, reordered, first, dict(first, prevouts=['cc']), dict(first, tx='dd')]
    result = compare([first, second], target)
    if [entry['native_input_index'] for entry in result['matches']] != [1, 0]:
        raise AssertionError('order-independent matching failed')
    if [entry['target_index'] for entry in result['pending']] != [2, 3, 4]:
        raise AssertionError('duplicate, changed prevout or changed transaction received credit')
    if compare([first], [second])['identical_native_records']:
        raise AssertionError('changed input index received credit')
    if unpack({'inputs': [first, second]}, 2) != (['inputs'], [first, second]):
        raise AssertionError('wrapped input table was not recovered')
    try:
        unpack({'a': [first, second], 'b': [first, second]}, 2)
    except ValueError:
        pass
    else:
        raise AssertionError('ambiguous input table was accepted')


def publish(report):
    payload = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(dir=BENCH, mode='w', encoding='utf-8', newline='\n', delete=False) as stream:
        name = stream.name
        try:
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            stream.close()
            Path(name).unlink(missing_ok=True)
            raise
    try:
        os.replace(name, REPORT)
    finally:
        Path(name).unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for count in PINS:
        parser.add_argument(f'--inputs-{count}', type=Path)
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    self_test()
    if args.self_test:
        return
    if digest(RECEIPT.read_bytes()) != RECEIPT_PIN:
        raise ValueError('native receipt differs from the Turn 347 publication')
    files = locate({count: getattr(args, f'inputs_{count}') for count in PINS})
    native_location, native_rows = files[138]
    report = {
        'schema': 'sitoshi-native-input-coverage/1',
        'native_receipt_sha256': RECEIPT_PIN,
        'native_inputs_sha256': PINS[138],
        'native_table_path': native_location,
        'indices': 'zero-based positions in the pinned files',
        'comparison': 'Complete blind JSON records, including IDs, with one-to-one occurrence matching. A changed record receives no inherited credit.',
        'targets': {},
    }
    for count in (141, 149):
        target = {'inputs_sha256': PINS[count]}
        if count in files:
            location, rows = files[count]
            result = compare(native_rows, rows)
            if result['identical_native_records'] + result['records_without_exact_native_match'] != count:
                raise AssertionError('incomplete target accounting')
            target.update(result, status='compared', table_path=location)
        else:
            target['status'] = 'pinned_input_file_unavailable'
        report['targets'][str(count)] = target
    publish(report)
    print(json.dumps({
        'report': str(REPORT.relative_to(ROOT)),
        'report_sha256': digest(REPORT.read_bytes()),
        'targets': {count: {key: value for key, value in target.items() if key in ('status', 'identical_native_records', 'records_without_exact_native_match')} for count, target in report['targets'].items()},
    }, sort_keys=True))


if __name__ == '__main__':
    main()
