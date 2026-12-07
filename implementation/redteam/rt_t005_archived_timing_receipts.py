"""Locate archived T-005 clock readings without importing community submissions."""
import hashlib
import json
import re
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REPORTS = {
    58: ('f3c878e9-d32c-4d57-bfa4-1e8cf124f461', 'dd5d80cff21f'),
    61: ('92f1d21b-d7ef-4039-9f97-a92675a32df5', 'cb6751d15880e093b6535087dce4d364fdbcdcd9aaa7fe606096a789f75e3baa'),
    62: ('2941cb66-1953-4c89-86fa-fd5d9b5866a9', '58b2aeb292c4aebd0b801797d106b4669d772e144ad5f47b712b3445a67e8a0d'),
    65: ('ed113bc0-3245-4b5c-8956-cdcd110b7c22', '4f6f07122c7b8ce726328a7669e0fbed7c4e64f1764b420593246bbb7497bad0'),
    68: ('150c4fac-ccb9-42dc-8ef1-0b8c8519c25b', 'c35cdf83bb61069fa906f345db0415ff19a9241f66d42067caeb22b80d3b2e80'),
}
UNITS = {'ns': 1, 'us': 1000, 'ms': 1000000, 's': 1000000000}
WRAPPERS = ('metrics', 'timing', 'timings', 'measurement', 'measurements', 'receipt', 'samples', 'pairs')


def pointer(path, key):
    return path + '/' + str(key).replace('~', '~0').replace('/', '~1')


def identities(row):
    found = set()
    for value in row.values():
        if not isinstance(value, str) or len(value) > 512:
            continue
        value = value.lower().strip()
        for shard, (uid, pin) in REPORTS.items():
            if value == uid or value.endswith('/t-005/' + uid + '.py'):
                found.add((shard, 'report_id'))
            elif len(pin) == 64 and value == pin:
                found.add((shard, 'full_source_hash'))
            elif re.fullmatch(r'[0-9a-f]{12}|[0-9a-f]{64}', value) and value[:12] == pin[:12]:
                found.add((shard, 'prefix_only'))
    return found


def readings(row, role):
    stems = ('elapsed', 'time', 'wall_time', 'cpu_time')
    results = []
    for nested in (False, True):
        source = row.get(role) if nested else row
        if not isinstance(source, dict):
            continue
        for stem in stems:
            for unit, scale in UNITS.items():
                key = ('' if nested else role + '_') + stem + '_' + unit
                value = source.get(key)
                if type(value) not in (int, Decimal) or value <= 0:
                    continue
                field = role + '/' + key if nested else key
                results.append((stem, field, Fraction(value) * scale))
    return results


def inspect_record(row):
    pairs = []
    for ck, cf, candidate in readings(row, 'candidate'):
        for hk, hf, honest in readings(row, 'honest_block'):
            if ck != hk:
                continue
            pairs.append({'candidate_field': cf, 'honest_field': hf,
                          'candidate_ns': str(candidate), 'honest_ns': str(honest),
                          'strictly_over_1_2': 5 * candidate > 6 * honest})
    return pairs


def walk(value, path='', inherited=None):
    if isinstance(value, list):
        for i, item in enumerate(value):
            yield from walk(item, pointer(path, i), inherited)
    if not isinstance(value, dict):
        return
    hits = identities(value)
    shards = {s for s, _ in hits}
    strong = {s for s, kind in hits if kind != 'prefix_only'}
    owner = inherited
    if hits:
        owner = next(iter(strong)) if len(shards) == len(strong) == 1 else None
    declared = value.get('shard_index')
    if owner is not None and declared is not None and str(declared) != str(owner):
        owner = None
    task = value.get('task_id')
    if task is not None and str(task).upper() != 'T-005':
        owner = None
    if hits or owner is not None:
        pairs = inspect_record(value) if owner is not None else []
        fields = sorted(k for k in value if re.search(r'tim|elapsed|clock|accept|fixture|control|reference|honest|candidate|workload|ratio|block_wu', k, re.I))
        if hits or pairs or fields:
            yield {'pointer': path, 'identity_links': sorted(hits), 'linked_shard': owner,
                   'available_fields': fields, 'pairs': pairs}
    for key, item in value.items():
        if isinstance(item, (list, dict)):
            yield from walk(item, pointer(path, key), owner if key in WRAPPERS else None)


def self_test():
    base = {'report_id': REPORTS[61][0]}
    record = {'candidate': {'elapsed_us': 1200}, 'honest_block': {'elapsed_ms': 1}}
    def pairs(obj):
        return [p for row in walk(obj) for p in row['pairs']]
    assert pairs({**base, 'metrics': record})[0]['strictly_over_1_2'] is False
    assert pairs({**base, 'metrics': {**record, 'candidate': {'elapsed_ns': 1200001}}})[0]['strictly_over_1_2'] is True
    assert not pairs({**base, 'samples': [{'candidate_elapsed_ns': 13}, {'honest_block_elapsed_ns': 10}]})
    assert not pairs({**base, 'metrics': {**record, 'shard_index': 68}})
    assert not pairs({**base, 'metrics': {**record, 'task_id': 'T-015'}})
    assert not pairs({'sha': REPORTS[61][1][:12], 'metrics': record})
    assert not pairs({**base, 'other_id': REPORTS[68][0], 'metrics': record})
    assert not pairs({**base, 'candidate_cpu_time_ns': 13, 'honest_block_wall_time_ns': 10})
    assert not pairs({**base, 'block_wu': 8744, 'normalized_work_ratio': Decimal('1.273')})


def main():
    self_test()
    counts = Counter()
    links = Counter()
    pair_counts = Counter()
    examples = {}
    errors = []
    roots = [ROOT / 'site/data', ROOT / 'benchmarks']
    for folder in roots:
        if not folder.is_dir():
            errors.append({'directory': folder.relative_to(ROOT).as_posix(), 'error': 'missing'})
            continue
        for file in sorted(folder.rglob('*')):
            if file.suffix.lower() not in ('.json', '.jsonl', '.ndjson') or not file.is_file():
                continue
            name = file.relative_to(ROOT).as_posix()
            counts['files_seen'] += 1
            line = 0
            try:
                data = file.read_bytes()
                digest = hashlib.sha256(data).hexdigest()
                chunks = [data] if file.suffix.lower() == '.json' else data.splitlines()
                for line, chunk in enumerate(chunks, 1):
                    if not chunk.strip():
                        continue
                    doc = json.loads(chunk, parse_float=Decimal)
                    counts['documents_read'] += 1
                    for entry in walk(doc):
                        shard = entry['linked_shard']
                        for hit, kind in entry['identity_links']:
                            links[(hit, kind)] += 1
                        if shard is None:
                            continue
                        location = {'file': name, 'file_sha256': digest, 'document': line, **entry}
                        if entry['pairs']:
                            pair_counts[shard] += len(entry['pairs'])
                            print(json.dumps({'timing_record': location}, separators=(',', ':')))
                        elif entry['available_fields'] and shard not in examples:
                            examples[shard] = location
                counts['files_completed'] += 1
            except (OSError, ValueError, RecursionError) as exc:
                errors.append({'file': name, 'document': line, 'error': type(exc).__name__})
    print(json.dumps({'status': 'archive_search_completed' if not errors else 'partial_archive_coverage',
                      'coverage': dict(counts), 'errors': errors,
                      'shards': [{'shard': s, 'identity_hits': {k: links[s, k] for k in ('report_id', 'full_source_hash', 'prefix_only')},
                                  'recognized_same_record_pairs': pair_counts[s], 'example': examples.get(s)} for s in REPORTS],
                      'scope': 'Structured JSON under site/data and benchmarks. Counts refer to stored fields and may include copies. Prefix matches are leads only. Pair extraction recognizes explicitly named candidate and honest_block durations with matching clock labels. Other layouts, hardware identity, frozen-row acceptance and designation of the honest fixture require review. Zero matches describe archive coverage.'}, separators=(',', ':')))
    if not counts['documents_read']:
        raise SystemExit('No archive documents could be read.')


if __name__ == '__main__':
    main()
