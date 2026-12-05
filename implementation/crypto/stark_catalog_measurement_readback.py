"""Prepare and test the STARK catalog size correction. The checkout is read-only."""
import copy
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CATALOG = Path('specs/proposals/catalog.json')
PROTOTYPE = Path('implementation/crypto/stark_pq_agg_proto.py')
TURN_611_SOURCE = 'e634701e8d7f03de3b3aced657321aca541355e2104d68f751a4b7cae9918b13'
PROPOSAL = 'stark-sig-aggregation'
ESTIMATE = 45_000
MEASURED = 578_212


def records(node, path=()):
    if isinstance(node, dict):
        by_key = bool(path) and path[-1] == PROPOSAL
        if by_key and node.get('id', PROPOSAL) != PROPOSAL:
            raise ValueError('catalog key and explicit proposal ID disagree')
        if (by_key or node.get('id') == PROPOSAL) and 'sig_bytes' in node:
            yield path, node
        for key, child in node.items():
            yield from records(child, path + (key,))
    elif isinstance(node, list):
        for index, child in enumerate(node):
            yield from records(child, path + (index,))


def pointer(path):
    return ''.join('/' + str(token).replace('~', '~0').replace('/', '~1') for token in path)


def plan(document):
    matches = list(records(document))
    if len(matches) != 1:
        paths = [pointer(path) for path, _ in matches]
        raise ValueError(f'expected one {PROPOSAL} row with sig_bytes, found {paths}')
    path, row = matches[0]
    size = row['sig_bytes']
    if type(size) is not int or size not in (ESTIMATE, MEASURED):
        raise ValueError(f'unrecognized sig_bytes at {pointer(path)}: {size!r}; review measurement scope')
    if size == MEASURED:
        return path, row, []
    # Array indices may move before application. A slug-keyed row lacking an
    # explicit ID uses a full-row test so a concurrent edit requires a reread.
    identity = {'op': 'test', 'path': pointer(path + ('id',)), 'value': PROPOSAL}
    if 'id' not in row:
        identity = {'op': 'test', 'path': pointer(path), 'value': copy.deepcopy(row)}
    field = pointer(path + ('sig_bytes',))
    return path, row, [identity, {'op': 'test', 'path': field, 'value': ESTIMATE},
                       {'op': 'replace', 'path': field, 'value': MEASURED}]


def preview(document, patch):
    """Exercise the emitted RFC 6902 test/replace operations on an isolated copy."""
    result = copy.deepcopy(document)
    for operation in patch:
        target = result
        parts = operation['path'].split('/')[1:]
        for index, part in enumerate(parts):
            key = part.replace('~1', '/').replace('~0', '~')
            if isinstance(target, list):
                key = int(key)
            if index + 1 < len(parts):
                target = target[key]
            elif operation['op'] == 'test':
                if target[key] != operation['value']:
                    raise ValueError('stale patch at ' + operation['path'])
            elif operation['op'] == 'replace' and key == 'sig_bytes':
                if type(target[key]) is not int:
                    raise ValueError('size field changed type')
                target[key] = operation['value']
            else:
                raise ValueError('unexpected patch operation')
    return result


def expect_refusal(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError('unsafe or ambiguous edit proceeded')


def self_test():
    target = {'id': PROPOSAL, 'status': 'REJECTED', 'sig_bytes': ESTIMATE}
    neighbor = {'id': 'other', 'sig_bytes': ESTIMATE}
    source = {'rows': [target, neighbor]}
    _, _, patch = plan(source)
    expected = copy.deepcopy(source)
    expected['rows'][0]['sig_bytes'] = MEASURED
    assert preview(source, patch) == expected
    assert plan(expected)[2] == []
    expect_refusal(lambda: preview({'rows': [neighbor, target]}, patch))
    expect_refusal(lambda: preview(expected, patch))
    expect_refusal(lambda: plan([target, target]))
    expect_refusal(lambda: plan([dict(target, sig_bytes='45000')]))
    expect_refusal(lambda: plan([dict(target, sig_bytes=527_844)]))
    changed = {'rows': [dict(target, status='UNDER_REVIEW'), neighbor]}
    assert preview(changed, patch)['rows'][0] == dict(target, status='UNDER_REVIEW', sig_bytes=MEASURED)
    keyed = {'proposals/test~1': {PROPOSAL: {'sig_bytes': ESTIMATE}}}
    _, _, keyed_patch = plan(keyed)
    assert preview(keyed, keyed_patch) == {'proposals/test~1': {PROPOSAL: {'sig_bytes': MEASURED}}}
    assert source['rows'][0]['sig_bytes'] == ESTIMATE


def main():
    self_test()
    digest = hashlib.sha256((ROOT / PROTOTYPE).read_bytes()).hexdigest()
    if digest != TURN_611_SOURCE:
        raise ValueError(f'prototype source differs from the Turn 611 receipt: {digest}')
    raw = (ROOT / CATALOG).read_bytes()
    document = json.loads(raw.decode('utf-8-sig'))
    path, row, patch = plan(document)
    projected = preview(document, patch)
    after_path, after_row, remaining = plan(projected)
    assert after_path == path and after_row == dict(row, sig_bytes=MEASURED) and not remaining
    print(json.dumps({'catalog': CATALOG.as_posix(), 'catalog_sha256': hashlib.sha256(raw).hexdigest(),
                      'row_pointer': pointer(path), 'stored_sig_bytes': row['sig_bytes'],
                      'stored_status': row.get('status'), 'measured_raw_two_input_proof_bytes': MEASURED,
                      'measurement_turn': 611, 'prototype_sha256': digest, 'patch': patch,
                      'result': 'PATCH_READY' if patch else 'ALREADY_CORRECT'}, sort_keys=True))


if __name__ == '__main__':
    main()
