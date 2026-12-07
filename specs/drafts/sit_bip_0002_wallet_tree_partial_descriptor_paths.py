"""SIT-BIP-0002 wallet recovery draft | Partial public descriptor, one control block

For a wallet that funded a direct 32-byte script-tree root, the input to recovery
is the exact scriptPubKey from the independently authenticated intended outpoint.
The wallet supplies its surviving public scripts. A backup, cosigner, or earlier
spend of the same tree may supply a script and its control block. The supplier
need not be trusted. A previous spend is useful only if the proof opens the
current funding commitment. The wallet must still hold the spending credentials.

This bounded profile covers at most nine distinct scripts, leaf version 0xc0,
and a scriptPubKey of 0x52 0x20 followed by the root. Its control item is the
single byte 0xc0 followed by zero to eight 32-byte hashes, nearest sibling first.
CompactSize framing of the enclosing witness item is outside this function.

First verify the supplied path for a surviving script. At level j, let A be the
running digest immediately before combining it with sibling S[j]. If a subtree
built from surviving scripts hashes to S[j], each of its leaf paths extends by
A followed by S[j+1:] to reach the funded root. An opaque sibling does not stop
other levels from being opened. Verify every resulting control independently
against the funded output before returning the map. The missing script, signing
keys and previously unseen hashes inside an opaque sibling are outside the
recovery result. This is a wallet procedure and adds no consensus or wire fields.
"""

import hashlib
import json
from collections import Counter
from itertools import product
from time import process_time


VERSION = b'\xc0'
PROGRAM = b'\x52\x20'
MAX_LEAVES = 9


def tagged_prefix(name):
    tag = hashlib.sha256(name).digest()
    return hashlib.sha256(tag + tag)


LEAF = tagged_prefix(b'TapLeaf')
BRANCH = tagged_prefix(b'TapBranch')


def leaf_hash(script):
    n = len(script)
    if not 0 < n <= 10000:
        raise ValueError('script length outside wallet profile')
    size = bytes([n]) if n < 253 else b'\xfd' + n.to_bytes(2, 'little')
    h = LEAF.copy()
    h.update(VERSION + size + script)
    return h.digest()


def branch(a, b):
    h = BRANCH.copy()
    h.update(a + b if a < b else b + a)
    return h.digest()


def open_control(funded, script, control):
    if len(funded) != 34 or funded[:2] != PROGRAM:
        raise ValueError('unexpected funding script')
    if control[:1] != VERSION or len(control) > 257 or (len(control) - 1) % 32:
        raise ValueError('invalid control item')
    current = leaf_hash(script)
    steps = []
    for offset in range(1, len(control), 32):
        sibling = control[offset:offset + 32]
        steps.append((current, sibling))
        current = branch(current, sibling)
    if current != funded[2:]:
        raise ValueError('path does not open the funding output')
    return steps


def candidate_subtrees(scripts):
    # Each record is (root, script) or (root, (left_record, right_record)).
    # Requiring the low bit on the left visits each unordered partition once.
    table = {}
    for mask in range(1, 1 << len(scripts)):
        low = mask & -mask
        if mask == low:
            script = scripts[low.bit_length() - 1]
            records = [(leaf_hash(script), script)]
        else:
            records = []
            part = (mask - 1) & mask
            while part:
                if part & low:
                    for a, b in product(table[part], table[mask ^ part]):
                        records.append((branch(a[0], b[0]), (a, b)))
                part = (part - 1) & mask
        table[mask] = records
        yield from records


def recover(funded, scripts, anchor, control):
    if not 1 <= len(scripts) <= MAX_LEAVES or anchor not in scripts:
        raise ValueError('invalid descriptor inventory or unknown anchor')
    if len({leaf_hash(script) for script in scripts}) != len(scripts):
        raise ValueError('duplicate descriptor leaves')
    steps = open_control(funded, anchor, control)
    result = {anchor: control}
    remaining = [s for s in scripts if s != anchor]
    suffix = {}
    for j, (below, sibling) in enumerate(steps):
        suffix[sibling] = (below,) + tuple(s for _, s in steps[j + 1:])

    def publish(record, path):
        _, contents = record
        if isinstance(contents, bytes):
            item = VERSION + b''.join(path)
            open_control(funded, contents, item)
            result[contents] = item
            return
        left, right = contents
        publish(left, (right[0],) + path)
        publish(right, (left[0],) + path)

    if suffix:
        for record in candidate_subtrees(remaining):
            path = suffix.pop(record[0], None)
            if path is not None:
                publish(record, path)
            if not suffix:
                break
    return result


def reference_tree(shape, scripts):
    # Construct original controls topologically. The recovery routine receives
    # neither this topology nor the member sets used by the coverage oracle.
    if isinstance(shape, int):
        script = scripts[shape]
        return leaf_hash(script), {script: []}
    left, left_paths = reference_tree(shape[0], scripts)
    right, right_paths = reference_tree(shape[1], scripts)
    for path in left_paths.values():
        path.append((right, frozenset(right_paths)))
    for path in right_paths.values():
        path.append((left, frozenset(left_paths)))
    return branch(left, right), {**left_paths, **right_paths}


def check(value, message):
    if not value:
        raise RuntimeError(message)


def require_rejection(*args):
    try:
        recover(*args)
    except ValueError:
        return
    raise RuntimeError('invalid recovery request accepted')


def fixture_script(label):
    return b'\xa8\x20' + hashlib.sha256(label.encode()).digest() + b'\x87'


def run_fixture(name, shape):
    scripts = [fixture_script(f'public-fixture-{i}') for i in range(9)]
    root, oracle = reference_tree(shape, scripts)
    funded = PROGRAM + root
    controls = {s: VERSION + b''.join(h for h, _ in path) for s, path in oracle.items()}
    histogram = Counter()
    replacements = 0
    start = process_time()
    for anchor in scripts:
        for missing in scripts:
            if missing == anchor:
                continue
            inventory = [s for s in reversed(scripts) if s != missing]
            opaque, = [group for _, group in oracle[anchor] if missing in group]
            expected = {s: controls[s] for s in scripts if s not in opaque}
            got = recover(funded, inventory, anchor, controls[anchor])
            check(got == expected, 'coverage or original control mismatch')
            histogram[len(got)] += 1
            if anchor == scripts[0] and missing == scripts[-1]:
                wrong = inventory + [fixture_script('unrelated descriptor script')]
                check(recover(funded, wrong, anchor, controls[anchor]) == expected,
                      'replacement script changed the recoverable paths')
                replacements += 1
    anchor = scripts[0]
    item = controls[anchor]
    changed = item[:-1] + bytes([item[-1] ^ 1])
    wrong_output = funded[:-1] + bytes([funded[-1] ^ 1])
    invalid = [
        (wrong_output, scripts, anchor, item),
        (funded, scripts, anchor, changed),
        (funded, scripts, anchor, b'\xc2' + item[1:]),
        (funded, scripts, anchor, item[:-1]),
        (funded, scripts, anchor, VERSION + bytes(32 * 9)),
        (funded, scripts, scripts[1], item),
        (funded, scripts[:-1] + [anchor], anchor, item),
        (funded, scripts[1:], anchor, item),
    ]
    for args in invalid:
        require_rejection(*args)
    check(sum(histogram.values()) == 72 and replacements == 1, 'fixture coverage')
    return {'tree': name, 'missing_leaf_cases_by_paths_restored': dict(sorted(histogram.items())),
            'replacement_cases': replacements, 'invalid_requests_rejected': len(invalid),
            'test_process_cpu_s': round(process_time() - start, 6)}


def main():
    forked = (((0, 1), (2, 3)), ((4, 5), (6, (7, 8))))
    deep = 8
    for i in reversed(range(8)):
        deep = (i, deep)
    rows = [run_fixture('forked', forked), run_fixture('deep', deep)]
    check(1 in rows[1]['missing_leaf_cases_by_paths_restored'], 'opaque large sibling absent')
    check(8 in rows[1]['missing_leaf_cases_by_paths_restored'], 'single missing sibling absent')
    print(json.dumps({'schema': 'sitoshi-wallet-partial-descriptor/1', 'status': 'passed',
                      'fixtures': rows, 'scope': 'Public path recovery on synthetic funded roots. Requires one valid control for a surviving script. CPU covers the fixture tests. Physical verifier pricing remains open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
