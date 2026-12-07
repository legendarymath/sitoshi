"""SIT-BIP-0002 wallet draft. Single public-script erasure backup, revision 1.

Scope: a funded direct-root output with scriptPubKey 52 20 <32-byte root>.
The wallet selects this backup profile outside the transaction. Inputs to restore
are the parity record, all surviving public leaf records, and the exact funding
scriptPubKey independently authenticated for the intended wallet outpoint.
Signing keys, satisfaction data, private derivation paths and wallet labels must
be backed up separately. Creating the parity record requires the complete tree's
leaf set before the loss. The parity record is sensitive wallet metadata.

Wire: uint8 leaf_count followed by one parity stripe extending to end of record.
This profile accepts 2..9 distinct (leaf_version, raw_script) pairs. Frame each
as uint8 leaf_version || raw_script || 01. Right-pad each frame with zeroes to
the longest frame and XOR the frames bytewise. Store the entire stripe, even if
its last byte is zero. The profile permits even version bytes other than 50 hex
and scripts up to 10,000 bytes. These bounds govern this wallet format.

Restore: require exactly leaf_count - 1 surviving, distinct pairs. XOR their
frames into a copy of the stripe. Strip right-hand zeroes from that result,
require its final byte to be 01, and recover the version and exact script bytes.
Require a distinct, valid recovered leaf and the original canonical stripe width.
Enumerate unordered binary trees over the completed set. A wallet may stop at
the first matching root under the TapLeaf/TapBranch hash binding assumption.
Release the recovered leaf and paths only after every path opens the exact funded
scriptPubKey. An interrupted search has an unknown outcome. An exhausted search
without a match returns no paths. This erasure profile requires a known missing
entry by count. It does not locate a silent substitution in a full descriptor.

Verification measures public script and control reconstruction on synthetic
funded outputs. It does not execute a spend or measure consensus verifier cost.
"""

import hashlib
import json
import time
from functools import lru_cache


MAX_SCRIPT = 10_000
OUTPUT_PREFIX = bytes.fromhex('5220')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def frame(record):
    version, script = record
    require(type(version) is int and 0 <= version <= 254 and version % 2 == 0 and version != 0x50, 'leaf version')
    require(type(script) is bytes and len(script) <= MAX_SCRIPT, 'raw script')
    return bytes([version]) + script + b'\x01'


def xor_into(dst, data):
    require(len(data) <= len(dst), 'surviving frame exceeds stripe')
    for i, value in enumerate(data):
        dst[i] ^= value


def backup(records):
    require(2 <= len(records) <= 9, 'leaf count')
    frames = [frame(record) for record in records]
    require(len(set(frames)) == len(frames), 'duplicate leaf')
    stripe = bytearray(max(map(len, frames)))
    for item in frames:
        xor_into(stripe, item)
    return bytes([len(records)]) + stripe


def complete_records(blob, survivors):
    require(type(blob) is bytes and 3 <= len(blob) <= MAX_SCRIPT + 3, 'record length')
    require(2 <= blob[0] <= 9 and len(survivors) == blob[0] - 1, 'expected one erasure')
    stripe = bytearray(blob[1:])
    for record in survivors:
        xor_into(stripe, frame(record))
    recovered = bytes(stripe).rstrip(b'\x00')
    require(len(recovered) >= 2 and recovered[-1] == 1, 'frame terminator')
    records = list(survivors) + [(recovered[0], recovered[1:-1])]
    require(backup(records) == blob, 'noncanonical stripe')
    return tuple(sorted(records))


def tag_prefix(name):
    digest = hashlib.sha256(name).digest()
    return digest + digest


LEAF = tag_prefix(b'TapLeaf')
BRANCH = tag_prefix(b'TapBranch')


def leaf_hash(record):
    version, script = record
    length = len(script)
    size = bytes([length]) if length < 253 else b'\xfd' + length.to_bytes(2, 'little')
    return hashlib.sha256(LEAF + bytes([version]) + size + script).digest()


def branch(a, b):
    children = a + b if a <= b else b + a
    return hashlib.sha256(BRANCH + children).digest()


def paths_for_shape(records, shape):
    if isinstance(shape, int):
        record = records[shape]
        return leaf_hash(record), {record: bytes([record[0]])}
    left, lp = paths_for_shape(records, shape[0])
    right, rp = paths_for_shape(records, shape[1])
    paths = {record: path + right for record, path in lp.items()}
    paths.update({record: path + left for record, path in rp.items()})
    return branch(left, right), paths


def opens(record, control, output):
    if not control or control[0] != record[0] or (len(control) - 1) % 32:
        return False
    current = leaf_hash(record)
    for i in range(1, len(control), 32):
        current = branch(current, control[i:i + 32])
    return OUTPUT_PREFIX + current == output


def search(records, output):
    require(type(output) is bytes and len(output) == 34 and output.startswith(OUTPUT_PREFIX), 'funding script')
    leaves = tuple(map(leaf_hash, records))
    require(len(set(leaves)) == len(records), 'ambiguous leaf digests')

    @lru_cache(maxsize=None)
    def small(mask):
        return tuple(generate(mask))

    def generate(mask):
        if mask & (mask - 1) == 0:
            index = mask.bit_length() - 1
            yield leaves[index], index
            return
        anchor = mask & -mask
        subset = (mask - 1) & mask
        while subset:
            if subset & anchor:
                a, b = subset, mask ^ subset
                if a.bit_count() < b.bit_count():
                    a, b = b, a
                # The smaller child has at most four leaves in this profile.
                right_options = small(b)
                for left, left_shape in generate(a):
                    for right, right_shape in right_options:
                        yield branch(left, right), (left_shape, right_shape)
            subset = (subset - 1) & mask

    checked = 0
    try:
        for digest, shape in generate((1 << len(records)) - 1):
            checked += 1
            if digest != output[2:]:
                continue
            root, paths = paths_for_shape(records, shape)
            require(OUTPUT_PREFIX + root == output and len(paths) == len(records), 'incomplete candidate')
            require(all(opens(record, path, output) for record, path in paths.items()), 'path check')
            return paths, checked
        return {}, checked
    finally:
        small.cache_clear()


def restore(blob, survivors, output):
    return search(complete_records(blob, survivors), output)


def fixture_oracle(records, shape):
    # Build original controls top-down with a separately implemented hash encoder.
    def tagged(name, message):
        prefix = hashlib.sha256(name.encode('ascii')).digest()
        return hashlib.sha256(prefix * 2 + message).digest()

    def digest(node):
        if isinstance(node, int):
            v, script = records[node]
            n = len(script)
            prefix = bytes([n]) if n <= 252 else bytes([253, n & 255, n >> 8])
            return tagged('TapLeaf', bytes([v]) + prefix + script)
        return tagged('TapBranch', b''.join(sorted(digest(child) for child in node)))

    paths = {}

    def descend(node, ancestors):
        if isinstance(node, int):
            record = records[node]
            paths[record] = bytes([record[0]]) + b''.join(reversed(ancestors))
            return
        a, b = node
        descend(a, ancestors + [digest(b)])
        descend(b, ancestors + [digest(a)])

    descend(shape, [])
    return OUTPUT_PREFIX + digest(shape), paths


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError('invalid input accepted')


def fixture_scripts():
    # OP_NOP padding followed by OP_SHA256 PUSH32 <commitment> OP_EQUAL.
    records = []
    for i, size in enumerate((35, 36, 38, 44, 58, 81, 144, 252, 253)):
        commitment = hashlib.sha256(bytes([i])).digest()
        script = b'\x61' * (size - 35) + b'\xa8\x20' + commitment + b'\x87'
        records.append((0xc0, script))
    return records


def main():
    # Fixed byte-level vector with a trailing zero in a script and a zero at
    # the end of the stripe. Dropping trailing zeroes from the stripe is invalid.
    pair = [(0xc0, b'\x01\x00'), (0xc2, b'\x00\x01')]
    vector = bytes.fromhex('0202010100')
    require(backup(pair) == vector, 'wire vector')
    for record in pair:
        require(complete_records(vector, [record]) == tuple(sorted(pair)), 'wire recovery')
    reject(complete_records, vector + b'\x00', pair[:1])
    reject(complete_records, vector[:-1], pair[:1])
    reject(complete_records, vector, pair)
    reject(backup, [pair[0], pair[0]])
    edges = [(0xc0, b''), (0xc2, b'\x01\x00\x00'), (0xc0, bytes(MAX_SCRIPT))]
    for index in range(len(edges)):
        require(complete_records(backup(edges), edges[:index] + edges[index + 1:]) == tuple(sorted(edges)), 'edge framing')
    records = fixture_scripts()
    blob = backup(records)
    shapes = {
        'forked': (((0, 1), (2, 3)), ((4, 5), (6, (7, 8)))),
        'deep': (0, (1, (2, (3, (4, (5, (6, (7, 8))))))))
    }
    rows = []
    for name, shape in shapes.items():
        output, expected = fixture_oracle(records, shape)
        recovered_sets = set()
        for i in range(len(records)):
            survivors = list(reversed(records[:i] + records[i + 1:]))
            recovered_sets.add(complete_records(blob, survivors))
        require(recovered_sets == {tuple(sorted(records))}, 'erasure did not reproduce descriptor')
        # Every erasure supplied exactly the same bytes to the deterministic
        # tree search. Run that search once per funded root.
        start = time.process_time()
        paths, checked = restore(blob, records[:-1], output)
        seconds = time.process_time() - start
        require(paths == expected and len(paths) == 9, 'funded control mismatch')
        rows.append({'tree': name, 'erasure_positions_checked': len(records), 'distinct_completed_sets': len(recovered_sets), 'exact_controls': len(paths), 'tree_candidates_checked': checked, 'restore_cpu_s': seconds})
    # A changed parity byte can decode to another well-framed, distinct script.
    # Only the independently authenticated output authorizes returning paths.
    short = records[:7]
    output, _ = fixture_oracle(short, (((0, 1), (2, 3)), ((4, 5), 6)))
    altered = bytearray(backup(short))
    altered[2] ^= 1
    require(complete_records(bytes(altered), short[:-1]) != tuple(sorted(short)), 'mutation ineffective')
    paths, checked = restore(bytes(altered), short[:-1], output)
    require(not paths and checked == 10395, 'bad stripe reached funded output or search incomplete')
    reject(restore, backup(short), short[:-1], b'\x51' + output[1:])
    print(json.dumps({'schema': 'sitoshi-wallet-descriptor-erasure/1', 'status': 'passed', 'parity_record_B': len(blob), 'longest_raw_script_B': max(len(s) for _, s in records), 'funded_fixtures': rows, 'altered_stripe_exhausted_candidates': checked, 'altered_stripe_paths_returned': len(paths), 'scope': 'Public leaf records and direct-root controls. One known erasure. Independently authenticated funding output assumed. No signing keys, spend execution or physical verifier measurements.'}, sort_keys=True))


if __name__ == '__main__':
    main()
