"""Measure serialized R9-sized correlation openings using public synthetic fixtures.

Rows and challenges use little-endian bit order. Every tree sends U_i XOR W,
where U_i is its full row XOR and W is the fixture witness. Commitments and
corrections precede the challenge. This research encoding uses SHAKE256 for
seed and row expansion. It implements neither FAEST nor a recovery proof.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import struct
import subprocess
import sys
import tempfile
import time

import numpy as np


CONTEXT = b'Sitoshi SR1H public correlation fixture v1'
HEADER = struct.Struct('>4sIHH')
DATASET = Path('benchmarks/sr1h_r9_vole_opening_row_replay.json')
PROFILES = (11, 13, 16)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def xof(data, size):
    return hashlib.shake_256(data).digest(size)


def layout(bits, challenge_bits, trees):
    require(1 <= trees <= challenge_bits <= 128 and 1 <= bits <= 204150, 'profile')
    base, extra = divmod(challenge_bits, trees)
    depths = [base + int(i < extra) for i in range(trees)]
    require(max(depths) <= 12, 'tree depth')
    return HEADER.pack(b'VOC1', bits, challenge_bits, trees), (bits + 7) // 8, depths


def bounded_bytes(data, bits):
    width = (bits + 7) // 8
    raw = xof(data, width)
    tail = bits % 8
    return raw if tail == 0 else raw[:-1] + bytes([raw[-1] & ((1 << tail) - 1)])


def tree_tag(header, context, index):
    return sha(b'profile' + header + sha(context) + struct.pack('>H', index))


def children(tag, node, seed):
    pair = xof(b'branch' + tag + struct.pack('>I', node) + seed, 32)
    return pair[:16], pair[16:]


def leaves(tag, node, seed, limit):
    stack = [(node, seed)]
    while stack:
        current, value = stack.pop()
        if current >= limit:
            yield current - limit, value
        else:
            left, right = children(tag, current, value)
            stack.extend(((2 * current + 1, right), (2 * current, left)))


def leaf_values(tag, pos, seed, bits):
    label = tag + struct.pack('>I', pos) + seed
    return sha(b'leaf' + label), bounded_bytes(b'row' + label, bits)


def hidden_indices(prefix, context, depths):
    size = (sum(depths) + 7) // 8
    value = int.from_bytes(xof(b'open' + sha(context) + prefix, size), 'little')
    indices = []
    for depth in depths:
        indices.append(value & ((1 << depth) - 1))
        value >>= depth
    return indices


def opening(tag, seed, depth, hidden):
    siblings = []
    node = 1
    for shift in reversed(range(depth)):
        pair = children(tag, node, seed)
        direction = (hidden >> shift) & 1
        siblings.append(pair[1 - direction])
        seed = pair[direction]
        node = 2 * node + direction
    hidden_commit = sha(b'leaf' + tag + struct.pack('>I', hidden) + seed)
    return hidden_commit + b''.join(siblings)


def prove_fixture(bits, challenge_bits, trees, context):
    header, width, depths = layout(bits, challenge_bits, trees)
    witness = int.from_bytes(bounded_bytes(b'witness' + context + header, bits), 'little')
    prefix = bytearray(header)
    states = []
    for i, depth in enumerate(depths):
        tag = tree_tag(header, context, i)
        root = xof(b'public fixture root' + tag, 16)
        commits = bytearray()
        total = 0
        ones = [0] * depth
        for pos, seed in leaves(tag, 1, root, 1 << depth):
            commit, raw = leaf_values(tag, pos, seed, bits)
            commits.extend(commit)
            row = int.from_bytes(raw, 'little')
            total ^= row
            for bit in range(depth):
                if pos & (1 << bit):
                    ones[bit] ^= row
        prefix.extend(sha(b'tree' + tag + commits))
        prefix.extend((total ^ witness).to_bytes(width, 'little'))
        states.append((tag, root, ones))
    wire = bytearray(prefix)
    oracle = bytearray()
    for depth, hidden, (tag, root, ones) in zip(depths, hidden_indices(prefix, context, depths), states):
        wire.extend(opening(tag, root, depth, hidden))
        for bit, value in enumerate(ones):
            expected = value ^ witness if hidden & (1 << bit) else value
            oracle.extend(expected.to_bytes(width, 'little'))
    return bytes(wire), bytes(oracle)


def recover_rows(tag, bits, depth, hidden, record, expected_root):
    limit = 1 << depth
    width = (bits + 7) // 8
    rows = np.zeros((limit, width), dtype=np.uint8)
    digests = bytearray(32 * limit)
    digests[32 * hidden:32 * (hidden + 1)] = record[:32]
    node = 1
    for level in range(depth):
        direction = (hidden >> (depth - level - 1)) & 1
        offset = 32 + 16 * level
        seed = record[offset:offset + 16]
        sibling = 2 * node + (1 - direction)
        for pos, leaf_seed in leaves(tag, sibling, seed, limit):
            commit, raw = leaf_values(tag, pos, leaf_seed, bits)
            digests[32 * pos:32 * (pos + 1)] = commit
            rows[pos] = np.frombuffer(raw, dtype=np.uint8)
        node = 2 * node + direction
    require(sha(b'tree' + tag + digests) == expected_root, 'tree commitment')
    return rows


def columns(rows, depth, hidden, correction, mode):
    width = rows.shape[1]
    require(correction.shape == (width,), 'correction width')
    work = rows
    for bit in range(depth):
        hidden_bit = (hidden >> bit) & 1
        side = 1 - hidden_bit
        if mode == 'direct':
            step = 1 << bit
            selected = rows.reshape(-1, 2, step, width)[:, side, :, :]
            column = np.bitwise_xor.reduce(selected, axis=(0, 1))
        elif mode == 'fold':
            column = np.bitwise_xor.reduce(work[side::2], axis=0)
            if bit + 1 < depth:
                work = np.bitwise_xor(work[::2], work[1::2])
        else:
            raise ValueError('unknown verifier')
        require(column.shape == (width,), 'column width')
        if hidden_bit:
            column = np.bitwise_xor(column, correction)
        yield column.tobytes()


def sections(width, depths):
    return {'header': HEADER.size, 'tree_commitments': 32 * len(depths),
            'corrections': width * len(depths), 'hidden_leaf_digests': 32 * len(depths),
            'sibling_seeds': 16 * sum(depths)}


def verify(wire, bits, challenge_bits, trees, context, mode):
    header, width, depths = layout(bits, challenge_bits, trees)
    require(len(wire) == sum(sections(width, depths).values()), 'wire length')
    require(wire[:HEADER.size] == header, 'wire header')
    cursor = HEADER.size + trees * (32 + width)
    indices = hidden_indices(wire[:cursor], context, depths)
    output = bytearray()
    for i, (depth, hidden) in enumerate(zip(depths, indices)):
        start = HEADER.size + i * (32 + width)
        root = wire[start:start + 32]
        correction = np.frombuffer(wire, dtype=np.uint8, offset=start + 32, count=width)
        require(bits % 8 == 0 or int(correction[-1]) >> (bits % 8) == 0, 'correction padding')
        end = cursor + 32 + 16 * depth
        rows = recover_rows(tree_tag(header, context, i), bits, depth, hidden, wire[cursor:end], root)
        for column in columns(rows, depth, hidden, correction, mode):
            output.extend(column)
        cursor = end
    require(cursor == len(wire) and len(output) == challenge_bits * width, 'output length')
    return bytes(output)


def regression():
    comparisons = 0
    for bits in (1, 7, 8, 9, 31, 32, 33):
        header, width, _ = layout(bits, 4, 1)
        tag = tree_tag(header, CONTEXT, 0)
        root = xof(b'test' + tag, 16)
        full = [leaf_values(tag, i, seed, bits) for i, seed in leaves(tag, 1, root, 16)]
        tree = sha(b'tree' + tag + b''.join(item[0] for item in full))
        values = [int.from_bytes(item[1], 'little') for item in full]
        witness = (1 << bits) - 1
        mask = witness
        for value in values:
            mask ^= value
        correction = np.frombuffer(mask.to_bytes(width, 'little'), dtype=np.uint8)
        for hidden in range(16):
            rows = recover_rows(tag, bits, 4, hidden, opening(tag, root, 4, hidden), tree)
            for i, value in enumerate(values):
                require(int.from_bytes(rows[i].tobytes(), 'little') == (0 if i == hidden else value), 'leaf replay')
            expected = []
            for bit in range(4):
                value = witness if hidden & (1 << bit) else 0
                for i, full_row in enumerate(values):
                    if i & (1 << bit):
                        value ^= full_row
                expected.append(value.to_bytes(width, 'little'))
            for mode in ('direct', 'fold'):
                require(list(columns(rows, 4, hidden, correction, mode)) == expected, 'column replay')
                comparisons += len(expected)
    bits, k, trees = 33, 7, 2
    header, width, depths = layout(bits, k, trees)
    wire, oracle = prove_fixture(bits, k, trees, CONTEXT)
    for mode in ('direct', 'fold'):
        require(verify(wire, bits, k, trees, CONTEXT, mode) == oracle, 'five-byte round trip')
    openings_start = len(header) + trees * (32 + width)
    cases = {'truncated': (wire[:-1], CONTEXT), 'trailing': (wire + b'x', CONTEXT),
             'wrong_context': (wire, CONTEXT + b'x')}
    for name, index, delta in [('header', 0, 1), ('tree_root', len(header), 1),
                               ('padding', len(header) + 32 + width - 1, 128),
                               ('hidden_digest', openings_start, 1), ('sibling', openings_start + 32, 1)]:
        damaged = bytearray(wire)
        damaged[index] ^= delta
        cases[name] = (bytes(damaged), CONTEXT)
    rejected = {}
    for name, (data, context) in cases.items():
        try:
            verify(data, bits, k, trees, context, 'fold')
        except ValueError as exc:
            rejected[name] = str(exc)
        else:
            raise AssertionError(name)
    return {'small_column_comparisons': comparisons, 'five_byte_record_bytes': len(wire), 'rejections': rejected}


def child(args):
    wire = args.wire.read_bytes()
    start = time.thread_time_ns()
    output = verify(wire, 204150, 120, args.trees, CONTEXT, args.mode)
    elapsed = time.thread_time_ns() - start
    args.output.write_bytes(output)
    print(json.dumps({'cpu_ns': elapsed, 'affinity': sorted(os.sched_getaffinity(0))}))


def measure(trees, folder, core):
    bits, k = 204150, 120
    _, width, depths = layout(bits, k, trees)
    wire, oracle = prove_fixture(bits, k, trees, CONTEXT)
    parts = sections(width, depths)
    require(sum(parts.values()) == len(wire), 'serialized section sum')
    path = folder / 'opening.bin'
    output = folder / 'columns.bin'
    path.write_bytes(wire)
    samples = []
    for trial in range(4):
        order = ('direct', 'fold') if trial % 2 == 0 else ('fold', 'direct')
        for position, mode in enumerate(order):
            output.unlink(missing_ok=True)
            cmd = [sys.executable, str(Path(__file__).resolve()), '--wire', str(path), '--output', str(output),
                   '--trees', str(trees), '--mode', mode]
            report = json.loads(subprocess.check_output(cmd, text=True))
            require(report['affinity'] == [core], 'child affinity')
            require(output.read_bytes() == oracle, 'full prover correlation mismatch')
            samples.append({'trial': trial, 'position': position, 'mode': mode, 'cpu_ns': report['cpu_ns']})
    medians = {m: statistics.median(s['cpu_ns'] for s in samples if s['mode'] == m) / 1e6 for m in ('direct', 'fold')}
    return {'trees': trees, 'depths': depths, 'serialized_bytes': len(wire), 'sections_bytes': parts,
            'opening_sha256': sha(wire).hex(), 'checked_column_bytes_per_trial': len(oracle),
            'columns_sha256': sha(oracle).hex(), 'trials': samples, 'median_cpu_ms': medians}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--wire', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--trees', type=int, choices=PROFILES)
    parser.add_argument('--mode', choices=('direct', 'fold'))
    args = parser.parse_args()
    if args.wire is not None:
        require(args.output is not None and args.trees is not None and args.mode is not None, 'child arguments')
        child(args)
        return
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    checks = regression()
    with tempfile.TemporaryDirectory() as tmp:
        profiles = [measure(trees, Path(tmp), core) for trees in PROFILES]
    dataset = {'schema': 1, 'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
               'scope': 'Synthetic correlation openings. CPU includes parsing, challenge generation, SHAKE256 expansion, SHA256 commitment checks and column construction. File I/O and process startup are excluded. A recovery circuit, payment authorization and a proof security analysis remain open.',
               'witness_bits': 204150, 'challenge_bits': 120, 'context_hex': CONTEXT.hex(),
               'cpu': core, 'platform': platform.platform(), 'python': platform.python_version(),
               'numpy': np.__version__, 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
               'regression': checks, 'profiles': profiles}
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, mode='w', encoding='utf-8', delete=False) as handle:
        staged = Path(handle.name)
        try:
            json.dump(dataset, handle, indent=2, allow_nan=False)
            handle.write('\n')
        except BaseException:
            handle.close()
            staged.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(staged.read_text(encoding='utf-8')) == dataset, 'dataset round trip')
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET), 'sha256': sha(DATASET.read_bytes()).hex(),
                      'regression': checks, 'profiles': [{key: p[key] for key in ('trees', 'serialized_bytes', 'median_cpu_ms')} for p in profiles]}))


if __name__ == '__main__':
    main()
