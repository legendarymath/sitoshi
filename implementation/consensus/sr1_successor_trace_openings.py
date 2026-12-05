"""Measure the layer-zero opening section for the two-row SR-1 descriptor.

The verifier gets an expected commitment, public query sites and wire bytes.
The corpus contains canonical field encodings with production dimensions.
It supplies no SHA-512 constraint proof or whole-transcript privacy claim.
"""
import gc
import hashlib
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from pathlib import Path

P = 2013265921
G = 1 << 17                 # Four evaluation points per logical group.
STRIDE = 16                 # Multiplication by the trace-domain generator.
DRAWS = 121
SEEDS = (4201, 4202, 4203, 4204)
LAYOUTS = ('natural-flat', 'successive-flat', 'natural-selective', 'successive-selective')
U32 = struct.Struct('<I')
WORDS = struct.Struct('<44I')  # Four trace elements and four degree-ten masks.
DOMAIN = b'SR1/two-row-opening/experiment-1/'


def digest(data):
    return hashlib.sha256(data).digest()


def require(value, message):
    if not value:
        raise ValueError(message)


def position(group, layout):
    if layout.startswith('natural-'):
        return group
    return (group % STRIDE) * (G // STRIDE) + group // STRIDE


def next_group(group):
    return (group + STRIDE) % G


def corpus_leaf(group):
    raw = hashlib.shake_256(DOMAIN + b'corpus' + U32.pack(group)).digest(WORDS.size)
    return WORDS.pack(*(word % P for word in WORDS.unpack(raw)))


def leaf_hash(group, trace, mask_commitment):
    return digest(b'\x00' + U32.pack(group) + trace + mask_commitment)


def mask_hash(mask):
    return digest(b'\x02' + mask)


def branch(left, right):
    return digest(b'\x01' + left + right)


def bind(layout, root):
    return digest(DOMAIN + layout.encode('ascii') + b'\x00' + root)


def build(corpus, layout):
    selective = layout.endswith('-selective')
    leaves = [None] * G
    for group, row in enumerate(corpus):
        mask = row[16:]
        leaves[position(group, layout)] = leaf_hash(group, row[:16], mask_hash(mask) if selective else mask)
    levels = [leaves]
    while len(levels[-1]) > 1:
        prev = levels[-1]
        levels.append([branch(prev[i], prev[i + 1]) for i in range(0, len(prev), 2)])
    return levels, bind(layout, levels[-1][0])


def queries(seed, commitment=b''):
    # Each little-endian draw reduces uniformly to a 17-bit logical group.
    raw = hashlib.shake_256(DOMAIN + b'queries' + U32.pack(seed) + commitment).digest(4 * DRAWS)
    return [word % G for (word,) in struct.iter_unpack('<I', raw)]


def sites(draws):
    require(bool(draws) and all(0 <= x < G for x in draws), 'query domain')
    primary = set(draws)
    return primary, sorted(primary | {next_group(x) for x in primary})


def encode(corpus, levels, layout, draws):
    primary, opened = sites(draws)
    selective = layout.endswith('-selective')
    payload = bytearray()
    parts = {'trace': 0, 'raw_mask': 0, 'mask_digest': 0, 'merkle_frontier': 0}
    for group in opened:
        row = corpus[group]
        payload.extend(row[:16])
        parts['trace'] += 16
        if selective and group not in primary:
            payload.extend(mask_hash(row[16:]))
            parts['mask_digest'] += 32
        else:
            payload.extend(row[16:])
            parts['raw_mask'] += 160
    layer = {position(group, layout) for group in opened}
    for hashes in levels[:-1]:
        missing = sorted({i ^ 1 for i in layer} - layer)
        for i in missing:
            payload.extend(hashes[i])
        parts['merkle_frontier'] += 32 * len(missing)
        layer = {i // 2 for i in layer}
    require(sum(parts.values()) == len(payload), 'wire accounting')
    return bytes(payload), parts


def canonical(data):
    require(all(word < P for (word,) in struct.iter_unpack('<I', data)), 'field encoding')


def verify(layout, expected_root, draws, wire):
    require(layout in LAYOUTS, 'layout')
    primary, opened = sites(draws)
    offset = 0

    def take(size):
        nonlocal offset
        end = offset + size
        require(end <= len(wire), 'short opening')
        result = wire[offset:end]
        offset = end
        return result

    nodes, traces, masks = {}, {}, {}
    selective = layout.endswith('-selective')
    for group in opened:
        trace = take(16)
        canonical(trace)
        traces[group] = trace
        if selective and group not in primary:
            mask_commitment = take(32)
        else:
            mask = take(160)
            canonical(mask)
            if group in primary:
                masks[group] = mask
            mask_commitment = mask_hash(mask) if selective else mask
        nodes[position(group, layout)] = leaf_hash(group, trace, mask_commitment)
    for _ in range(G.bit_length() - 1):
        parents = {}
        for parent in sorted({i // 2 for i in nodes}):
            left, right = 2 * parent, 2 * parent + 1
            a = nodes[left] if left in nodes else take(32)
            b = nodes[right] if right in nodes else take(32)
            parents[parent] = branch(a, b)
        nodes = parents
    require(offset == len(wire), 'trailing opening bytes')
    require(bind(layout, nodes[0]) == expected_root, 'commitment mismatch')
    view = []
    for group in draws:
        following = traces[next_group(group)]
        # Crossing the last group advances to the next limb of the four-point coset.
        if group + STRIDE >= G:
            following = following[4:] + following[:4]
        view.append((traces[group], following, masks[group]))
    return view


def reference_view(corpus, draws):
    result = []
    for group in draws:
        fields = []
        for limb in range(4):
            point = (group + limb * G + STRIDE) % (4 * G)
            next_limb, logical = divmod(point, G)
            fields.append(corpus[logical][4 * next_limb:4 * next_limb + 4])
        result.append((corpus[group][:16], b''.join(fields), corpus[group][16:]))
    return result


def must_reject(layout, root, draws, wire):
    try:
        verify(layout, root, draws, wire)
    except ValueError:
        return
    raise RuntimeError('accepted altered opening')


def controls(corpus, levels, layout, root):
    draws = [G - 1, G - STRIDE, G - STRIDE - 1, 0, STRIDE, 0]
    wire, _ = encode(corpus, levels, layout, draws)
    require(verify(layout, root, draws, wire) == reference_view(corpus, draws), 'boundary view')
    # First logical group is zero and is primary, with its trace and full mask on wire.
    # Group 15 follows zero in sorted order and is a successor-only opening.
    primary, opened = sites(draws)
    require(opened[:2] == [0, 15] and 15 not in primary, 'control geometry')
    for index in (0, 16, 176 + 16, len(wire) - 1):
        changed = bytearray(wire)
        changed[index] ^= 1
        must_reject(layout, root, draws, bytes(changed))
    must_reject(layout, root, draws, U32.pack(P) + wire[4:])
    must_reject(layout, root, draws, wire[:-1])
    must_reject(layout, root, draws, wire + b'x')
    must_reject(layout, bytes(32), draws, wire)
    other = LAYOUTS[(LAYOUTS.index(layout) + 1) % len(LAYOUTS)]
    must_reject(other, root, draws, wire)


def save(data):
    output = Path(__file__).resolve().parents[2] / 'benchmarks' / 'sr1_successor_trace_openings.json'
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=output.parent, delete=False) as handle:
        tmp = Path(handle.name)
        try:
            json.dump(data, handle, indent=2, allow_nan=False)
            handle.write('\n')
        except BaseException:
            handle.close()
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, output)
    finally:
        tmp.unlink(missing_ok=True)
    return output


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'single-core affinity')
    corpus = [corpus_leaf(i) for i in range(G)]
    jobs, rows, roots = {}, [], {}
    for layout in LAYOUTS:
        levels, root = build(corpus, layout)
        roots[layout] = root.hex()
        controls(corpus, levels, layout, root)
        for seed in SEEDS:
            for mode in ('matched', 'root_bound'):
                draws = queries(seed, root if mode == 'root_bound' else b'')
                wire, parts = encode(corpus, levels, layout, draws)
                require(verify(layout, root, draws, wire) == reference_view(corpus, draws), 'query view')
                primary, opened = sites(draws)
                row = {'seed': seed, 'query_mode': mode, 'layout': layout,
                       'primary_groups': len(primary), 'successor_only_groups': len(opened) - len(primary),
                       'opening_bytes': len(wire), 'section_bytes': parts,
                       'commitment_bytes': len(root), 'wire_sha256': digest(wire).hex(), 'verify_cpu_ns': []}
                jobs[seed, mode, layout] = (root, draws, wire, row)
                rows.append(row)
        del levels
    gc.collect()
    comparisons = []
    for seed in SEEDS:
        for mode in ('matched', 'root_bound'):
            for trial in range(8):
                # Every layout runs twice in each ordinal position on the same pinned core.
                order = LAYOUTS[trial % 4:] + LAYOUTS[:trial % 4]
                for layout in order:
                    root, draws, wire, row = jobs[seed, mode, layout]
                    start = time.process_time_ns()
                    verify(layout, root, draws, wire)
                    row['verify_cpu_ns'].append(time.process_time_ns() - start)
            base = jobs[seed, mode, 'natural-flat'][3]
            for layout in LAYOUTS:
                row = jobs[seed, mode, layout][3]
                row['median_verify_cpu_ns'] = statistics.median(row['verify_cpu_ns'])
                comparisons.append({'seed': seed, 'query_mode': mode, 'layout': layout,
                                    'opening_bytes_saved_vs_natural_flat': base['opening_bytes'] - row['opening_bytes'],
                                    'median_paired_cpu_ns_saved': statistics.median(a - b for a, b in zip(base['verify_cpu_ns'], row['verify_cpu_ns']))})
    data = {'status': 'PASS', 'source_sha256': digest(Path(__file__).read_bytes()).hex(),
            'scope': 'Layer-zero opening section for a public canonical-field fixture. One root supplied separately. Timing includes parsing, hashing, canonicality and both logical row reads.',
            'query_modes': {'matched': 'Identical logical draws across layouts.', 'root_bound': 'Experimental sampler binds each layout commitment. No subsequent FRI rounds.'},
            'field_prime': P, 'domain_points': 4 * G, 'trace_stride': STRIDE, 'draws': DRAWS,
            'cpu_affinity': [cpu], 'machine': platform.machine(), 'python': platform.python_version(),
            'roots': roots, 'panels': rows, 'comparisons': comparisons}
    output = save(data)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + output.name,
                      'panels': len(rows), 'matched_successive_selective': [c for c in comparisons if c['layout'] == 'successive-selective' and c['query_mode'] == 'matched']}))


if __name__ == '__main__':
    main()
