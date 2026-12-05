"""Round-trip the shared base openings of an SR-1 split quotient.

The two wire formats use identical roots, requested leaves and authentication
paths. Roots and requested indices are public inputs to both decoders. This
fixture measures base-opening transport only. It uses deterministic public
polynomials and makes no privacy or Fiat-Shamir security claim.
"""
import argparse
import fcntl
import hashlib
import json
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2013265921
GENERATOR = 31
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
FORS = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
FORS_HASH = 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'
SPLIT = 'implementation/crypto/sr1_split_quotient_field_privacy.py'
LABELS = (b'T', b'A', b'B')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def word(value):
    return value.to_bytes(4, 'little')


def field_law():
    a, b, q = z3.Ints('share_a share_b quotient')
    canonical = [a >= 0, a < P, b >= 0, b < P, q >= 0, q < P]
    reconstructed = z3.If(q >= a, q - a, q - a + P)
    relation = (a + b) % P == q
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*canonical, relation != (b == reconstructed))
    require(solver.check() == z3.unsat, 'canonical share equivalence')
    solver = z3.Solver()
    solver.add(q == 0, a == 0, b == P, relation, b != reconstructed)
    require(solver.check() == z3.sat, 'noncanonical representative control')


def poly(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + coefficient) % P
    return value


def quotient(t, x, n):
    denominator = (pow(x, n, P) - 1) % P
    require(denominator != 0, 'opening intersects trace domain')
    return t * (t - 1) * pow(denominator, P - 2, P) % P


def leaf_hash(label, index, values):
    return digest(b'leaf' + label + word(index) + b''.join(map(word, values)))


def parent(label, left, right):
    return digest(b'node' + label + left + right)


def tree(label, leaves):
    levels = [[leaf_hash(label, i, values) for i, values in enumerate(leaves)]]
    while len(levels[-1]) > 1:
        current = levels[-1]
        levels.append([parent(label, current[i], current[i + 1])
                       for i in range(0, len(current), 2)])
    return levels


def path_for(levels, index):
    path = []
    for level in levels[:-1]:
        path.append(level[index ^ 1])
        index >>= 1
    return b''.join(path)


def verify_path(label, index, values, path, root):
    node = leaf_hash(label, index, values)
    for offset in range(0, len(path), 32):
        sibling = path[offset:offset + 32]
        if index & 1:
            node = parent(label, sibling, node)
        else:
            node = parent(label, node, sibling)
        index >>= 1
    require(node == root, 'Merkle root mismatch')


def orbit(index, n, omega):
    size = 16 * n
    return [GENERATOR * pow(omega, index + k * (size // 4), P) % P
            for k in range(4)]


def decode(wire, compact, n, indices, roots):
    width = 4 * n
    depth = width.bit_length() - 1
    omega = pow(GENERATOR, (P - 1) // (16 * n), P)
    offset = 0
    expanded = bytearray()

    def take(size):
        nonlocal offset
        require(offset + size <= len(wire), 'truncated opening')
        chunk = wire[offset:offset + size]
        offset += size
        return chunk

    for index in indices:
        xs = orbit(index, n, omega)
        fields = {}
        for label in LABELS:
            if label == b'B':
                expected = [(quotient(t, x, n) - a) % P
                            for x, t, a in zip(xs, fields[b'T'], fields[b'A'])]
            if compact and label == b'B':
                values = expected
            else:
                values = [int.from_bytes(take(4), 'little') for _ in xs]
                require(all(v < P for v in values), 'noncanonical field word')
                if label == b'B':
                    require(values == expected, 'quotient relation')
            fields[label] = values
            path = take(depth * 32)
            verify_path(label, index, values, path, roots[label])
            expanded.extend(b''.join(map(word, values)) + path)
    require(offset == len(wire), 'trailing bytes')
    return bytes(expanded)


def must_reject(wire, compact, n, indices, roots, reason):
    try:
        decode(wire, compact, n, indices, roots)
    except ValueError as error:
        require(str(error) == reason, 'unexpected rejection: ' + str(error))
        return
    raise ValueError('invalid opening accepted')


def fixture(n):
    size = 16 * n
    width = size // 4
    omega = pow(GENERATOR, (P - 1) // size, P)
    require(pow(omega, size, P) == 1 and pow(omega, size // 2, P) != 1, 'domain order')
    rng = random.Random(1210000 + n)
    mask = [rng.randrange(P) for _ in range(n)]
    a_poly = [rng.randrange(P) for _ in range(3 * n - 1)]
    leaves = {label: [] for label in LABELS}
    inv_two = (P + 1) // 2
    for index in range(width):
        rows = []
        for x in orbit(index, n, omega):
            # (1 + X^(n/2))/2 is Boolean on the order-n subgroup.
            base_trace = (1 + pow(x, n // 2, P)) * inv_two % P
            t = (base_trace + (pow(x, n, P) - 1) * poly(mask, x)) % P
            a = poly(a_poly, x)
            rows.append((t, a, (quotient(t, x, n) - a) % P))
        for label, values in zip(LABELS, zip(*rows)):
            leaves[label].append(values)
    trees = {label: tree(label, leaves[label]) for label in LABELS}
    roots = {label: trees[label][-1][0] for label in LABELS}
    indices = (1, width - 2)
    full = bytearray()
    compact = bytearray()
    for index in indices:
        for label in LABELS:
            values = b''.join(map(word, leaves[label][index]))
            path = path_for(trees[label], index)
            full.extend(values + path)
            if label != b'B':
                compact.extend(values)
            compact.extend(path)
    full, compact = bytes(full), bytes(compact)
    require(decode(full, False, n, indices, roots) == full, 'expanded opening')
    require(decode(compact, True, n, indices, roots) == full, 'exact reconstruction')
    require(len(full) - len(compact) == 32, 'serialized byte delta')
    damaged = compact[:-1] + bytes([compact[-1] ^ 1])
    must_reject(damaged, True, n, indices, roots, 'Merkle root mismatch')
    must_reject(word(P) + compact[4:], True, n, indices, roots, 'noncanonical field word')
    must_reject(compact[:-1], True, n, indices, roots, 'truncated opening')
    must_reject(compact + b'\x00', True, n, indices, roots, 'trailing bytes')
    must_reject(compact, True, n, indices[::-1], roots, 'Merkle root mismatch')
    wrong_roots = dict(roots)
    wrong_roots[b'B'] = roots[b'A']
    must_reject(compact, True, n, indices, wrong_roots, 'Merkle root mismatch')
    return dict(trace_rows=n, full_bytes=len(full), compact_bytes=len(compact),
                saved_bytes=len(full) - len(compact), expanded_sha256=digest(full).hex())


def replay(path):
    result = subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT,
                            text=True, stdout=subprocess.PIPE, timeout=240, check=True)
    return result.stdout


def recheck_sources():
    require(digest((ROOT / FORS).read_bytes()).hex() == FORS_HASH, 'external source changed')
    replay(FORS)
    output = replay(SPLIT)
    decoder = json.JSONDecoder()
    matched = {}
    for i, character in enumerate(output):
        if character != '{':
            continue
        try:
            row, _ = decoder.raw_decode(output, i)
        except ValueError:
            continue
        if row.get('trace_rows') == 128 and row.get('schedule') in (2, 3):
            matched[row['schedule']] = (row['shared_base_evaluations'],
                                        row['single_quotient_field_bytes'], row['split_field_bytes'],
                                        row['extra_common_dimensions'])
    require(matched == {2: (8, 404, 616, 0), 3: (8, 364, 552, 0)}, 'Turn 1207 replay')
    return matched


def archive(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// SR1-AUTHENTICATED-SHARE-ELISION-v1'
    lines = [marker, '== Reconstructing a shared SR-1 quotient opening', '',
             'At a common off-domain point, the verifier computes the Booleanity quotient from the opened masked trace. Subtracting the first quotient share recovers the unique canonical second share. The verifier uses the recovered bytes and the supplied authentication path to check the second root. Z3 checked uniqueness for canonical BabyBear field words.', '',
             'Each transport fixture opened two radix-four leaves in each of three independently authenticated trees. The byte counts include field words and all six authentication paths. Both formats use the same external roots and query indices.', '']
    for row in rows:
        lines.append('- {trace_rows} trace rows used {full_bytes} B with both shares on the wire and {compact_bytes} B with second-share reconstruction. Both decoders produced identical expanded bytes.'.format(**row))
    lines.extend(['', 'Turn 1207 reproduced eight shared base evaluations on each of the two 128-row schedules checked here. Its split field messages occupied 616 B and 552 B for schedules 2 and 3. Those totals cover different data from the authenticated transport fixtures above.', '',
                  'Turn 1209 verified a local privacy coupling through two radix-four folds on fixed paths. Full-transcript privacy, adaptive queries and funded-wallet binding remain open. The separate Turn 1208 complete HMAC replay measured median serial and prefix verification times of 108.3014415 ms and 79.4360545 ms on one x86 core. Its public payment input was an opaque 32-byte fixture. SR-1 remains under review.', ''])
    section = ('\n' + '\n'.join(lines)).encode('utf-8')
    directory = os.open(draft.parent, os.O_RDONLY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        original = draft.read_bytes()
        if marker.encode() in original:
            require(section in original, 'existing archival section differs')
            return 'already recorded'
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
        try:
            candidate.write_bytes(original + section)
            candidate.chmod(draft.stat().st_mode & 0o777)
            with tempfile.TemporaryDirectory() as scratch:
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                                str(Path(scratch) / 'preview.pdf')], cwd=ROOT, check=True, timeout=180)
            require(draft.read_bytes() == original, 'archival draft changed during preview')
            os.replace(candidate, draft)
        finally:
            if candidate.exists():
                candidate.unlink()
    finally:
        os.close(directory)
    return 'appended after preview compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(digest(public.read_bytes()).hex() == PUBLIC_HASH, 'public v0.7 digest')
    field_law()
    rows = [fixture(n) for n in (64, 128)]
    matched = recheck_sources()
    archive_status = archive(rows) if args.archive else 'verification only'
    print(json.dumps(dict(status='PASS', fixtures=rows, external_fors_sha256=FORS_HASH,
                          turn_1207_rows=matched, original_source_sha256=digest((ROOT / SPLIT).read_bytes()).hex(),
                          canonical_share_disagreement='unsat', noncanonical_control='sat',
                          z3_version=z3.get_version_string(), archive=archive_status,
                          public_v07_sha256=PUBLIC_HASH), sort_keys=True))


if __name__ == '__main__':
    main()
