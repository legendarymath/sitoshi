"""Measure two consecutive radix-four openings with and without folded-value reuse.

Run from any directory. --archive stages and compiles a draft before installing it.
The public polynomial is the Boolean indicator of the first trace row. Both
commitments, all queries, and all authentication hashes are shared by the codecs.
This fixture checks opening transport only. Roots and query context are external
inputs to both decoders. Neither encoding constitutes a complete recovery proof.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2**251 + 17 * 2**192 + 1
ROWS = 32768
DOMAIN = 8 * ROWS
FIRST = DOMAIN // 4
SECOND = FIRST // 4
SHIFT = 3
OMEGA = pow(3, (P - 1) // DOMAIN, P)
IOTA = pow(OMEGA, FIRST, P)
INV4 = pow(4, -1, P)
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'implementation/formal/release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'implementation/formal/release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def enc(value):
    return value.to_bytes(32, 'big')


def field_challenge(label, root):
    return int.from_bytes(sha(b'SR1-two-oracle-v1/' + label + root), 'big') % P


def leaf(tag, payload):
    return sha(tag + b'L' + payload)


def parent(tag, left, right):
    return sha(tag + b'N' + left + right)


def tree(tag, payloads):
    levels = [[leaf(tag, data) for data in payloads]]
    while len(levels[-1]) > 1:
        children = levels[-1]
        levels.append([parent(tag, children[k], children[k + 1]) for k in range(0, len(children), 2)])
    return levels


def quotient_mix(t, inverse_vanishing, beta):
    return (t + beta * t * (t - 1) * inverse_vanishing) % P


def fixture():
    require(pow(OMEGA, DOMAIN, P) == 1 and pow(OMEGA, DOMAIN // 2, P) == P - 1, 'domain order')
    require(pow(SHIFT, DOMAIN, P) != 1, 'coset overlaps trace')
    units = [pow(IOTA, k, P) for k in range(4)]
    vanishing = [(pow(SHIFT * pow(OMEGA, j, P) % P, ROWS, P) - 1) % P for j in range(8)]
    inv_vanishing = [pow(v, -1, P) for v in vanishing]
    inv_rows = pow(ROWS, -1, P)
    first = []
    x = SHIFT
    for j in range(FIRST):
        # L_0(X) = (X^ROWS - 1)/(ROWS*(X-1)). On the trace it is 1,0,...,0.
        numerator = vanishing[j % 8] * inv_rows % P
        first.append(b''.join(enc(numerator * pow((x * u - 1) % P, -1, P) % P) for u in units))
        x = x * OMEGA % P
    t1 = tree(b'A', first)
    r1 = t1[-1][0]
    beta = field_challenge(b'boolean/', r1)
    alpha = field_challenge(b'fold/', r1)
    inverse_matrix = [[pow(u, -m, P) for u in units] for m in range(4)]
    folded = []
    inv_x = pow(SHIFT, -1, P)
    inv_omega = pow(OMEGA, -1, P)
    for j, group in enumerate(first):
        values = [int.from_bytes(group[k:k + 32], 'big') for k in range(0, 128, 32)]
        g = [quotient_mix(v, inv_vanishing[j % 8], beta) for v in values]
        # Inverse four-point DFT followed by evaluation at alpha/x.
        coefficients = [sum(a * b for a, b in zip(row, g)) * INV4 % P for row in inverse_matrix]
        ratio = alpha * inv_x % P
        value = 0
        for coefficient in reversed(coefficients):
            value = (value * ratio + coefficient) % P
        folded.append(enc(value))
        inv_x = inv_x * inv_omega % P
    second = [b''.join(folded[j + k * SECOND] for k in range(4)) for j in range(SECOND)]
    t2 = tree(b'B', second)
    return (first, second), (t1, t2), (r1, t2[-1][0])


def verifier_fold(j, values, beta, alpha):
    # Independent Lagrange evaluation at alpha on the four actual coset points.
    x = SHIFT * pow(OMEGA, j, P) % P
    points = [x * pow(IOTA, k, P) % P for k in range(4)]
    inv_z = pow((pow(x, ROWS, P) - 1) % P, -1, P)
    result = 0
    for k, point in enumerate(points):
        numerator = denominator = 1
        for h, other in enumerate(points):
            if h != k:
                numerator = numerator * (alpha - other) % P
                denominator = denominator * (point - other) % P
        term = quotient_mix(values[k], inv_z, beta)
        result += term * numerator * pow(denominator, -1, P)
    return enc(result % P)


def queries(roots, count):
    seed = b'SR1-two-oracle-v1/queries' + b''.join(roots) + count.to_bytes(2, 'big')
    selected = set()
    counter = 0
    while len(selected) < count:
        digest = sha(seed + counter.to_bytes(4, 'big'))
        counter += 1
        for k in range(0, len(digest), 2):
            selected.add(int.from_bytes(digest[k:k + 2], 'big'))
            if len(selected) == count:
                break
    return sorted(selected)


def put_path(out, levels, indices):
    active = set(indices)
    for layer in levels[:-1]:
        missing = sorted((j ^ 1) for j in active if (j ^ 1) not in active)
        for j in missing:
            out.extend(layer[j])
        active = {j // 2 for j in active}


def pack(payloads, trees, indices, reuse):
    first, second = payloads
    out = bytearray()
    for j in indices:
        out.extend(first[j])
    put_path(out, trees[0], indices)
    selected = set(indices)
    groups = sorted({j % SECOND for j in indices})
    for group in groups:
        for slot in range(4):
            if not reuse or group + slot * SECOND not in selected:
                out.extend(second[group][32 * slot:32 * (slot + 1)])
    put_path(out, trees[1], groups)
    return bytes(out)


class Reader:
    def __init__(self, packet):
        self.packet = packet
        self.pos = 0

    def word(self):
        end = self.pos + 32
        require(end <= len(self.packet), 'short packet')
        result = self.packet[self.pos:end]
        self.pos = end
        return result

    def field(self):
        word = self.word()
        require(int.from_bytes(word, 'big') < P, 'noncanonical field')
        return word


def check_path(reader, tag, opened, count, expected):
    active = {j: leaf(tag, raw) for j, raw in opened.items()}
    while count > 1:
        parents = sorted({j // 2 for j in active})
        following = {}
        for j in parents:
            left = active[2 * j] if 2 * j in active else reader.word()
            right = active[2 * j + 1] if 2 * j + 1 in active else reader.word()
            following[j] = parent(tag, left, right)
        active = following
        count //= 2
    require(active[0] == expected, 'Merkle root mismatch')


def verify(packet, roots, indices, reuse):
    require(indices and indices == sorted(set(indices)) and 0 <= indices[0] <= indices[-1] < FIRST, 'query positions')
    reader = Reader(packet)
    first = {j: b''.join(reader.field() for _ in range(4)) for j in indices}
    check_path(reader, b'A', first, FIRST, roots[0])
    beta = field_challenge(b'boolean/', roots[0])
    alpha = field_challenge(b'fold/', roots[0])
    derived = {}
    for j, raw in first.items():
        values = [int.from_bytes(raw[k:k + 32], 'big') for k in range(0, 128, 32)]
        derived[j] = verifier_fold(j, values, beta, alpha)
    second = {}
    for group in sorted({j % SECOND for j in indices}):
        words = []
        for slot in range(4):
            j = group + slot * SECOND
            if reuse and j in derived:
                word = derived[j]
            else:
                word = reader.field()
                if j in derived:
                    require(word == derived[j], 'fold mismatch')
            words.append(word)
        second[group] = b''.join(words)
    check_path(reader, b'B', second, SECOND, roots[1])
    require(reader.pos == len(packet), 'trailing bytes')


def z3_savings():
    # c[k-1] counts second leaves containing exactly k queried first leaves.
    counts = z3.IntVector('occupancy', 4)
    q = z3.Int('distinct_first_queries')
    touched = z3.Sum(list(counts))
    untransmitted = z3.Sum([(k + 1) * counts[k] for k in range(4)])
    remaining = z3.Sum([(3 - k) * counts[k] for k in range(4)])
    solver = z3.Solver()
    solver.add(*[c >= 0 for c in counts], touched <= SECOND, q == untransmitted, q > 0)
    require(solver.check() == z3.sat, 'empty occupancy model')
    solver.add(128 * touched - 32 * remaining != 32 * q)
    require(solver.check() == z3.unsat, 'fold reuse accounting')
    return 'unsat'


def must_reject(packet, roots, positions, reuse):
    try:
        verify(packet, roots, positions, reuse)
    except ValueError as exc:
        return str(exc)
    raise RuntimeError('negative control accepted')


def compare(payloads, trees, roots, positions):
    baseline = pack(payloads, trees, positions, False)
    compact = pack(payloads, trees, positions, True)
    verify(baseline, roots, positions, False)
    verify(compact, roots, positions, True)
    saving = len(baseline) - len(compact)
    require(saving == 32 * len(positions), 'serialized saving')
    changed = bytearray(compact)
    changed[-1] ^= 1
    controls = {
        'authentication_byte': must_reject(bytes(changed), roots, positions, True),
        'wrong_second_root': must_reject(compact, (roots[0], bytes(32)), positions, True),
        'truncated': must_reject(compact[:-1], roots, positions, True),
        'trailing': must_reject(compact + b'\x00', roots, positions, True),
        'noncanonical_field': must_reject(enc(P) + compact[32:], roots, positions, True),
    }
    return dict(queries=len(positions), second_leaves=len({j % SECOND for j in positions}), baseline_bytes=len(baseline), reuse_bytes=len(compact), saved_bytes=saving, reuse_sha256=sha(compact).hex(), controls=controls)


def replay_checks():
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        sandbox = Path(tmp)
        for rel in ('implementation', 'specs', 'benchmarks', 'site/data'):
            source = ROOT / rel
            if source.is_dir():
                shutil.copytree(source, sandbox / rel, ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
        for rel, expected in REPLAYS.items():
            script = sandbox / rel
            require(sha(script.read_bytes()).hex() == expected, 'source revision changed: ' + rel)
            run = subprocess.run([sys.executable, str(script)], cwd=sandbox, capture_output=True, text=True, timeout=180)
            if run.returncode:
                raise RuntimeError(rel + '\n' + (run.stdout + run.stderr)[-3000:])
            results[rel] = dict(source_sha256=expected, exit=run.returncode)
    return results


def archive(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    marker = '// release-sr1-cross-oracle-fold-reuse-v1'
    lines = [marker, '=== Reusing a verified FRI fold across commitments',
             'The public test uses 32,768 Boolean trace rows and a rate of 1/8. The verifier interpolates each four-point opening and uses its result as one field element in the second Merkle commitment. Both encodings authenticate the same two roots. Packet sizes below exclude those external roots and the query context.']
    for row in rows:
        lines.append(f"At {row['queries']} distinct queries the explicit packet used {row['baseline_bytes']:,} bytes. Reconstructing the folds reduced it to {row['reuse_bytes']:,} bytes, saving {row['saved_bytes']:,} bytes.")
    lines += ['These measurements cover two consecutive oracle openings on a public indicator polynomial. Later FRI rounds, private HMAC transitions, spend binding and the quantum soundness argument remain open under SR1-Q1.',
              'Turn 1172 also verified two streamed SLH-DSA approvals on a guarded 65,536-byte host thread stack. The observed depth was 2,280 bytes for streaming and 4,776 bytes for stock signing on both messages. The empty-call and 8 KiB calibration depths were 200 and 8,304 bytes. Device RAM, heap use and leakage remain unmeasured.']
    section = ('\n\n' + '\n\n'.join(lines) + '\n').encode()
    if marker.encode() in original:
        require(section in original, 'existing archive section differs')
        return 'already present'
    fd, name = tempfile.mkstemp(dir=draft.parent, suffix='.typ')
    staged = Path(name)
    try:
        with os.fdopen(fd, 'wb') as handle:
            handle.write(original + section)
        shutil.copymode(draft, staged)
        with tempfile.TemporaryDirectory() as temp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(temp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=120)
        require(draft.read_bytes() == original, 'draft changed during compile')
        os.replace(staged, draft)
    finally:
        staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public_pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(sha(public_pdf.read_bytes()).hex() == V07, 'published v0.7 digest')
    replays = replay_checks()
    bound = z3_savings()
    payloads, trees, roots = fixture()
    rows = [compare(payloads, trees, roots, queries(roots, q)) for q in (32, 75, 150)]
    # Force occupancies 1, 2, 3 and 4. A fully recovered leaf consumes zero field words.
    forced = sorted(group + slot * SECOND for group in range(4) for slot in range(group + 1))
    control = compare(payloads, trees, roots, forced)
    require(control['second_leaves'] == 4 and control['saved_bytes'] == 320, 'occupancy coverage')
    # Recommit to a contradictory folded value. Both decoders must still bind the fold.
    first, second = payloads
    altered = list(second)
    altered[0] = enc((int.from_bytes(second[0][:32], 'big') + 1) % P) + second[0][32:]
    bad_tree = tree(b'B', altered)
    bad_roots = (roots[0], bad_tree[-1][0])
    contradictions = {}
    for mode in (False, True):
        packet = pack((first, altered), (trees[0], bad_tree), forced, mode)
        contradictions['reuse' if mode else 'explicit'] = must_reject(packet, bad_roots, forced, mode)
    require(contradictions == {'explicit': 'fold mismatch', 'reuse': 'Merkle root mismatch'}, 'recommitted control')
    draft = archive(rows) if args.archive else 'verification only'
    print(json.dumps(dict(status='PASS', draft=draft, z3_version=z3.get_version_string(), occupancy_counterexample=bound, public_v07_sha256=V07, roots=[r.hex() for r in roots], replays=replays, profiles=rows, forced_occupancies=control, recommitted_control=contradictions, scope='Two authenticated openings, public indicator trace, external roots and query context. Complete recovery size and security remain open.'), sort_keys=True))


if __name__ == '__main__':
    main()
