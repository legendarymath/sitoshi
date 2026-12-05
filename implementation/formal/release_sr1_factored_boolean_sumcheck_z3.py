"""Compare two interactive sumcheck encodings on a public SR-1-sized fixture.

The verifier has the full field table. Deterministic verifier tapes reproduce
interactive transcripts. They provide no Fiat-Shamir security claim.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
P = (1 << 251) + 17 * (1 << 192) + 1
BITS = 30408
ROUNDS = 15
N = 1 << ROUNDS
INV2 = pow(2, -1, P)
INV6 = pow(6, -1, P)
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fixture(label):
    packed = hashlib.shake_256(b'Sitoshi public size fixture ' + label).digest(BITS // 8)
    bits = [(byte >> bit) & 1 for byte in packed for bit in range(8)]
    return bits + [0] * (N - len(bits))


def tape(label):
    # Field sampling by rejection from a whole number of field intervals.
    limit = (1 << 256) // P * P
    values = []
    counter = 0
    while len(values) < 2 * ROUNDS:
        raw = hashlib.sha256(b'SR1 sumcheck test coins ' + label + counter.to_bytes(4, 'big')).digest()
        counter += 1
        candidate = int.from_bytes(raw, 'big')
        if candidate < limit:
            values.append(candidate % P)
    return values[:ROUNDS], values[ROUNDS:]


def blend(left, right, point):
    return (left + point * (right - left)) % P


def weight_table(points):
    # The first point selects the least significant table-index bit.
    weights = [1]
    for point in points:
        weights = ([(1 - point) * w % P for w in weights]
                   + [point * w % P for w in weights])
    return weights


def quadratic(samples, x):
    a, b, c = samples
    return (a + x * (b - a) + x * (x - 1) * INV2 * (c - 2*b + a)) % P


def cubic(samples, x):
    a, b, c, d = samples
    return (quadratic((a, b, c), x)
            + x * (x - 1) * (x - 2) * INV6 * (d - 3*c + 3*b - a)) % P


def encode(values):
    return b''.join(v.to_bytes(32, 'little') for v in values)


def decode(packet, width):
    require(len(packet) == ROUNDS * width * 32, 'packet length')
    values = [int.from_bytes(packet[i:i+32], 'little') for i in range(0, len(packet), 32)]
    require(all(v < P for v in values), 'noncanonical field element')
    return [values[i:i+width] for i in range(0, len(values), width)]


def make_packets(trace, weights, challenges):
    table = list(trace)
    reference = []
    factored = []
    prefix = 1
    for i, (z, r) in enumerate(zip(weights, challenges)):
        suffix = weight_table(weights[i+1:])
        require(len(table) == 2 * len(suffix), 'prover dimension')
        q = [0, 0, 0]
        folded = []
        for j, w in enumerate(suffix):
            lo, hi = table[2*j:2*j+2]
            for t, value in enumerate((lo, hi, (2*hi - lo) % P)):
                q[t] = (q[t] + w * value * (value - 1)) % P
            folded.append(blend(lo, hi, r))
        # Generic cubic sends p(0), p(2), p(3). The sum claim supplies p(1).
        for t in (0, 2, 3):
            reference.append(prefix * blend(1-z, z, t) * quadratic(q, t) % P)
        # The normalized quadratic satisfies (1-z)q(0) + z*q(1) = claim.
        # When z=0, send q(1) and recover q(0) directly from the claim.
        factored.extend((q[0] if z else q[1], q[2]))
        prefix = prefix * blend(1-z, z, r) % P
        table = folded
    return encode(reference), encode(factored)


def terminal_value(trace, challenges):
    # Independent verifier evaluation, by a dot product rather than the
    # prover's successive pair folds. This reads every public field entry.
    require(len(trace) == N and all(0 <= v < P for v in trace), 'public table')
    return sum(v*w for v, w in zip(trace, weight_table(challenges))) % P


def verify(packet, profile, trace, weights, challenges):
    require(len(weights) == len(challenges) == ROUNDS, 'verifier dimension')
    require(profile in ('factored', 'cubic'), 'profile')
    require(all(0 <= x < P for x in weights + challenges), 'verifier coins')
    factored = profile == 'factored'
    rows = decode(packet, 2 if factored else 3)
    claim = 0
    scale = 1
    for row, z, r in zip(rows, weights, challenges):
        if factored:
            sent, q2 = row
            if z:
                q0 = sent
                q1 = (claim - (1-z)*q0) * pow(z, -1, P) % P
            else:
                q0, q1 = claim, sent
            claim = quadratic((q0, q1, q2), r)
        else:
            p0, p2, p3 = row
            claim = cubic((p0, (claim-p0) % P, p2, p3), r)
            scale = scale * blend(1-z, z, r) % P
    value = terminal_value(trace, challenges)
    return claim == scale * value * (value - 1) % P


def formal_checks():
    # Polynomial identities over Z descend to this field. Clearing 2 and 6
    # verifies interpolation and the degree drop without modular division in SMT.
    a, b, c, z, x = z3.Ints('a b c z x')
    def q(t):
        return a + b*t + c*t*t
    def line(t):
        return (1-z) + (2*z-1)*t
    def pol(t):
        return line(t)*q(t)
    def same(name, left, right):
        solver = z3.Solver()
        solver.add(z3.simplify(left-right, som=True) != 0)
        require(solver.check() == z3.unsat, name)
        return name
    p0, p1, p2, p3 = [pol(t) for t in range(4)]
    six_cubic = (6*p0 + 6*x*(p1-p0) + 3*x*(x-1)*(p2-2*p1+p0)
                 + x*(x-1)*(x-2)*(p3-3*p2+3*p1-p0))
    checks = [same('weighted_endpoint_sum', p0+p1, (1-z)*q(0)+z*q(1)),
              same('cubic_reference', six_cubic, 6*pol(x)),
              same('factored_quadratic', 2*q(0) + 2*x*(q(1)-q(0))
                   + x*(x-1)*(q(2)-2*q(1)+q(0)), 2*q(x))]
    solver = z3.Solver()
    solver.add(z >= 0, z < P, z == 0, (1-z) % P == 0)
    require(solver.check() == z3.unsat, 'endpoint pivot')
    return checks + ['endpoint_pivot']


def malformed_rejected(packet, trace, weights, challenges):
    try:
        return not verify(packet, 'factored', trace, weights, challenges)
    except ValueError:
        return True


def exercise():
    records = []
    for label in (b'first', b'second', b'pivot'):
        trace = fixture(label)
        weights, challenges = tape(label)
        if label == b'pivot':
            # Include a vanishing cubic prefix and both endpoint pivots.
            weights[:3] = [0, 1, INV2]
            challenges[0] = 1
        ref, compact = make_packets(trace, weights, challenges)
        require(len(ref) == 1440 and len(compact) == 960, 'serialized lengths')
        require(verify(ref, 'cubic', trace, weights, challenges), 'cubic honest')
        require(verify(compact, 'factored', trace, weights, challenges), 'factored honest')
        if label != b'pivot':
            bad = trace.copy()
            bad[BITS-1] = 2
            # Build fresh prover messages from the bad table as well as testing
            # direct substitution at the public verifier's terminal evaluation.
            bad_ref, bad_compact = make_packets(bad, weights, challenges)
            require(not verify(bad_ref, 'cubic', bad, weights, challenges), 'bad cubic table')
            require(not verify(bad_compact, 'factored', bad, weights, challenges), 'bad factored table')
            require(not verify(compact, 'factored', bad, weights, challenges), 'table substitution')
            mutated = bytearray(compact)
            mutated[-32] ^= 1
            for packet in (mutated, compact[:-1], compact+b'\0', encode([P])+compact[32:]):
                require(malformed_rejected(packet, trace, weights, challenges), 'packet control')
        records.append({'fixture': label.decode(), 'cubic_bytes': len(ref),
                        'factored_bytes': len(compact), 'saving_bytes': len(ref)-len(compact),
                        'factored_sha256': digest(compact)})
    return records


def replay():
    result = {}
    for name, expected in REPLAYS.items():
        path = Path(__file__).with_name(name).resolve()
        require(digest(path.read_bytes()) == expected, 'replay source changed: ' + name)
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True,
                             stdout=subprocess.PIPE, check=True, timeout=300)
        require('PASS' in run.stdout, 'missing replay receipt: ' + name)
        result[name] = expected
    return result


SECTION = '''
== SR-1 public trace Booleanity by factored sumcheck

For the public size fixture, 30,408 bits occupy a field table padded to 32,768 entries. Each of the 15 interactive rounds has a public linear weight multiplying a private-degree-at-most-two round polynomial. The incoming claim determines one weighted endpoint. The factored encoding therefore transmits two 32-byte field elements per round. The three test fixtures each used 960 bytes of prover messages. The matched cubic encoding used 1,440 bytes on the same verifier tapes. Both decoders accepted the honest fixtures. On two nondegenerate tapes both rejected fresh messages generated from a table containing the field element 2.

For a table fixed before the verifier draws its weights, the multilinear extension of the Booleanity residual is nonzero if any entry is outside 0 and 1. Independent uniform field weights hide that error with probability at most 15 divided by the field size. A false normalized claim survives a round only at a root of a nonzero polynomial of degree at most two. The interactive error bound including all rounds is therefore at most 45 divided by the field size, assuming an exact terminal evaluation. The replay uses deterministic tapes to test arithmetic and encoding.

The verifier reads all 32,768 public entries for the terminal evaluation. The 960 bytes count only prover messages. The fixture matches the SR-1 trace dimensions. A private recovery proof still requires a binding and hiding evaluation protocol, HMAC transition constraints, spend binding and a quantum soundness analysis. SR1-Q1 remains open.
'''.replace('a private-degree-at-most-two round polynomial', 'a round polynomial of degree at most two')


def record_draft():
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = path.read_bytes()
    addition = SECTION.encode('utf-8')
    if addition in before:
        return 'already recorded'
    require(SECTION.splitlines()[1].encode() not in before, 'existing section differs')
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        # Place the source beside the draft so its relative includes resolve.
        with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(before.rstrip(b'\r\n') + b'\n' + addition)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(tmp) / 'draft-check.pdf')], cwd=ROOT, check=True, timeout=300)
            require(path.read_bytes() == before, 'archival draft changed during verification')
            os.chmod(candidate, path.stat().st_mode & 0o777)
            os.replace(candidate, path)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(digest(public.read_bytes()) == V07, 'public v0.7 digest')
    identities = formal_checks()
    rows = exercise()
    replays = replay()
    draft = record_draft() if args.record else 'check only'
    print(json.dumps({'status': 'PASS', 'fixtures': rows, 'field_entries_read': N,
                      'interactive_error_upper': f'{3*ROUNDS}/{P}', 'z3': z3.get_version_string(),
                      'identities': identities, 'formal_replay_sources': replays,
                      'public_v07_sha256': V07, 'draft': draft,
                      'scope': 'Public Booleanity component. Verifier coins, full table, private evaluation proof and transaction are outside the prover-message counts.'}, sort_keys=True))


if __name__ == '__main__':
    main()
