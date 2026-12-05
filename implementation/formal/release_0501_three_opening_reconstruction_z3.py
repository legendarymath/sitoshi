"""Check three-opening reconstruction for an explicit BIP-32 master HMAC circuit.

Run from any directory. --record-archive also compile-checks and installs the
archival entry after the checks pass. The public release is read only.

Model: before the challenge, each party is bound to a table of 64-bit wire
values and AND masks. The three output shares and the public digest are fixed.
Challenge i opens tables i and (i+1) mod 3. It checks i's local gates and i's
output. This deliberately explicit model makes no wire-size or privacy claim.
"""
import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import random
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
MASK = (1 << 64) - 1
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
FORMAL = {
    'release_pq_frame_overhead_z3.py': '659a3d8f684d486920280bc16adb2e7f510f1d032ba6af140955db4fbd1e9609',
    'release_ots_key_reference_scope_z3.py': '4a9ba71a4a8146e6f44bab18ebb4574f56d7a5ecc647607b735f1072164bb247',
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def words(data):
    require(len(data) % 8 == 0, 'partial SHA-512 word')
    return [int.from_bytes(data[i:i+8], 'big') for i in range(0, len(data), 8)]


def root_floor(n, degree):
    lo, hi = 0, 1 << ((n.bit_length() + degree - 1) // degree)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** degree <= n:
            lo = mid
        else:
            hi = mid
    return lo


def constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    iv = [root_floor(p << 128, 2) & MASK for p in primes[:8]]
    rc = [root_floor(p << 192, 3) & MASK for p in primes]
    return iv, rc


def linear(op, value, arg):
    if op == 'xor':
        return value ^ arg
    if op == 'ror':
        return ((value >> arg) | (value << (64 - arg))) & MASK
    if op == 'shr':
        return value >> arg
    if op == 'shl':
        return (value << arg) & MASK
    raise ValueError(op)


class Circuit:
    def __init__(self):
        self.nodes = []
        self.literals = {}
        self.outputs = []

    def node(self, op, a, b=0):
        index = len(self.nodes)
        self.nodes.append((op, a, b))
        return index

    def const(self, v):
        if v not in self.literals:
            self.literals[v] = self.node('constant', v)
        return self.literals[v]

    def gate(self, op, a, b):
        left = self.nodes[a]
        if left[0] == 'constant':
            if op in ('and', 'xor'):
                right = self.nodes[b]
                if right[0] == 'constant':
                    v = left[1] & right[1] if op == 'and' else left[1] ^ right[1]
                    return self.const(v)
            else:
                return self.const(linear(op, left[1], b))
        return self.node(op, a, b)

    def xor3(self, a, b, c):
        return self.gate('xor', self.gate('xor', a, b), c)

    def sigma(self, x, r, s, t, last='ror'):
        return self.xor3(self.gate('ror', x, r), self.gate('ror', x, s), self.gate(last, x, t))

    def add_pair(self, a, b):
        # Parallel carry prefixes. Generate and propagate are disjoint, so
        # XOR combines the two possible sources of a carry at each distance.
        g = self.gate('and', a, b)
        original = p = self.gate('xor', a, b)
        for distance in (1, 2, 4, 8, 16, 32):
            extension = self.gate('and', p, self.gate('shl', g, distance))
            g = self.gate('xor', g, extension)
            if distance < 32:
                p = self.gate('and', p, self.gate('shl', p, distance))
        return self.gate('xor', original, self.gate('shl', g, 1))

    def add(self, first, *rest):
        for term in rest:
            first = self.add_pair(first, term)
        return first

    def compress(self, state, block, rc):
        w = list(block)
        for i in range(16, 80):
            w.append(self.add(w[i-16], self.sigma(w[i-15], 1, 8, 7, 'shr'), w[i-7], self.sigma(w[i-2], 19, 61, 6, 'shr')))
        a, b, c, d, e, f, g, h = state
        for k, wi in zip(rc, w):
            choose = self.gate('xor', g, self.gate('and', e, self.gate('xor', f, g)))
            majority = self.gate('xor', a, self.gate('and', self.gate('xor', a, b), self.gate('xor', a, c)))
            t1 = self.add(h, self.sigma(e, 14, 18, 41), choose, k, wi)
            t2 = self.add(self.sigma(a, 28, 34, 39), majority)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]

    def build(self):
        iv, rc = constants()
        iv = list(map(self.const, iv))
        rc = list(map(self.const, rc))
        key = b'Bitcoin seed'.ljust(128, b'\x00')
        def midstate(pad):
            block = words(bytes(v ^ pad for v in key))
            return self.compress(iv, list(map(self.const, block)), rc)
        inner, outer = midstate(0x36), midstate(0x5c)
        padding = list(map(self.const, [1 << 63] + [0] * 6 + [1536]))
        seed = [self.node('input', i) for i in range(8)]
        digest = self.compress(inner, seed + padding, rc)
        self.outputs = self.compress(outer, digest + padding, rc)


def local_and(x, y, next_x, next_y, mask, next_mask):
    return (x & y) ^ (x & next_y) ^ (next_x & y) ^ mask ^ next_mask


def prove_gate_and_adder():
    # AND is bitwise. Proving the identity on one arbitrary bit covers all
    # positions, including masks correlated between positions or gates.
    x, y, r, out = [[z3.BitVec(f'{name}{i}', 1) for i in range(3)] for name in ('x', 'y', 'r', 'out')]
    solver = z3.Solver()
    for i in range(3):
        j = (i + 1) % 3
        solver.add(out[i] == local_and(x[i], y[i], x[j], y[j], r[i], r[j]))
    require(solver.check() == z3.sat, 'empty gate relation')
    solver.add((out[0] ^ out[1] ^ out[2]) != ((x[0] ^ x[1] ^ x[2]) & (y[0] ^ y[1] ^ y[2])))
    require(solver.check() == z3.unsat, 'AND reconstruction failed')
    # Interpret the actual add_pair graph over arbitrary 64-bit inputs.
    circuit = Circuit()
    index = circuit.add_pair(circuit.node('input', 0), circuit.node('input', 1))
    inputs = z3.BitVecs('add_x add_y', 64)
    values = []
    for op, a, b in circuit.nodes:
        if op == 'input':
            value = inputs[a]
        elif op == 'and':
            value = values[a] & values[b]
        elif op == 'xor':
            value = values[a] ^ values[b]
        elif op == 'shl':
            value = values[a] << b
        else:
            raise ValueError(op)
        values.append(value)
    solver = z3.SolverFor('QF_BV')
    solver.add(values[index] != inputs[0] + inputs[1])
    require(solver.check() == z3.unsat, 'SHA-512 modular adder failed')


def make_tables(circuit, seed, rng):
    rows, masks = [[], [], []], [{}, {}, {}]
    seed_words = words(seed)
    for wire, (op, a, b) in enumerate(circuit.nodes):
        if op == 'input':
            u, v = rng.getrandbits(64), rng.getrandbits(64)
            result = [u, v, seed_words[a] ^ u ^ v]
        elif op == 'constant':
            result = [a, 0, 0]
        elif op == 'and':
            for m in masks:
                m[wire] = rng.getrandbits(64)
            result = []
            for i in range(3):
                j = (i + 1) % 3
                result.append(local_and(rows[i][a], rows[i][b], rows[j][a], rows[j][b], masks[i][wire], masks[j][wire]))
        else:
            result = [linear(op, row[a], row[b] if op == 'xor' else b) for row in rows]
        for row, value in zip(rows, result):
            row.append(value)
    return list(zip(rows, masks))


def opens(circuit, party, own, adjacent, outputs, digest):
    row, masks = own
    neighbor, neighbor_masks = adjacent
    if any((p ^ q ^ r) != h for (p, q, r), h in zip(zip(*outputs), words(digest))):
        return False
    for wire, (op, a, b) in enumerate(circuit.nodes):
        if op == 'input':
            continue
        if op == 'constant':
            expected = a if party == 0 else 0
        elif op == 'and':
            expected = local_and(row[a], row[b], neighbor[a], neighbor[b], masks[wire], neighbor_masks[wire])
        else:
            expected = linear(op, row[a], row[b] if op == 'xor' else b)
        if row[wire] != expected:
            return False
    return [row[w] for w in circuit.outputs] == outputs[party]


def check_fixtures():
    circuit = Circuit()
    circuit.build()
    # Inputs, output shares, and views have fixed lengths in this typed model.
    # Pseudorandom masks here are public regression fixtures.
    rng = random.Random(5011088)
    checks = 0
    for seed in (bytes(64), bytes(range(64)), bytes([255]) * 64, hashlib.sha512(b'SR-1 three openings').digest()):
        digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
        tables = make_tables(circuit, seed, rng)
        outputs = [[row[w] for w in circuit.outputs] for row, _ in tables]
        for i in range(3):
            args = (circuit, i, tables[i], tables[(i + 1) % 3], outputs)
            require(opens(*args, digest), 'HMAC opening failed')
            require(not opens(*args, bytes([digest[0] ^ 1]) + digest[1:]), 'wrong digest accepted')
            checks += 1
    require(2 ** 347 < 3 ** 219, 'fixed-length trit encoding wraps')
    require((2 ** 219) << 128 == 2 ** 347, 'incorrect sampler bound')
    return {'positive_openings': checks, 'wrong_digest_rejections': checks, 'word_and_gates': sum(op == 'and' for op, _, _ in circuit.nodes)}


def baseline_replays():
    for filename, expected in FORMAL.items():
        path = ROOT / 'implementation/formal' / filename
        require(sha(path.read_bytes()) == expected, 'source mismatch: ' + filename)
        subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True)
    r4 = ROOT / 'specs/drafts/sit_bip_0501_r4_two_compression_relation.py'
    run = subprocess.run([sys.executable, str(r4)], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
    decoder = json.JSONDecoder()
    for pos, char in enumerate(run.stdout):
        if char == '{':
            try:
                data, _ = decoder.raw_decode(run.stdout[pos:])
            except ValueError:
                continue
            if isinstance(data, dict) and 'linear_floor' in data and 'z3' in data:
                require(data['linear_floor']['budget_bits_strict_30000'] == 239992, 'R4 bit budget')
                require(data['linear_floor']['tau_max'] == 2, 'R4 repetition floor')
                require(data['z3']['le_2p20_parties_reach_128_in_budget'] == 'unsat', 'R4 party bound')
                return sha(r4.read_bytes())
    raise RuntimeError('R4 benchmark receipt missing')


ENTRY = '''

== BIP-32 recovery: binding the challenge openings

Turn 1074 measured a 3,272,776-byte proof for one funded BIP-86 payment. Median verification took 68.414322 ms across five fresh processes. Turn 1079 restored the same proof after byte shuffling and DEFLATE; that representation occupied 3,248,561 bytes. Turn 1086 counted 239,992 bits available under a strict 30,000-byte limit. In its model of one transmitted bit per Boolean AND per repetition, at most two repetitions fit.

Turn 1088 checked a sampler that reads 44 SHAKE256 bytes and uses 347 bits to select 219 trits. The release reconstruction check gives an explicit sufficient condition for its one-attempt bound. Each round binds three complete wire tables, their masks, and the three output shares before sampling. Each challenge checks one party against its cyclic neighbor. If all three openings pass, XOR reconstructs the seed at the inputs. At each AND gate the six cross and diagonal terms together with the three remaining terms give the product of the two reconstructed input bits, and each mask cancels twice. Linear gates preserve XOR sharing. Induction in circuit order therefore gives the public master HMAC at the output. Under these bindings, a statement with no seed witness admits at most two challenge choices in each round. The sampler assigns each reachable vector probability 1 / 2^347, so the total accepting mass is at most 2^219 / 2^347. This bound assumes one uniform draw and binding commitments to every round before the draw.

The checker proves the AND identity and the 64-bit modular adder with Z3 and replays all three openings for four fixed 64-byte seeds against HMAC-SHA512. Its explicit wire tables serve as a proof model. The native spend verifier still needs a correspondence proof covering its actual commitments, output shares, challenge encoding, and transaction binding. Fiat–Shamir security under quantum queries remains open.

== Falcon evidence and the FE-1 reference veto

Turn 1084 replayed 1,024 distinct Falcon payments on one x86-64 host. Median verification took 25.476 microseconds per payment for direct verification and 20.793 for recovery. Turn 1085 found 26 old-node acceptance violations in 4,368 modeled transactions under the naive shared reference table. The leaf-typed and commitment-recomputing models each recorded zero on that corpus. Independent clearance of an implemented reference rule, cross-platform pricing, and complete block and relay replay remain release gates. Turn 1087 separately confirmed that all eight Falcon wallet fixtures could spend after seed replay and after exported-key import in each of four rounding modes on one host. Device memory and leakage remain open.
'''


def archive():
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = path.read_bytes()
    entry = ENTRY.encode('utf-8')
    marker = b'== BIP-32 recovery: binding the challenge openings'
    if marker in before:
        require(entry in before, 'existing archive entry differs; preserve editorial edits')
    candidate = before if marker in before else before + entry
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        draft = Path(tmp) / 'candidate.typ'
        # Keep relative asset and include paths rooted beside the real draft.
        with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as handle:
            adjacent = Path(handle.name)
        try:
            adjacent.write_bytes(candidate)
            pdf = draft.with_suffix('.pdf')
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(adjacent), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compilation produced no PDF')
            require(path.read_bytes() == before, 'archive changed during compile')
            if candidate != before:
                os.chmod(adjacent, stat.S_IMODE(path.stat().st_mode))
                os.replace(adjacent, path)
        finally:
            adjacent.unlink(missing_ok=True)
    return sha(candidate)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record-archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(sha(public.read_bytes()) == PUBLIC_HASH, 'public v0.7 digest mismatch')
    prove_gate_and_adder()
    fixtures = check_fixtures()
    r4_hash = baseline_replays()
    result = {'status': 'PASS', 'fixtures': fixtures, 'z3': {'wrong_reconstructed_and': 'unsat', 'wrong_modular_sum': 'unsat'}, 'z3_version': z3.get_version_string(), 'r4_source_sha256': r4_hash, 'historical_formal_replays': FORMAL, 'public_v07_sha256': PUBLIC_HASH, 'scope': 'Fixed complete wire-table commitments and uniform sampler bits. Native commitment coverage, spend binding and QROM security remain open.'}
    if args.record_archive:
        result['compile_checked_archive_sha256'] = archive()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
