'''Measure target specialization in the SHA-512 circuit for SIT-BIP-0501.

The measured packet is the bit-packed AND-output field of one neighboring
three-party XOR-shared view. Input shares, openings, commitments and Fiat-Shamir
are outside this measurement. All tapes and seeds here are public test fixtures.
'''
import argparse
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
MASK = (1 << 64) - 1
FIRST_GATE = 514  # two constants followed by the 512 input bits
MARKER = '// release-sr1-public-scalar-round-substitution-v1'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def words(data):
    check(len(data) % 8 == 0, 'unaligned word input')
    return [int.from_bytes(data[i:i + 8], 'big') for i in range(0, len(data), 8)]


def bits(value):
    return tuple((value >> j) & 1 for j in range(64))


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


PRIMES = [n for n in range(2, 410) if all(n % d for d in range(2, math.isqrt(n) + 1))][:80]
IV = [bits(math.isqrt(p << 128) & MASK) for p in PRIMES[:8]]
K = [bits(cube_root(p << 192) & MASK) for p in PRIMES]


class Circuit:
    def __init__(self):
        self.nodes = [None] * FIRST_GATE

    def gate(self, op, a, b):
        self.nodes.append((op, a, b))
        return len(self.nodes) - 1

    def xor(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return a | b
        return self.gate('^', a, b)

    def both(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == b or b == 1:
            return a
        if a == 1:
            return b
        return self.gate('&', a, b)

    def add(self, a, b):
        carry = 0
        result = []
        for i, (u, v) in enumerate(zip(a, b)):
            different = self.xor(u, v)
            result.append(self.xor(different, carry))
            if i < 63:
                carry = self.xor(u, self.both(different, self.xor(u, carry)))
        return tuple(result)

    def total(self, first, *others):
        for term in others:
            first = self.add(first, term)
        return first

    def sigma(self, w, a, b, c, shift=False):
        return tuple(self.xor(self.xor(w[(i+a) % 64], w[(i+b) % 64]),
                              0 if shift and i+c >= 64 else w[(i+c) % 64]) for i in range(64))

    def compress(self, initial, block, targets=None, specialize=False):
        w = list(block)
        check(len(w) == 16, 'invalid compression block')
        a, b, c, d, e, f, g, h = initial
        differences = []
        for i in range(80):
            if i >= 16:
                w.append(self.total(self.sigma(w[i-2], 19, 61, 6, True), w[i-7],
                                    self.sigma(w[i-15], 1, 8, 7, True), w[i-16]))
            choose = tuple(self.xor(z, self.both(x, self.xor(y, z))) for x, y, z in zip(e, f, g))
            majority = tuple(self.xor(x, self.both(self.xor(x, y), self.xor(x, z))) for x, y, z in zip(a, b, c))
            t1 = self.total(h, self.sigma(e, 14, 18, 41), choose, K[i], w[i])
            new_a = self.add(t1, self.add(self.sigma(a, 28, 34, 39), majority))
            if targets is not None and i >= 76:
                expected = targets[79-i]
                differences.extend(self.xor(x, y) for x, y in zip(new_a, expected))
                if specialize:
                    new_a = expected
            a, b, c, d, e, f, g, h = new_a, a, b, c, self.add(d, t1), e, f, g
        if targets is not None:
            return differences
        return [self.add(x, y) for x, y in zip(initial, (a, b, c, d, e, f, g, h))]

    def live_program(self, outputs):
        live = bytearray(len(self.nodes))
        for wire in outputs:
            live[wire] = 1
        program = []
        for i in range(len(live)-1, FIRST_GATE-1, -1):
            if live[i]:
                op, a, b = self.nodes[i]
                live[a] = live[b] = 1
                program.append((i, op, a, b))
        program.reverse()
        return program


def candidate(target, specialize):
    circuit = Circuit()
    def midstate(pad):
        key = b'Bitcoin seed'.ljust(128, b'\0')
        return circuit.compress(IV, [bits(x) for x in words(bytes(b ^ pad for b in key))])
    inner, outer = midstate(0x36), midstate(0x5c)
    check(len(circuit.nodes) == FIRST_GATE, 'constant midstates must fold completely')
    padding = [bits(x) for x in words(b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big'))]
    inputs = [tuple(range(2 + 64*i, 66 + 64*i)) for i in range(8)]
    inner_digest = circuit.compress(inner, inputs + padding)
    # SHA-512 feed-forward adds each fixed outer midstate word modulo 2^64.
    outer_words = [sum(b << j for j, b in enumerate(w)) for w in outer]
    targets = [bits((x-y) & MASK) for x, y in zip(words(target), outer_words[:4])]
    outputs = circuit.compress(outer, inner_digest + padding, targets, specialize)
    return circuit.live_program(outputs), outputs, len(circuit.nodes)


def rotate_parties(x):
    return (x >> 1) | ((x & 1) << 2)


def bit_at(packet, index):
    return (packet[index // 8] >> (index % 8)) & 1


def fold_parity(x):
    return (x ^ (x >> 1) ^ (x >> 2)) & 1


def replay(program, outputs, size, seed, domain, expected_accept, check_openings):
    gates = sum(op == '&' for _, op, _, _ in program)
    masks = hashlib.shake_256(b'masks' + domain).digest(gates)
    input_masks = hashlib.shake_256(b'input' + domain).digest(512)
    seed_bits = [b for w in words(seed) for b in bits(w)]
    initial = bytearray([0, 7])
    for secret, r in zip(seed_bits, input_masks):
        pair = r & 3
        initial.append(pair | ((secret ^ fold_parity(pair)) << 2))
    wires = bytearray(size)
    wires[:FIRST_GATE] = initial
    packets = [bytearray((gates+7)//8) for _ in range(3)]
    gate = 0
    for i, op, a, b in program:
        x, y = wires[a], wires[b]
        if op == '^':
            wires[i] = x ^ y
        else:
            r = masks[gate] & 7
            result = (x & y) ^ (x & rotate_parties(y)) ^ (rotate_parties(x) & y) ^ r ^ rotate_parties(r)
            wires[i] = result
            for party, packet in enumerate(packets):
                packet[gate//8] |= ((result >> party) & 1) << (gate % 8)
            gate += 1
    check(gate == gates, 'AND tape length')
    accepted = all(fold_parity(wires[i]) == 0 for i in outputs)
    check(accepted == expected_accept, 'predicate disagrees with independent HMAC')
    if check_openings:
        for p in range(3):
            q = (p+1) % 3
            local = bytearray(size)
            def pair_view(x):
                return ((x >> p) & 1) | (((x >> q) & 1) << 1)
            local[:FIRST_GATE] = bytes(pair_view(x) for x in initial)
            gate = 0
            for i, op, a, b in program:
                x, y = local[a], local[b]
                if op == '^':
                    local[i] = x ^ y
                else:
                    xp, xq, yp, yq = x & 1, x >> 1, y & 1, y >> 1
                    r = pair_view(masks[gate])
                    own = (xp & yp) ^ (xp & yq) ^ (xq & yp) ^ (r & 1) ^ (r >> 1)
                    check(own == bit_at(packets[p], gate), 'recomputed party gate')
                    local[i] = own | (bit_at(packets[q], gate) << 1)
                    gate += 1
            check(all(local[i] == pair_view(wires[i]) for i in outputs), 'opened outputs')
    return {'live_AND': gates, 'neighbor_B': len(packets[0])}


def formal():
    # A round produces the new A word and the remaining 448 state bits.
    # Uninterpreted functions quantify over every deterministic round map.
    state = z3.BitVec('outer_state', 512)
    plain = forced = state
    plain_checks, forced_checks = [], []
    for i in range(4):
        word = z3.Function('new_word_' + str(i), state.sort(), z3.BitVecSort(64))
        rest = z3.Function('remaining_state_' + str(i), state.sort(), z3.BitVecSort(448))
        target = z3.BitVec('target_' + str(i), 64)
        plain_checks.append(word(plain) == target)
        forced_checks.append(word(forced) == target)
        plain = z3.Concat(word(plain), rest(plain))
        forced = z3.Concat(target, rest(forced))
    def result(expr, expected):
        solver = z3.Solver()
        solver.add(expr)
        verdict = str(solver.check())
        check(verdict == expected, 'unexpected solver verdict ' + verdict)
        return verdict
    proof = {'different_acceptance': result(z3.And(*plain_checks) != z3.And(*forced_checks), 'unsat')}
    for i in range(4):
        kept = forced_checks[:i] + forced_checks[i+1:]
        proof['missing_check_' + str(i)] = result(z3.And(z3.And(*kept), z3.Not(z3.And(*plain_checks))), 'sat')
    mid, target, work = z3.BitVecs('mid digest working_word', 64)
    proof['feedforward_subtraction'] = result((work + mid == target) != (work == target - mid), 'unsat')
    return proof


def external_replay():
    # Reproduce Turn 1454's two serialized witness fields using live library sizes.
    # The witness item count and any additional script-path fields are excluded.
    enabled = oqs.get_enabled_sig_mechanisms()
    rows = {}
    for names, expected in [(('ML-DSA-44',), 3738), (('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'), 7892)]:
        name = next(n for n in names if n in enabled)
        with oqs.Signature(name) as signer:
            key = signer.generate_keypair()
            msg = b'Sitoshi release editor / SR-1 scalar round replay'
            sig = signer.sign(msg)
            check(signer.verify(msg, sig, key), 'external signature')
        def frame(item):
            n = len(item)
            check(n <= 65535, 'fixture exceeds uint16')
            prefix = bytes([n]) if n < 253 else b'\xfd' + n.to_bytes(2, 'little')
            return prefix + item
        actual = len(frame(key) + frame(sig))
        check(actual == expected, 'Turn 1454 framing drift')
        k, s = z3.Ints('pk_length sig_length')
        solver = z3.Solver()
        solver.add(k == len(key), s == len(sig), k + s + z3.If(k < 253, 1, 3) + z3.If(s < 253, 1, 3) != expected)
        check(solver.check() == z3.unsat, 'external framing certificate')
        rows[name] = actual
    return rows


def release_hashes():
    releases = ROOT / 'specs/releases'
    manifest = {}
    for line in (releases / 'SHA256SUMS.txt').read_text().splitlines():
        if line.strip():
            digest, name = line.split(maxsplit=1)
            name = Path(name.lstrip('*')).name
            check(name not in manifest, 'duplicate release entry')
            actual = hashlib.sha256((releases / name).read_bytes()).hexdigest()
            check(actual == digest.lower(), 'release checksum ' + name)
            manifest[name] = actual
    check(set(manifest) == {p.name for p in releases.glob('*.pdf')}, 'incomplete release manifest')
    check(manifest.get('Sitoshi-PQ-BTC-v0.7.pdf') == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'v0.7 pin')
    return manifest


def archive(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    entries = '\n'.join('- Fixture {}: {} to {} live AND gates, {} to {} bytes in one packed neighboring view.'.format(i, r['ordinary']['live_AND'], r['specialized']['live_AND'], r['ordinary']['neighbor_B'], r['specialized']['neighbor_B']) for i, r in enumerate(rows))
    section = (MARKER + '\n== Public master-scalar words in the SR-1 recovery circuit\n\n'
               'Subtracting the fixed outer HMAC chaining words from the public master scalar yields the last four SHA-512 A words. The circuit checks each computed word against its public value before using that value in subsequent rounds. Z3 proved that the two circuits accept the same inputs for every deterministic round map. Omitting any one of the four checks admits a counterexample in that model.\n\n' + entries + '\n\n'
               'Both circuits use the same ripple adders, public-constant folding and dead-gate removal. Each seed was checked against an independent HMAC and all three adjacent view openings were replayed. The counts cover the packed neighboring AND outputs for one repetition. The complete SR-1 proof size and recovery time remain open.\n').encode()
    normalized = original.replace(b'\r\n', b'\n')
    if MARKER.encode() in normalized:
        check(normalized.count(MARKER.encode()) == 1 and section in normalized, 'archived measurements differ')
        candidate_bytes = original
    else:
        candidate_bytes = original + b'\n\n' + section
    temp_name = None
    try:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as tmp:
            temp_name = Path(tmp.name)
            tmp.write(candidate_bytes)
        with tempfile.TemporaryDirectory() as dest:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp_name), str(Path(dest) / 'proof.pdf')], cwd=ROOT, check=True)
        if candidate_bytes != original:
            check(draft.read_bytes() == original, 'draft changed during compilation')
            shutil.copymode(draft, temp_name)
            os.replace(temp_name, draft)
    finally:
        if temp_name is not None:
            temp_name.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = formal()
    external = external_replay()
    manifest = release_hashes()
    rows = []
    for n in range(2):
        domain = b'SR1 public word panel ' + bytes([n])
        seed = hashlib.sha512(domain).digest()
        target = hmac.digest(b'Bitcoin seed', seed, 'sha512')[:32]
        changed = bytes([seed[0] ^ 1]) + seed[1:]
        check(hmac.digest(b'Bitcoin seed', changed, 'sha512')[:32] != target, 'changed seed fixture')
        row = {}
        for specialized, label in [(False, 'ordinary'), (True, 'specialized')]:
            program, outputs, size = candidate(target, specialized)
            row[label] = replay(program, outputs, size, seed, domain, True, True)
            replay(program, outputs, size, changed, domain + b'negative', False, False)
            del program
        check(row['specialized']['neighbor_B'] < row['ordinary']['neighbor_B'], 'no serialized saving')
        row['saved_neighbor_B'] = row['ordinary']['neighbor_B'] - row['specialized']['neighbor_B']
        rows.append(row)
    if args.archive:
        archive(rows)
    print(json.dumps({'status': 'PASS', 'z3': proofs, 'z3_version': z3.get_version_string(), 'external_two_fields_B': external, 'fixtures': rows, 'private_draft_compiled': args.archive, 'release_sha256': manifest, 'scope': 'One neighboring AND-output field per repetition. No complete proof size or cryptographic security estimate.'}, sort_keys=True))


if __name__ == '__main__':
    main()
