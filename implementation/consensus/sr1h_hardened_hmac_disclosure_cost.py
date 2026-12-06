"""Count the private multiplications in concrete hardened-CKD HMAC circuits.

Run from any directory with Python 3.10+. All wallet material is synthetic.
The public-chain-code case assumes a pre-existing authenticated parent chain
code. Publishing a parent chain code for recovery is outside this experiment.
"""

import hashlib
import hmac
import json
import math
import os
import platform
import sys
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'sr1h_hardened_hmac_disclosure_cost.json'
MASK64 = (1 << 64) - 1
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
PROFILES = ('private_key_private_inner', 'private_key_open_inner', 'bound_public_key_private_inner')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha_constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    iv = [math.isqrt(p << 128) & MASK64 for p in primes[:8]]
    rounds = []
    for p in primes:
        target = p << 192
        lo, hi = 0, 1 << 68
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if mid ** 3 <= target:
                lo = mid
            else:
                hi = mid
        rounds.append(lo & MASK64)
    require(iv[0] == 0x6A09E667F3BCC908 and rounds[-1] == 0x6C44198C4A475817, 'SHA constants')
    return iv, rounds


IV, ROUND = sha_constants()


class Circuit:
    # Each wire evaluates one Boolean gate simultaneously across all fixtures.
    # Wire IDs 0 and 1 are literals. Public inputs keep their own wire IDs,
    # even when every fixture happens to supply the same bit.
    def __init__(self, lanes):
        self.lanes = lanes
        self.values = [0, (1 << lanes) - 1]
        self.private = bytearray([0, 0])
        self.count = Counter()

    def wire(self, value, private):
        result = len(self.values)
        self.values.append(value)
        self.private.append(private)
        return result

    def xor(self, a, b):
        if a == b:
            return 0
        if not a or not b:
            return a or b
        self.count['xor'] += 1
        return self.wire(self.values[a] ^ self.values[b], self.private[a] | self.private[b])

    def mul(self, a, b):
        if not a or not b:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        secret_inputs = self.private[a] + self.private[b]
        self.count[('public_and', 'public_private_and', 'private_private_and')[secret_inputs]] += 1
        return self.wire(self.values[a] & self.values[b], bool(secret_inputs))

    def input_bytes(self, rows, private):
        require(len(rows) == self.lanes and len({len(r) for r in rows}) == 1, 'input shape')
        return [[self.wire(sum(((r[i] >> bit) & 1) << j for j, r in enumerate(rows)), private)
                 for bit in range(8)] for i in range(len(rows[0]))]

    def output_bytes(self, byte_wires):
        return [bytes(sum(((self.values[w] >> j) & 1) << bit for bit, w in enumerate(byte))
                      for byte in byte_wires) for j in range(self.lanes)]

    def majority(self, a, b, c):
        return self.xor(a, self.mul(self.xor(a, b), self.xor(a, c)))

    def add(self, x, y):
        carry = 0
        out = []
        for i, (a, b) in enumerate(zip(x, y)):
            out.append(self.xor(self.xor(a, b), carry))
            if i != 63:
                carry = self.majority(a, b, carry)
        return out

    def total(self, *words):
        work = list(words)
        while len(work) > 2:
            a, b, c = work[:3]
            summed = [self.xor(self.xor(x, y), z) for x, y, z in zip(a, b, c)]
            carry = [0] + [self.majority(x, y, z) for x, y, z in zip(a[:-1], b[:-1], c[:-1])]
            work = [summed, carry] + work[3:]
        return self.add(*work)

    def sigma(self, word, r1, r2, r3, shift=False):
        tail = word[r3:] + ([0] * r3 if shift else word[:r3])
        return [self.xor(self.xor(word[(i + r1) % 64], word[(i + r2) % 64]), tail[i]) for i in range(64)]

    def compress(self, state, block):
        require(len(block) == 128 and len(state) == 8, 'compression shape')
        schedule = [sum(block[i:i + 8][::-1], []) for i in range(0, 128, 8)]
        for i in range(16, 80):
            schedule.append(self.total(self.sigma(schedule[i - 2], 19, 61, 6, True), schedule[i - 7],
                                       self.sigma(schedule[i - 15], 1, 8, 7, True), schedule[i - 16]))
        a, b, c, d, e, f, g, h = state
        for k, w in zip(ROUND, schedule):
            choose = [self.xor(z, self.mul(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            maj = [self.majority(x, y, z) for x, y, z in zip(a, b, c)]
            t1 = self.total(h, self.sigma(e, 14, 18, 41), choose, literal(k, 64), w)
            t2 = self.add(self.sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]


def literal(n, width):
    return [(n >> i) & 1 for i in range(width)]


def literals(data):
    return [literal(b, 8) for b in data]


def pad_block(circuit, key, byte):
    mask = literal(byte, 8)
    return [[circuit.xor(w, m) for w, m in zip(b, mask)] for b in key] + literals(bytes([byte]) * 96)


def final_block(payload):
    n = len(payload)
    require(n < 112, 'expected one final SHA-512 block')
    return payload + literals(b'\x80' + bytes(111 - n) + ((128 + n) * 8).to_bytes(16, 'big'))


def digest_wires(state):
    return [word[i:i + 8] for word in state for i in range(56, -1, -8)]


def fixtures():
    rows = []
    for j in range(32):
        seed = hashlib.sha512(b'Sitoshi synthetic hardened HMAC gate fixtures v1' + bytes([j])).digest()
        root = hmac.digest(b'Bitcoin seed', seed, 'sha512')
        scalar, cc = root[:32], root[32:]
        require(0 < int.from_bytes(scalar, 'big') < ORDER, 'invalid synthetic master scalar')
        index = (0x80000000 | (0, 1, 0x7fffffff, j * 65537)[j % 4]).to_bytes(4, 'big')
        data = b'\x00' + scalar + index
        inner = hashlib.sha512(bytes(x ^ 0x36 for x in cc.ljust(128, b'\x00')) + data).digest()
        out = hmac.digest(cc, data, 'sha512')
        tweak = int.from_bytes(out[:32], 'big')
        require(tweak < ORDER and (int.from_bytes(scalar, 'big') + tweak) % ORDER != 0, 'invalid child')
        rows.append((scalar, cc, index, inner, out))
    return rows


def evaluate(profile, rows, mutate=False):
    cir = Circuit(len(rows))
    scalar, cc, indices, inner_ref, out_ref = map(list, zip(*rows))
    public_cc = profile == 'bound_public_key_private_inner'
    key = cir.input_bytes(cc, not public_cc)
    msg = literals(b'\x00') + cir.input_bytes(scalar, True) + cir.input_bytes(indices, False)
    initial = [literal(x, 64) for x in IV]
    blocks = {}

    def compression(name, state, block):
        before = cir.count.copy()
        value = cir.compress(state, block)
        blocks[name] = dict(cir.count - before)
        return value

    inner_state = compression('inner_key_pad', initial, pad_block(cir, key, 0x36))
    inner = digest_wires(compression('inner_message', inner_state, final_block(msg)))
    observed = cir.output_bytes(inner)
    require(observed == inner_ref, 'inner SHA-512 reference mismatch')
    equality_ok = [True] * len(rows)
    if profile == 'private_key_open_inner':
        supplied = [bytes([x[0] ^ 1]) + x[1:] for x in inner_ref] if mutate else inner_ref
        public_inner = cir.input_bytes(supplied, False)
        # Linear output equations bind all 512 public bits used by the outer hash.
        diff = [[cir.xor(a, b) for a, b in zip(x, y)] for x, y in zip(inner, public_inner)]
        equality_ok = [not any(delta) for delta in cir.output_bytes(diff)]
        inner = public_inner
    outer_state = compression('outer_key_pad', initial, pad_block(cir, key, 0x5c))
    out = cir.output_bytes(digest_wires(compression('outer_digest', outer_state, final_block(inner))))
    if mutate:
        require(profile == 'private_key_open_inner' and not any(equality_ok), 'opened digest not bound')
        return {'rejected_bad_inner_openings': len(rows)}
    require(all(equality_ok) and out == out_ref, 'HMAC-SHA512 reference mismatch')
    private_ands = cir.count['private_private_and']
    require(private_ands == sum(x.get('private_private_and', 0) for x in blocks.values()), 'count reconciliation')
    if public_cc:
        require(all(blocks[n].get('private_private_and', 0) == 0 for n in ('inner_key_pad', 'outer_key_pad')), 'public pad classification')
    return {'profile': profile, 'compression_gates': blocks, 'all_gates': dict(cir.count),
            'private_private_and_per_derivation': private_ands, 'reference_matches': len(rows),
            'opened_inner_equations': 512 if profile == 'private_key_open_inner' else 0,
            'hmac_only_margin_to_f39_targets_bits': {str(t): t - private_ands for t in (162557, 138749)}}


def main():
    rows = fixtures()
    panels = [evaluate(p, rows) for p in PROFILES]
    controls = evaluate('private_key_open_inner', rows, mutate=True)
    for scalar, cc, index, _, expected in rows:
        different = bytes([cc[0] ^ 1]) + cc[1:]
        require(hmac.digest(different, b'\x00' + scalar + index, 'sha512') != expected, 'foreign chain-code fixture')
    controls['foreign_chain_code_reference_mismatches'] = len(rows)
    result = {'status': 'PASS', 'python': platform.python_version(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'fixture_count': len(rows), 'hardened_indices': [int.from_bytes(r[2], 'big') for r in rows],
              'reference_digest_set_sha256': hashlib.sha256(b''.join(r[4] for r in rows)).hexdigest(),
              'panels': panels, 'controls': controls,
              'counting_model': 'Each secret-secret AND is one multiplication over GF(2). XOR, literal simplifications and multiplication by a public bit consume no private multiplication. Counts are for the implemented netlist. The same adder network is used in every panel.',
              'scope': 'Only the hardened-CKD HMAC. Parent scalar validity and valid child checks are fixture checks outside the circuit. Standalone profile counts exclude field conversion, point multiplication, payment binding, transcript overhead and verifier work.',
              'disclosure_scope': 'The conditional panel requires an already authenticated public parent chain code independent of the claimed recovery. Parent xpub exposure needs its own ownership analysis under a quantum adversary. Do not combine this panel with a published inner digest. No historical eligibility, disclosure safety or new consensus rule is established.',
              'serialized_recovery_proof_bytes': None, 'full_verifier_ms': None}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DEST.parent, delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_bytes(data)
        require(json.loads(tmp.read_bytes()) == result, 'dataset round trip')
        os.replace(tmp, DEST)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST.relative_to(ROOT)), 'sha256': hashlib.sha256(data).hexdigest(),
                      'private_and_per_hmac': {p['profile']: p['private_private_and_per_derivation'] for p in panels}, 'controls': controls}))


if __name__ == '__main__':
    main()
