"""Count live private inputs and AND outputs in two complete Boolean HMAC circuits.

Run from any directory. Pass --archive to check and install the Typst paragraph.
The byte calculation changes only the width of the 16 correction rows in T1768.
"""
import argparse
from array import array
import hashlib
import hmac
import json
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
WIDTH = 195590
BASE_BYTES = 393780
CAP = 399580
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
MASK64 = (1 << 64) - 1
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
INDEX = bytes.fromhex('ffffffff')


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def constants():
    # Exact fractional binary digits of the square and cube roots in SHA-512.
    primes = []
    candidate = 2
    while len(primes) < 80:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1

    def fraction(p, degree):
        target = p << (64 * degree)
        lo, hi = 0, 1 << 72
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid ** degree <= target:
                lo = mid
            else:
                hi = mid
        return lo & MASK64

    return [fraction(p, 2) for p in primes[:8]], [fraction(p, 3) for p in primes]


IV, K = constants()


def literal(value, bits):
    return [(value >> i) & 1 for i in range(bits)]


def fixtures():
    pairs = []
    for i in range(8):
        label = b'sitoshi/release/hmac-live-width/v1/' + bytes([i])
        cc = hashlib.sha256(label + b'/chain').digest()
        k = int.from_bytes(hashlib.sha256(label + b'/parent').digest(), 'big')
        pairs.append((cc, (1 + k % (ORDER - 1)).to_bytes(32, 'big')))
    return pairs


class Circuit:
    # A literal is twice its node number plus one complement bit. Node zero is false.
    # Each byte in values evaluates one wire across all eight independent fixtures.
    def __init__(self, carry_save):
        self.carry_save = carry_save
        self.kind = bytearray([0])
        self.values = bytearray([0])
        self.left = array('I', [0])
        self.right = array('I', [0])

    def value(self, wire):
        return self.values[wire >> 1] ^ (255 if wire & 1 else 0)

    def node(self, kind, x, y, value):
        out = len(self.kind) << 1
        self.kind.append(kind)
        self.left.append(x >> 1)
        self.right.append(y >> 1)
        self.values.append(value)
        return out

    def private_bytes(self, samples):
        return [[self.node(1, 0, 0, sum(((s[j] >> bit) & 1) << lane for lane, s in enumerate(samples)))
                 for bit in range(8)] for j in range(32)]

    def xor(self, a, b):
        if a < 2:
            return b ^ a
        if b < 2:
            return a ^ b
        if a >> 1 == b >> 1:
            return a ^ b
        return self.node(2, a, b, self.value(a) ^ self.value(b))

    def both(self, a, b):
        if a == 0 or b == 0 or a == (b ^ 1):
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.node(3, a, b, self.value(a) & self.value(b))

    def majority(self, a, b, c):
        # Choosing a constant pivot exposes AND/OR with constant inputs to folding.
        if b < 2:
            a, b = b, a
        elif c < 2:
            a, c = c, a
        return self.xor(a, self.both(self.xor(a, b), self.xor(a, c)))

    def add(self, x, y):
        out, carry = [], 0
        for i, (a, b) in enumerate(zip(x, y)):
            out.append(self.xor(self.xor(a, b), carry))
            if i != 63:
                carry = self.majority(a, b, carry)
        return out

    def total(self, *terms):
        work = list(terms)
        if self.carry_save:
            while len(work) >= 3:
                a, b, c = work[:3]
                low = [self.xor(self.xor(x, y), z) for x, y, z in zip(a, b, c)]
                high = [0] + [self.majority(x, y, z) for x, y, z in zip(a[:-1], b[:-1], c[:-1])]
                work = work[3:] + [low, high]
        value = work[0]
        for word in work[1:]:
            value = self.add(value, word)
        return value

    def sigma(self, word, a, b, c, shift=False):
        last = word[c:] + ([0] * c if shift else word[:c])
        return [self.xor(self.xor(word[(i+a) % 64], word[(i+b) % 64]), last[i]) for i in range(64)]

    def sha512(self, data):
        size = len(data)
        trailer = b'\x80' + bytes((111 - size) % 128) + (8 * size).to_bytes(16, 'big')
        data = data + [literal(x, 8) for x in trailer]
        require(len(data) == 256, 'expected two blocks per hash')
        state = [literal(x, 64) for x in IV]
        for start in (0, 128):
            words = [sum(reversed(data[j:j+8]), []) for j in range(start, start+128, 8)]
            for t in range(16, 80):
                words.append(self.total(self.sigma(words[t-2], 19, 61, 6, True), words[t-7],
                                        self.sigma(words[t-15], 1, 8, 7, True), words[t-16]))
            a, b, c, d, e, f, g, h = state
            for t in range(80):
                choose = [self.xor(z, self.both(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
                maj = [self.majority(x, y, z) for x, y, z in zip(a, b, c)]
                t1 = self.total(h, literal(K[t], 64), self.sigma(e, 14, 18, 41), choose, words[t])
                new_a = self.total(t1, self.sigma(a, 28, 34, 39), maj)
                a, b, c, d, e, f, g, h = new_a, a, b, c, self.add(d, t1), e, f, g
            state = [self.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]
        return [word[i:i+8] for word in state for i in range(56, -1, -8)]

    def live_counts(self, digest):
        live = bytearray(len(self.kind))
        for byte in digest:
            for w in byte:
                live[w >> 1] = 1
        counts = [0] * 4
        for i in range(len(live) - 1, 0, -1):
            if live[i]:
                op = self.kind[i]
                counts[op] += 1
                if op >= 2:
                    live[self.left[i]] = live[self.right[i]] = 1
        return dict(private_inputs=counts[1], affine_xors=counts[2], quadratic_outputs=counts[3])


def measure(carry_save):
    pairs = fixtures()
    circuit = Circuit(carry_save)
    key = circuit.private_bytes([cc for cc, _ in pairs]) + [literal(0, 8)] * 96
    parent = circuit.private_bytes([k for _, k in pairs])

    def pad(byte):
        return [[w ^ ((byte >> i) & 1) for i, w in enumerate(row)] for row in key]

    inner = circuit.sha512(pad(0x36) + [literal(0, 8)] + parent + [literal(x, 8) for x in INDEX])
    digest = circuit.sha512(pad(0x5c) + inner)
    oracle = []
    for lane, (cc, k) in enumerate(pairs):
        actual = bytes(sum(((circuit.value(w) >> lane) & 1) << i for i, w in enumerate(byte)) for byte in digest)
        expected = hmac.digest(cc, b'\x00' + k + INDEX, 'sha512')
        require(actual == expected, 'digest mismatch on lane ' + str(lane))
        oracle.append(actual)
    counts = circuit.live_counts(digest)
    require(counts['private_inputs'] == 512, 'lost private input bits')
    width = counts['private_inputs'] + counts['quadratic_outputs']
    return dict(**counts, committed_bits=width, receiver_bytes_at_width=receiver_bytes(width),
                margin_to_cap_bytes=CAP - receiver_bytes(width), digest_set_sha256=hashlib.sha256(b''.join(oracle)).hexdigest())


def receiver_bytes(width):
    return BASE_BYTES + 16 * ((width + 7) // 8 - (WIDTH + 7) // 8)


def formal():
    x, y, z = z3.BitVecs('x y z', 64)
    maj = x ^ ((x ^ y) & (x ^ z))
    ordinary = (x & y) | (x & z) | (y & z)
    w = z3.Int('committed_width')
    fixed = BASE_BYTES - 16 * ((WIDTH + 7) // 8)
    limit = 8 * ((CAP - fixed) // 16)
    require(receiver_bytes(limit) <= CAP < receiver_bytes(limit + 1), 'integer wire boundary')
    for name, counterexample in [('majority', maj != ordinary),
                                 ('carry_save_mod_64', x+y+z != (x^y^z) + (maj << 1)),
                                 ('width_boundary', z3.And(w > limit, fixed + 16*((w+7)/8) <= CAP))]:
        solver = z3.Solver()
        solver.set(timeout=30000)
        # The word identity follows by summing the exact per-column identity with
        # weights 2**i and dropping bit 64. Check that local lemma without an adder miter.
        if name == 'carry_save_mod_64':
            a, b, c = [z3.Extract(0, 0, v) for v in (x, y, z)]
            ext = lambda bit: z3.ZeroExt(1, bit)
            m = a ^ ((a ^ b) & (a ^ c))
            counterexample = ext(a)+ext(b)+ext(c) != ext(a^b^c) + (ext(m) << 1)
        solver.add(counterexample)
        require(solver.check() == z3.unsat, name)
    return limit


def archive(text):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    begin = '// BEGIN release quadratic HMAC live width v1'
    end = '// END release quadratic HMAC live width v1'
    section = begin + '\n' + text + '\n' + end
    source = original.decode('utf-8')
    if begin in source or end in source:
        require(source.count(begin) == source.count(end) == 1 and section in source, 'existing archive entry differs')
        return 'already present'
    staged = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as f:
            staged = Path(f.name)
            f.write(original + b'\n\n' + section.encode('utf-8') + b'\n')
        with tempfile.TemporaryDirectory() as directory:
            preview = Path(directory) / 'proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(preview)], check=True)
            require(preview.read_bytes().startswith(b'%PDF-'), 'private compile failed')
        require(path.read_bytes() == original, 'archive changed during compile')
        staged.chmod(stat.S_IMODE(path.stat().st_mode))
        staged.replace(path)
    finally:
        if staged is not None and staged.exists():
            staged.unlink()
    return 'added after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == PUBLIC_HASH, 'public v0.9 digest mismatch')
    replays = {}
    for name, expected in [('release_mldsa44_hint_reference_crossover_z3.py', '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c'),
                           ('release_sr1h_scalar_range_prefix_deficits_z3.py', '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb')]:
        path = HERE / name
        require(hashlib.sha256(path.read_bytes()).hexdigest() == expected, 'replay source differs ' + name)
        subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
        replays[name] = expected
    limit = formal()
    ripple, csa = measure(False), measure(True)
    require(ripple['digest_set_sha256'] == csa['digest_set_sha256'], 'circuit disagreement')
    paragraph = ('== Private BIP-32 HMAC circuit width\n'
                 'At hardened child index 4294967295, the ripple-carry circuit used '
                 f"{ripple['committed_bits']:,} committed bits and the carry-save circuit used {csa['committed_bits']:,}. "
                 'Each count includes the private parent scalar, private chain code and one bit per live AND output. '
                 'Both circuits matched all 512 HMAC digest bits for eight deterministic private input pairs. '
                 f"Holding Turn 1768’s framing fixed gives {ripple['receiver_bytes_at_width']:,} and {csa['receiver_bytes_at_width']:,} modeled receiver bytes, respectively. "
                 f'The 399,580-byte allowance admits at most {limit:,} committed bits in that format before any additional proof fields. '
                 'Turn 1768 timed a different width. End-to-end payment proof size and verification time remain open under F36.')
    archive_status = archive(paragraph) if args.archive else 'verification only'
    print(json.dumps(dict(status='PASS', ripple=ripple, carry_save=csa,
                          carry_save_minus_ripple_bits=csa['committed_bits']-ripple['committed_bits'],
                          maximum_width_in_receiver_envelope=limit, z3_version=z3.get_version_string(),
                          z3_counterexamples={'majority_word':'unsat', 'exact_column_sum':'unsat', 'width_boundary':'unsat'},
                          repository_replays=replays, archive=archive_status, public_v09_sha256=PUBLIC_HASH,
                          serialized_payment_proof_bytes=None, full_payment_verifier_ms=None,
                          scope='Fixed public index. Counts describe these Boolean circuits with local constant folding and dead-node elimination. The byte model preserves all non-row fields of T1768 and assumes one witness WU per byte. Private input fixtures use valid scalars. The circuits check HMAC only.')))


if __name__ == '__main__':
    main()
