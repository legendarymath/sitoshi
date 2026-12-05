"""Certify SHA-512 word addition over Goldilocks and replay it on BIP-32 master HMACs.

Every operand and result is a range-checked 64-bit word. The low bits must be
openings of those SAME words. An independently supplied low digit is unsound.
This is a relation and trace checker, not a proof system or a wallet protocol.
"""
import argparse
from collections import Counter
import hashlib
import hmac
import json
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
B = 1 << 64
MASK = B - 1
P = B - (1 << 32) + 1
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MASTER_KEY = b'Bitcoin seed'
VECTOR_IL = 'e8f32e723decf4051aefac8e2c93c9c5b214313817cdb01a1494b917c8436b35'
VECTOR_IR = '873dff81c02f525623fd1fe5167eac3a55a049de3d314bb42ee227ffed37d508'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def field_certificates():
    # All integers in [0, m*(B-1)] are sums of m words, by filling one word
    # at a time. Thus the aggregate S loses no information for this query.
    S, out, carry, multiple = z3.Ints('S out carry multiple')
    rows = {}
    for m in (2, 4, 5, 6, 7):
        delta = S - out - B * carry
        base = [S >= 0, S <= m * MASK, out >= 0, out < B,
                carry >= 0, carry < m, delta == multiple * P, multiple != 0]
        attempts = []
        for bits in range(5):
            radix = 1 << bits
            solver = z3.Solver()
            solver.set(timeout=20000)
            solver.add(*base, delta % radix == 0)
            result = solver.check()
            require(result in (z3.sat, z3.unsat), solver.reason_unknown())
            row = {'low_bits': bits, 'nonzero_discrepancy': str(result)}
            if result == z3.sat:
                model = solver.model()
                total, proposed, quotient = [model.eval(v).as_long() for v in (S, out, carry)]
                residual = total - proposed - B * quotient
                require(residual != 0 and residual % P == residual % radix == 0, 'lower-width control')
                row['discrepancy_in_field_moduli'] = residual // P
            attempts.append(row)
            if result == z3.unsat:
                break
        require(attempts[-1]['nonzero_discrepancy'] == 'unsat', 'no sound width')
        k = attempts[-1]['low_bits']
        # Independent upper bound: delta is a multiple of both coprime
        # moduli, while abs(delta) <= m*B-1. Smaller widths have SAT witnesses.
        require((1 << k) * P > m * B - 1 and math.gcd(1 << k, P) == 1, 'integer certificate')
        rows[m] = {'minimum_low_bits': k, 'search': attempts}
    return rows


def root_floor(n, degree):
    lo, hi = 0, 1 << ((n.bit_length() + degree - 1) // degree)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** degree <= n:
            lo = mid
        else:
            hi = mid
    return lo


def sha_constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    def fractions(ps, degree):
        return tuple(root_floor(p << (64 * degree), degree) & MASK for p in ps)
    return fractions(primes[:8], 2), fractions(primes, 3)


IV, K = sha_constants()


def rotr(x, n):
    return ((x >> n) | (x << (64 - n))) & MASK


def check_relation(words, out, carry, low_carry, bits):
    m = len(words)
    if not (0 <= out < B and 0 <= carry < m and 0 <= low_carry < m):
        return False
    if any(x < 0 or x >= B for x in words):
        return False
    radix = 1 << bits
    low_sum = sum(x % radix for x in words)
    return ((sum(words) - out - B * carry) % P == 0 and
            (low_sum - out % radix - radix * low_carry) % P == 0)


class Trace:
    def __init__(self, certs):
        self.certs = certs
        self.counts = Counter()

    def add(self, *words):
        m = len(words)
        bits = self.certs[m]['minimum_low_bits']
        radix = 1 << bits
        carry, out = divmod(sum(words), B)
        low_carry = sum(x % radix for x in words) // radix
        require(check_relation(words, out, carry, low_carry, bits), 'honest trace rejected')
        self.counts[m] += 1
        return out


def compress(state, block, add, fused):
    require(len(block) == 128, 'SHA-512 block length')
    w = [int.from_bytes(block[i:i+8], 'big') for i in range(0, 128, 8)]
    for t in range(16, 80):
        x, y = w[t-15], w[t-2]
        s0 = rotr(x, 1) ^ rotr(x, 8) ^ (x >> 7)
        s1 = rotr(y, 19) ^ rotr(y, 61) ^ (y >> 6)
        w.append(add(w[t-16], s0, w[t-7], s1))
    a, b, c, d, e, f, g, h = state
    for constant, word in zip(K, w):
        big1 = rotr(e, 14) ^ rotr(e, 18) ^ rotr(e, 41)
        choose = g ^ (e & (f ^ g))
        big0 = rotr(a, 28) ^ rotr(a, 34) ^ rotr(a, 39)
        majority = (a & b) ^ (a & c) ^ (b & c)
        common = (h, big1, choose, constant, word)
        if fused:
            next_e = add(*common, d)
            next_a = add(*common, big0, majority)
        else:
            t1 = add(*common)
            t2 = add(big0, majority)
            next_e = add(d, t1)
            next_a = add(t1, t2)
        a, b, c, d, e, f, g, h = next_a, a, b, c, next_e, e, f, g
    return tuple(add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h)))


def pad_state(mask):
    key_block = MASTER_KEY.ljust(128, b'\0')
    block = bytes(x ^ mask for x in key_block)
    return compress(IV, block, lambda *v: sum(v) & MASK, False)


def finish(state, payload, trace, fused):
    # Exactly one public 128-byte ipad/opad block precedes this payload.
    require(len(payload) <= 111, 'fixture requires another SHA-512 block')
    block = (payload + b'\x80').ljust(112, b'\0') + ((128 + len(payload)) * 8).to_bytes(16, 'big')
    return b''.join(x.to_bytes(8, 'big') for x in compress(state, block, trace.add, fused))


def check_master(certs):
    vector = bytes(range(16))
    seeds = [vector, bytes(64), b'\xff' * 64, bytes(range(64))]
    seeds.extend(hashlib.sha512(b'Sitoshi/BIP32/goldilocks/' + i.to_bytes(4, 'big')).digest() for i in range(16))
    require(hmac.digest(MASTER_KEY, vector, 'sha512').hex() == VECTOR_IL + VECTOR_IR, 'BIP-32 vector 1')
    inner, outer = pad_state(0x36), pad_state(0x5c)
    profiles = {}
    for name, fused in [('ordinary', False), ('direct', True)]:
        reference = None
        for seed in seeds:
            trace = Trace(certs)
            inner_digest = finish(inner, seed, trace, fused)
            actual = finish(outer, inner_digest, trace, fused)
            require(actual == hmac.digest(MASTER_KEY, seed, 'sha512'), 'master HMAC mismatch')
            counts = dict(sorted(trace.counts.items()))
            if reference is None:
                reference = counts
            require(reference == counts, 'input-dependent trace shape')
        profiles[name] = {'arity_counts_per_master': reference, 'additions_per_master': sum(reference.values())}
    # Two 80-round compressions. The 64 schedule extensions and eight
    # feed-forward additions in each compression are common to both schedules.
    require(profiles['ordinary']['arity_counts_per_master'] == {2: 496, 4: 128, 5: 160}, 'ordinary schedule')
    require(profiles['direct']['arity_counts_per_master'] == {2: 16, 4: 128, 6: 160, 7: 160}, 'direct schedule')
    return {'fixtures': len(seeds), 'seed_lengths_bytes': sorted(set(map(len, seeds))), 'profiles': profiles}


def range_controls(certs):
    for m, cert in certs.items():
        bits = cert['minimum_low_bits']
        words = [MASK] * m
        carry, out = divmod(sum(words), B)
        low = sum(x % (1 << bits) for x in words) // (1 << bits)
        require(check_relation(words, out, carry, low, bits), 'boundary control')
        variants = [(words, out ^ 1, carry, low), (words, out, m, low),
                    (words, out, carry, (low + 1) % m), ([B] + words[1:], out, carry, low)]
        require(all(not check_relation(*v, bits) for v in variants), 'malformed trace accepted')


def replay(filename):
    path = ROOT / 'implementation/formal' / filename
    proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=300)
    require(proc.returncode == 0, filename + ' failed: ' + proc.stderr[-1200:])
    # Some liboqs builds print a diagnostic before the JSON receipt.
    decoder = json.JSONDecoder()
    for pos, ch in enumerate(proc.stdout):
        if ch == '{':
            try:
                obj, end = decoder.raw_decode(proc.stdout, pos)
            except ValueError:
                continue
            if not proc.stdout[end:].strip():
                return obj
    raise ValueError(filename + ' produced no complete receipt')


def prior_work():
    frames = replay('release_pq_frame_overhead_z3.py')
    reference = replay('release_ots_key_reference_scope_z3.py')
    sizes = {k: v['verified_frame_bytes'] for k, v in frames['schemes'].items()}
    require(frames['budget_bytes'] == 8192 and sizes == {'Falcon-padded-512': 1570, 'ML-DSA-44': 3739, 'SQIsign-p324-3': 286}, 'frame regression')
    require(reference['inputs'] == reference['distinct_fixture_digests'] == 16 and reference['admitted_key_counts_for_distinct_digests'] == [16] and reference['atomic_ledger_transition'] == 'proved', 'key-reference regression')
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(hashlib.sha256(public.read_bytes()).hexdigest() == PUBLIC_SHA, 'public checksum mismatch')
    return {'frame_bytes': sizes, 'distinct_key_reference_digests': 16, 'public_v07_sha256': PUBLIC_SHA}


def archive(master, certs):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = path.read_bytes()
    marker = '// RELEASE-BIP32-GOLDILOCKS-DIRECT-SUMS-1'
    old = master['profiles']['ordinary']['additions_per_master']
    new = master['profiles']['direct']['additions_per_master']
    widths = ', '.join(str(certs[m]['minimum_low_bits']) for m in (2, 4, 5, 6, 7))
    section = ('\n\n' + marker + '\n== BIP-32 seed recovery: checking SHA-512 round sums\n\n'
               + f'The release checker reproduced the full master HMAC on {master["fixtures"]} seeds, including BIP-32 test vector 1. With both public HMAC pad states precomputed, the ordinary schedule used {old} modular additions per master HMAC. Writing the two round outputs directly used {new}. The comparison counts modular additions in these two schedules. Each direct sum has more operands. Prover time, proof bytes and total constraint cost remain unmeasured.\n\n'
               + f'For 2, 4, 5, 6 and 7 unsigned 64-bit operands, the minimum low-bit check widths were respectively {widths}. The model checks the addition modulo the Goldilocks prime and checks the low digit of those same words. It bounds the claimed carry from zero through the operand count minus one. Together the checks force integer equality. An implementation must constrain each word and bind its low digit to its bit decomposition.\n\n'
               + 'Turn 1035 verified that the SR-1 record exposes classical sibling spending keys. Its audit found the same-output spending policy satisfiable with the original activation condition. The master HMAC result supplies one arithmetic component. Private output binding, a serialized recovery proof and independent Red-Team clearance remain open.\n')
    addition = section.encode('utf-8')
    if marker.encode() in before:
        require(addition in before, 'existing archival section differs')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=path.parent) as directory:
        candidate = Path(directory) / path.name
        # Relative includes and image paths resolve from the source directory.
        with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as f:
            trial = Path(f.name)
            f.write(before + addition)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(trial), str(Path(directory) / 'review.pdf')], cwd=ROOT, check=True, timeout=180)
            shutil.copy2(trial, candidate)
            shutil.copymode(path, candidate)
            require(path.read_bytes() == before, 'archival draft advanced during verification')
            candidate.replace(path)
        finally:
            trial.unlink(missing_ok=True)
    return 'recorded and typeset'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    certs = field_certificates()
    range_controls(certs)
    master = check_master(certs)
    prior = prior_work()
    result = {'status': 'PASS', 'master_hmac': master, 'z3': certs, 'repository_replay': prior,
              'scope': 'Two SHA-512 schedules over range-checked bit-decomposed words. The measured unit is a modular addition relation. No commitment, full derivation proof, security-level estimate or serialized proof is produced.'}
    if args.archive:
        result['archive'] = archive(master, certs)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
