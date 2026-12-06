"""Check the SR-1 round equations with derived Goldilocks quotients.

Run from any directory with Python 3, z3-solver and Typst on PATH.
The candidate uses the existing bounded round words and their bound low bits.
Only the explicit carry field is measured. No private proof is generated.
"""
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
M = 1 << 64
MASK = M - 1
P = M - (1 << 32) + 1
INV_M = pow(M, -1, P)
ALPHABET = [(e, a) for e in range(6) for a in range(7) if -1 <= a - e <= 2]


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def solver_check(expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    actual = solver.check()
    check(actual == expected, f'expected {expected}, got {actual}: {solver.reason_unknown()}')
    return str(actual)


def prove_round_bounds():
    # The six factors below exhaust P-1. The order certificate establishes
    # that arithmetic modulo P is in a field, as the split range polynomial requires.
    factors = (2, 3, 5, 17, 257, 65537)
    check((1 << 32) * math.prod(factors[1:]) == P - 1, 'factorization')
    for prime in factors:
        check(all(prime % i for i in range(2, math.isqrt(prime) + 1)), 'prime factor')
    check(pow(7, P - 1, P) == 1, 'order certificate')
    check(all(math.gcd(pow(7, (P - 1) // prime, P) - 1, P) == 1 for prime in factors), 'order factors')
    total, word, q, alias = z3.Ints('round_total output_word derived_integer_q alias')
    result = {}
    for terms in (6, 7):
        # Once the split polynomial vanishes, q has a representative 0..terms-1.
        equation = total - word - M * q == P * alias
        bounds = [total >= 0, total <= terms * MASK, word >= 0, word < M, q >= 0, q < terms]
        result[f'{terms}_terms_alias_outside_seven'] = solver_check(z3.unsat, *bounds, equation, z3.Or(alias <= -8, alias >= 8))
    # M is divisible by 8. Equality of the bound low three bits therefore
    # forces P*alias = 0 mod 8. Combine this with the first two lemmas.
    result['nonzero_alias_survives_bound_low_bits'] = solver_check(z3.unsat, alias >= -7, alias <= 7, alias != 0, (P % 8 * alias) % 8 == 0)
    result['exact_round_has_out_of_range_quotient'] = solver_check(z3.unsat, total >= 0, total <= terms * MASK, word >= 0, word < M, total == M * q + word, z3.Or(q < 0, q >= terms))
    return result


def external_wots_check():
    # SLH-DSA-SHA2-128s uses 32 message digits and 3 checksum digits in base 16.
    # c counts the verifier's remaining message-chain steps. The three checksum
    # chains contribute 45 minus the sum of c's three digits.
    c, lo, mid, hi = z3.Ints('wots_checksum digit_lo digit_mid digit_hi')
    domain = [c >= 0, c <= 480, c == lo + 16 * mid + 256 * hi]
    for digit in (lo, mid, hi):
        domain += [digit >= 0, digit < 16]
    work = c + 45 - lo - mid - hi
    outcomes = {
        'outside_chain_step_interval': solver_check(z3.unsat, *domain, z3.Or(work < 45, work > 510)),
        'off_fifteen_step_grid': solver_check(z3.unsat, *domain, work % 15 != 0),
        'minimum_attained': solver_check(z3.sat, *domain, c == 0, work == 45),
        'maximum_attained': solver_check(z3.sat, *domain, c == 480, work == 510),
    }
    costs = [v + 45 - sum((v >> shift) & 15 for shift in (0, 4, 8)) for v in range(481)]
    check((min(costs), max(costs)) == (45, 510), 'independent WOTS+ enumeration')
    return outcomes


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


PRIMES = [n for n in range(2, 410) if all(n % i for i in range(2, math.isqrt(n) + 1))]
K = [cube_root(p << 192) & MASK for p in PRIMES[:80]]
IV = tuple(math.isqrt(p << 128) & MASK for p in PRIMES[:8])


def rotate(x, n):
    return ((x >> n) | (x << (64 - n))) & MASK


def schedule(block):
    check(len(block) == 128, 'block length')
    w = [int.from_bytes(block[i:i+8], 'big') for i in range(0, 128, 8)]
    for i in range(16, 80):
        x, y = w[i-15], w[i-2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        w.append((w[i-16] + s0 + w[i-7] + s1) & MASK)
    return w


def range_product(q, terms):
    # t, t+4, t+6 pair the roots (0,5), (1,4), (2,3).
    # Count only variable-by-variable field products, excluding constant scaling.
    products = 0
    def mul(x, y):
        nonlocal products
        products += 1
        return (x * y) % P
    t = mul(q, q - 5)
    value = mul(mul(t, t + 4), t + 6)
    if terms == 7:
        value = mul(value, q - 6)
    return value, products


def derived_check(inputs, output):
    # Reference evaluation projects from the same words for both checks.
    # An AIR using independently supplied low bits would need binding constraints.
    check(0 <= output < M and all(0 <= x < M for x in inputs), 'word domain')
    residue = (sum(x % P for x in inputs) - output % P) % P
    q = residue * INV_M % P
    value, products = range_product(q, len(inputs))
    low_ok = (sum(x & 7 for x in inputs) & 7) == (output & 7)
    return value == 0 and low_ok, q, products


def compress(state, block, record=None):
    a, b, c, d, e, f, g, h = state
    for constant, word in zip(K, schedule(block), strict=True):
        big1 = rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)
        big0 = rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)
        common = (h, big1, (e & f) ^ (~e & g), constant, word)
        e_inputs = common + (d,)
        a_inputs = common + (big0, (a & b) ^ (a & c) ^ (b & c))
        next_e, next_a = sum(e_inputs) & MASK, sum(a_inputs) & MASK
        if record is not None:
            ok_e, qe, pe = derived_check(e_inputs, next_e)
            ok_a, qa, pa = derived_check(a_inputs, next_a)
            check(ok_e and ok_a and pe + pa == 7, 'derived range check')
            expected = (sum(e_inputs) // M, sum(a_inputs) // M)
            check((qe, qa) == expected and expected in ALPHABET, 'carry disagreement')
            for inputs, output in ((e_inputs, next_e), (a_inputs, next_a)):
                for delta in (1, 8):
                    check(not derived_check(inputs, (output + delta) & MASK)[0], 'altered arithmetic word accepted')
            record.append(expected)
        a, b, c, d, e, f, g, h = next_a, a, b, c, next_e, e, f, g
    return tuple((x + y) & MASK for x, y in zip(state, (a, b, c, d, e, f, g, h)))


def final_block(payload):
    check(len(payload) == 64, 'BIP-32 fixture payload length')
    return payload + bytes([128]) + bytes(47) + (192 * 8).to_bytes(16, 'big')


def state_bytes(words):
    return b''.join(x.to_bytes(8, 'big') for x in words)


def fixtures():
    key = b'Bitcoin seed'
    key_block = key.ljust(128, bytes(1))
    inner = compress(IV, bytes(x ^ 0x36 for x in key_block))
    outer = compress(IV, bytes(x ^ 0x5c for x in key_block))
    check(len(ALPHABET) == 22, 'round-pair radix')
    rows_total = 0
    for i in range(32):
        seed = hashlib.sha512(b'Sitoshi SR-1 derived quotient fixture/' + bytes([i])).digest()
        rows = []
        digest = state_bytes(compress(inner, final_block(seed), rows))
        complete = state_bytes(compress(outer, final_block(digest), rows))
        check(complete == hmac.digest(key, seed, 'sha512'), 'full HMAC mismatch')
        check(len(rows) == 160, 'round count')
        rank = 0
        for pair in rows:
            rank = 22 * rank + ALPHABET.index(pair)
        width = ((22 ** len(rows) - 1).bit_length() + 7) // 8
        raw = rank.to_bytes(width, 'big')
        check(len(raw) == 90, 'explicit reference carry record')
        decoded = int.from_bytes(raw, 'big')
        for wanted in reversed(rows):
            decoded, digit = divmod(decoded, 22)
            check(ALPHABET[digit] == wanted, 'reference decode mismatch')
        check(decoded == 0, 'reference decode remainder')
        rows_total += len(rows)
    return {'full_HMACs': 32, 'checked_rounds': rows_total, 'reference_carry_B_per_seed': width, 'explicit_carry_B_with_derived_checks': 0, 'range_products_per_round': 7, 'range_degrees': [6, 7]}


def release_hashes():
    expected = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, name = line.split(maxsplit=1)
        name = Path(name.lstrip('*')).name
        check(name not in expected, 'duplicate release entry')
        actual = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
        check(actual == digest.lower(), f'release digest mismatch for {name}')
        expected[name] = actual
    check(all(f'Sitoshi-PQ-BTC-v0.{i}.pdf' in expected for i in range(1, 8)), 'incomplete release manifest')
    check(expected['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'v0.7 digest')
    return expected


def archive():
    heading = '= SR-1 round verification with derived carries'
    section = '''

= SR-1 round verification with derived carries

A BIP-32 master HMAC over a 64-byte seed has two seed-dependent SHA-512 compression blocks. Each round produces two new words. Given bounded input and output words, the verifier computes each carry as the field difference between the input sum and the output, divided by the field residue of two to the power 64. The six-term update admits carries 0 through 5. The seven-term update admits 0 through 6. A polynomial with those roots checks the range. Equality of the lowest three sum bits, taken from the same words, excludes every remaining multiple of the Goldilocks prime.

The RunPod check reconstructed 32 complete master HMACs against the standard library. Across 5,120 rounds it recovered both integer quotients exactly. The radix-22 reference record occupied 90 bytes per seed. Computing the quotients removed the explicit carry field. The two range polynomials used seven variable-by-variable field multiplications per round in the reference evaluator and had degrees six and seven. A private proof must also bind the word decompositions, enforce the low-bit equations and pay for the resulting constraint degree. Its total byte count and verification time remain open.

Turn 1476 measured 12,701 and 12,781 bytes for joint low-degree proofs of the two public SHA-512 schedules. Separate proofs on the same fixtures totaled 23,946 and 23,610 bytes. Turn 1474 reported a distinct frozen FRI accounting threshold of 12 recoveries for a 30,720-byte allowance per recovery. Neither measurement establishes a private single-seed proof under 30,000 bytes.

For the external SLH-DSA-SHA2-128s comparison, Z3 bounded the verifier's remaining chain steps within one WOTS+ signature at 45 through 510. Both endpoints are attainable. This count excludes FORS, authentication paths and the other hypertree layers. Turn 1471 separately measured a median 79.982 ms saved across four native restore-and-sign comparisons with a 4,096-byte writable worker page.

Turn 1473 measured 4,217,856 WU for 1,024 individually signed payment transactions, 4,556,800 WU for independently confirmable manifest payments, and 348,886 WU for one jointly signed transaction on private regtest. Only the joint transaction fit its full panel in one block. At Turn 1475 Red-Team recorded closure of the earlier restored-issuance and dust-receipt findings. Its SIT-BIP-0413 invoice-band finding remained open at the Turn 1476 cutoff.
'''
    before = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if heading.encode() in before:
        check(before.count(heading.encode()) == 1 and addition in before, 'existing archive section differs')
        candidate = before
    else:
        candidate = before + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as writer:
        path = Path(writer.name)
        writer.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as out:
            pdf = Path(out) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], cwd=ROOT, check=True)
            check(pdf.read_bytes().startswith(b'%PDF-'), 'private compilation output')
        check(DRAFT.read_bytes() == before, 'draft changed during verification')
        if candidate != before:
            os.chmod(path, DRAFT.stat().st_mode)
            os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)


def main():
    proofs = prove_round_bounds()
    wots = external_wots_check()
    # Check the factored evaluator against the literal split polynomial,
    # including field representatives adjacent to zero and to the last root.
    for terms in (6, 7):
        for q in list(range(16)) + [P - 2, P - 1]:
            check(range_product(q, terms)[0] == math.prod(q - j for j in range(terms)) % P, 'factored range polynomial')
    result = fixtures()
    hashes = release_hashes()
    archive()
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'round_lemmas': proofs, 'external_SLH_WOTS': wots, 'recovery': result, 'release_sha256': hashes, 'private_draft_compiled': True, 'scope': 'Explicit carry field only. Existing bounded words and bound low bits are prerequisites. Complete private proof size, AIR degree budget and verifier time remain unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
