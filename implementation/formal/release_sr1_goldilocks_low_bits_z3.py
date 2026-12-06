"""Verify a compact carry field for the two private-input BIP-32 HMAC blocks.

The exactness lemma requires the field value and the three low bits of each
operand and output to come from the same range-constrained 64-bit word. This
program checks arithmetic and a field encoding. It does not implement a STARK.
"""
import hashlib
import hmac
import json
import math
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
BASE = 1 << 64
MASK = BASE - 1
PRIME = BASE - (1 << 32) + 1
# T is the sum of five words. Relative to floor(T / BASE), adding d
# contributes 0 or 1 to the quotient, and adding sigma0 + maj adds 0..2.
PAIRS = sorted({(k + i, k + j) for k in range(5) for i in range(2) for j in range(3)})
RADIX = len(PAIRS)
RANK = {pair: i for i, pair in enumerate(PAIRS)}
RECORD_BYTES = ((RADIX ** 80 - 1).bit_length() + 7) // 8


def require(condition, message):
    if not condition:
        raise ValueError(message)


def query(name, clauses, expected, results):
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(*clauses)
    actual = solver.check()
    require(actual == expected, f'{name}: expected {expected}, got {actual}')
    results[name] = str(actual)


def formal():
    results = {}
    t, d, u, qe, qa = z3.Ints('common fifth_word extra_two carry_e carry_a')
    ranges = [0 <= t, t <= 5 * MASK, 0 <= d, d <= MASK, 0 <= u, u <= 2 * MASK]
    divisions = [0 <= t + d - qe * BASE, t + d - qe * BASE < BASE,
                 0 <= t + u - qa * BASE, t + u - qa * BASE < BASE]
    allowed = z3.Or(*[z3.And(qe == e, qa == a) for e, a in PAIRS])
    query('carry_pair_outside_alphabet', ranges + divisions + [z3.Not(allowed)], z3.unsat, results)
    x, out, q, k = z3.Ints('integer_sum output_word quotient alias_multiplier')
    delta = x - (q * BASE + out)
    bounds = [0 <= x, x <= 7 * MASK, 0 <= out, out < BASE, 0 <= q, q <= 6]
    query('field_alias_multiplier_outside_seven', bounds + [delta == k * PRIME,
          z3.Or(k <= -8, k >= 8)], z3.unsat, results)
    # If both checks pass, delta = k*p and delta = 0 mod 8. Reduce p mod 8
    # first to keep the second Presburger query small on older pod Z3 builds.
    query('nonzero_field_alias_survives_low_three_bits', [k >= -7, k <= 7,
          k != 0, ((PRIME % 8) * k) % 8 == 0], z3.unsat, results)
    wrong = 4 * PRIME
    wrong_q, wrong_word = divmod(wrong, BASE)
    require((wrong_q, wrong_q) in RANK, 'negative control must use an encodable pair')
    query('two_bit_control_accepts_wrong_word', bounds + [x == 0, q == wrong_q,
          out == wrong_word, delta == -4 * PRIME, delta % 4 == 0, delta % 8 != 0], z3.sat, results)
    # External baseline. WOTS+ uses 32 base-16 message digits for n=16.
    # Under coordinatewise message dominance with at least one strict digit,
    # the digit-sum increase s is positive. Coordinatewise dominance of the
    # checksum digits would imply a nonnegative weighted checksum increase.
    s, c0, c1, c2 = z3.Ints('message_sum_increase checksum_low_delta checksum_mid_delta checksum_hi_delta')
    query('slh_wots_checksum_all_chains_nondecreasing', [s >= 1, s <= 480,
          c0 >= 0, c1 >= 0, c2 >= 0, c0 + 16*c1 + 256*c2 == -s], z3.unsat, results)
    return results


def icbrt(value):
    lo = 0
    hi = 1 << ((value.bit_length() + 2) // 3)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 3 <= value:
            lo = mid
        else:
            hi = mid
    return lo


def sha_constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % i for i in range(2, math.isqrt(n) + 1)):
            primes.append(n)
        n += 1
    return ([math.isqrt(p << 128) & MASK for p in primes[:8]],
            [icbrt(p << 192) & MASK for p in primes])


IV, CONSTANTS = sha_constants()


def rotate(word, bits):
    return ((word >> bits) | (word << (64 - bits))) & MASK


def compress(state, block):
    require(len(block) == 128, 'wrong SHA-512 block length')
    words = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 128, 8)]
    for i in range(16, 80):
        x, y = words[i - 15], words[i - 2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        words.append((words[i - 16] + s0 + words[i - 7] + s1) & MASK)
    a, b, c, d, e, f, g, h = state
    trace = []
    for constant, word in zip(CONSTANTS, words):
        upper_e = rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)
        upper_a = rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)
        common = h + upper_e + ((e & f) ^ (~e & g)) + constant + word
        extra = upper_a + ((a & b) ^ (a & c) ^ (b & c))
        next_e, next_a = (common + d) & MASK, (common + extra) & MASK
        trace.append((common + d, common + extra, next_e, next_a))
        a, b, c, d, e, f, g, h = next_a, a, b, c, next_e, e, f, g
    return [(x + y) & MASK for x, y in zip(state, (a, b, c, d, e, f, g, h))], trace


def master_hmac(seed):
    key = b'Bitcoin seed'.ljust(128, b'\x00')
    payload = seed
    traces = []
    for pad in (0x36, 0x5c):
        prefix_state, _ = compress(IV, bytes(x ^ pad for x in key))
        require(len(payload) == 64, 'expected a seed or a SHA-512 digest')
        final = payload + b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big')
        state, trace = compress(prefix_state, final)
        traces.append(trace)
        payload = b''.join(x.to_bytes(8, 'big') for x in state)
    require(payload == hmac.digest(b'Bitcoin seed', seed, 'sha512'), 'full HMAC mismatch')
    return traces


def encode(trace):
    require(len(trace) == 80, 'one record covers one compression block')
    rank = 0
    for se, sa, _, _ in trace:
        rank = rank * RADIX + RANK[(se // BASE, sa // BASE)]
    return rank.to_bytes(RECORD_BYTES, 'big')


def decode(packet):
    if len(packet) != RECORD_BYTES:
        return None
    rank = int.from_bytes(packet, 'big')
    if rank >= RADIX ** 80:
        return None
    pairs = []
    for _ in range(80):
        rank, digit = divmod(rank, RADIX)
        pairs.append(PAIRS[digit])
    return pairs[::-1]


def word_ok(total, output, quotient, bits=3):
    delta = total - output - quotient * BASE
    return 0 <= output < BASE and delta % PRIME == 0 and delta % (1 << bits) == 0


def verify_record(trace, packet):
    pairs = decode(packet)
    if pairs is None or len(trace) != len(pairs):
        return False
    return all(word_ok(se, e, qe) and word_ok(sa, a, qa)
               for (se, sa, e, a), (qe, qa) in zip(trace, pairs))


def recovery_replay():
    require((RADIX, RECORD_BYTES) == (22, 45), 'wrong alphabet or packet width')
    require(decode((RADIX ** 80).to_bytes(RECORD_BYTES, 'big')) is None, 'out-of-range rank accepted')
    q, alias = divmod(4 * PRIME, BASE)
    require(word_ok(0, alias, q, 2) and not word_ok(0, alias, q), 'two-bit negative control failed')
    observed = set()
    count = 0
    for i in range(32):
        seed = hashlib.sha512(b'SR1-low-three-bits-v1' + bytes([i])).digest()
        for trace in master_hmac(seed):
            packet = encode(trace)
            require(verify_record(trace, packet), 'valid record rejected')
            observed.update(decode(packet))
            changed = (int.from_bytes(packet, 'big') + 1) % (RADIX ** 80)
            require(not verify_record(trace, changed.to_bytes(RECORD_BYTES, 'big')), 'changed carry accepted')
            require(not verify_record(trace, packet[:-1]), 'short packet accepted')
            count += 1
    return {'seeds': 32, 'blocks': count, 'rounds_per_seed': 160, 'carry_B_per_seed': 2 * RECORD_BYTES,
            'encoding_radix': RADIX, 'distinct_pairs_in_fixtures': len(observed)}


def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('field outside tested serialization range')


def external_replay():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    result = {}
    for names, expected in [(('ML-DSA-44',), 3738),
                            (('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'), 7892)]:
        alg = next(name for name in names if name in enabled)
        msg = b'Sitoshi release editor external framing replay'
        with oqs.Signature(alg) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            require(signer.verify(msg, sig, pk), 'external signature verification failed')
            require(not signer.verify(msg + b'!', sig, pk), 'changed external message accepted')
        fields = compact_size(len(pk)) + pk + compact_size(len(sig)) + sig
        require(len(fields) == expected, f'{alg} two-field length changed')
        result[alg] = len(fields)
    return result


def release_hashes():
    directory = ROOT / 'specs/releases'
    recorded = {}
    for line in (directory / 'SHA256SUMS.txt').read_text().splitlines():
        if line.strip():
            digest, path = line.split(maxsplit=1)
            name = Path(path.lstrip('*')).name
            require(name not in recorded, 'duplicate checksum entry')
            recorded[name] = digest.lower()
    actual = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in directory.glob('*.pdf')}
    expected = {f'Sitoshi-PQ-BTC-v0.{i}.pdf' for i in range(1, 8)}
    require(set(actual) == expected and recorded == actual, 'public release manifest mismatch or milestone changed')
    require(actual['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'v0.7 digest mismatch')
    return actual


MARKER = '// SR1-GOLDILOCKS-LOW-THREE-V1'
SECTION = '''
= Seed recovery with a full-word carry check

SIT-BIP-0501 uses two seed-dependent SHA-512 compression blocks for a 64-byte BIP-32 seed. Turn 1458 recorded both updated-word carries in 180 bytes. In the full-word encoding, each round selects one of 22 carry pairs. Packing 80 selections into a single base-22 integer takes 45 bytes per block, or 90 bytes per seed. All 32 fixtures reproduced the complete standard-library HMAC. Each of the 64 blocks rejected a changed carry record.

An integer residual that vanishes in the Goldilocks field is a multiple of its prime modulus. The input and carry ranges bound that multiplier between −7 and 7. When the lowest three bits also agree, the multiplier is divisible by eight and must be zero. Two bits admit a residual of four times the modulus. A proof circuit must bind both checks to the same 64-bit word decompositions. The 90 bytes cover carry selections alone. The cost of enforcing those decompositions and the effect on a complete serialized recovery proof remain open.

Turn 1467 separately removed 29 and 31 bytes from one neighboring MPC view on two fixtures. These figures belong to a different proof representation. The external framing replay counted 3,738 bytes for the ML-DSA-44 key and signature fields and 7,892 bytes for SLH-DSA-128s, including each field's length prefix.

= Restored wallet issuance and the release vote

The SIT-BIP-0413 R8.12.1 candidate removes the separate 330-sat receipt. A restored wallet can direct an ordinary incoming payment or change to a quarantined address. Turn 1466 recorded fresh issuance in 806 of 806 drained-wallet histories, against zero of 806 under the preceding rule. Turn 1459 measured 616 WU with redirected change and 788 WU with a separate receipt on stock regtest. Turn 1465 produced a 7,856-byte SLH-DSA signature with one guarded 4,096-byte page for mutable signer state on a Linux host. Physical signer RAM and leakage remain unmeasured. At editorial review the council recorded one approval and an open Red-Team veto. R8.12.1 remains under review, and v0.7 remains the public specification.
'''


def update_draft():
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    addition = (MARKER + '\n' + SECTION).encode('utf-8')
    if MARKER.encode() in before:
        require(before.count(MARKER.encode()) == 1 and addition in before, 'archival entry differs')
        candidate = before
    else:
        candidate = before + b'\n\n' + addition
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
        staged = Path(f.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], check=True, cwd=ROOT)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private compile produced no PDF')
        require(draft.read_bytes() == before, 'draft changed during private compile')
        if candidate != before:
            shutil.copymode(draft, staged)
            os.replace(staged, draft)
    finally:
        staged.unlink(missing_ok=True)
    return 'private compile passed'


if __name__ == '__main__':
    report = {'z3_version': z3.get_version_string(), 'z3': formal(), 'recovery': recovery_replay(),
              'external_two_fields_B': external_replay(), 'release_sha256': release_hashes()}
    report['archive'] = update_draft()
    report['status'] = 'PASS'
    print(json.dumps(report, sort_keys=True))
