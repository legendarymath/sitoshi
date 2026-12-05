"""Check public-word substitution in the last four rounds of the BIP-32 master HMAC.

Run from any directory. Add --record to typeset and install the archival note.
Circuit inputs are the eight words after round 76 and four expanded schedule
words. Depth starts there. Ch uses one AND per bit. The ripple adder uses the
one-AND majority identity. XOR, inversion and fanout have zero AND depth.
Only public constants are folded. Counts include the final equality reduction.
"""

import argparse
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
MASK = (1 << 64) - 1
KEY = b'Bitcoin seed'
CURRENT_PDF = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cube_root(value):
    lo, hi = 0, 1 << ((value.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= value:
            lo = mid
        else:
            hi = mid
    return lo


primes = []
for candidate in range(2, 410):
    if all(candidate % p for p in primes if p * p <= candidate):
        primes.append(candidate)
IV = [math.isqrt(p << 128) & MASK for p in primes[:8]]
K = [cube_root(p << 192) & MASK for p in primes[:80]]


def rotate(value, shift):
    return ((value >> shift) | (value << (64 - shift))) & MASK


def expand(block):
    require(len(block) == 128, 'SHA-512 block length')
    words = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 128, 8)]
    for i in range(16, 80):
        x, y = words[i - 15], words[i - 2]
        small0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        small1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        words.append((words[i - 16] + small0 + words[i - 7] + small1) & MASK)
    return words


def advance(state, words, count):
    a, b, c, d, e, f, g, h = state
    for i in range(count):
        sigma1 = rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)
        t1 = (h + sigma1 + (g ^ (e & (f ^ g))) + K[i] + words[i]) & MASK
        sigma0 = rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)
        t2 = sigma0 + (a ^ ((a ^ b) & (a ^ c)))
        a, b, c, d, e, f, g, h = (t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g
    return [a, b, c, d, e, f, g, h]


def outer_fixture(seed):
    key_block = KEY.ljust(128, b'\0')
    ipad = bytes(x ^ 0x36 for x in key_block)
    opad = bytes(x ^ 0x5c for x in key_block)
    inner = hashlib.sha512(ipad + seed).digest()
    mid = [(x + y) & MASK for x, y in zip(IV, advance(IV, expand(opad), 80))]
    words = expand(inner + b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big'))
    digest = hmac.digest(KEY, seed, 'sha512')
    final = advance(mid, words, 80)
    reconstructed = b''.join(((x + y) & MASK).to_bytes(8, 'big') for x, y in zip(mid, final))
    require(reconstructed == digest, 'full master HMAC differs from hashlib')
    # Digest order is E80, E79, E78, E77 after subtracting the outer midstate.
    target = [((int.from_bytes(digest[8*i:8*i+8], 'big') - mid[i]) & MASK) for i in (7, 6, 5, 4)]
    return advance(mid, words, 76), words[76:], target, digest[32:], mid[4:]


def symbolic_equivalence():
    word = z3.BitVecSort(64)
    start = [z3.BitVec('initial_%d' % i, 64) for i in range(3)]
    public = [z3.BitVec('public_%d' % i, 64) for i in range(4)]
    forward, checks = [], []
    for i in range(4):
        # Each function fixes its D, H, K and schedule word and takes E, F, G.
        # Proving the substitution for arbitrary functions covers SHA-512 here.
        step = z3.Function('step_%d' % i, word, word, word, word)
        forward.append(step(*(list(reversed(forward)) + start)[:3]))
        independent = step(*(list(reversed(public[:i])) + start)[:3])
        checks.append(independent == public[i])
    reference = z3.And(*[a == b for a, b in zip(forward, public)])
    solver = z3.SolverFor('QF_UFBV')
    solver.add(reference != z3.And(*checks))
    require(solver.check() == z3.unsat, 'four-equation substitution failed')
    for omitted in range(4):
        solver = z3.SolverFor('QF_UFBV')
        solver.add(z3.Not(reference), *[c for i, c in enumerate(checks) if i != omitted])
        require(solver.check() == z3.sat, 'missing-equation control failed')
    return {'different_predicate': 'unsat', 'omit_one_equation_in_abstract_recurrence': ['sat'] * 4}


# Each bit is (fixture value, secret AND depth). A depth of -1 means public.
def word_bits(value, public=False):
    return [((value >> bit) & 1, -1 if public else 0) for bit in range(64)]


def xor(a, b):
    return a[0] ^ b[0], max(a[1], b[1])


class Circuit:
    def __init__(self):
        self.gates = 0

    def and_bit(self, a, b):
        if a[1] < 0:
            return b if a[0] else (0, -1)
        if b[1] < 0:
            return a if b[0] else (0, -1)
        self.gates += 1
        return a[0] & b[0], 1 + max(a[1], b[1])

    def add(self, left, right):
        carry = (0, -1)
        out = []
        for i, (x, y) in enumerate(zip(left, right)):
            out.append(xor(xor(x, y), carry))
            if i < 63:
                carry = xor(x, self.and_bit(xor(x, y), xor(x, carry)))
        return out

    def next_e(self, d, h, e, f, g, schedule, constant):
        sigma = [xor(xor(e[(i + 14) % 64], e[(i + 18) % 64]), e[(i + 41) % 64]) for i in range(64)]
        choose = [xor(z, self.and_bit(x, xor(y, z))) for x, y, z in zip(e, f, g)]
        left = self.add(self.add(sigma, choose), word_bits(constant, public=True))
        return self.add(self.add(d, h), self.add(left, schedule))

    def conjunction(self, bits):
        while len(bits) > 1:
            bits = [self.and_bit(bits[i], bits[i + 1]) for i in range(0, len(bits) - 1, 2)] + (bits[-1:] if len(bits) % 2 else [])
        return bits[0]


def circuit_cost(state, schedule, target, parallel):
    circuit = Circuit()
    a, b, c, d, e, f, g, h = map(word_bits, state)
    history = [e, f, g]
    comparisons = []
    for i, (d_word, h_word) in enumerate(zip([d, c, b, a], [h, g, f, e])):
        actual = circuit.next_e(d_word, h_word, *history[:3], word_bits(schedule[i]), K[76 + i])
        expected = word_bits(target[i], public=True)
        comparisons.extend(xor((1, -1), xor(x, y)) for x, y in zip(actual, expected))
        history.insert(0, expected if parallel else actual)
    accepted, depth = circuit.conjunction(comparisons)
    return bool(accepted), (circuit.gates, depth)


def parallel_accepts(state, schedule, target):
    a, b, c, d, e, f, g, h = state
    history = [e, f, g]
    for i, (dw, hw) in enumerate(zip([d, c, b, a], [h, g, f, e])):
        x, y, z = history[:3]
        sigma = rotate(x, 14) ^ rotate(x, 18) ^ rotate(x, 41)
        result = (dw + hw + sigma + (z ^ (x & (y ^ z))) + schedule[i] + K[76 + i]) & MASK
        if result != target[i]:
            return False
        history.insert(0, target[i])
    return True


def measure():
    rows = []
    rejected = 0
    for i in range(32):
        seed = hashlib.sha512(b'Sitoshi parallel outer checks v1' + i.to_bytes(2, 'big')).digest()
        state, schedule, target, code, mid = outer_fixture(seed)
        require(parallel_accepts(state, schedule, target), 'valid chain code rejected')
        serial_ok, serial = circuit_cost(state, schedule, target, False)
        parallel_ok, parallel = circuit_cost(state, schedule, target, True)
        require(serial_ok and parallel_ok, 'bit-circuit mismatch')
        for bit in range(256):
            changed = bytearray(code)
            changed[bit // 8] ^= 1 << (bit % 8)
            claim = [((int.from_bytes(changed[8*j:8*j+8], 'big') - mid[j]) & MASK) for j in (3, 2, 1, 0)]
            require(not parallel_accepts(state, schedule, claim), 'changed chain code accepted')
            if bit in (0, 64, 128, 192):
                require(not circuit_cost(state, schedule, claim, True)[0], 'bit-circuit accepted a changed word')
            rejected += 1
        rows.append((*serial, *parallel))
    def bounds(values):
        return [min(values), max(values)]
    return {'seeds': len(rows), 'changed_chain_codes_rejected': rejected,
            'serial_and_gates': bounds([r[0] for r in rows]), 'serial_and_layers': bounds([r[1] for r in rows]),
            'parallel_and_gates': bounds([r[2] for r in rows]), 'parallel_and_layers': bounds([r[3] for r in rows]),
            'paired_layers_saved': bounds([r[1] - r[3] for r in rows])}


def replay(scratch):
    # Earlier release checks can update their own archival working copy.
    checkout = scratch / 'replay'
    for name in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / name, checkout / name, ignore=shutil.ignore_patterns('__pycache__'))
    previous = checkout / 'implementation/formal/release_bip32_chaincode_outer_tail_z3.py'
    run = subprocess.run([sys.executable, str(previous)], cwd=checkout, text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError((run.stdout + run.stderr)[-4000:])
    for offset, ch in enumerate(run.stdout):
        if ch != '{':
            continue
        try:
            record, _ = json.JSONDecoder().raw_decode(run.stdout[offset:])
        except ValueError:
            continue
        if isinstance(record, dict) and 'repository_replay' in record:
            break
    else:
        raise ValueError('Turn 1015 emitted no repository replay receipt')
    require(record.get('status') == 'PASS', 'Turn 1015 status')
    evidence = record['repository_replay']
    require(evidence['lms_wire_bytes'] == {'39_spread': 49558, '40_spread': 50776, '41_spread': 51994, '44_adjacent': 49568, '45_adjacent': 50722, '46_adjacent': 51812}, 'LMS wire replay')
    scope = evidence['sitoshi_key_scope']
    require(scope['admitted_key_counts_for_distinct_digests'] == [16] and scope['atomic_ledger_transition'] == 'proved' and scope['cached_digest_control'] == 'passed', 'SIT-BIP-0002 replay')
    return evidence


def archive(stats, scratch, record):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    marker = '// release-bip32-parallel-chaincode-checks-v1'
    note = f'''{marker}
== Four independent checks of the public BIP-32 master chain code

The public chain code and the fixed outer HMAC midstate determine E77 through E80. Each of the last four SHA-512 rounds can read its earlier E words directly from that statement. The verifier must enforce all four equalities. Z3 proved their conjunction equivalent to forward evaluation for arbitrary round functions. On {stats['seeds']} fixed-length seed fixtures the implementation matched the complete master HMAC and rejected {stats['changed_chain_codes_rejected']} one-bit changes to the public chain code.

Counting from the round-76 state and the four expanded schedule words through the final equality check, the serial circuit used {stats['serial_and_layers'][0]}–{stats['serial_and_layers'][1]} AND layers. The independent checks used {stats['parallel_and_layers'][0]}–{stats['parallel_and_layers'][1]}. The corresponding AND gate counts were {stats['serial_and_gates'][0]}–{stats['serial_and_gates'][1]} and {stats['parallel_and_gates'][0]}–{stats['parallel_and_gates'][1]}. The model uses ripple addition, free XOR and free fanout. Turn 1003 measured 3,307,788 serialized bytes for the earlier native construction. Proof size and verifier time for this substitution remain open. A wallet recovery claim also requires a binding to the enrolled Bitcoin output.

=== Related wallet evidence under review

For SIT-BIP-0412 R6, Turn 1011 found that two default Taproot sponsor signatures filled the weight cap at all 16 tested depths. Using one explicit ALL signature in that pair exceeded the cap by 1 WU at every depth. Independent review of the pin bound remains open.

For SIT-BIP-0413, Turn 1012 restored the enrolled ML-DSA-44 key from 32 seed bytes in eight fixtures. The wallet still needs its recovery branch and enrollment record. Turn 1013 passed the R7 wallet freeze regression. Turn 1014 mined two fee-sponsorship packages on Core 28 with the same 65-byte recipient signature. The children each weighed 847 WU and paid 2,000 and 8,000 sat respectively. The 445 WU parent used a Taproot key-path surrogate. The proposed one-time-signature parent remains subject to independent review.
'''
    text = before.decode('utf-8')
    if marker in text:
        require(note in text.replace('\r\n', '\n'), 'archival marker exists with different results')
        updated = before
    else:
        updated = before + ('\n\n' + note).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as staged:
        staged.write(updated)
        candidate = Path(staged.name)
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(scratch / 'draft.pdf')], check=True, cwd=ROOT)
        require(draft.read_bytes() == before, 'archival draft changed during compilation')
        if record and updated != before:
            os.chmod(candidate, draft.stat().st_mode & 0o777)
            os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'typeset and recorded' if record else 'typeset for verification'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == CURRENT_PDF, 'public v0.7 SHA-256 mismatch')
    proof = symbolic_equivalence()
    stats = measure()
    with tempfile.TemporaryDirectory() as temporary:
        scratch = Path(temporary)
        replayed = replay(scratch)
        archival = archive(stats, scratch, args.record)
    print(json.dumps({'status': 'PASS', 'archive': archival, 'z3': proof, 'tail_circuit': stats,
                      'repository_replay': replayed, 'public_v07_sha256': CURRENT_PDF,
                      'scope': 'Tail predicate only. Native proof bytes, verifier latency and output ownership remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
