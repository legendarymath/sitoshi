"""Check terminal CKDpriv validity and its contribution to a weighted BIP84 relation.

Run from any directory. Pass --archive to compile and install the verified draft note.
The Boolean panels count AND calls after propagation of public constants. XOR is free.
They cover the changed terminal kernel; HMAC and weighted multiplication are excluded.
"""
import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
M = 1 << 256
GX = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
SIZES = (1, 16, 64, 256)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def formal_checks():
    p, t, w, subtract = z3.Ints('parent tweak weight subtract_order')
    total = p + t
    child = z3.If(total >= N, total - N, total)
    valid_parent = z3.And(0 < p, p < N)
    word = z3.And(0 <= t, t < M)
    traditional = z3.And(t < N, child != 0)
    folded = z3.And(t < N, t != N - p)
    # This is also the reduce-once selector used by the concrete ripple circuit.
    low_sum = z3.If(total >= M, total - M, total)
    select_reduced = z3.Or(total >= M, low_sum + M - N >= M)
    adjusted = low_sum + M - N
    low_adjusted = z3.If(adjusted >= M, adjusted - M, adjusted)
    wire_child = z3.If(select_reduced, low_adjusted, low_sum)
    checks = [
        ('exact BIP32 acceptance at the requested index', [valid_parent, word, traditional != folded]),
        ('reference circuit returns the canonical child', [valid_parent, word, t < N, wire_child != child]),
        ('shared complement fits one word', [valid_parent, z3.Or(N - p <= 0, N - p >= M)]),
        ('zero tweak is valid for every valid parent', [valid_parent, t == 0, z3.Not(folded)]),
    ]
    # Each child changes the unreduced weighted sum by an integer multiple of N.
    # Summing the identity gives the batch result for arbitrary weights and batch size.
    residual = w * (p + t - subtract * N) - w * p - w * t + N * (w * subtract)
    checks.append(('weighted substitution preserves the residue per term', [z3.simplify(residual, som=True) != 0]))
    coeff, quotient = z3.Ints('parent_coefficient coefficient_quotient')
    correction = (coeff - quotient * N) * p - coeff * p + N * quotient * p
    checks.append(('public parent coefficient can be reduced once', [z3.simplify(correction, som=True) != 0]))
    names = []
    for name, counterexample in checks:
        solver = z3.Solver()
        solver.set(timeout=30000)
        solver.add(*counterexample)
        result = solver.check()
        require(result == z3.unsat, f'{name}: {result}')
        names.append(name)
    return names


# A wire is (bit value, known at circuit construction). Witness and HMAC words
# stay variable even when a synthetic test happens to give them a simple value.
def word(value, fixed=False):
    return [((value >> i) & 1, fixed) for i in range(256)]


def xor(a, b):
    return (a[0] ^ b[0], a[1] and b[1])


def inv(a):
    return (1 ^ a[0], a[1])


class Circuit:
    def __init__(self):
        self.ands = 0

    def both(self, a, b):
        if a[1]:
            return b if a[0] else a
        if b[1]:
            return a if b[0] else b
        self.ands += 1
        return (a[0] & b[0], False)

    def either(self, a, b):
        return inv(self.both(inv(a), inv(b)))

    def add(self, left, right, carry=(0, True)):
        result = []
        for a, b in zip(left, right, strict=True):
            result.append(xor(xor(a, b), carry))
            carry = xor(a, self.both(xor(a, b), xor(a, carry)))
        return result, carry

    def nonzero(self, bits):
        result = (0, True)
        for bit in bits:
            result = self.either(result, bit)
        return result

    def in_range(self, tweak):
        _, overflow = self.add(tweak, word(M - N, True))
        return inv(overflow)

    def canonical_child(self, parent, tweak):
        in_range = self.in_range(tweak)
        raw, high = self.add(parent, tweak)
        reduced, above_order = self.add(raw, word(M - N, True))
        select = self.either(high, above_order)
        child = [xor(a, self.both(select, xor(a, b))) for a, b in zip(raw, reduced, strict=True)]
        return self.both(in_range, self.nonzero(child)), child

    def complement(self, parent):
        result, _ = self.add(word(N, True), [inv(a) for a in parent], (1, True))
        return result

    def valid_terminal(self, complement, tweak):
        difference = [xor(a, b) for a, b in zip(complement, tweak, strict=True)]
        return self.both(self.in_range(tweak), self.nonzero(difference))


def integer(bits):
    return sum(bit[0] << i for i, bit in enumerate(bits))


def boundary_controls():
    cases = 0
    for p in (1, 2, N // 2, N - 2, N - 1):
        circuit = Circuit()
        parent = word(p)
        complement = circuit.complement(parent)
        require(integer(complement) == N - p, 'wrong shared complement')
        candidates = {0, 1, N - 1, N, N + 1, M - 1, N - p - 1, N - p, N - p + 1, M - p - 1, M - p}
        for t in sorted(x for x in candidates if 0 <= x < M):
            want = t < N and (p + t) % N != 0
            accept, child = circuit.canonical_child(parent, word(t))
            compact = circuit.valid_terminal(complement, word(t))
            require(bool(accept[0]) == want == bool(compact[0]), 'invalid-child decision mismatch')
            if t < N:
                require(integer(child) == (p + t) % N, 'wrong child at boundary')
            cases += 1
    return cases


def panel(size, p):
    # The test branches use G and -G, whose SEC encodings differ only in parity.
    # These are synthetic branch states. No wallet key or blockchain data is used.
    pubkey = bytes([2 if p == 1 else 3]) + GX
    chain = hashlib.sha256(b'Sitoshi terminal branch fixture' + pubkey).digest()
    reference = Circuit()
    folded = Circuit()
    parent = word(p)
    complement = folded.complement(parent)
    branch_weight = 19
    parent_coefficient = branch_weight
    reference_sum = branch_weight * p
    tweak_sum = 0
    for i in range(size):
        index = i.to_bytes(4, 'big')
        digest = hmac.digest(chain, pubkey + index, 'sha512')
        t = int.from_bytes(digest[:32], 'big')
        weight = int.from_bytes(hashlib.sha256(b'fixture weight' + pubkey + index).digest(), 'big') % N
        accept, child = reference.canonical_child(parent, word(t))
        compact = folded.valid_terminal(complement, word(t))
        require(t < N and (p + t) % N != 0 and accept[0] and compact[0], 'unexpected invalid fixture at pinned index')
        require(integer(child) == (p + t) % N, 'canonical child mismatch')
        reference_sum += weight * integer(child)
        parent_coefficient += weight
        tweak_sum += weight * t
    folded_sum = (parent_coefficient % N) * p + tweak_sum
    require(reference_sum % N == folded_sum % N, 'weighted payment mismatch')
    return {'terminal_children': size, 'canonical_ANDs': reference.ands, 'folded_ANDs': folded.ands,
            'saved_ANDs': reference.ands - folded.ands}


def verified_row(path):
    process = subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT, capture_output=True,
                             text=True, timeout=360, check=False)
    require(process.returncode == 0, f'{path}: {(process.stderr + process.stdout)[-1600:]}')
    for line in reversed(process.stdout.splitlines()):
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if isinstance(row, dict) and row.get('status') == 'verified':
            return row
    raise ValueError(f'Missing verified result from {path}')


def replays():
    payment = verified_row('specs/drafts/sit_bip_0501_bip84_single_quotient.py')
    rows = [(r['spending_keys'], r['total_terms'], r['separate_private_record_B'], r['shared_private_record_B'])
            for r in payment['panels']]
    expected = [(1, 3, 468, 157), (16, 18, 2808, 157), (64, 66, 10296, 157), (256, 258, 40248, 158)]
    require(rows == expected, 'T2743 record sizes differ from the archive')
    p2mr = verified_row('implementation/crypto/p2mr_receive_policy_and_pq_item_cost.py')
    require((p2mr['optimal_sizes_checked'], p2mr['profiles_checked']) == (7856, 3), 'T2733 replay differs')
    return rows


def release_hashes():
    releases = ROOT / 'specs/releases'
    found = {}
    for line in (releases / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        checksum, name = line.split(maxsplit=1)
        filename = Path(name.lstrip('*')).name
        require(re.fullmatch(r'Sitoshi-PQ-BTC-v[0-9]+\.[0-9]+\.pdf', filename), 'unexpected release filename')
        require(filename not in found, 'duplicate release entry')
        actual = hashlib.sha256((releases / filename).read_bytes()).hexdigest()
        require(actual == checksum.lower(), f'hash mismatch for {filename}')
        found[filename] = actual
    files = {p.name for p in releases.glob('Sitoshi-PQ-BTC-v*.pdf')}
    require(set(found) == files and 'Sitoshi-PQ-BTC-v1.3.pdf' in found, 'incomplete release manifest')
    return found


def archive(panels, receipts):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    heading = '== Terminal BIP32 tweaks in the weighted BIP84 recovery statement'
    measurements = '\n'.join(f"- {r['terminal_children']} children: {r['canonical_ANDs']:,} AND gates with canonical child scalars and {r['folded_ANDs']:,} with a shared parent complement." for r in panels)
    note = f'''\n\n{heading}

For a terminal child of parent scalar $p$, let $t$ be the unsigned left half of the BIP32 HMAC and $n$ the secp256k1 group order. The requested index is valid exactly when $t < n$ and $t != n - p$. A zero tweak is valid. The wallet computes the private complement once per branch. Every child still requires its own HMAC and validity check at the requested index.

In the weighted sum, add each child's public weight to its parent's coefficient and apply that same weight to the private tweak. Reduction modulo the group order gives the same payment residue. Z3 checked the acceptance rule over every 256-bit tweak and the integer identities used for this substitution. The substitution applies where the weighted relation is the final consumer of the child scalar. A child used for further private derivation still needs its canonical scalar.

{measurements}

These counts use explicit ripple circuits, free XOR and propagation of public constants. They include the shared complement and both validity predicates. They exclude HMAC, coefficient preparation, weighted products and proof-system costs. Both synthetic branches produced the same counts. No serialized proof or verifier timing was measured here.

The Turn 2743 replay measured 157, 157, 157 and 158 private quotient-and-carry bytes for 1, 16, 64 and 256 spending keys plus two parents. Separate records occupied 468, 2,808, 10,296 and 40,248 bytes. The Turn 2733 P2MR replay checked three argument profiles and all 7,856 field lengths in its sizing test. The submitted council snapshot records two approvals and an open R6.5 veto.\n'''
    addition = note.encode('utf-8')
    if heading.encode() in original:
        require(addition in original, 'existing section differs; review before replacing')
        return 'matching section present'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
            tmp.write(original + addition)
        with tempfile.TemporaryDirectory() as work:
            pdf = Path(work) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=300)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compile produced no PDF')
        require(release_hashes() == receipts, 'release manifest changed during verification')
        shutil.copymode(draft, candidate)
        require(draft.read_bytes() == original, 'draft changed during verification')
        os.replace(candidate, draft)
        return 'draft compiled and section archived'
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = formal_checks()
    controls = boundary_controls()
    panels = [panel(size, 1) for size in SIZES]
    require(panels == [panel(size, N - 1) for size in SIZES], 'gate schedule depends on fixture bits')
    require(all(r['saved_ANDs'] > 0 for r in panels), 'no gate saving in a submitted panel')
    rows = replays()
    hashes = release_hashes()
    result = archive(panels, hashes) if args.archive else 'verification only'
    print(json.dumps({'status': 'verified', 'z3_unsat': proofs, 'boundary_cases': controls,
                      'synthetic_branches': 2, 'panels': panels, 'T2743_records': rows,
                      'T2733_profiles': 3, 'public_pdf_hashes_checked': len(hashes), 'draft': result,
                      'scope': 'Terminal validity and weighted residue. Full proof size, CPU and adaptive security remain open.'}))


if __name__ == '__main__':
    main()
