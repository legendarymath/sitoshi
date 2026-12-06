"""Certify the minimum combined chain work for a full-domain, 23-chain antichain.

Each digit selects a position on a chain. Signing walks to that position and
verification walks to the endpoint. Count only those chain applications.
A product of finite chains admits a symmetric chain decomposition. Its middle
rank therefore has maximum antichain size. The rectangle certificate below is
the induction step: multiply each old symmetric chain by the next coordinate.
Moving one step from a longer cap to a shorter cap weakly increases every
rank coefficient. Repeating terminates because the sum of squared caps falls.
Together these facts reduce a search over all cap vectors and antichains to an
integer search over balanced cap vectors. No hash-security reduction is assumed.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
CHAINS = 23
DOMAIN = 1 << 256
BASE_CAP = 3369
BASE_RANK = 38743
MARKER = '// release_ots_unequal_chain_capacity_z3'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def formal_checks():
    a, b, i, j, k, t, r = z3.Ints('a b i j k t r')
    small = lambda x, y: z3.If(x <= y, x, y)
    large = lambda x, y: z3.If(x >= y, x, y)
    answers = {}

    def exclude(name, assumptions, failure):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*assumptions, failure)
        verdict = solver.check()
        require(verdict == z3.unsat, f'{name}: {verdict}')
        answers[name] = str(verdict)

    # The kth chain in [0,a] x [0,b] follows row k, then column a-k.
    box = [a >= 0, b >= 0, i >= 0, i <= a, j >= 0, j <= b]
    layer = small(j, a - i)
    rank = i + j
    exclude('every_point_has_one_chain_coordinate', box,
            z3.Or(layer < 0, layer > small(a, b), rank < layer,
                  rank > a+b-layer, small(a-layer, rank-layer) != i))
    interval = [a >= 0, b >= 0, k >= 0, k <= small(a, b), t >= k, t <= a+b-k]
    x = small(a-k, t-k)
    y = t-x
    exclude('every_symmetric_chain_coordinate_decodes', interval,
            z3.Or(x < 0, x > a, y < 0, y > b, small(y, a-x) != k))
    next_x = small(a-k, t+1-k)
    next_y = t+1-next_x
    exclude('consecutive_points_are_comparable', interval + [t < a+b-k],
            z3.Or(next_x < x, next_y < y, next_x+next_y != x+y+1))

    def pair_count(u, v):
        return large(0, small(u, r)-large(0, r-v)+1)

    exclude('balancing_two_caps_exact_rank_gain', [a >= 0, b >= a+2],
            pair_count(a+1, b-1)-pair_count(a, b) !=
            z3.If(z3.And(r >= a+1, r <= b-1), 1, 0))
    digits = z3.IntVector('left_digit', CHAINS)
    other = z3.IntVector('right_digit', CHAINS)
    exclude('equal_sum_distinct_vectors_are_incomparable',
            [z3.Sum(digits) == z3.Sum(other)] + [x <= y for x, y in zip(digits, other)],
            z3.Or(*[x != y for x, y in zip(digits, other)]))
    return answers


def balanced(total):
    base, extra = divmod(total, CHAINS)
    return (base,) * (CHAINS-extra) + (base+1,) * extra


@lru_cache(maxsize=32768)
def cumulative(caps, limit):
    # Count assignments whose sum is at most limit, by inclusion-exclusion.
    if limit < 0:
        return 0
    terms = [(0, 1)]
    for cap, count in Counter(caps).items():
        terms = [(offset+j*(cap+1), weight*(-1)**j*comb(count, j))
                 for offset, weight in terms for j in range(count+1)
                 if offset+j*(cap+1) <= limit]
    n = len(caps)
    return sum(weight*comb(limit-offset+n, n) for offset, weight in terms)


def count(caps, rank):
    return cumulative(caps, rank)-cumulative(caps, rank-1)


def width(total):
    return count(balanced(total), total//2)


def encode(index, caps, rank):
    require(0 <= index < count(caps, rank), 'rank index outside slice')
    result = []
    for pos, cap in enumerate(caps):
        tail = caps[pos+1:]
        full = cumulative(tail, rank)
        lo, hi = 0, cap
        while lo < hi:
            mid = (lo+hi)//2
            through_mid = full-cumulative(tail, rank-mid-1)
            if index < through_mid:
                hi = mid
            else:
                lo = mid+1
        index -= full-cumulative(tail, rank-lo)
        result.append(lo)
        rank -= lo
    require(index == 0 and rank == 0, 'unranking residual')
    return tuple(result)


def decode(digits, caps, rank):
    require(len(digits) == len(caps) and sum(digits) == rank, 'invalid digit sum')
    index = 0
    for pos, (digit, cap) in enumerate(zip(digits, caps)):
        require(0 <= digit <= cap, 'invalid digit')
        tail = caps[pos+1:]
        index += cumulative(tail, rank)-cumulative(tail, rank-digit)
        rank -= digit
    return index


def check_small_boxes():
    boxes = 0
    for caps in product(range(4), repeat=3):
        vectors = list(product(*(range(c+1) for c in caps)))
        by_sum = Counter(map(sum, vectors))
        for rank in range(sum(caps)+1):
            expected = [v for v in vectors if sum(v) == rank]
            require(count(caps, rank) == len(expected), 'small rank count')
            for index, vector in enumerate(expected):
                require(encode(index, caps, rank) == vector, 'small unrank')
                require(decode(vector, caps, rank) == index, 'small rank')
        require(max(by_sum.values()) == count(caps, sum(caps)//2), 'middle rank')
        boxes += 1
    return boxes


def certificate():
    small_boxes = check_small_boxes()
    lo, hi = 0, CHAINS*BASE_CAP
    while width(hi) < DOMAIN:
        hi *= 2
    while lo < hi:
        mid = (lo+hi)//2
        if width(mid) >= DOMAIN:
            hi = mid
        else:
            lo = mid+1
    total = lo
    caps = balanced(total)
    middle = total//2
    below, at = width(total-1), width(total)
    require(below < DOMAIN <= at, 'adjacent capacity certificate')
    panel = [0, 1, DOMAIN-2, DOMAIN-1, at-1]
    panel += [int.from_bytes(sha256(f'sitoshi/ots/capacity/{i}'.encode()).digest(), 'big')
              for i in range(16)]
    for index in panel:
        vector = encode(index, caps, middle)
        require(decode(vector, caps, middle) == index, '256-bit rank round trip')
    return {'chain_count': CHAINS, 'minimum_total_steps': total,
            'caps_and_multiplicities': sorted(Counter(caps).items()),
            'sign_steps_on_middle_rank': middle, 'verify_steps_on_middle_rank': total-middle,
            'width_one_step_below': str(below), 'width_at_minimum': str(at),
            'baseline_total_steps': CHAINS*BASE_CAP,
            'baseline_slice_size': str(count((BASE_CAP,)*CHAINS, BASE_RANK)),
            'baseline_minus_minimum_steps': CHAINS*BASE_CAP-total,
            'small_boxes_exhausted': small_boxes, 'rank_vectors_checked': len(panel)}


def slh_replay():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    names = ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple')
    # Only use an explicitly pure SLH-DSA mechanism for the archival comparison.
    name = next((n for n in names[:2] if n in enabled), None)
    require(name is not None, 'pure SLH-DSA-SHA2-128s unavailable')
    message = b'Sitoshi release check: distinct SLH escape authorization'
    with oqs.Signature(name) as signer:
        pk = signer.generate_keypair()
        signature = signer.sign(message)
    with oqs.Signature(name) as verifier:
        require(verifier.verify(message, signature, pk), 'SLH positive control')
        require(not verifier.verify(message+b'.', signature, pk), 'SLH message binding')
    require((len(pk), len(signature)) == (32, 7856), 'SLH sizes')
    # Isolate BIP-341 control-item serialization. These are length fixtures.
    def control_item(depth):
        body = bytes(33+32*depth)
        return bytes([len(body)])+body
    delta = len(control_item(1))-len(control_item(0))
    require(delta == 32, 'control item delta')
    return {'mechanism': name, 'pk_B': len(pk), 'sig_B': len(signature),
            'depth_zero_to_one_witness_delta_B': delta}


def release_hashes():
    folder = ROOT/'specs/releases'
    manifest = (folder/'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    hashes = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        lines = [line for line in manifest if name in line]
        require(len(lines) == 1, f'manifest entry for {name}')
        digest = sha256((folder/name).read_bytes()).hexdigest()
        require(digest in re.findall(r'\b[0-9a-f]{64}\b', lines[0].lower()), name)
        hashes[name] = digest
    require(hashes['Sitoshi-PQ-BTC-v0.7.pdf'] == PUBLIC_HASH, 'public v0.7 pin')
    return hashes


def archive(cert, slh):
    draft = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    distribution = ', '.join(f'{n} chains capped at {c:,}' if n != 1 else f'1 chain capped at {c:,}'
                             for c, n in cert['caps_and_multiplicities'])
    section = f'''{MARKER}
== Chain work for a full 256-bit digest

Turn 1437 tested rebroadcast, fee replacement and wallet restore with a one-time leaf and an SLH-DSA escape leaf. Its eight-step model found no repeated one-time signature under the modeled journal and restore rules. The Red-Team veto remains open.

For 23 chains, the least combined signer and verifier work that supports $2^256$ pairwise incomparable digest vectors is {cert['minimum_total_steps']:,} chain steps. One encoding uses {distribution}. On its middle rank the signer performs {cert['sign_steps_on_middle_rank']:,} steps and the verifier performs {cert['verify_steps_on_middle_rank']:,}. The Turn 1437 uniform caps total {cert['baseline_total_steps']:,} steps. These counts exclude digest encoding, hashing the endpoints into a public key, and script validation.

Each symmetric chain meets the middle rank once and contains at most one member of any antichain. Balancing two unequal caps can only increase a rank's size. The resulting middle rank is too small at one fewer total step. This establishes the capacity of the digit encoding. A forgery-cost estimate also needs assumptions about the hash chains, the digest mapping and the number of signing keys.

A fresh SLH-DSA-SHA2-128s signature occupied {slh['sig_B']:,} bytes and verified under a {slh['pk_B']}-byte public key. Adding one sibling to a depth-zero control block added {slh['depth_zero_to_one_witness_delta_B']} serialized witness bytes. Turn 1440 separately showed why restore needs funding history. After ordinary spends at epochs 3 and 6, the history scan found epochs 0, 3, 6 and 9. A six-miss scan of current UTXOs stopped before epoch 9. The recovery bound assumes the qualifying historical funding survives on the selected chain.
'''.encode('utf-8')
    if MARKER.encode() in original:
        require(section in original, 'existing archival figures differ')
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n')+b'\n\n'+section
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        # Keep the staged source beside the draft so relative includes resolve.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            staged = Path(f.name)
        try:
            staged.write_bytes(candidate)
            pdf = Path(tmp)/'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                           cwd=ROOT, check=True)
            with pdf.open('rb') as f:
                require(f.read(5) == b'%PDF-', 'private PDF build')
            require(draft.read_bytes() == original, 'archival draft changed during build')
            if candidate != original:
                shutil.copymode(draft, staged)
                os.replace(staged, draft)
        finally:
            staged.unlink(missing_ok=True)
    return 'privately compiled'


def main():
    proofs = formal_checks()
    cert = certificate()
    slh = slh_replay()
    hashes = release_hashes()
    built = archive(cert, slh)
    print(json.dumps({'status': 'PASS', 'proofs': proofs, 'capacity': cert, 'slh': slh,
                      'release_sha256': hashes, 'archive': built,
                      'z3_version': z3.get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()
