"""Check the byte floor for the verified-leaf SLH-DSA transport grammar.

Each payment carries literal R and FORS fields. Each distinct WOTS+ address
carries one full WOTS+ signature. Inside each owner's hypertree, the receiver
derives opened leaves and parents. A missing subtree costs one 16-byte digest.
Keys, messages and record order are supplied externally. The one-byte selector
is included. This models address sharing and makes no aggregate-proof claim.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
METHOD = 'SLH_DSA_PURE_SHA2_128S'
V08 = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
N = 16
LAYERS = 7
HEIGHT = 9
TOTAL_HEIGHT = HEIGHT * LAYERS
PREFIX = N + 14 * (12 + 1) * N
WOTS = 35 * N
SIGNATURE = PREFIX + LAYERS * (WOTS + HEIGHT * N)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def floor_for_owner(payments, occupied, height=HEIGHT, layers=LAYERS):
    depth = height * layers
    require(1 <= occupied <= min(payments, 1 << depth), 'invalid occupancy')
    records = sum((occupied - 1) // (1 << (height * layer)) + 1 for layer in range(layers))
    frontier = ((1 << depth) - occupied).bit_count()
    return payments * PREFIX + records * WOTS + frontier * N


def topology(positions, height, layers):
    current = set(positions)
    records, boundary = [], []
    for level in range(height * layers):
        if level % height == 0:
            records.extend((level // height, pos) for pos in sorted(current))
        boundary.extend((level, pos ^ 1) for pos in sorted(current) if (pos ^ 1) not in current)
        current = {pos >> 1 for pos in current}
    require(current == {0}, 'positions outside tree')
    return records, boundary


def prove():
    # The disjoint missing subtrees partition the 2^63 - k unopened leaves.
    # At each binary column, f_i incoming subtree counts and the carry from
    # below give the binary digit and twice the outgoing carry. Summing these
    # column identities gives sum(f_i) = popcount(2^63-k) + sum(carries).
    depth = TOTAL_HEIGHT
    digits = [z3.Int('bit_%d' % i) for i in range(depth)]
    carries = [z3.IntVal(0)] + [z3.Int('carry_%d' % i) for i in range(1, depth)] + [z3.IntVal(0)]
    counts = [digits[i] + 2 * carries[i + 1] - carries[i] for i in range(depth)]
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(*[z3.And(b >= 0, b <= 1) for b in digits])
    solver.add(*[c >= 0 for c in carries], *[f >= 0 for f in counts])
    require(solver.check() == z3.sat, 'inconsistent column premises')
    solver.add(z3.Sum(counts) < z3.Sum(digits))
    require(solver.check() == z3.unsat, 'missing-subtree bound unproved')

    # One WOTS+ record at layer j covers at most 512^j bottom positions.
    k, records = z3.Ints('occupied records')
    for layer in range(LAYERS):
        capacity = 1 << (HEIGHT * layer)
        solver = z3.Solver()
        solver.set(timeout=5000)
        solver.add(k >= 1, k <= 1 << depth, records * capacity >= k)
        solver.add(records < (k - 1) / capacity + 1)
        require(solver.check() == z3.unsat, 'WOTS+ coverage bound unproved')

    # A one-leaf increase can lower popcount(2^63-k) by at most one:
    # binary subtraction clears one set bit and sets the trailing zero bits.
    # It also adds one bottom WOTS+ record. Check the minimum net byte cost
    # for each possible trailing-zero count, including higher-layer records.
    trailing, extra = z3.Ints('trailing extra_records')
    solver = z3.Solver()
    solver.add(trailing >= 0, trailing < depth, extra >= 0)
    solver.add(WOTS * (1 + extra) + N * (trailing - 1) < WOTS - N)
    require(solver.check() == z3.unsat, 'occupancy monotonicity unproved')

    # Exhaust all nonempty subsets of a two-layer, four-way toy hypertree.
    # Check the optimum at every occupancy against actual record enumeration.
    minima = {}
    for mask in range(1, 1 << 16):
        positions = [p for p in range(16) if (mask >> p) & 1]
        wots, frontier = topology(positions, 2, 2)
        count = len(positions)
        cost = count * PREFIX + len(wots) * WOTS + len(frontier) * N
        minima[count] = min(minima.get(count, cost), cost)
    require(all(minima[k] == floor_for_owner(k, k, 2, 2) for k in minima), 'toy optimum mismatch')

    # Consecutive positions starting at zero attain both bounds at once.
    # Exercise the real cross-layer boundary on each side of 512 positions.
    for occupied in (1, 2, 15, 16, 17, 64, 256, 511, 512, 513, 1024):
        wots, frontier = topology(range(occupied), HEIGHT, LAYERS)
        wire = occupied * PREFIX + len(wots) * WOTS + len(frontier) * N
        require(wire == floor_for_owner(occupied, occupied), 'packed witness mismatch')
    return {'binary_columns': depth, 'wots_coverage_lemmas': LAYERS, 'toy_subsets': (1 << 16) - 1, 'minimum_extra_bytes_per_new_bottom_position': WOTS - N}


def bottom_position(pk, message, sig):
    # Pure SLH-DSA with empty context. SHA2-128s uses 21 FORS-index bytes,
    # seven bytes for the low 54 tree bits and two for the low nine leaf bits.
    framed = bytes(2) + message
    randomizer = sig[:N]
    inner = hashlib.sha256(randomizer + pk + framed).digest()
    mgf_block = hashlib.sha256(randomizer + pk[:N] + inner + bytes(4)).digest()
    tree = int.from_bytes(mgf_block[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(mgf_block[28:30], 'big') & 511
    return (tree << HEIGHT) | leaf


def remember(table, key, value):
    require(table.setdefault(key, value) == value, 'inconsistent records at the same address')


def panel(shared):
    sections = bytearray([1])
    owners = {}
    with oqs.Signature(METHOD) as signer:
        for i in range(16):
            if i == 0 or not shared:
                pk = bytes(signer.generate_keypair())
                require(pk not in owners, 'independent fixture repeated a key')
                owners[pk] = (set(), {}, {})
            message = hashlib.sha256(b'Sitoshi/SLH/wire-floor/payment/' + i.to_bytes(4, 'big')).digest()
            sig = bytes(signer.sign(message))
            require(len(pk) == 32 and len(sig) == SIGNATURE, 'stock parameter mismatch')
            require(signer.verify(message, sig, pk), 'stock payment verification failed')
            pos = bottom_position(pk, message, sig)
            positions, wots_records, siblings = owners[pk]
            positions.add(pos)
            sections.extend(sig[:PREFIX])
            offset = PREFIX
            for layer in range(LAYERS):
                remember(wots_records, (layer, pos), sig[offset:offset + WOTS])
                offset += WOTS
                for step in range(HEIGHT):
                    level = layer * HEIGHT + step
                    remember(siblings, (level, pos ^ 1), sig[offset:offset + N])
                    offset += N
                    pos >>= 1
            require(offset == len(sig) and pos == 0, 'signature layout mismatch')
    lower = 1
    for positions, wots_records, siblings in owners.values():
        records, boundary = topology(positions, HEIGHT, LAYERS)
        require(set(records) == set(wots_records), 'WOTS+ enumeration mismatch')
        for key in records:
            sections.extend(wots_records[key])
        for key in boundary:
            sections.extend(siblings[key])
        lower += floor_for_owner(16 if shared else 1, len(positions))
    require(len(sections) >= lower, 'serialized section below occupancy floor')
    if not shared:
        require(len(owners) == 16 and len(sections) == lower == 1 + 16 * SIGNATURE, 'independent-key equality failed')
    return {'payments': 16, 'owners': len(owners), 'occupied_bottom_positions': sum(len(v[0]) for v in owners.values()), 'stock_accepts': 16, 'serialized_section_B': len(sections), 'occupancy_floor_B': lower}


def archive(text):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == V08, 'published v0.8 digest mismatch')
    marker = '// release-editor: slh128s-hypertree-floor-v1'
    original = draft.read_bytes()
    addition = (marker + '\n' + text.strip() + '\n').encode('utf-8')
    if marker.encode() in original:
        require(original.count(marker.encode()) == 1 and addition in original, 'existing archival entry differs')
        return 'already recorded'
    updated = original + b'\n\n' + addition
    with tempfile.TemporaryDirectory() as work:
        with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='.slh-floor-', suffix='.typ', delete=False) as source:
            candidate = Path(source.name)
        try:
            candidate.write_bytes(updated)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(work) / 'check.pdf')], cwd=ROOT, check=True, timeout=90)
            require(draft.read_bytes() == original, 'draft changed during typesetting')
            candidate.chmod(draft.stat().st_mode & 0o777)
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'privately typeset and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    formal = prove()
    shared_floor = 1 + floor_for_owner(16, 1)
    distinct_floor = 1 + floor_for_owner(16, 16)
    independent = 1 + 16 * floor_for_owner(1, 1)
    require((shared_floor, distinct_floor, independent) == (51777, 60113, 125697), 'release fixtures disagree')
    shared_panel, independent_panel = panel(True), panel(False)
    note = '''== How far can SLH-DSA hypertree sharing go?
For 16 separately signed payments, the literal randomizer and FORS fields take 2,928 bytes per payment. Even if all 16 payments use one wallet and land on one bottom leaf, the seven WOTS+ records and their authentication paths bring the signature section to 51,777 bytes including its selector. Each additional occupied bottom position costs at least another 544 bytes. With 16 distinct bottom positions under one key, even the best placement needs 60,113 bytes. With 16 distinct keys the section occupies exactly 125,697 bytes. The receiver is supplied the ordered keys and payment messages. These bounds apply to the encoding that sends each addressed WOTS+ record once and derives all available Merkle parents. Constructions that change the FORS encoding or prove signature verification use a different byte model.

Turn 1605 measured a separate CPU result. Across 64 payments from one wallet, caching saved 1,203 tweakable-hash calls and the median paired cached-to-ordinary Python CPU ratio was 1.0098. Across 64 independent wallets it saved zero calls. SIT-BIP-0002 retains stock SLH-DSA pricing.

The FE-1 R6.2 submission at Turn 1604 timed out after 180 seconds and was reverted. Its proposed portable limits await a successful replay and ARM64 measurements. Annex P.1 findings AP-F7, AP-F9 and AP-F10 and the T-018 review remain open for v0.9.'''
    result = {'status': 'PASS', 'z3': z3.get_version_string(), 'formal': formal, 'one_owner_16_any_positions_floor_B': shared_floor, 'one_owner_16_distinct_positions_floor_B': distinct_floor, 'independent_16_exact_B': independent, 'fresh_panels': [shared_panel, independent_panel], 'scope': 'Literal R and FORS, addressed WOTS+ and missing-subtree digests, externally supplied keys and messages. Fresh stock signatures verified before serialization. CPU and consensus weight excluded.', 'public_release': False}
    if args.archive:
        result['archive'] = archive(note)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
