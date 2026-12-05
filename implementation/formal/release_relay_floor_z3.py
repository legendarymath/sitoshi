"""Replay Turn 26 recovery bytes and apply the Turn 24 physical-annex model.

The golden rows are the archived RunPod stdout. Synthetic byte strings below
exercise wire framing only. This replay does not sign or relay transactions.
Run with --update-draft to install the verified results in the private archive.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
INLINE_TX_BYTES = 30283  # Turn 20 wire replay, eight ML-DSA inputs
FLOOR = 3140
# name, missing transactions, inline recovery bytes, first-use recovery bytes
RELAY = (
    ('mixed_0', 0, 0, 0), ('mixed_1', 1, 30350, 25090),
    ('mixed_12', 12, 363474, 320079), ('mixed_48', 48, 1453698, 1226203),
    ('mixed_96', 96, 2907330, 2444450),
    ('only_shared', 32, 969154, 674594),
    ('only_interleaved', 32, 969154, 800834),
    ('only_distinct', 32, 969154, 969154),
)


def compact(n):
    if not 0 <= n < 2**64:
        raise ValueError('CompactSize out of range')
    if n < 253:
        return bytes([n])
    for tag, size in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * size):
            return bytes([tag]) + n.to_bytes(size, 'little')


def witness(items):
    return compact(len(items)) + b''.join(compact(len(item)) + item for item in items)


def require(condition, label):
    if not condition:
        raise ValueError(label)


def query(label, expected, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    actual = solver.check()
    if actual != expected:
        raise ValueError(f'{label}: expected {expected}, got {actual}')
    return str(actual)


def floor_cost():
    signature = bytes(2420)
    compact_size = len(witness([signature]))
    inline_size = len(witness([signature, bytes(1312)]))
    require((50 + compact_size, 50 + inline_size) == (2474, 3789), 'Turn 20 input budgets')
    # An annex starts with 0x50. Its CompactSize length and the stack count are on wire.
    def added(payload):
        annex = b'\x50' + bytes(payload - 1)
        return len(witness([signature, annex])) - compact_size
    payload = next(n for n in range(1, FLOOR + 1) if 50 + compact_size + added(n) >= FLOOR)
    cost = added(payload)
    n = z3.Int('annex_payload_bytes')
    prefix = z3.If(n < 253, 1, z3.If(n < 65536, 3, z3.If(n < 2**32, 5, 9)))
    proof = query('smaller floor-paying annex', z3.unsat, n >= 1, n < payload,
                  50 + compact_size + n + prefix >= FLOOR)
    removed = inline_size - compact_size
    require((payload, cost, removed) == (663, 666, 1315), 'serialized key and annex sizes')
    require(4 * (removed - cost) == 2596, 'Turn 24 four-reference receipt')
    return removed, cost, payload, proof


def cohort_bounds():
    # Each cohort contains 32 eight-input transactions. Omitted keys per tx are 7, 4, 0.
    shared, interleaved, distinct = z3.Ints('shared interleaved distinct')
    counts = (shared, interleaved, distinct)
    domain = [term for c in counts for term in (c >= 0, c <= 32)]
    k = sum(counts)
    omitted = 7 * shared + 4 * interleaved
    middle = z3.If(k <= 32, 0, z3.If(k <= 64, k - 32, 32))
    low = 4 * middle + 7 * z3.If(k > 64, k - 64, 0)
    high = 4 * middle + 7 * z3.If(k < 32, k, 32)
    proof = query('outside recovery bounds', z3.unsat, *domain, z3.Or(omitted < low, omitted > high))
    # Construct both endpoints for every k. This also checks empty and full recovery.
    for missing in range(97):
        first = min(32, missing)
        second = min(32, max(0, missing - 32))
        last = max(0, missing - 64)
        for layout, endpoint in (((last, second, first), low), ((first, second, last), high)):
            fixed = [c == value for c, value in zip(counts, layout)]
            query('attainable endpoint', z3.sat, *domain, *fixed, k == missing, omitted == endpoint)
    return counts, domain, omitted, proof


def replay():
    removed, annex, payload, annex_proof = floor_cost()
    counts, domain, omitted, bounds_proof = cohort_bounds()
    pure = {'only_shared': (32, 0, 0), 'only_interleaved': (0, 32, 0), 'only_distinct': (0, 0, 32)}
    rows = {}
    for name, missing, archived_inline, archived_first in RELAY:
        # Each nonempty request and response carries a block hash and count. In this
        # fixture each differential index occupies one byte. Transport headers are excluded.
        framing = 2 * (32 + len(compact(missing))) + missing if missing else 0
        inline = framing + missing * INLINE_TX_BYTES
        require(inline == archived_inline, f'{name}: absolute inline byte count')
        key_count, remainder = divmod(inline - archived_first, removed)
        require(remainder == 0, f'{name}: partial serialized key')
        fixed = [c == v for c, v in zip(counts, pure[name])] if name in pure else []
        query(name, z3.sat, *domain, *fixed, sum(counts) == missing, omitted == key_count)
        first_use = inline - key_count * removed
        floored = first_use + key_count * annex
        require(first_use == archived_first, f'{name}: first-use byte count')
        rows[name] = dict(missing=missing, omitted_keys=key_count, inline_B=inline,
                          first_use_B=first_use, modeled_floor_B=floored, retained_B=inline - floored)
    return dict(rows=rows, annex_payload_B=payload, annex_wire_B=annex,
                smaller_paying_annex=annex_proof, outside_cohort_bounds=bounds_proof)


def archive(result):
    rows = result['rows']
    section = '''// Release editor evidence: relay-floor replay, turns 24–28
= What a receiving peer saves

Turn 26 serialized compact-block recovery for 96 eight-input transactions. When the peer already had every transaction, recovery used zero bytes. When it needed all 96, the inline encoding used 2,907,330 bytes and first-use disclosure used 2,444,450 bytes. For 32 missing transactions, the saving depended on which payments the peer lacked. Shared-key spends saved 294,560 bytes, interleaved spends saved 168,320 bytes, and distinct-key spends saved zero.

In the Turn 9 and Turn 20 witness fixture, omitting a complete serialized ML-DSA key saves 1,315 bytes and leaves 2,474 units for the input. Applying the proposed 3,140-unit floor to that fixture takes a 663-byte annex including its marker, plus a three-byte length. This leaves 649 bytes per omitted key. The table applies that rule to Turn 26's missing transactions. The floor column is a wire-size calculation for transactions constructed with the annex before signing. The first two byte columns reproduce the archived recovery traffic. A consensus encoding with a mandatory empty key slot needs its own wire calculation.

#table(columns: 4, [Missing transactions], [Inline bytes], [First-use bytes], [With floor, modeled],
'''
    for name in ('mixed_0', 'mixed_1', 'mixed_12', 'mixed_48', 'mixed_96'):
        row = rows[name]
        section += '  [{missing}], [{inline_B:,}], [{first_use_B:,}], [{modeled_floor_B:,}],\n'.format(**row)
    section += ''' )

For the three 32-transaction cohorts, Z3 checked the lower and upper savings bounds for every missing count from 0 to 96. Both endpoints are attainable at each count. Missing transactions can contain zero, four or seven omitted keys in this fixture. The missing count alone therefore gives a range for a partially missing block.

= Decisions through symposium turn 28

The Red-Team closed the typed 520-byte operand blocker in Turn 27. Canonical disclosure at the first eligible input for each referenced key still needs consensus text. Turn 27 proved uniqueness and minimum weight for the modeled disclosure layout. Its mutation corpus accepted zero changed signatures among 2,870 ML-DSA-44, 1,128 Falcon-padded-512 and 8,306 SLH-DSA-SHA2-128s trials. Those finite tests leave general signature malleability open.

The council still has to choose a verification charging rule. Turn 24 verified a 3,140-unit ML-DSA floor and a 1,331-unit Falcon-padded-512 floor. In Turn 28's alternative block meter, every check pays its full algorithm debit. Z3 excluded mixed workloads above 1.11 normalized honest blocks under the modeled four-million-unit limit. That result bounds a weighted count of checks. Mixed-algorithm elapsed time still needs a host measurement.
'''
    old = DRAFT.read_bytes()
    marker = section.splitlines()[0].encode()
    addition = section.encode('utf-8')
    if marker in old:
        require(addition in old, 'existing relay-floor section differs; review before replacing')
        candidate = old
    else:
        candidate = old.rstrip(b'\r\n') + b'\n\n' + addition
    with tempfile.TemporaryDirectory() as temp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as src:
            staged = Path(src.name)
        try:
            staged.write_bytes(candidate)
            pdf = Path(temp) / 'review.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private draft compile')
            digest = hashlib.sha256(candidate).hexdigest()
            require(DRAFT.read_bytes() == old, 'archive changed during verification')
            if candidate != old:
                shutil.copymode(DRAFT, staged)
                os.replace(staged, DRAFT)
            return digest
        finally:
            if staged.exists():
                staged.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    result = replay()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'public v0.1 SHA-256 mismatch')
    result.update(public_v01_sha256=digest, z3_version=z3.get_version_string())
    if args.update_draft:
        result['private_typst_sha256'] = archive(result)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
