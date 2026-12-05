"""Check the RB-3 lookup and AU-1f vector. --archive also typesets and installs the checked draft."""
import argparse
import ast
from bisect import bisect_left
from hashlib import sha256
from itertools import combinations_with_replacement
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from z3 import And, Bool, If, Ints, Not, Solver, unsat

ROOT = Path(__file__).resolve().parents[2]
ARCH = 'specs/drafts/sit_bip_0401_r25_2_1_record_encoding.py'
AUDIT = 'implementation/redteam/sit_bip_0401_r25_2_au1_closure_audit.py'
RB3 = 'specs/drafts/sit_bip_0412_r2_rb3_opening_rule.py'
FRAMES = 'implementation/formal/release_pq_frame_overhead_z3.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RECORDS_DIGEST = '567eca7adac69231826ebaaa59505003ccb72afabb80f03d7f9fcf3ab10f2f41'
SNAPSHOT_DIGEST = '6f128e9713bda04a778b72f1bf975201f3bfc286d7ecf075f48b1a0568f5cb13'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).digest()


def verify_snapshot():
    # Literal wire bytes provide an oracle independent of either repository encoder.
    records = bytes.fromhex('01000000' '000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f' '0102000000000000' '02000000' '00f2052a01000000' '00f2052a01000000')
    require(len(records) == 64, 'record vector length')
    candidates = set()
    for source in (ARCH, AUDIT):
        for node in ast.walk(ast.parse((ROOT / source).read_bytes())):
            if isinstance(node, ast.Constant) and isinstance(node.value, (bytes, str)):
                value = node.value
                candidates.add(value if isinstance(value, bytes) else value.encode('utf-8'))
    tags = [tag for tag in candidates if digest(digest(tag) * 2 + records).hex() == RECORDS_DIGEST]
    require(len(tags) == 1, 'could not identify the exact tag bytes from the frozen vector')
    coins = bytes(range(0x20, 0x40))
    inner = digest(digest(tags[0]) * 2 + records)
    outer = digest(digest(coins + inner)).hex()
    require(outer == SNAPSHOT_DIGEST, 'outer hash mismatch')
    for wrong in (inner + coins, coins[::-1] + inner, coins + inner[::-1]):
        require(digest(digest(wrong)).hex() != outer, 'byte-order control failed')
    return tags[0].hex(), records.hex()


def prove_lookup():
    height, exposure, candidate, witness = Ints('height exposure candidate witness')
    exposed = Bool('exposed')
    low = height - 2016
    high = If(And(exposed, exposure <= height - 144), exposure - 1, height - 144)

    def eligible(entry):
        return And(height - entry >= 144, height - entry <= 2016, If(exposed, entry < exposure, True))

    def exclude(label, *terms):
        solver = Solver()
        solver.add(*terms)
        require(solver.check() == unsat, label)

    exclude('interval differs from RB-3', eligible(candidate) != And(candidate >= low, candidate <= high))
    # If any eligible witness exists, lower_bound(low) exists and lies between low and that witness.
    exclude('lower_bound missed an eligible witness', eligible(witness), candidate >= low, candidate <= witness, Not(eligible(candidate)))
    exclude('lookup admitted an ineligible entry', candidate >= low, candidate <= high, Not(eligible(candidate)))


def lookup(heights, reveal, exposure):
    pos = bisect_left(heights, reveal - 2016)
    upper = reveal - 144
    if exposure is not None:
        upper = min(upper, exposure - 1)
    return pos < len(heights) and heights[pos] <= upper


def exercise_lookup():
    reveal = 3000
    edges = (983, 984, 985, 2855, 2856, 2857)
    count = 0
    for size in range(5):
        for heights in combinations_with_replacement(edges, size):
            for exposure in (None, *edges):
                expected = any(144 <= reveal - h <= 2016 and (exposure is None or h < exposure) for h in heights)
                require(lookup(heights, reveal, exposure) == expected, repr((heights, exposure)))
                count += 1
    return count


def replay(path):
    run = subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT, capture_output=True, text=True, timeout=180)
    require(run.returncode == 0, f'{path} failed\n{run.stdout[-1000:]}\n{run.stderr[-1000:]}')
    # liboqs can print a startup notice before its JSON object.
    for i, line in enumerate(run.stdout.splitlines()):
        if line.lstrip().startswith('{'):
            return json.loads('\n'.join(run.stdout.splitlines()[i:]))
    raise ValueError(f'{path} produced no JSON receipt')


def verify_receipts():
    rb = replay(RB3)
    require(rb['status'] == 'PASS' and rb['failures'] == [], 'RB-3 replay failed')
    for name, total in [('copy_once', 168), ('copy_rolling', 180)]:
        row = rb[name]
        require(row['newest_voided'] == total and row['rb3_voided'] == 0, name)
    require(rb['random_properties']['trials'] == 20000 and rb['random_properties']['rb3_copy_violations'] == 0, 'RB-3 random replay')
    frame = replay(FRAMES)
    require(frame['budget_bytes'] == 8192, 'frame budget changed')
    for scheme, expected in [('ML-DSA-44', (3739, 2, 357)), ('Falcon-padded-512', (1570, 5, 68)), ('SQIsign-p324-3', (286, 28, 6))]:
        row = frame['schemes'][scheme]
        actual = (row['verified_frame_bytes'], row['turn_938_count'], row['largest_uniform_extra_bytes_preserving_count'])
        require(actual == expected and row['counterexample_to_exact_limit'] == 'unsat', scheme)


def archive(tag, records, cases):
    marker = '// release-editor: au1f-rb3-index-v1'
    section = f'''{marker}
= Snapshot verification and reserve openings (v0.8 working draft)

== SIT-BIP-0401 R25.2.1 snapshot commitment (AU-1f)
R22 remains adopted. For the R25.2.1 candidate, let `C` be the 32 raw bytes of the coins hash and `R` the canonical record bytes. Decode the tag from hex `{tag}` and let `T = SHA256(tag)`. Compute `D = SHA256(T || T || R)`, then `snapshot = SHA256(SHA256(C || D))`. Concatenate raw digest bytes in the order shown. Hexadecimal text is used only to display the vector.

The Turn 933 vector has one script with hash bytes `00` through `1f`, a withdrawal counter of 513 sat, and two outputs of 5,000,000,000 sat each. Its complete record encoding is
#raw("{records}", block: true)
With `C` equal to the successive bytes `20` through `3f` (hex), the two expected digests are
#raw("D        {RECORDS_DIGEST}\nsnapshot {SNAPSHOT_DIGEST}", block: true)

Turn 942 obtained identical encodings for 10,000 record sets and matching decoder decisions on 20,000 mutations. R25.1 accepted all three named snapshot changes and all 19,803 changed random snapshots. The candidate rejected each of them. The other 197 random trials left the snapshot unchanged. Red-Team retains authority over its release veto.

== SIT-BIP-0412 R2 reserve lookup
For a single commitment digest, index confirmed entry heights on the active chain in non-decreasing order. At reveal height `H`, find the first entry at or above `H - 2016`. If it exists, accept the height test when it is at most `H - 144` and strictly earlier than the first x-only exposure, if one exists. An entry in the exposure block fails this test. If any entry qualifies, the first entry above the inclusive lower bound qualifies as well. This lets an implementation use binary search. The index and first-exposure height must describe the same active chain.

Z3 checked the height predicate for arbitrary integer heights. The executable lookup matched enumeration on {cases} boundary cases covering empty lists and repeated heights. Turn 941's replay preserved all 168 openings under one copy per digest and all 180 openings under repeated copies. SIT-BIP-0412 remains under review.

== Signature encoding and verification evidence
Turn 944's 8,192-byte frame budget accommodates two ML-DSA-44 frames, five padded Falcon frames or 28 SQIsign-p324-3 frames. The largest uniform addition per input that preserves each count is 357, 68 or 6 bytes respectively. These bounds apply to serialized key-and-signature frames. Turn 943 separately measured signed 16-input transactions. At every distinct-key count from 1 through 16, padded Falcon, MAYO-2 and SQIsign weighed less than ML-DSA-44 in both of the tested two-item witness encodings.

Turn 940 recovered all 32 original ML-DSA-44 signatures after Rice decoding. The median framed saving was 39 bytes, with a paired median decode-plus-verify premium of 36,279 ns. On Turn 945's separate 32-signature corpus, ranking the hint positions saved a median 41 bytes and added a paired median 357,706.5 ns on the Python/liboqs host. The two corpora do not establish a paired speed or size comparison between the codecs. The adopted ML-DSA-44 encoding remains R6.20.
'''
    # A Typst string requires an escaped newline between the two displayed digest lines.
    section = section.replace(f'{RECORDS_DIGEST}\nsnapshot ', f'{RECORDS_DIGEST}\\nsnapshot ')
    old = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if marker.encode() in old:
        require(old.count(marker.encode()) == 1 and addition in old, 'existing marked section differs')
        candidate = old
    else:
        candidate = old + b'\n\n' + addition
    tmp = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as source:
            tmp = Path(source.name)
            source.write(candidate)
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp), str(Path(out) / 'preview.pdf')], cwd=ROOT, check=True, timeout=180)
        require(DRAFT.read_bytes() == old, 'archive changed during typesetting')
        if candidate != old:
            tmp.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(tmp, DRAFT)
        return {'draft_sha256': sha256(candidate).hexdigest(), 'draft_changed': candidate != old, 'typeset': 'passed'}
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    tag, records = verify_snapshot()
    prove_lookup()
    cases = exercise_lookup()
    verify_receipts()
    result = {'snapshot_digest': SNAPSHOT_DIGEST, 'tag_hex': tag, 'rb3_z3': 'unsat for all counterexample queries', 'lookup_cases': cases, 'replayed_turns': [941, 944], 'public_release': False}
    if args.archive:
        result.update(archive(tag, records, cases))
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
