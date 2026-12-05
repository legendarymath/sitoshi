"""Check how transaction boundaries affect the Turn 955 witness comparison."""
import argparse
import hashlib
import json
import os
from contextlib import ExitStack
from pathlib import Path
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
NAMES = ('MAYO-2', 'Falcon-padded-512')
MARKER = '// release-mayo-falcon-transaction-partition-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay(relative_path, field=None):
    run = subprocess.run([sys.executable, str(ROOT / relative_path)], cwd=ROOT,
                         capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(f'{relative_path} failed\n{run.stdout[-1500:]}\n{run.stderr[-1500:]}')
    if field is None:
        return
    decoder = json.JSONDecoder()
    for line_start in range(len(run.stdout)):
        if run.stdout[line_start] != '{' or (line_start and run.stdout[line_start - 1] != '\n'):
            continue
        try:
            result, _ = decoder.raw_decode(run.stdout[line_start:])
        except ValueError:
            continue
        if isinstance(result, dict) and field in result:
            return result[field]
    raise RuntimeError(f'{relative_path} did not emit {field}')


def item(data):
    size = len(data)
    require(size < 65536, 'item outside fixture size range')
    prefix = bytes([size]) if size < 253 else b'\xfd' + size.to_bytes(2, 'little')
    return prefix + data


def layouts():
    grouped = [[key] * 8 for key in range(8)]
    cases = {'grouped': grouped}
    for cycle in (5, 6):
        rows = [row.copy() for row in grouped]
        for tx in range(cycle):
            rows[tx][-1] = (tx + 1) % cycle
        cases[f'cycle_{cycle}'] = rows
    cases['spread'] = [[(tx + pos) % 8 for pos in range(8)] for tx in range(8)]
    return cases


def encode_case(rows, signers, keys):
    flat = [key for row in rows for key in row]
    require(len(rows) == 8 and all(len(row) == 8 for row in rows), 'transaction sizes')
    require([flat.count(key) for key in range(8)] == [8] * 8, 'key use counts')
    layout_hash = hashlib.sha256(bytes(flat)).digest()
    totals = {'first': set(), 'repeat': set()}
    witness_bytes = 0
    disclosures = 0
    for tx, row in enumerate(rows):
        first_slot = {}
        for slot, key in enumerate(row):
            # A fixture digest binds the layout and input. This is not a Bitcoin sighash.
            message = hashlib.sha256(b'Sitoshi/partition/v1' + layout_hash + bytes([tx, slot])).digest()
            signature = signers[key].sign(message)
            if key in first_slot:
                source = first_slot[key]
                require(source < slot and row[source] == key, 'reference must resolve in this transaction')
                material, kind = bytes([source]), 'repeat'
            else:
                first_slot[key] = slot
                material, kind = keys[key], 'first'
                disclosures += 1
            frame = b'\x02' + item(material) + item(signature)
            resolved = keys[row[material[0]]] if kind == 'repeat' else material
            require(signers[key].verify(message, signature, resolved), 'signature verification failed')
            totals[kind].add(len(frame))
            witness_bytes += len(frame)
    return disclosures, witness_bytes, totals


def measure(name, cases):
    lengths = {'first': set(), 'repeat': set()}
    results = {}
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(name)) for _ in range(8)]
        keys = [signer.generate_keypair() for signer in signers]
        require(len(set(keys)) == 8, 'fixture needs eight distinct public keys')
        for label, rows in cases.items():
            count, size, observed = encode_case(rows, signers, keys)
            results[label] = {'disclosures': count, 'bytes': size}
            for kind in lengths:
                lengths[kind].update(observed[kind])
    require(all(len(values) == 1 for values in lengths.values()), f'{name} frame sizes varied')
    first, repeat = (next(iter(lengths[kind])) for kind in ('first', 'repeat'))
    for result in results.values():
        expected = 64 * repeat + result['disclosures'] * (first - repeat)
        require(result['bytes'] == expected, 'serialized byte total differs from model')
    return first, repeat, results


def prove(label, *counterexample):
    solver = z3.Solver()
    solver.add(*counterexample)
    result = solver.check()
    require(result == z3.unsat, f'{label}: {result}')


def boundary(measured):
    uses, disclosures = z3.Ints('uses disclosures')
    for name, (first, repeat, _) in measured.items():
        def cost(k):
            return k * repeat + z3.If(k > 0, first - repeat, 0)
        prove(name + ' empty group', cost(0) != 0)
        prove(name + ' append one use', uses >= 0,
              cost(uses + 1) - cost(uses) != z3.If(uses == 0, first, repeat))
    mf, mr, mayo = measured[NAMES[0]]
    ff, fr, falcon = measured[NAMES[1]]
    slope = (mf - mr) - (ff - fr)
    require(slope > 0 and fr > mr, 'unexpected ordering of disclosure and repeat costs')
    limit = (64 * (fr - mr) - 1) // slope
    delta = 64 * (mr - fr) + disclosures * slope
    prove('strict crossover', disclosures >= 8, disclosures <= 64,
          (delta < 0) != (disclosures <= limit))
    prove('no tied layout', disclosures >= 8, disclosures <= 64, delta == 0)
    samples = {}
    for label in mayo:
        d = mayo[label]['disclosures']
        require(d == falcon[label]['disclosures'], 'layouts differ between schemes')
        diff = mayo[label]['bytes'] - falcon[label]['bytes']
        require(diff == 64 * (mr - fr) + d * slope, 'difference disagrees with actual witness bytes')
        samples[d] = diff
    require({8, limit, limit + 1, 64} <= samples.keys(), 'missing realizable crossover control')
    require(samples[limit] < 0 < samples[limit + 1], 'adjacent fixtures must reverse ranking')
    return limit, samples


def update_archive(limit, samples):
    section = f'''{MARKER}
== Witness cost when a wallet splits a batch

Turn 955 measured one transaction-scoped key at a time. MAYO-2 used fewer witness bytes than Falcon-padded-512 from five through 64 uses of that key in one transaction. The comparison changes when a wallet splits the same spends across transactions. Each distinct key needs a full disclosure the first time it appears in each transaction.

The release fixture signs 64 inputs with eight keys, uses each key eight times, and places eight inputs in each of eight transactions. Each input carries a two-item witness with either a public key or a one-byte reference to its first disclosure in the same transaction. With {limit} key disclosures across the batch, MAYO-2 saves {-samples[limit]:,} witness bytes. With {limit + 1} disclosures, padded Falcon saves {samples[limit + 1]:,} bytes. Both layouts preserve every key's use count and every transaction's input count. Z3 checked the per-key byte recurrence and the crossover across the full disclosure range. The comparison covers serialized fixture witnesses and uses a synthetic signing digest. Algorithm tags, other transaction fields, device signing costs and consensus admission require separate accounting.

== Reserve recovery and payment assignment under review

For SIT-BIP-0412, Turn 952 compared 3,833,088 verdicts across the reorg simulation. RB-4 recorded zero mismatched verdicts. Dropping entries at age 2,016 without undo recorded 4,577. Restoring an expired entry requires access to the disconnecting block's undo data. A key disclosed off-chain can still leave the owner and another claimant eligible together.

For SIT-BIP-0413, Turn 954 checked 24 bounded input and output shapes. Turn 953 compared the scan and indexed assignment implementations on 65,400 cases. At 1,024 distinct outputs, the reported median was 1,145,488 ns for the scan and 146,655 ns for the index. With one claim, the corresponding medians were 3,645 ns and 129,461 ns. The wallet's gain from moving its payment independently still depends on the signing digest supported by the PQ tapleaf.
'''
    old = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if MARKER.encode() in old:
        require(old.count(MARKER.encode()) == 1 and addition in old, 'existing archive section differs')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        # Keep the source beside the draft so relative Typst imports resolve identically.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(old + b'\n\n' + addition)
            candidate.chmod(DRAFT.stat().st_mode & 0o777)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(tmp) / 'proof.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == old, 'archive changed during typesetting')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated and typeset'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replay('implementation/formal/release_ots_key_reference_scope_z3.py')
    frames = replay('implementation/formal/release_pq_frame_overhead_z3.py', 'schemes')
    require(frames['Falcon-padded-512']['verified_frame_bytes'] == 1570, 'Turn 944 frame changed')
    ranges = replay('implementation/crypto/mayo_witness_key_reuse_threshold.py',
                    'strictly_lighter_shared_key_count_ranges_inclusive')
    require(ranges['MAYO-2 versus Falcon-padded-512'] == [[5, 64]], 'Turn 955 range changed')
    cases = layouts()
    measured = {name: measure(name, cases) for name in NAMES}
    require(measured['MAYO-2'][:2] == (3172, 243), 'Turn 955 MAYO-2 frame changed')
    require(measured['Falcon-padded-512'][0] == 1570, 'Falcon disclosure frame differs')
    limit, samples = boundary(measured)
    archive = update_archive(limit, samples) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'replayed_turns': [939, 944, 955],
                      'frames_and_layout_bytes': measured, 'largest_winning_disclosure_count': limit,
                      'mayo_minus_falcon_bytes_by_disclosures': samples, 'z3_counterexamples': 'unsat',
                      'archive': archive, 'public_release': False}, sort_keys=True))


if __name__ == '__main__':
    main()
