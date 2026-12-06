import argparse
import hashlib
import hmac
import json
import os
import struct
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
DOMAIN = b'Sitoshi/0413/history-index/fixture/v1/'
MAGIC = b'EHX1'
COUNT = 1024
START = 8192
WALLET = hashlib.sha256(DOMAIN + b'wallet descriptor and derivation profile').digest()
KEY = hashlib.sha256(DOMAIN + b'reproducible test key').digest()
MARKER = '// Release evidence: 0413 epoch history search tags v1'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def subkey(label, descriptor=WALLET):
    return hmac.digest(KEY, DOMAIN + label + descriptor, 'sha256')


def program(label, number):
    # Opaque, deterministic witness-program fixtures. No wallet keygen is timed.
    root = hashlib.sha256(DOMAIN + label + struct.pack('>Q', number)).digest()
    return bytes([0x52, 32]) + root


def epoch_program(epoch):
    return program(b'epoch', epoch)


def tag_for(script, key, width):
    return hmac.digest(key, script, 'sha256')[:width]


def encode(start, count, descriptor=WALLET):
    tag_key = subkey(b'tag/', descriptor)
    header = MAGIC + struct.pack('>II', start, count)
    tags = b''.join(tag_for(epoch_program(e), tag_key, 3) for e in range(start, start + count))
    body = header + tags
    return body + hmac.digest(subkey(b'mac/', descriptor), body, 'sha256')


def decode(packet, start, count, descriptor=WALLET):
    check(len(packet) == 44 + 3 * count, 'index length')
    body, mac = packet[:-32], packet[-32:]
    check(hmac.compare_digest(hmac.digest(subkey(b'mac/', descriptor), body, 'sha256'), mac), 'index authentication')
    check(body[:12] == MAGIC + struct.pack('>II', start, count), 'index coverage')
    return [body[i:i + 3] for i in range(12, len(body), 3)]


def reject(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError('invalid index accepted')


def funding_rows():
    # The iterator supplies historical outputs, including outputs later spent.
    # Tuple fields are unique occurrence ID, script, value and later-spent flag.
    rows = [(i, program(b'other', i), 400, False) for i in range(65536)]
    cases = [(0, 330, True), (17, 401, True), (17, 402, False),
             (311, 0, False), (657, 500, False), (1023, 600, True)]
    for offset, value, spent in cases:
        rows.append((len(rows), epoch_program(START + offset), value, spent))
    return rows


def index_scan(rows, tags, width):
    slots = defaultdict(list)
    for offset, tag in enumerate(tags):
        slots[tag[:width]].append(START + offset)
    key = subkey(b'tag/')
    derived = {}
    hits = []
    comparisons = 0
    for occurrence, script, value, spent in rows:
        if value <= 0:
            continue
        for epoch in slots.get(tag_for(script, key, width), ()):
            if epoch not in derived:
                derived[epoch] = epoch_program(epoch)
            comparisons += 1
            if derived[epoch] == script:
                hits.append((occurrence, epoch, spent))
    return hits, {'full_scripts_derived': len(derived), 'candidate_comparisons': comparisons,
                  'largest_epoch_bucket': max(map(len, slots.values()))}


def search_panel():
    packet = encode(START, COUNT)
    tags = decode(packet, START, COUNT)
    check(len(packet) == 3116, 'wire target')
    reject(lambda: decode(packet[:-1], START, COUNT))
    reject(lambda: decode(packet + b'x', START, COUNT))
    damaged = bytearray(packet)
    damaged[12] ^= 1
    reject(lambda: decode(bytes(damaged), START, COUNT))
    reject(lambda: decode(packet, START + 1, COUNT))
    reject(lambda: decode(packet, START, COUNT, bytes(32)))
    rows = funding_rows()
    by_script = defaultdict(list)
    for epoch in range(START, START + COUNT):
        by_script[epoch_program(epoch)].append(epoch)
    oracle = [(n, e, spent) for n, script, value, spent in rows if value > 0 for e in by_script.get(script, ())]
    check(len(oracle) == 5 and sum(spent for _, _, spent in oracle) == 3, 'history controls')
    panels = {}
    for width in (3, 1):
        hits, stats = index_scan(rows, tags, width)
        check(hits == oracle, 'scanner differs from exhaustive oracle')
        check(stats['full_scripts_derived'] <= COUNT, 'derivation count exceeds covered range')
        panels[str(width)] = stats
    check(panels['1']['largest_epoch_bucket'] > 1, 'collision control missing')
    check(panels['1']['candidate_comparisons'] > len(oracle), 'no false candidate exercised')
    # Force an *actual funded epoch* to share a bucket with another funded epoch.
    bucket = defaultdict(list)
    for i, tag in enumerate(tags):
        bucket[tag[:1]].append(START + i)
    left, right = next(es[:2] for es in bucket.values() if len(es) >= 2)
    pair = [(0, epoch_program(left), 330, True), (1, epoch_program(right), 330, False)]
    check(index_scan(pair, tags, 1)[0] == [(0, left, True), (1, right, False)], 'colliding funded slots lost')
    return {'packet_B': len(packet), 'covered_epochs': COUNT, 'history_outputs': len(rows),
            'positive_occurrences_matched': len(oracle), 'later_spent_matches': 3, 'tag_width_panels': panels}


def prove():
    # The arbitrary tag function includes constant functions and every collision pattern.
    script = z3.BitVecSort(272)
    tag = z3.Function('tag', script, z3.BitVecSort(24))
    stored, seen = z3.Consts('stored seen', script)
    positive = z3.Bool('positive')
    candidate = tag(stored) == tag(seen)
    exact = z3.And(positive, stored == seen)
    accepted = z3.And(positive, candidate, stored == seen)
    pk, sig = z3.Ints('pk sig')
    # These two CompactSize branches cover all four measured item lengths.
    def prefix(n):
        return z3.If(n <= 252, 1, 3)
    framed = pk + prefix(pk) + sig + prefix(sig)
    cases = {
        'full_comparison_differs_from_exhaustive_search': (accepted != exact, z3.unsat),
        'tag_only_can_match_another_script': (z3.And(positive, candidate, stored != seen), z3.sat),
        'ML_DSA_44_two_item_framing_drift': (z3.And(pk == 1312, sig == 2420, framed != 3738), z3.unsat),
        'SLH_DSA_128s_two_item_framing_drift': (z3.And(pk == 32, sig == 7856, framed != 7892), z3.unsat)}
    results = {}
    for name, (claim, expected) in cases.items():
        solver = z3.Solver()
        solver.add(claim)
        result = solver.check()
        check(result == expected, name)
        results[name] = str(result)
    return results


def compact_size(n):
    if n <= 252:
        return bytes([n])
    return bytes([253]) + struct.pack('<H', n)


def external_replay():
    enabled = oqs.get_enabled_sig_mechanisms()
    slh = next(n for n in enabled if n.upper().replace('-', '_') in ('SLH_DSA_PURE_SHA2_128S', 'SLH_DSA_SHA2_128S'))
    result = {}
    for name, expected in [('ML-DSA-44', (1312, 2420, 3738)), (slh, (32, 7856, 7892))]:
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            msg = DOMAIN + b'framed disclosure replay'
            sig = signer.sign(msg)
            check(signer.verify(msg, sig, pk), 'fresh signature verification')
            wire = compact_size(len(pk)) + pk + compact_size(len(sig)) + sig
            check((len(pk), len(sig), len(wire)) == expected, 'external framing replay')
            result[name] = len(wire)
    return result


def verify_archive():
    lines = (RELEASES / 'SHA256SUMS.txt').read_text().splitlines()
    manifest = {}
    for line in lines:
        if line.strip():
            digest, filename = line.split(maxsplit=1)
            manifest[Path(filename.lstrip('*')).name] = digest.lower()
    names = {p.name for p in RELEASES.glob('Sitoshi-PQ-BTC-v*.pdf')}
    check('Sitoshi-PQ-BTC-v0.7.pdf' in names and names == set(manifest), 'release manifest coverage')
    for name in names:
        check(hashlib.sha256((RELEASES / name).read_bytes()).hexdigest() == manifest[name], name)
    return manifest['Sitoshi-PQ-BTC-v0.7.pdf']


def update_draft(search):
    section = '\n'.join([MARKER, '= Finding historical payments after an R8.11 restore',
        'Turn 1450 rebuilt 1,024 one-time commitments in 4.950 seconds of median CPU time. Its 32,812-byte full backup returned every commitment in 0.209 milliseconds of median CPU time.',
        f'The search fixture uses {search["packet_B"]:,} bytes for the same epoch count. It stores a three-byte keyed tag of each expected output script, a 12-byte header and a 32-byte authentication code. A tag selects candidate epochs. The wallet derives each candidate script once and compares its full bytes with the historical output.',
        f'An exhaustive search and the index found the same {search["positive_occurrences_matched"]} positive-value output occurrences in {search["history_outputs"]:,} fixtures, including {search["later_spent_matches"]} later spent. A one-byte collision control recovered payments to both epochs sharing a tag. Z3 verified per-epoch equality with exhaustive matching for an arbitrary tag function.',
        'The result assumes a correctly generated index for the expected descriptor and exact epoch range, a complete supplied history and identical script derivation at restore. The fixtures use opaque witness programs. End-to-end R8.11 restore latency, chain receipt validation and discovery beyond the covered range remain open. A missing or invalid index requires full derivation for its range. R8.11 remains under review.',
        'Turn 1452 independently reconstructed the 1,312-byte public key and 2,560-byte secret key of ML-DSA-44 from each of eight algorithm seeds. All eight payments verified with liboqs. A fresh serialization replay measured 3,738 bytes for the ML-DSA key and signature and 7,892 bytes for the SLH-DSA pair, before the remaining witness items. The ML-DSA branch requires a choice before funding. R8.11 specifies a salted SLH-DSA escape leaf.',
        '// End release evidence: 0413 epoch history search tags v1', ''])
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    if MARKER in source:
        check(section in source, 'existing evidence section differs')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        directory = Path(tmp)
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as target:
            candidate = Path(target.name)
        try:
            candidate.write_bytes(original + b'\n' + section.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(directory / 'review.pdf')], check=True)
            check(DRAFT.read_bytes() == original, 'draft changed during private compilation')
            os.chmod(candidate, DRAFT.stat().st_mode & 0o777)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'privately compiled and appended'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    results = {'z3': prove(), 'search': search_panel(), 'two_witness_items_B': external_replay(),
               'public_v07_sha256': verify_archive()}
    if args.archive:
        results['draft'] = update_draft(results['search'])
    print(json.dumps({'status': 'PASS', **results}, sort_keys=True))


if __name__ == '__main__':
    main()
