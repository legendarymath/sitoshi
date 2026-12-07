"""Check a partial-availability extension of the T2678 paired-key relay fixture."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
TITLE = 'Partial witness availability in a 16-payment relay reply'
ALGOS = ('Falcon-padded-512', 'MAYO-2')


def item(value):
    size = len(value)
    assert size <= 65535
    prefix = bytes([size]) if size < 253 else b'\xfd' + size.to_bytes(2, 'little')
    return prefix + value


def read_item(wire, pos):
    if pos >= len(wire):
        raise ValueError('missing item length')
    size = wire[pos]
    pos += 1
    if size == 253:
        if pos + 2 > len(wire):
            raise ValueError('truncated item length')
        size = int.from_bytes(wire[pos:pos + 2], 'little')
        if size < 253:
            raise ValueError('noncanonical item length')
        pos += 2
    elif size > 253:
        raise ValueError('unsupported item length')
    end = pos + size
    if end > len(wire):
        raise ValueError('truncated item')
    return wire[pos:end], end


def message(slot):
    return hashlib.sha256(b'Sitoshi partial witness availability fixture\x00' + bytes([slot])).digest()


def make_fixture(algorithm, pairs):
    rows = {}
    for left, right in pairs:
        with oqs.Signature(algorithm) as signer:
            key = signer.generate_keypair()
            for slot in (left, right):
                rows[slot] = key, signer.sign(message(slot))
    assert len(rows) == 64 and len({key for key, _ in rows.values()}) == 32
    return rows


def advertised_slots(others, bitmap):
    if len(others) != 48 or len(bitmap) != 6:
        raise ValueError('invalid availability dimensions')
    flags = int.from_bytes(bitmap, 'little')
    return [slot for bit, slot in enumerate(others) if flags & (1 << bit)]


def encode(rows, requested, allowed):
    retained = {rows[slot][0]: slot for slot in allowed}
    earlier = {}
    wire = bytearray()
    disclosures = 0
    for index, slot in enumerate(requested):
        key, signature = rows[slot]
        if key in retained:
            wire.append(retained[key])
        elif key in earlier:
            wire.append(64 + earlier[key])
        else:
            wire.extend(item(key))
            disclosures += 1
        earlier.setdefault(key, index)
        wire.extend(item(signature))
    return bytes(wire), disclosures


def decode(wire, retained, count):
    rows = []
    pos = 0
    for _ in range(count):
        if pos == len(wire):
            raise ValueError('missing key token')
        token = wire[pos]
        if token == 253:
            key, pos = read_item(wire, pos)
        elif token in retained:
            key = retained[token]
            pos += 1
        elif 64 <= token < 64 + len(rows):
            key = rows[token - 64][0]
            pos += 1
        else:
            raise ValueError('unavailable key reference')
        signature, pos = read_item(wire, pos)
        rows.append((key, signature))
    if pos != len(wire):
        raise ValueError('trailing data')
    return rows


def run_panels(algorithm, pairs):
    rows = make_fixture(algorithm, pairs)
    key_width, sig_width = {'Falcon-padded-512': (900, 669), 'MAYO-2': (2931, 240)}[algorithm]
    assert {(len(item(k)), len(item(s))) for k, s in rows.values()} == {(key_width, sig_width)}
    costs = {}
    endpoint_savings = []
    with oqs.Signature(algorithm) as verifier:
        for full_pairs in range(9):
            split_count = 16 - 2 * full_pairs
            split = pairs[full_pairs:full_pairs + split_count]
            requested = sorted([slot for pair in pairs[:full_pairs] for slot in pair] + [a for a, _ in split])
            others = sorted(set(rows).difference(requested))
            assert len(requested) == 16 and len(others) == 48
            expected = [rows[slot] for slot in requested]
            baseline, baseline_keys = encode(rows, requested, [])
            assert baseline_keys == 16 - full_pairs and decode(baseline, {}, 16) == expected
            for unavailable in range(split_count + 1):
                withheld = {b for _, b in split[:unavailable]}
                mask = sum(1 << i for i, slot in enumerate(others) if slot not in withheld).to_bytes(6, 'little')
                allowed = advertised_slots(others, mask)
                assert set(allowed) == set(others) - withheld
                wire, fresh = encode(rows, requested, allowed)
                # Give the independent reader only the keys its receiver advertised.
                restored = decode(wire, {slot: rows[slot][0] for slot in allowed}, 16)
                assert restored == expected and fresh == full_pairs + unavailable
                for slot, (key, signature) in zip(requested, restored, strict=True):
                    assert verifier.verify(message(slot), signature, key)
                hits = split_count - unavailable
                assert len(baseline) - len(wire) == hits * (key_width - 1)
                costs[full_pairs, unavailable] = len(mask) + len(wire)
                assert costs[full_pairs, unavailable] == 6 + fresh * (key_width - 1) + 16 * (1 + sig_width)
                if unavailable == 0:
                    endpoint_savings.append(len(baseline) - len(wire))
    archived = {'Falcon-padded-512': [14384,12586,10788,8990,7192,5394,3596,1798,0], 'MAYO-2': [46880,41020,35160,29300,23440,17580,11720,5860,0]}
    assert endpoint_savings == archived[algorithm] and len(costs) == 81
    return costs


def prove(cases):
    p, u = z3.Ints('fully_missing_pairs unavailable_split_mates')
    fresh = p + u
    def cost(key_item, sig_item):
        return 6 + fresh * key_item + (16 - fresh) + 16 * sig_item
    delta = cost(2931, 240) - cost(900, 669)
    solver = z3.Solver()
    solver.add(p >= 0, p <= 8, u >= 0, u <= 16 - 2*p)
    solver.add(z3.Or((delta < 0) != (fresh <= 3), delta == 0, delta != 2031*fresh - 6864))
    assert solver.check() == z3.unsat
    by_fresh = {}
    for (pairs, unavailable), measured in cases.items():
        n = pairs + unavailable
        assert measured == 2031*n - 6864
        by_fresh[n] = measured
    assert set(by_fresh) == set(range(17)) and (by_fresh[3], by_fresh[4]) == (-771, 1260)
    return by_fresh


def check_public_hashes():
    ledger = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    recorded = {}
    for line in ledger.splitlines():
        name = re.search(r'Sitoshi-PQ-BTC-v[0-9.]+\.pdf', line)
        if name:
            digest = re.search(r'\b[0-9a-fA-F]{64}\b', line)
            assert digest and name[0] not in recorded
            recorded[name[0]] = digest[0].lower()
    assert 'Sitoshi-PQ-BTC-v1.3.pdf' in recorded
    assert set(recorded) == {p.name for p in RELEASES.glob('Sitoshi-PQ-BTC-v*.pdf')}
    for name, digest in recorded.items():
        assert hashlib.sha256((RELEASES / name).read_bytes()).hexdigest() == digest
    return len(recorded)


def archive(delta):
    section = f'''== {TITLE}

The Turn 2678 fixture has 64 payments arranged in 32 pairs. Each pair uses one key. A receiver requests 16 payments and can identify which of the other 48 witnesses it can still use. This experiment spends six request bytes to advertise those positions. Both peers interpret the bits in ascending transaction order.

A pair with both payments missing requires one full key. A pair with one payment missing also requires a full key if the receiver has withheld its mate. Let $d$ count these disclosures. Across 81 availability cases per algorithm, the measured MAYO-2 request-and-reply payload minus the padded Falcon payload was $2031 d - 6864$ bytes. MAYO-2 saved {-delta[3]} bytes at three disclosures. Falcon saved {delta[4]} bytes at four. Z3 checked the strict boundary throughout the fixture domain. At zero retained-key hits the availability request adds six bytes over the reply-only control.

The reader reconstructed all 16 key and signature pairs in every case. Stock liboqs verified each signature on its slot-specific test digest. The byte counts cover the bitmap, key items or references, and signature items. Bitcoin transaction framing, peer negotiation, network latency, verification costs and consensus weight are outside this comparison.
'''
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    if '== ' + TITLE in source:
        assert section in source.replace('\r\n', '\n')
        return 'section already present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent, prefix='.partial-availability-') as td:
        # Keep the candidate source beside the draft so its relative imports resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.partial-availability-', suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
        try:
            candidate.write_bytes(original + b'\n\n' + section.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(td) / 'preview.pdf')], cwd=ROOT, check=True)
            assert DRAFT.read_bytes() == original, 'archival draft changed during verification'
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'draft compiled and section archived'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    slots = list(range(64))
    random.Random(2678).shuffle(slots)
    pairs = list(zip(slots[::2], slots[1::2], strict=True))
    falcon, mayo = [run_panels(algorithm, pairs) for algorithm in ALGOS]
    assert falcon.keys() == mayo.keys()
    delta = prove({case: mayo[case] - falcon[case] for case in falcon})
    public_count = check_public_hashes()
    archived = archive(delta) if args.archive else 'verification only'
    print(json.dumps({'status': 'passed', 'availability_cases_per_algorithm': len(falcon), 'stock_signature_checks': 16 * (len(falcon) + len(mayo)), 'bitmap_B': 6, 'MAYO_minus_Falcon_B_by_fresh_keys': delta, 'T2678_savings_rows_reproduced': 18, 'public_PDF_hashes_checked': public_count, 'archive': archived, 'scope': 'Experimental relay fields and synthetic signed payment digests'}))


if __name__ == '__main__':
    main()
