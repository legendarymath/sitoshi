"""Check the byte capacity of a lossless, byte-aligned ML-DSA-44 relay hint record."""
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
RICE_DATA = ROOT / 'benchmarks/mldsa44_bounded_rice_hint_relay.json'
RICE_SHA = '251819865467ab8300500db2cb290d3d0da3024083d241a395bba9032a5e7291'
MARKER = '// release-mldsa44-hint-record-capacity-v1'
SLOTS, LIMIT = 1024, 80


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def layout():
    rows = []
    start = 0
    for weight in range(LIMIT + 1):
        count = math.comb(SLOTS, weight)
        width = min(50, ((count - 1).bit_length() + 7) // 8)
        unit = 256 ** width
        tags = (count + unit - 1) // unit
        rows.append((start, tags, width, unit, count))
        start += tags
    require(start <= 256, 'weight ranges exceed one header byte')
    return rows


ROWS = layout()


def rank_positions(positions):
    return sum(math.comb(p, i) for i, p in enumerate(positions, 1))


def unrank_positions(n, weight, rank):
    if not 0 <= rank < math.comb(n, weight):
        raise ValueError('rank outside layer')
    positions = [0] * weight
    end = n
    for i in range(weight, 0, -1):
        lo, hi = i - 1, end
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if math.comb(mid, i) <= rank:
                lo = mid
            else:
                hi = mid
        positions[i - 1] = lo
        rank -= math.comb(lo, i)
        end = lo
    require(rank == 0, 'unranking left a remainder')
    return positions


def parse_hint(raw):
    if len(raw) != 84:
        raise ValueError('wrong hint field length')
    positions = []
    begin = 0
    for poly, end in enumerate(raw[80:]):
        if not begin <= end <= LIMIT:
            raise ValueError('invalid cumulative weight')
        part = raw[begin:end]
        if any(a >= b for a, b in zip(part, part[1:])):
            raise ValueError('unordered hint positions')
        positions.extend(256 * poly + p for p in part)
        begin = end
    if any(raw[begin:80]):
        raise ValueError('nonzero padding')
    return positions


def make_hint(positions):
    indices = bytearray()
    ends = bytearray()
    for poly in range(4):
        indices.extend(p % 256 for p in positions if p // 256 == poly)
        ends.append(len(indices))
    return bytes(indices) + bytes(LIMIT - len(indices)) + bytes(ends)


def pack_rank(weight, rank):
    start, _, width, unit, count = ROWS[weight]
    if not 0 <= rank < count:
        raise ValueError('rank outside layer')
    page, low = divmod(rank, unit)
    return bytes([start + page]) + low.to_bytes(width, 'big')


def encode(raw):
    positions = parse_hint(raw)
    return pack_rank(len(positions), rank_positions(positions))


def decode(record):
    if not record:
        raise ValueError('missing header')
    tag = record[0]
    for weight, (start, tags, width, unit, count) in enumerate(ROWS):
        if start <= tag < start + tags:
            if len(record) != 1 + width:
                raise ValueError('wrong record length')
            rank = (tag - start) * unit + int.from_bytes(record[1:], 'big')
            if rank >= count:
                raise ValueError('unused rank')
            return make_hint(unrank_positions(SLOTS, weight, rank))
    raise ValueError('unused header')


def rejects(function, value):
    try:
        function(value)
    except ValueError:
        return
    raise RuntimeError('invalid fixture accepted')


def formal_check():
    # An independent Pascal recurrence counts all canonical hint fields. Even a
    # decoder given the record length for free has only sum(256**j) strings.
    pascal = [1] + [0] * LIMIT
    for _ in range(SLOTS):
        for k in range(LIMIT, 0, -1):
            pascal[k] += pascal[k - 1]
    require(pascal == [r[4] for r in ROWS], 'independent layer count differs')
    population = sum(pascal)
    strings_through_50 = sum(256 ** j for j in range(51))
    require(population > strings_through_50, '50-byte counting lower bound failed')
    tag, left, right, size = z3.Ints('tag left right size')

    def selected(weight):
        return z3.Or(*[z3.And(weight == k, tag >= start, tag < start + tags, size == width + 1)
                       for k, (start, tags, width, _, _) in enumerate(ROWS)])

    def check(condition, expected):
        solver = z3.Solver()
        solver.add(condition)
        require(solver.check() == expected, 'unexpected Z3 result')

    # Give each interpretation its own length so overlapping tags of different
    # lengths would also fail this check.
    other_size = z3.Int('other_size')
    other = z3.substitute(selected(right), (size, other_size))
    check(z3.And(selected(left), other, left != right), z3.unsat)
    check(z3.And(selected(left), size > 51), z3.unsat)
    check(z3.And(selected(left), size == 51), z3.sat)
    for weight in range(11):
        ranks = set()
        for positions in itertools.combinations(range(10), weight):
            r = rank_positions(positions)
            require(unrank_positions(10, weight, r) == list(positions), 'toy inverse')
            ranks.add(r)
        require(ranks == set(range(math.comb(10, weight))), 'toy rank coverage')
    endpoint = 0
    for k, (start, tags, width, unit, count) in enumerate(ROWS):
        for r in {0, count - 1, min(unit - 1, count - 1), min(unit, count - 1)}:
            record = pack_rank(k, r)
            raw = decode(record)
            positions = parse_hint(raw)
            require(len(positions) == k and rank_positions(positions) == r, 'endpoint rank')
            require(encode(raw) == record, 'endpoint encoding')
            endpoint = max(endpoint, len(record))
            rejects(decode, record[:-1])
            rejects(decode, record + bytes(1))
        if count < tags * unit:
            page, low = divmod(count, unit)
            rejects(decode, bytes([start + page]) + low.to_bytes(width, 'big'))
    used = sum(r[1] for r in ROWS)
    for unused in range(used, 256):
        rejects(decode, bytes([unused]))
    rejects(encode, bytes([1]) + bytes(83))
    rejects(encode, bytes(80) + bytes([2, 2, 2, 2]))
    rejects(encode, bytes(80) + bytes([1, 0, 0, 0]))
    require(endpoint == 51, 'maximum record length unreachable')
    return {'canonical_fields': str(population), 'strings_through_50_B': str(strings_through_50),
            'header_values_used': used, 'largest_round_tripped_B': endpoint,
            'ambiguous_header': 'unsat', 'above_51_B': 'unsat', 'at_51_B': 'sat'}


def live_signatures():
    sizes = []
    lengths_by_weight = {}
    for i in range(64):
        payment = hashlib.sha256(b'Sitoshi/release/hint-record/v1' + i.to_bytes(2, 'big')).digest()
        with oqs.Signature('ML-DSA-44') as signer:
            public = signer.generate_keypair()
            sig = signer.sign(payment)
            require(len(sig) == 2420 and signer.verify(payment, sig, public), 'baseline signature')
            record = encode(sig[-84:])
            restored = sig[:-84] + decode(record)
            require(restored == sig and signer.verify(payment, restored, public), 'reconstruction')
            wrong = bytes([payment[0] ^ 1]) + payment[1:]
            require(not signer.verify(wrong, restored, public), 'wrong payment accepted')
            sizes.append(len(record))
            lengths_by_weight[sig[-1]] = len(record)
    saved = 64 * 84 - sum(sizes)
    require(saved >= 64 * (84 - 51), 'batch exceeds the proved record ceiling')
    return {'independent_keys': 64, 'verified': 64, 'wrong_payments_rejected': 64,
            'record_bytes': sum(sizes), 'saved_hint_bytes': saved, 'lengths_by_weight': lengths_by_weight}


def replay_w5():
    script = ROOT / 'implementation/formal/release_w5_p2mr_block_framing_z3.py'
    result = subprocess.run([sys.executable, str(script)], cwd=ROOT, check=True, capture_output=True, text=True)
    for line in result.stdout.splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if isinstance(row, dict) and row.get('status') == 'PASS' and row.get('W5_replay') == '3 accepted, 30 negatives rejected':
            counts = {k: v['payments'] for k, v in row['limits'].items()}
            require(counts == {'FA': 1951, 'ML': 911, 'SLH': 139}, 'W5 capacity changed')
            return counts
    raise RuntimeError('missing W5 replay receipt: ' + result.stdout[-1000:])


def archive(live):
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        return 'already present'
    saved = live['saved_hint_bytes']
    note = f'''\n\n{MARKER}
== ML-DSA-44 hint relay

A canonical 84-byte hint field selects up to 80 positions among 1,024 slots. The relay encoder sends a one-byte header followed by the rank of that selection within its weight class. The header identifies the weight, the number of following bytes and any high rank bits. The largest valid record occupies 51 bytes. Even counting every byte string of every length through 50 gives fewer strings than there are valid fields. This lower bound applies to an independent record with no per-payment side information.

For 64 independent payment keys, the release check recovered all 64 original 2,420-byte signatures and liboqs rejected all 64 changed payment digests. On the first archived run the records saved {saved} bytes across the hint fields. The worst-case saving is 33 bytes per field before outer relay framing. Turn 2224 measured a 59-byte Rice ceiling and a 2,474-byte packet saving on its own 64-payment fixture. The two fixtures support separate observations. The new check establishes byte capacity and interoperability. Decoder timing and a paired packet comparison remain open. SIT-BIP-0002 retains the canonical ML-DSA witness and the frozen 3,907 WU floor.
'''
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        staged = Path(temp) / 'archive.typ'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-hint-', suffix='.typ', delete=False) as f:
            source = Path(f.name)
        try:
            source.write_bytes(original + note.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(temp) / 'check.pdf')], cwd=ROOT, check=True)
            shutil.copy2(source, staged)
            shutil.copymode(DRAFT, staged)
            require(DRAFT.read_bytes() == original, 'draft changed during compilation')
            require(digest(PUBLIC) == PUBLIC_SHA, 'public archive mismatch')
            os.replace(staged, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return 'updated'


def main():
    require(digest(PUBLIC) == PUBLIC_SHA, 'v1.3 SHA-256 mismatch')
    historical = 'fixture absent'
    if RICE_DATA.is_file():
        historical = digest(RICE_DATA)
        if historical != RICE_SHA:
            historical = 'different fixture SHA-256 ' + historical
    formal = formal_check()
    live = live_signatures()
    counts = replay_w5()
    draft = archive(live)
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'formal': formal,
                      'fresh_liboqs': live, 'W5_replayed_payments': counts, 'draft': draft,
                      'turn_2224_dataset_identity': historical, 'v1.3_sha256': PUBLIC_SHA}, sort_keys=True))


if __name__ == '__main__':
    main()
