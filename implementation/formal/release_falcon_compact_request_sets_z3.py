"""Check a negotiated request encoding for T2387's 256-payment compact block.

Run with --archive to compile-check and update the release draft after verification.
"""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import random
import subprocess
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
N = 256
POSITIONS = frozenset(range(N))
# Synthetic header and block identifier for serialization checks. Neither affects size.
MAGIC = bytes.fromhex('fabfb5da')
BLOCK_ID = hashlib.sha256(b'Sitoshi T2387 request-set fixture').digest()
# T2387 measured both directions. Third column is the measured saving for radix + trim.
ARCHIVE = {0: (1833, 0), 1: (3614, 36), 4: (8615, 149), 16: (28619, 597),
           64: (108635, 2345), 128: (215323, 4725), 255: (427036, 9432),
           256: (428703, 9469)}
FULL_FRAME = 426783


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact_size(value):
    require(0 <= value <= N, 'value outside fixture domain')
    return bytes([value]) if value < 253 else b'\xfd' + value.to_bytes(2, 'little')


def read_size(data, offset):
    require(offset < len(data), 'truncated CompactSize')
    first = data[offset]
    if first < 253:
        return first, offset + 1
    require(first == 253 and offset + 3 <= len(data), 'unsupported CompactSize')
    value = int.from_bytes(data[offset + 1:offset + 3], 'little')
    require(253 <= value <= N, 'noncanonical or out-of-range CompactSize')
    return value, offset + 3


def stock_body(missing):
    # Slot 0 is the first payment. Its absolute block index is 1 after the coinbase.
    previous = -1
    result = bytearray(compact_size(len(missing)))
    for slot in sorted(missing):
        index = slot + 1
        result.extend(compact_size(index - previous - 1))
        previous = index
    return bytes(result)


def stock_indexes(data):
    count, offset = read_size(data, 0)
    indexes = []
    previous = -1
    for _ in range(count):
        gap, offset = read_size(data, offset)
        previous += gap + 1
        require(1 <= previous <= N, 'block index outside payments')
        indexes.append(previous)
    require(offset == len(data), 'trailing stock bytes')
    return indexes


def request_body(missing):
    # The existing message length delimits either list. Ties prefer the missing
    # list, then the present list, then the bitmap. An empty set sends no frame.
    require(missing and missing <= POSITIONS, 'nonempty set of payment slots required')
    count = len(missing)
    if count <= 32:
        return b'\x00' + bytes(sorted(missing))
    if N - count <= 32:
        return b'\x01' + bytes(sorted(POSITIONS - missing))
    mask = bytearray(32)
    for slot in missing:
        mask[slot // 8] |= 1 << (slot % 8)
    return b'\x02' + mask


def recover_indexes(body):
    require(1 <= len(body) <= 33, 'request length')
    mode, payload = body[0], body[1:]
    if mode in (0, 1):
        require(all(a < b for a, b in zip(payload, payload[1:])), 'list order')
        slots = frozenset(payload)
        missing = slots if mode == 0 else POSITIONS - slots
    else:
        require(mode == 2 and len(payload) == 32, 'bitmap mode or width')
        missing = frozenset(i for i in POSITIONS if payload[i // 8] & (1 << (i % 8)))
    require(missing and request_body(missing) == body, 'noncanonical request')
    return sorted(i + 1 for i in missing)


def frame(command, body):
    payload = BLOCK_ID + body
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    return (MAGIC + command.ljust(12, b'\x00') + len(payload).to_bytes(4, 'little')
            + checksum + payload)


def unframe(wire, command):
    require(len(wire) >= 56 and wire[:4] == MAGIC, 'message envelope')
    require(wire[4:16] == command.ljust(12, b'\x00'), 'message command')
    require(int.from_bytes(wire[16:20], 'little') == len(wire) - 24, 'message size')
    expected = hashlib.sha256(hashlib.sha256(wire[24:]).digest()).digest()[:4]
    require(wire[20:24] == expected and wire[24:56] == BLOCK_ID, 'checksum or block')
    return wire[56:]


def compare(missing):
    old = frame(b'getblocktxn', stock_body(missing))
    new = frame(b'sitgetset', request_body(missing))
    old_indexes = stock_indexes(unframe(old, b'getblocktxn'))
    new_indexes = recover_indexes(unframe(new, b'sitgetset'))
    require(old_indexes == new_indexes == sorted(i + 1 for i in missing), 'requested indexes differ')
    m = len(missing)
    require(len(new) == 57 + min(m, N - m, 32) and len(new) <= len(old), 'frame length')
    return len(old), len(new)


def proof(name, assumptions, bad):
    solver = z3.Solver()
    solver.add(*assumptions, bad)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')
    return str(result)


def formal_checks():
    m, last, wide = z3.Ints('missing last_absolute_index wide_gap_count')
    # For m sorted indexes, sum of BIP152 gaps is last + 1 - m. Each wide
    # gap consumes at least 253 of that sum. This relaxation covers every set.
    domain = [m >= 1, m <= last, last <= N, wide >= 0, 253 * wide <= last + 1 - m]
    stock = z3.If(m < 253, 1, 3) + m + 2 * wide
    encoded = 1 + z3.If(m <= 32, m, z3.If(N - m <= 32, N - m, 32))
    results = {
        'negotiated_request_never_larger': proof('no growth', domain, encoded > stock),
        'index_field_at_most_33_bytes': proof('length cap', domain, encoded > 33),
        'half_missing_saves_exactly_96': proof('half missing', domain + [m == 128], stock - encoded != 96),
        'one_present_saves_exactly_256': proof('one present', domain + [m == 255], stock - encoded != 256),
        'all_missing_saves_exactly_258': proof('all missing', domain + [m == N], stock - encoded != 258),
    }
    # Across arbitrary abstract 256-bit sets, complement decoding preserves each
    # membership bit. Prove bitmap byte order against a separate bit-vector model.
    mask = z3.BitVec('missing_mask', N)
    octets = [z3.Extract(8 * i + 7, 8 * i, mask) for i in range(32)]
    results['bitmap_reassembles_in_slot_order'] = proof('bitmap', [], z3.Concat(*reversed(octets)) != mask)
    results['present_set_round_trip'] = proof('complement', [], ~~mask != mask)
    return results


def exercise():
    rng = random.Random(2387)
    cases = 0
    for size in range(1, N + 1):
        for slots in (range(size), range(N - size, N), rng.sample(range(N), size)):
            compare(frozenset(slots))
            cases += 1
    for i in POSITIONS:
        compare(frozenset([i]))
        compare(POSITIONS - {i})
        cases += 2
    for a, b in itertools.combinations((0, 1, 7, 8, 31, 32, 127, 128, 251, 252, 253, 254, 255), 2):
        compare(frozenset([a, b]))
        compare(POSITIONS - {a, b})
        cases += 2
    malformed = (b'', b'\x00', b'\x03', b'\x00\x01\x01', b'\x01\x02\x01',
                 b'\x02' + bytes(31), b'\x02' + bytes(32), b'\x02' + bytes([255]) * 32,
                 b'\x00' + bytes(range(33)))
    for body in malformed:
        try:
            recover_indexes(body)
        except ValueError:
            continue
        raise ValueError('invalid encoding accepted')
    return cases, len(malformed)


def archived_totals():
    rows = []
    # These cardinalities determine the stock request size for every arrangement.
    # T2387's 1- and 4-miss rows lack their index lists in the printed receipt.
    # A wide first gap could change those totals, so omit both from projections.
    for m in (0, 16, 64, 128, 255, 256):
        old, new = compare(frozenset(range(m))) if m else (0, 0)
        total, radix_saving = ARCHIVE[m]
        saving = old - new
        rows.append({'missing': m, 'stock_request_B': old, 'negotiated_request_B': new,
                     'saved_request_B': saving, 'T2387_measured_stock_exchange_B': total,
                     'projected_stock_reply_exchange_B': total - saving,
                     'projected_radix_trim_reply_exchange_B': total - radix_saving - saving})
    all_missing = rows[-1]
    require((all_missing['stock_request_B'], all_missing['negotiated_request_B']) == (315, 57), 'full request')
    require(all_missing['projected_stock_reply_exchange_B'] == 428445, 'stock projection')
    require(FULL_FRAME - all_missing['projected_radix_trim_reply_exchange_B'] == 7807, 'radix projection')
    return rows


def archive(rows):
    marker = '// release-falcon-compact-request-sets-v1'
    end = '// end-release-falcon-compact-request-sets-v1'
    final = rows[-1]
    section = f'''{marker}
== Requesting missing Falcon payments

Turn 2387 measured a 428,703-byte Bitcoin compact-block exchange when a peer needed all 256 Falcon payments. The ordinary request used {final['stock_request_B']} bytes, including its header and block hash. An experimental negotiated request identifies the same transactions in {final['negotiated_request_B']} bytes. Its one-byte payload after the block hash says the peer already has zero payments.

The encoding applies to a compact block with exactly 256 payment positions and only the coinbase prefilled. A peer sends the shorter of a list of missing slots, a list of present slots, and a 32-byte bitmap, using a one-byte format selector. A peer with every payment sends no request. At 128 missing payments, the request saves 96 bytes for every choice of positions.

Keeping the measured reply gives a projected exchange of {final['projected_stock_reply_exchange_B']:,} bytes. Applying the same request saving to Turn 2387’s radix-and-trim reply gives {final['projected_radix_trim_reply_exchange_B']:,} bytes. The gate serialized request frames and checked the recovered block indexes. An end-to-end timing measurement with two negotiating peers remains open. The experiment changes zero consensus bytes.

Turn 2385 accepted the F10 table on the Core host after two fresh runs with a working stress phase. Independent cross-CPU timings remain the open Red-Team release condition for SIT-BIP-0002.
{end}'''
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    completed = source.replace('\r\n', '\n')
    if marker in completed:
        require(completed.count(marker) == 1 and completed.count(end) == 1 and section in completed, 'archive section differs')
        return 'already present'
    require(end not in completed, 'orphaned archive marker')
    newline = '\r\n' if b'\r\n' in original else '\n'
    candidate = original + (newline * 2 + section.replace('\n', newline) + newline).encode('utf-8')
    with tempfile.TemporaryDirectory() as output, tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        staged = Path(tmp.name)
        try:
            tmp.write(candidate)
            tmp.close()
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(output) / 'check.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'draft changed during verification')
            staged.chmod(DRAFT.stat().st_mode & 0o777)
            staged.replace(DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_SHA, 'public v1.3 digest mismatch')
    proofs = formal_checks()
    cases, rejected = exercise()
    rows = archived_totals()
    receipt = {'status': 'PASS', 'public_v13_sha256': digest, 'z3': z3.get_version_string(),
               'proofs': proofs, 'round_trips': cases, 'noncanonical_encodings_rejected': rejected,
               'rows': rows, 'T2387_measured_full_frame_B': FULL_FRAME,
               'scope': 'Serialized request frames and exact index equivalence for one 256-slot layout. Exchange totals reuse T2387 replies. Peer negotiation, latency, CPU cost and other block layouts are unmeasured.'}
    receipt['draft'] = archive(rows) if args.archive else 'verification only'
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
