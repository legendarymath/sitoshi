"""Verify the OV/SQIsign authorization-field boundary. Run with --archive to update the draft."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
OV = 'OV-Ip-pkc-skc'
SQ = 'SQIsign-p324-3'
N = 256
LIMIT = 50000
HEADER = struct.pack('<I', N)
BEGIN = '// BEGIN release_ov_sqisign_missing_key_bounds'
END = '// END release_ov_sqisign_missing_key_bounds'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def index_bytes(index):
    return struct.pack('<I', index)


def commitment(scheme, key):
    return digest(scheme.encode('ascii') + b'\x00' + key)


def payment(index, fingerprint):
    return digest(b'Sitoshi funding fixture v1\x00' + index_bytes(index) + fingerprint)


def native_material():
    # The same funding position may appear in alternate fixtures. Each fixture selects
    # exactly one previously generated key per position, before choosing a cache state.
    order = [(73 * i + 11) % N for i in range(N)]
    records = {}
    sizes = {}
    for scheme, positions in ((OV, range(N)), (SQ, order[:104])):
        with oqs.Signature(scheme) as signer:
            for i in positions:
                key = signer.generate_keypair()
                fingerprint = commitment(scheme, key)
                signature = signer.sign(payment(i, fingerprint))
                size = (len(key), len(signature))
                check(size == sizes.setdefault(scheme, size), 'variable record width')
                records[scheme, i] = (key, signature, fingerprint)
    check(sizes == {OV: (46591, 135), SQ: (83, 200)}, 'installed suite sizes differ from T2261/T2262')
    return records, order, sizes


def prove(sizes, mode):
    # s counts SQIsign funding positions. x and y count missing SQIsign and OV keys.
    s, x, y = z3.Ints('sq_funding missing_sq missing_ov')
    missing = x + y
    request = 36 * missing if mode == 'individual' else z3.If(missing > 0, 64, 0)
    ok, osig = sizes[OV]
    sk, ssig = sizes[SQ]
    total = len(HEADER) + (N - s) * osig + s * ssig + x * sk + y * ok + request
    domain = [s >= 0, s <= N, x >= 0, x <= s, y >= 0, y <= N - s]
    def query(*constraints):
        solver = z3.Solver()
        solver.add(*domain, *constraints)
        return str(solver.check())
    cutoff = 83 if mode == 'individual' else 103
    checks = {
        'endpoint_exists': query(missing == cutoff, total <= LIMIT),
        'more_missing_fit': query(missing > cutoff, total <= LIMIT),
        'any_missing_ov_fits': query(y >= 1, total <= LIMIT),
        'all_sq_with_warm_cache_fits': query(s == N, missing == 0, total <= LIMIT),
        'cheaper_next_count_than_50020': query(missing == cutoff + 1, total < 50020),
        'next_count_at_50020': query(missing == cutoff + 1, total == 50020),
    }
    check(list(checks.values()) == ['sat', 'unsat', 'unsat', 'unsat', 'unsat', 'sat'], str(checks))
    return {'maximum_missing': cutoff, 'queries': checks}


def wire_panel(records, order, sq_count, cold_positions, mode):
    sq_positions = set(order[:sq_count])
    schemes = [SQ if i in sq_positions else OV for i in range(N)]
    rows = [records[scheme, i] for i, scheme in enumerate(schemes)]
    fingerprints = [row[2] for row in rows]
    check(len(set(fingerprints)) == N, 'duplicate funding key')
    # Both peers already have this ordered funding manifest. Its acquisition is out of scope.
    context = digest(b'Sitoshi ordered funding keys v1\x00' + HEADER + b''.join(fingerprints))
    cold = sorted(set(cold_positions))
    frame = HEADER + b''.join(row[1] for row in rows)
    cache = {fp: row[0] for i, (fp, row) in enumerate(zip(fingerprints, rows)) if i not in cold}
    if not cold:
        request = b''
        requested = []
    elif mode == 'individual':
        request = b''.join(index_bytes(i) + fingerprints[i] for i in cold)
        requested = []
        for offset in range(0, len(request), 36):
            i = struct.unpack_from('<I', request, offset)[0]
            check(request[offset + 4:offset + 36] == fingerprints[i], 'request commitment')
            requested.append(i)
    else:
        mask = sum(1 << i for i in cold)
        request = context + mask.to_bytes(32, 'little')
        check(len(request) == 64 and request[:32] == context, 'request context')
        requested = [i for i in range(N) if request[32 + i // 8] & (1 << (i % 8))]
    check(requested == cold, 'request round trip')
    reply = b''.join(rows[i][0] for i in requested)
    offset = 0
    widths = {OV: (46591, 135), SQ: (83, 200)}
    for i in requested:
        length = widths[schemes[i]][0]
        key = reply[offset:offset + length]
        check(commitment(schemes[i], key) == fingerprints[i], 'returned funding key')
        cache[fingerprints[i]] = key
        offset += length
    check(offset == len(reply) and len(cache) == N, 'incomplete key repair')
    check(struct.unpack_from('<I', frame)[0] == N, 'signature count')
    offset = len(HEADER)
    with oqs.Signature(OV) as ov, oqs.Signature(SQ) as sq:
        for i, scheme in enumerate(schemes):
            length = widths[scheme][1]
            signature = frame[offset:offset + length]
            fp = fingerprints[i]
            verifier = ov if scheme == OV else sq
            check(verifier.verify(payment(i, fp), signature, cache[fp]), 'native verify at ' + str(i))
            offset += length
    check(offset == len(frame), 'signature frame exhausted')
    return {'sq_funded': sq_count, 'missing': len(cold), 'signature_frame_B': len(frame),
            'request_B': len(request), 'reply_B': len(reply), 'total_B': len(frame) + len(request) + len(reply),
            'verified': N}


def archive(panels):
    individual = panels['individual_at']['total_B']
    bitmap = panels['bitmap_at']['total_B']
    section = '\n'.join([BEGIN, '== Missing keys in a mixed OV and SQIsign payment batch', '',
        'The RunPod replay verified 256 independent authorizations per fixture. With every OV-Ip-pkc-skc key cached, the signature frame occupied 34,564 bytes. Requesting one missing OV key took the total to 81,191 bytes under the 36-byte request model.', '',
        f'For a mixed batch, 83 missing SQIsign keys fit in {individual:,} bytes using individual requests. A 32-byte batch identifier and a 32-byte position bitmap covered 103 missing SQIsign keys in {bitmap:,} bytes. Both boundaries were attained with the remaining OV keys cached. In each format the cheapest allocation with one additional missing key occupied 50,020 bytes. Z3 checked every funding count and both kinds of cache miss.', '',
        'Funding fixes the signature scheme before the receiver reports its cache state. A single missing OV key exhausts the budget for every allocation containing OV. Peers using the bitmap must already share the ordered funding commitments and associate the ordered reply with its request. The totals cover the signature frame, request payload and returned keys. Transport framing, manifest acquisition, timing and consensus admission are outside this measurement.', END])
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in source else '\n'
    section = section.replace('\n', newline)
    if BEGIN in source or END in source:
        check(source.count(BEGIN) == source.count(END) == 1, 'ambiguous archive markers')
        start = source.index(BEGIN)
        stop = source.index(END, start) + len(END)
        revised = source[:start] + section + source[stop:]
    else:
        revised = source + newline * 2 + section + newline
    if revised == source:
        return 'already current'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(revised.encode('utf-8'))
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(scratch) / 'draft.pdf')], cwd=ROOT, check=True)
        check(DRAFT.read_bytes() == original, 'draft changed during verification')
        shutil.copymode(DRAFT, candidate)
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    check(digest(PUBLIC.read_bytes()).hex() == PUBLIC_SHA, 'public v1.3 digest mismatch')
    q2 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_q2_paired_falcon_density_sqisign.py'
    replay = subprocess.run([sys.executable, str(q2)], cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True)
    receipts = [line for line in replay.stdout.splitlines() if line.startswith('PASS: SIT-BIP-0002 R6.5-Q2')]
    check(len(receipts) == 1 and 'SIT0002_Q2_SQISIGN_EXCLUDED_DENSITY_PRICED' in receipts[0], 'missing Q2 replay receipt')
    records, order, sizes = native_material()
    proofs = {mode: prove(sizes, mode) for mode in ('individual', 'bitmap')}
    panels = {'all_ov_warm': wire_panel(records, order, 0, [], 'individual'),
              'one_ov_missing': wire_panel(records, order, 0, order[:1], 'individual')}
    for mode, result in proofs.items():
        for label, count in (('at', result['maximum_missing']), ('next', result['maximum_missing'] + 1)):
            panels[mode + '_' + label] = wire_panel(records, order, count, order[:count], mode)
    expected = {'all_ov_warm': 34564, 'one_ov_missing': 81191, 'individual_at': 49836,
                'individual_next': 50020, 'bitmap_at': 49872, 'bitmap_next': 50020}
    check({name: panel['total_B'] for name, panel in panels.items()} == expected, 'serialized endpoint mismatch')
    status = archive(panels) if args.archive else 'read-only replay'
    print(json.dumps({'status': 'PASS', 'draft': status, 'z3': z3.get_version_string(), 'proofs': proofs,
                      'native_panels': panels, 'Q2_replay': receipts[0], 'v1.3_sha256': PUBLIC_SHA}, sort_keys=True))


if __name__ == '__main__':
    main()
