"""Check recovery costs against the signature-field saving in a measured P1 packet."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
P1 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_p1_slh128s_canonical_compact_relay.py'
SIG_BYTES = 7856
RAW = 64 * SIG_BYTES
HISTORICAL_COMPACT = 495691
MARKER = '// release-slh-refetch-break-even-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def getdata(wtxids):
    # BIP339 MSG_WTX and the single-byte CompactSize range used in both panels.
    require(1 <= len(wtxids) <= 64 and all(len(x) == 32 for x in wtxids), 'inventory shape')
    contents = bytes([len(wtxids)]) + b''.join(struct.pack('<I', 5) + x for x in wtxids)
    header = struct.pack('<4s12sI4s', bytes.fromhex('fabfb5da'), b'getdata', len(contents), hash256(contents)[:4])
    return header + contents


def wire_replay():
    # Inventory values are deterministic stand-ins. Only their serialized widths enter the proof.
    ids = [hash256(struct.pack('<I', i)) for i in range(40)]
    batch = len(getdata(ids))
    singles = sum(len(getdata([x])) for x in ids)
    responses = 327960  # T2256 measured 40 complete v1 tx messages in both panels.
    require((batch, singles, singles - batch) == (1465, 2440, 975), 'T2256 request framing')
    require((batch + responses, singles + responses) == (329425, 330400), 'T2256 two-way totals')
    return {'batch_request_B': batch, 'single_requests_B': singles, 'archived_responses_B': responses, 'batch_total_B': batch + responses}


def solver_check(label, constraints, expected):
    solver = z3.Solver()
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, f'{label}: expected {expected}, got {actual}')
    return str(actual)


def accounting(credit, bills):
    require(credit > 0, 'packet credit must be positive')
    n = z3.Int('credited_packets')
    bounds = {}
    for kind, bill in bills.items():
        cutoff = (bill + credit - 1) // credit
        premise = [n >= 0, n * credit >= bill]
        bounds[kind] = {
            'bill_B': bill, 'minimum_equal_packet_credits': cutoff,
            'one_fewer_shortfall_B': bill - (cutoff - 1) * credit,
            'at_cutoff_surplus_B': cutoff * credit - bill,
            'smaller_count_covers_bill': solver_check(kind + ' lower bound', premise + [n < cutoff], z3.unsat),
            'cutoff_covers_bill': solver_check(kind + ' attainment', premise + [n == cutoff], z3.sat),
        }
    return bounds


def fresh_packet():
    run = subprocess.run([sys.executable, str(P1)], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=150)
    if run.returncode:
        raise RuntimeError('P1 native replay failed\n' + run.stdout[-3000:])
    lines = [s for s in run.stdout.splitlines() if s.startswith('PASS: SIT-BIP-0002 R6.5-P1')]
    require(len(lines) == 1 and 'P1 censored 0 in 20 scenarios' in lines[0], 'missing P1 receiver result')
    match = re.search(r'packet\s+(\d+)\s+B\s+vs raw\s+(\d+)\s+B', lines[0])
    require(match is not None, 'missing native P1 byte counts')
    compact, raw = map(int, match.groups())
    require(raw == RAW and 0 < compact < raw, 'P1 packet shape')
    return compact, lines[0]


def update_draft(section):
    before = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in before else '\n'
    addition = section.replace('\n', newline).encode('utf-8')
    if MARKER.encode() in before:
        require(before.count(MARKER.encode()) == 1 and addition in before, 'conflicting archival entry')
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(before + newline.encode() * 2 + addition)
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=150)
        require(DRAFT.read_bytes() == before, 'draft changed during compilation, rerun against current text')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'public v1.3 digest mismatch')
    wire = wire_replay()
    bills = {'known_block_T2252': 97 + 319617, 'mempool_T2256': wire['batch_total_B']}
    historical_credit = RAW - HISTORICAL_COMPACT
    historical = accounting(historical_credit, bills)
    require([historical[k]['minimum_equal_packet_credits'] for k in bills] == [46, 47], 'historical cross-fixture thresholds')
    # A dedicated request is 61 bytes. Its v1 tx response has a 24-byte header
    # and carries at least the signature. All other transaction bytes only add cost.
    request = len(getdata([bytes(32)]))
    tx_body = z3.Int('canonical_transaction_body_bytes')
    single_floor = request + 24 + SIG_BYTES
    require(request == 61 and single_floor - historical_credit == 848, 'single recovery floor')
    one = solver_check('one dedicated refetch consumes the historical credit', [tx_body >= SIG_BYTES, request + 24 + tx_body <= historical_credit], z3.unsat)
    compact, p1_line = fresh_packet()
    fresh = accounting(RAW - compact, bills)
    section = MARKER + '\n== Compact SLH-DSA relay and recovery traffic\n\nTurn 2254 encoded 64 same-key signatures in 495,691 bytes and counted 502,784 raw signature bytes, a saving of 7,093 bytes. A dedicated Bitcoin v1 mempool refetch by wtxid costs at least 7,941 bytes for one such payment. The request occupies 61 bytes, the response header occupies 24 bytes, and the signature alone occupies 7,856 bytes. Other transaction fields increase the bill. Even this lower bound exceeds the measured packet saving by 848 bytes.\n\nTurn 2256 measured 329,425 bytes to refetch 40 unconfirmed payments from a serving regtest peer. One batched request used 1,465 bytes and the responses used 327,960 bytes. Forty pipelined requests used 975 additional bytes. Turn 2252 separately measured 319,714 bytes for 40 confirmed payments in a known block. At 7,093 bytes of credit per packet, covering those two bills takes 47 and 46 packet savings respectively. These comparisons pair the signature-field saving from one fixture with two-way recovery traffic from separate fixtures. Additional negotiation, announcements and routine packet framing are outside the comparison. Recovery frequency and peer availability on the public network remain unmeasured.\n'
    draft = update_draft(section)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'T2256_request_replay': wire, 'historical_credit_B': historical_credit, 'archived_panel_bounds': historical, 'single_refetch_lower_bound_B': single_floor, 'one_refetch_within_historical_credit': one, 'fresh_P1_receipt': p1_line, 'fresh_credit_B': RAW - compact, 'bounds_at_fresh_credit': fresh, 'draft': draft, 'public_v1.3_sha256': digest}, sort_keys=True))


if __name__ == '__main__':
    main()
