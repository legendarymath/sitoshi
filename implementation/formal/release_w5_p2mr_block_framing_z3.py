"""Replay W5 and certify homogeneous payment counts including Bitcoin block framing."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
W5 = ROOT / 'specs/drafts/sit_bip_0001_w5_p2mr_pq_destination_execution.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_HASH = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
LIMIT = 4_000_000
# Turn 2150 final receipt: physical WU, charged WU, payment-only quotient.
W5_ROWS = {'FA': [2049, 2049, 1952], 'ML': [4218, 4387, 911], 'SLH': [8372, 28585, 139]}
OPERANDS = {'FA': (897, 666), 'ML': (1312, 2420), 'SLH': (32, 7856)}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def compact_size(n):
    if n < 253:
        return bytes([n])
    for tag, fmt, upper in [(253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)]:
        if n < upper:
            return bytes([tag]) + struct.pack(fmt, n)
    raise ValueError(n)


def framed(payload):
    return compact_size(len(payload)) + payload


def replay_w5():
    run = subprocess.run([sys.executable, str(W5)], cwd=ROOT, text=True, capture_output=True, timeout=120)
    require(run.returncode == 0, (run.stdout + run.stderr)[-3000:])
    prefix = 'PASS: W5 | W5_P2MR_PQ_DESTINATION_EXECUTED | '
    receipts = [line[len(prefix):] for line in run.stdout.splitlines() if line.startswith(prefix)]
    require(len(receipts) == 1, 'Expected one W5 final receipt')
    rows, end = json.JSONDecoder().raw_decode(receipts[0])
    require(receipts[0][end:].strip() == '| negatives 30/30 | failed []', receipts[0])
    require(rows == W5_ROWS, f'W5 receipt changed: {rows}')
    return rows


def payment_weight(scheme):
    # Same-length stand-ins for the W5 witness items. W5 checks the actual signatures.
    pk, sig = OPERANDS[scheme]
    sizes = [sig, pk, 34, 65]
    witness = compact_size(len(sizes)) + b''.join(framed(bytes(size)) for size in sizes)
    return 4 * 94 + 2 + len(witness)


def tx_output(value, script):
    return struct.pack('<Q', value) + framed(script)


def coinbase_weights():
    # Height 1,000,000, a 34-byte payout script and a standard 38-byte witness commitment.
    # Payloads stand in for fixed-width hashes. This function measures serialization only.
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    height_push = b'\x03' + (1_000_000).to_bytes(3, 'little')
    prevout = bytes(32) + b'\xff' * 4
    txin = prevout + framed(height_push) + b'\xff' * 4
    payout = tx_output(312_500_000, bytes.fromhex('5120') + bytes(32))
    commitment = tx_output(0, bytes.fromhex('6a24aa21a9ed') + bytes(32))
    body = compact_size(1) + txin + compact_size(2) + payout + commitment
    stripped = version + body + locktime
    reserved_value = compact_size(1) + framed(bytes(32))
    full = version + b'\x00\x01' + body + reserved_value + locktime
    return len(stripped), len(full), 3 * len(stripped) + len(full)


def check_solver(expected, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'Expected {expected}, got {result}')
    return str(result)


def block_limits(rows, coinbase_wu):
    result = {}
    for scheme, (physical, charge, quotient) in rows.items():
        require(payment_weight(scheme) == physical, f'{scheme} witness serialization changed')
        require(LIMIT // charge == quotient, f'{scheme} payment-only quotient changed')
        count = quotient
        while True:
            overhead = coinbase_wu + 4 * (80 + len(compact_size(count + 1)))
            if count * charge + overhead <= LIMIT:
                break
            count -= 1
        n = z3.Int('payments_' + scheme)
        # At least one charged WU per payment gives n <= LIMIT. This covers all
        # feasible CompactSize widths, including the 252/253 transaction boundary.
        txs = n + 1
        width = z3.If(txs < 253, 1, z3.If(txs <= 65535, 3, 5))
        fits = [n >= 0, n <= LIMIT, n * charge + 4 * (80 + width) + coinbase_wu <= LIMIT]
        result[scheme] = {'payments': count, 'framing_WU': overhead,
                          'spare_WU': LIMIT - count * charge - overhead,
                          'at_limit': check_solver(z3.sat, *fits, n == count),
                          'any_larger': check_solver(z3.unsat, *fits, n > count)}
    require([result[k]['payments'] for k in ('FA', 'ML', 'SLH')] == [1951, 911, 139], str(result))
    return result


def archive(section):
    marker = b'// release-w5-p2mr-block-framing-v1'
    before = DRAFT.read_bytes()
    newline = b'\r\n' if b'\r\n' in before else b'\n'
    addition = marker + newline + section.strip().encode().replace(b'\n', newline) + newline
    if marker in before:
        require(before.count(marker) == 1 and addition in before, 'Existing W5 archive entry differs')
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release_w5_', suffix='.typ', delete=False) as draft:
        candidate = Path(draft.name)
        draft.write(before + newline * 2 + addition)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Missing Typst preview PDF')
        candidate.chmod(DRAFT.stat().st_mode)
        require(DRAFT.read_bytes() == before, 'Archive changed during preview; retry against latest draft')
        os.replace(candidate, DRAFT)
        return 'updated'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_HASH, 'Public v1.1 checksum mismatch')
    rows = replay_w5()
    stripped, total, cb_weight = coinbase_weights()
    limits = block_limits(rows, cb_weight)
    n = z3.Int('falcon_payments')
    charge = rows['FA'][1]
    quoted = rows['FA'][2]
    # Universal upper bound. Every Bitcoin block has an 80-byte header and every
    # coinbase serializes a 36-byte null prevout. Both receive base-byte weight.
    mandatory = 4 * (80 + 36)
    any_coinbase = check_solver(z3.unsat, n >= quoted, n * charge + mandatory <= LIMIT)
    payment_only_control = check_solver(z3.sat, n == quoted, n * charge <= LIMIT)
    slack = LIMIT - quoted * charge
    section = f'''== W5 payment capacity with a witness coinbase

Turn 2150 exercised the proposed P2MR carrier and SIT-BIP-0002 PQ leaves in a fixture verifier. All three signed paths passed and all 30 mutation controls were rejected. The replay reproduced physical weights of 2,049 WU for Falcon, 4,218 WU for ML-DSA and 8,372 WU for SLH-DSA. Their charged weights were 2,049, 4,387 and 28,585 WU respectively.

The payment-only quotient of 1,952 Falcon payments leaves {slack} WU. The block header and the coinbase input's null outpoint alone require {mandatory} WU. Z3 therefore excludes that count for every coinbase layout. An illustrative height-1,000,000 coinbase with a 34-byte payout script, a witness commitment and a 32-byte reserved value occupies {cb_weight} WU ({stripped} stripped bytes and {total} total bytes).

Including the header and the CompactSize count of all transactions gives homogeneous weight limits of {limits['FA']['payments']:,} Falcon, {limits['ML']['payments']:,} ML-DSA or {limits['SLH']['payments']:,} SLH-DSA payments for that coinbase. The remaining capacities are {limits['FA']['spare_WU']:,}, {limits['ML']['spare_WU']:,} and {limits['SLH']['spare_WU']:,} WU respectively. Each limit assumes distinct spendable inputs, one W5 payment shape and the frozen v1.2 charges. Node acceptance of a complete block and throughput on consumer hardware require separate tests.'''
    update = archive(section)
    print(json.dumps({'status': 'PASS', 'W5_replay': '3 accepted, 30 negatives rejected',
                      'coinbase_stripped_B': stripped, 'coinbase_total_B': total,
                      'coinbase_WU': cb_weight, 'limits': limits, 'any_coinbase_at_1952_FA': any_coinbase,
                      'payment_only_control': payment_only_control, 'archive': update,
                      'public_v1_1_sha256': PUBLIC_HASH}, sort_keys=True))


if __name__ == '__main__':
    main()
