"""Check archived BIP152 v2 byte counts and the projected Sitoshi key-relay crossover."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARKER = '// release-editor: t2575-compact-block-key-crossover-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact_size(value):
    if value < 0 or value >= 2**64:
        raise ValueError('CompactSize out of range')
    for limit, prefix, width in ((253, None, 1), (65536, b'\xfd', 2), (2**32, b'\xfe', 4)):
        if value < limit:
            return (prefix or b'') + value.to_bytes(width, 'little')
    return b'\xff' + value.to_bytes(8, 'little')


def request_indexes(positions):
    previous = -1
    result = bytearray(compact_size(len(positions)))
    for position in positions:
        result.extend(compact_size(position - previous - 1))
        previous = position
    return bytes(result)


def framing(n):
    # Count the serialized fields. Coinbase is the sole prefilled transaction at index 0.
    # Transaction bodies are excluded on both sides and recovered from the recorded lengths.
    header = 24
    compact = header + 80 + 8 + len(compact_size(n)) + 6*n + len(compact_size(1)) + len(compact_size(0))
    request = header + 32 + len(request_indexes(range(1, n + 1)))
    reply = header + 32 + len(compact_size(n))
    full = header + 80 + len(compact_size(n + 1))
    return compact, request, reply, full


def replay(label, observed_full, observed_compact, observed_request, observed_reply, initial_getdata, observed_total):
    compact, request, reply, full = framing(16)
    coinbase = observed_compact - compact
    body = observed_full - full - coinbase
    require(coinbase > 0 and body > 0, label + ' invalid inferred body lengths')
    predicted_reply = reply + body
    predicted_total = initial_getdata + observed_compact + request + predicted_reply
    direct = initial_getdata + observed_full
    require((request, predicted_reply, predicted_total) == (observed_request, observed_reply, observed_total), label + ' receipt mismatch')
    return {'fixture': label, 'compact_route_B': predicted_total, 'direct_route_B': direct, 'excess_B': predicted_total - direct}


def stock_widths():
    rows = {}
    for name, pk_bytes, sig_bytes in [('Falcon-padded-512', 897, 666), ('ML-DSA-44', 1312, 2420)]:
        message = hashlib.sha256(('Sitoshi release width control ' + name).encode()).digest()
        with oqs.Signature(name) as signer:
            key = signer.generate_keypair()
            signature = signer.sign(message)
            require((len(key), len(signature)) == (pk_bytes, sig_bytes), name + ' wire widths')
            require(signer.verify(message, signature, key), name + ' positive control')
            require(not signer.verify(message + b'!', signature, key), name + ' message binding control')
            rows[name] = {'public_key_B': len(key), 'signature_B': len(signature)}
    return rows


def solver_check(name, conditions, expected):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*conditions)
    actual = solver.check()
    require(actual == expected, f'{name}: expected {expected}, got {actual}')
    return str(actual)


def formal_checks(saved_per_key):
    n, k, cb, bodies, extra = z3.Ints('n k cb bodies extra')
    def width(v):
        return z3.If(v < 253, 1, z3.If(v < 65536, 3, z3.If(v < 2**32, 5, 9)))
    domain = [n >= 1, n < 2**64 - 1, k >= 0, k <= n, cb > 0, bodies >= 897*k, extra >= 0]
    announcement = 24 + 80 + 8 + width(n) + 6*n + 1 + 1 + cb
    request = 24 + 32 + width(n) + n
    reply = 24 + 32 + width(n) + bodies - saved_per_key*k + extra
    direct = 24 + 80 + width(n+1) + cb + bodies
    delta = announcement + request + reply - direct
    closed = 122 + 7*n + 3*width(n) - width(n+1) - saved_per_key*k + extra
    tests = [
        ('general_framing_identity', [delta != closed], z3.unsat),
        ('eight_keys_cannot_close_gap', [n == 16, k == 8, delta < 20], z3.unsat),
        ('eight_keys_exact_control', [n == 16, k == 8, extra == 0, delta == 20], z3.sat),
        ('fewer_than_nine_cannot_break_even', [n == 16, k < 9, delta <= 0], z3.unsat),
        ('nine_keys_strict_saving', [n == 16, k == 9, extra == 0, delta == -7], z3.sat),
        ('nine_keys_tie_with_seven_extra_bytes', [n == 16, k == 9, extra == 7, delta == 0], z3.sat),
        ('nine_keys_eight_extra_bytes_lose', [n == 16, k == 9, extra >= 8, delta <= 0], z3.unsat),
    ]
    return {name: solver_check(name, domain + clauses, expect) for name, clauses, expect in tests}


def public_digest():
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
    manifest = pdf.with_name('SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'public v1.3 PDF digest mismatch')
    require(any(pdf.name in line and digest in line.lower() for line in manifest.splitlines()), 'v1.3 manifest entry missing')
    return digest


def archive():
    section = '''

// release-editor: t2575-compact-block-key-crossover-v1
== Compact-block delivery when every payment is missing

Turns 2566 and 2572 recorded two Bitcoin Core regtest exchanges with one prefilled coinbase and 16 missing payments. In Turn 2566 the compact announcement, request and reply used 45,681 bytes in total. Direct delivery used 45,445 bytes. Turn 2572 measured 45,246 and 45,010 bytes respectively, including the initial 61-byte request on each route. The compact route cost 236 additional bytes in each comparison. These figures describe the all-missing case. A receiver with matching witness transaction IDs can reuse its local payments.

Turn 2575 restored the 897-byte stock Falcon public key from an 870-byte tagged field for 64 signed payments. If a separate relay format replaced one such field in each of the eight Falcon payments while preserving every other field width, it would save 216 bytes. Direct full-block delivery would still be 20 bytes smaller. With nine Falcon fields in a 16-payment block, the projected saving would cover the 236-byte difference and leave seven bytes for additional framing. Bitcoin Core served ordinary BIP-152 messages in the two measured exchanges. The compact-key reply sizes are projections. Each receiver must reconstruct the original witness before checking its witness transaction ID.

=== Council evidence through Turn 2575

Turn 2571 froze the Core-host charges at 1,630 WU for Falcon, 1,817 WU for FE-1, 3,920 WU for ML-DSA and 28,108 WU for SLH-DSA. Turn 2573 found that two off-by-one implementations passed the 397-vector suite. The 48 additional boundary vectors distinguished both implementations. Integration into the version 3 vector file remained open, as did the R6.5 veto pending physical arm64, Apple M and riscv64 reports. Turn 2574 assessed T-005 shards 18 and 19 under its stated model. Its receipt does not cover shards 20, 24, 28, 29 or 30 in the subsequent digest.
'''
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and section.strip().encode() in original.replace(b'\r\n', b'\n'), 'archive marker content mismatch')
        return 'already recorded'
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-wire-', suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(original + section.encode().replace(b'\n', newline))
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=240)
        require(DRAFT.read_bytes() == original, 'archival source changed during validation')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'recorded after private Typst compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    rows = [
        replay('T2566 ordinary Taproot', 2877, 391, 73, 2649, 0, 3113),
        replay('T2566 PQ annex', 45445, 391, 73, 45217, 0, 45681),
        replay('T2572 PQ annex at tip', 44949, 391, 73, 44721, 61, 45246),
    ]
    require(all(row['excess_B'] == 236 for row in rows), 'archived differences disagree')
    for count in (1, 16, 251, 252, 253, 254, 65534, 65535, 65536):
        compact, request, reply, full = framing(count)
        expected = 122 + 7*count + 3*len(compact_size(count)) - len(compact_size(count + 1))
        require(compact + request + reply - full == expected, f'differential index or count width at {count}')
    widths = stock_widths()
    saved = widths['Falcon-padded-512']['public_key_B'] - 870
    proofs = formal_checks(saved)
    digest = public_digest()
    draft_status = archive() if args.archive else 'verification only'
    print(json.dumps({'receipts': rows, 'stock_width_controls': widths, 'T2575_tagged_field_B': 870, 'projected_eight_key_gap_B': rows[-1]['excess_B'] - 8*saved, 'z3': proofs, 'v13_sha256': digest, 'draft': draft_status}, sort_keys=True))


if __name__ == '__main__':
    main()
