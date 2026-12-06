"""Check the v1.2 release evidence and install the verified archival section."""
import argparse
import hashlib
import json
import os
from math import comb
from pathlib import Path
import shutil
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
MARKER = '// release-v12-key-order-census'
EVIDENCE = {
    'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf': '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234',
    'benchmarks/mldsa44_transaction_prepared_keys.json': '9b7e27b07fb99a14cb7f20757aedb1c3c898068850c24f07c3d13ae4a3f7ac88',
    'benchmarks/w5_payment_batch_block_capacity.json': 'af8f8530c51e5277ab7a177a5748bdae8a9a59d7542e6b3be8f4b92d1314d9ce',
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def orders(n):
    # Label each distinct key by its first appearance. Each partition has one encoding.
    def extend(prefix, largest):
        if len(prefix) == n:
            yield prefix
            return
        for key in range(largest + 2):
            yield from extend(prefix + (key,), max(key, largest))

    yield from extend((0,), 0)


def peak(order):
    # Keep a record from its first use through verification of its last input.
    last = {key: i for i, key in enumerate(order)}
    live = set()
    high = 0
    for i, key in enumerate(order):
        live.add(key)
        high = max(high, len(live))
        if last[key] == i:
            live.remove(key)
    require(not live, 'record still live after final input')
    return high


def census():
    # Independent cardinality oracle. Choose the other members of the block
    # containing the first input, then partition the remaining inputs.
    bell = [1]
    rows = []
    for n in range(1, 10):
        bell.append(sum(comb(n - 1, k) * bell[n - 1 - k] for k in range(n)))
        count = 0
        high = 0
        for order in orders(n):
            count += 1
            high = max(high, peak(order))
        require(count == bell[n], f'length {n}: generated {count}, expected {bell[n]}')
        require(high == (n + 1) // 2, f'wrong maximum at length {n}')
        rows.append({'inputs': n, 'orders': count, 'peak': high})
    return rows


def check_bound():
    # At the current input each other live key has a distinct earlier use and
    # a distinct later use. The current key occupies one slot even if used once.
    n, earlier, later, other = z3.Ints('n earlier later other')
    s = z3.Solver()
    s.add(earlier >= 0, later >= 0, other >= 0, n == earlier + 1 + later)
    s.add(other <= earlier, other <= later)
    s.add(other + 1 > (n + 1) / 2)
    result = s.check()
    require(result == z3.unsat, f'live-key interval bound: {result}')
    for length in (12, 13, 32):
        half = length // 2
        first = tuple(range(half))
        middle = (half,) if length % 2 else ()
        require(peak(first + middle + first) == (length + 1) // 2, 'tightness witness failed')
    return str(result)


def release_section(rows):
    total = sum(row['orders'] for row in rows)
    return f'''{MARKER}
= v1.2 release record

== Verification charges and scope

The council adopted the SIT-BIP-0002 table at 1,471 WU per padded Falcon check, 1,641 WU per SIT-BIP-0304 FE-1 check, 3,907 WU per ML-DSA-44 check and 28,105 WU per SLH-DSA-SHA2-128s check. Turn 2147 recorded a maximum of 1.179099 times honest work in the tested integer block model. Cross-CPU replication remains open. Turn 2142 evaluated all six T-005 reports against the frozen table. Their reported ratios did not establish a breach under that model. Independent confirmation of the community submissions remains open.

== Payments per block

Turn 2154 included the block header, transaction count and coinbase when counting individual W5 payments. Turn 2160 mined six size-fixture blocks on Bitcoin Core 28.0 regtest. At one payment per transaction, the measured counts were 1,951 Falcon, 911 ML-DSA and 139 SLH-DSA payments. At up to 16 payments per transaction, they rose to 1,990, 919 and 140. Core checked the serialized blocks. The benchmark applied the proposed verification charges separately. W5 spend validation was tested in Turn 2150.

== ML-DSA key preparation and backup

Turn 2153 measured a prepared record of 20,548 bytes. Across 12 paired measurements per panel, median prepared-to-baseline CPU ratios were 0.498702, 0.547163 and 1.008127 for 1, 4 and 32 distinct keys in a 32-input sweep. Turn 2158 proved a separate storage bound. A verifier that knows each key's final input can prepare it once and release it immediately after that check. Each other live key needs one earlier and one later input. The worst order reaches 16 records or 328,768 bytes of prepared payload. Allocator overhead, the last-use index and concurrent transactions require separate accounting.

Turn 2162 reproduced the 16-record witness but failed its enumeration checks. The release census generated every key order up to renaming through nine inputs. Each length matched an independent Bell-number recurrence, giving {total:,} orders in total and {rows[-1]['orders']:,} at length nine. Z3 checked the interval bound for arbitrary positive input count. Concrete orders reached six records at 12 inputs and seven at 13.

Turn 2152 restored all four seed-backed ML-DSA fixtures from 32-byte seeds. Turn 2156 restored four expanded-only keys from a 662-byte payload and a separately authenticated 32-byte digest. Each restored key produced a fresh signature verified against the original public key. The 694-byte figure excludes encryption and storage framing.

== Fee bumps and restored wallets

Turn 2163 supersedes the general fee-input option in W6 for the tested default-pinned Lamport and Winternitz leaves. Those leaves commit to the parent payment with SIGHASH_DEFAULT. Raise its fee through a child spending the parent anchor or spendable change. Persist the outpoint and digest before publishing the signature. After a restore, quarantine the one-time leaf and use the committed stateless fallback. Turn 2157 verified an SLH-DSA fallback spend at 8,340 WU serialized weight and 28,557 WU charged weight. A separately tested leaf that explicitly pins 0x81 permits an exact-value fee input. That option requires selecting the corresponding leaf when constructing the output.

== Shared sweep authorization

Turn 2161 measured a 286-byte shared SQIsign authorization section. Against one Falcon check per input, 256 inputs was the first tested size at which shared SQIsign verified faster in at least seven of eight paired rounds. The measurement covered warm native verification on precomputed digests. Bitcoin transaction framing, Schnorr checks and transcript hashing were outside the timed section.
'''


def update_archive(section):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    if MARKER in text:
        require(text.count(MARKER) == 1 and section in text, 'existing v1.2 section differs')
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(original + b'\n\n' + section.encode('utf-8'))
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'candidate.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'invalid preflight PDF')
        require(DRAFT.read_bytes() == original, 'draft changed during preflight')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def check_public():
    pdf = RELEASES / 'Sitoshi-PQ-BTC-v1.2.pdf'
    recorded = []
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        fields = line.split(maxsplit=1)
        if len(fields) == 2 and Path(fields[1].lstrip('*')).name == pdf.name:
            recorded.append(fields[0].lower())
    digest = sha(pdf)
    require(recorded == [digest], 'v1.2 PDF and SHA256SUMS.txt must match exactly once')
    require(digest != EVIDENCE['specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'], 'v1.2 duplicates v1.1')
    return {'file': pdf.name, 'bytes': pdf.stat().st_size, 'sha256': digest}


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--update-archive', action='store_true')
    mode.add_argument('--check-public', action='store_true')
    args = parser.parse_args()
    if args.check_public:
        print(json.dumps(check_public(), sort_keys=True))
        return
    for name, expected in EVIDENCE.items():
        require(sha(ROOT / name) == expected, f'evidence digest mismatch: {name}')
    bound = check_bound()
    rows = census()
    state = update_archive(release_section(rows)) if args.update_archive else 'check only'
    print(json.dumps({'status': 'PASS', 'archive': state, 'orders_per_length': rows,
                      'total_orders': sum(r['orders'] for r in rows), 'bound_violation': bound,
                      'peak_payload_B': 16 * 20548, 'verified_files': EVIDENCE}, sort_keys=True))


if __name__ == '__main__':
    main()
