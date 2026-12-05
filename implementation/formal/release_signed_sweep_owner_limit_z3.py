"""Find and certify the independent-owner limit for the T1136 transaction shape."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
CAP = 49_999
STORE = 6_629_628
SQ = 'SQIsign-p324-3'
QR = 'QRUOV-1q31L3-aes'
OV = 'OV-Is-pkc'
SIZES = {SQ: (83, 200), QR: (23_641, 157), OV: (66_576, 96),
         'QRUOV-1q31L3-shake': (23_641, 157), 'MAYO-2': (2_928, 239),
         'Falcon-padded-512': (897, 666), 'ML-DSA-44': (1_312, 2_420)}
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
           'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError(n)


def transaction_template(n):
    # One 43-byte P2TR output. Each input has a fixed-width DEFAULT key-path witness.
    # These are serialization fixtures. The funded Core observations come from T1136.
    inputs = b''.join(hashlib.sha256(i.to_bytes(4, 'little')).digest() + bytes(4)
                      + b'\x00' + b'\xff' * 4 for i in range(n))
    output = (1000).to_bytes(8, 'little') + b'\x22\x51\x20' + bytes(32)
    return (b'\x02\x00\x00\x00\x00\x01' + compact(n) + inputs + b'\x01' + output
            + (b'\x01\x40' + bytes(64)) * n + bytes(4))


def header(n):
    return b'RSM01' + compact(n)


def fixed_bytes(n):
    return 107 * n + 54 + 2 * len(compact(n)) + 5


def best_cached(n):
    # SQ, QR and OV span the undominated cached (key size, signature size) pairs.
    # For fixed OV count, replacing SQ with QR saves 43 B at positive storage cost.
    best = None
    for ov in range(n + 1):
        rest = n - ov
        excess = fixed_bytes(n) + 96 * ov + 200 * rest - CAP
        qr = max(0, (excess + 42) // 43)
        if qr > rest:
            continue
        sq = rest - qr
        candidate = (66_576 * ov + 23_641 * qr + 83 * sq, sq, qr, ov)
        if best is None or candidate < best:
            best = candidate
    return best


def certify(n):
    # Enlarge the feasible region: fractional owners, free headers and no output cost.
    # Even the cheapest signed input consumes 41 base bytes plus 66 witness bytes.
    solver = z3.Solver()
    counts, wire, stored = [], [], []
    for i, (pk, sig) in enumerate(SIZES.values()):
        cached, inline = z3.Reals(f'cached_{i} inline_{i}')
        solver.add(cached >= 0, inline >= 0)
        counts.append(cached + inline)
        wire.append((107 + sig) * (cached + inline) + pk * inline)
        stored.append(pk * cached)
    solver.add(z3.Sum(counts) >= n + 1, z3.Sum(wire) <= CAP, z3.Sum(stored) <= STORE)
    result = solver.check()
    if result != z3.unsat:
        raise RuntimeError(f'Upper bound unproved at {n + 1}: {result}')
    return str(result)


def stock_packet(n, allocation):
    tx = transaction_template(n)
    roster, verifiers = [], {}
    material = bytearray(b'Sitoshi/signed-sweep-owner-limit/v1\x00')
    try:
        for suite, quantity in allocation.items():
            if quantity == 0:
                continue
            verifiers[suite] = oqs.Signature(suite)
            for _ in range(quantity):
                signer = oqs.Signature(suite)
                try:
                    pk = signer.generate_keypair()
                    assert len(pk) == SIZES[suite][0]
                    material.extend(suite.encode('ascii') + b'\x00' + hashlib.sha256(pk).digest())
                    roster.append((suite, pk, signer))
                except BaseException:
                    signer.free()
                    raise
        assert len(roster) == n and len({pk for _, pk, _ in roster}) == n
        msg = hashlib.sha256(material + tx).digest()
        frame = bytearray(header(n))
        for suite, _, signer in roster:
            signature = signer.sign(msg)
            assert len(signature) == SIZES[suite][1]
            frame.extend(signature)
        packet = bytes(frame)

        def verify(wire, message):
            prefix = header(n)
            if not wire.startswith(prefix):
                return False
            pos = len(prefix)
            for suite, pk, _ in roster:
                end = pos + SIZES[suite][1]
                if end > len(wire) or not verifiers[suite].verify(message, wire[pos:end], pk):
                    return False
                pos = end
            return pos == len(wire)

        times = []
        for _ in range(5):
            start = time.thread_time_ns()
            assert verify(packet, msg)
            times.append(time.thread_time_ns() - start)
        assert not verify(packet[:-1], msg)
        assert not verify(packet, hashlib.sha256(msg).digest())
        assert len(tx) + len(packet) <= CAP
        return {'owners': n, 'allocation': allocation, 'tx_template_bytes': len(tx),
                'detached_bytes': len(packet), 'combined_bytes': len(tx) + len(packet),
                'prior_key_bytes': sum(len(pk) for _, pk, _ in roster), 'packet_sha256': digest(packet),
                'verify_thread_ns': times, 'median_verify_ms': statistics.median(times) / 1e6}
    finally:
        for _, _, signer in roster:
            signer.free()
        for verifier in verifiers.values():
            verifier.free()


def replay(tmp):
    # Prior release scripts may archive their findings. Give them a private draft.
    copy = tmp / 'replay'
    for dirname in ('implementation', 'specs', 'benchmarks', 'site/data'):
        src = ROOT / dirname
        if src.exists():
            shutil.copytree(src, copy / dirname, ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
    for name, expected in REPLAYS.items():
        src = copy / 'implementation/formal' / name
        assert digest(src.read_bytes()) == expected, name
        result = subprocess.run([sys.executable, str(src)], cwd=copy, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
        if result.returncode or 'PASS' not in result.stdout:
            raise RuntimeError(f'{name} failed: {result.stdout[-1800:]}')


def archive(row, tmp):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// release_signed_sweep_owner_limit_z3'
    counts = ', '.join(f'{v} {k}' for k, v in row['allocation'].items() if v)
    section = f'''{marker}
== Independent owners in a signed sweep

With 6,629,628 bytes available for previously obtained public keys, the seven tested suites fit at most {row['owners']} independent owners below 50,000 delivery bytes in the Turn 1136 Taproot key-path transaction format. Each owner supplies a separate detached approval. The fitting allocation used {counts}, occupying {row['prior_key_bytes']} bytes of raw public keys. Its {row['detached_bytes']}-byte approval packet and {row['tx_template_bytes']}-byte signed-transaction template totaled {row['combined_bytes']} bytes. The receiver already knew the ordered, authenticated roster. Roster authentication and initial key delivery are outside the count.

Stock liboqs verified every approval on fresh keys. The median of five pinned thread-CPU checks was {row['median_verify_ms']:.3f} ms, including packet parsing. The new fixture measured serialization with fixed-width Bitcoin witness placeholders. The funded Bitcoin Core observations are Turn 1136's 49,999 bytes for 246 UOV owners and 50,202 for 247 with all keys available. Z3 excluded {row['owners'] + 1} or more owners even with fractional suite allocations, optional inline keys, and zero bytes charged for headers or outputs. The bound assumes one full public key per cached owner or inline disclosure, fixed signature widths, and one 64-byte Bitcoin key-path signature per input.

For SIT-BIP-0304, the Turn 1137 Red-Team run reported 168,106 native-opening cases and 105,145 opened-evaluation checks with zero divergences. ARM64 pricing or a tested fallback, disclosure-plus-reference relay and block replay, and the council release vote remain separate decisions.
'''
    old = draft.read_bytes()
    if marker.encode() in old:
        return 'already archived'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
        stage = Path(f.name)
    try:
        stage.write_bytes(old.rstrip(b'\r\n') + b'\n\n' + section.encode('utf-8'))
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(tmp / 'draft-check.pdf')],
                       cwd=ROOT, check=True, timeout=180)
        if draft.read_bytes() != old:
            raise RuntimeError('Archival draft changed during compilation; retry against its new contents')
        shutil.copymode(draft, stage)
        os.replace(stage, draft)
        return 'updated'
    finally:
        stage.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    release = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    assert digest(release.read_bytes()) == V07
    for n, receipt in [(246, 49_999), (247, 50_202), (256, 52_033)]:
        assert fixed_bytes(n) == len(transaction_template(n)) + len(header(n))
        assert fixed_bytes(n) + 96 * n == receipt
    for name, sizes in SIZES.items():
        with oqs.Signature(name) as verifier:
            assert (verifier.details['length_public_key'], verifier.details['length_signature']) == sizes
    feasible = []
    for n in range(1, CAP // (107 + 96) + 1):
        best = best_cached(n)
        if best and best[0] <= STORE:
            feasible.append((n, best))
    owners, (storage, sq, qr, ov) = feasible[-1]
    upper = certify(owners)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        replay(tmp)
        row = stock_packet(owners, {SQ: sq, QR: qr, OV: ov})
        assert row['prior_key_bytes'] == storage
        assert row['combined_bytes'] == fixed_bytes(owners) + 200 * sq + 157 * qr + 96 * ov
        report = {'status': 'PASS', 'fitting_packet': row, 'first_excluded_count': owners + 1,
                  'relaxed_upper_query': upper, 'replay_sha256': REPLAYS, 'v07_sha256': V07,
                  'cpu': cpu, 'z3': z3.get_version_string(), 'storage_cap': STORE, 'byte_cap': CAP}
        report['draft'] = archive(row, tmp) if args.archive else 'check only'
        print(json.dumps(report, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
