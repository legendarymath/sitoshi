"""Check post-restore issuance and independently replay the R8.9 fee accounting."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARKER = '// release-check: 0413-first-fresh-epoch-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def scan(history, gap=6):
    epoch = misses = 0
    while misses < gap:
        misses = 0 if epoch in history else misses + 1
        epoch += 1
    return epoch - 1


def opening_gate(epoch, recent, finalized):
    return z3.And(epoch - recent <= 3, epoch - finalized <= 6)


def check_issuance():
    last, recent, finalized, epoch = z3.Ints('last recent finalized epoch')
    horizon = last + 6
    first = horizon + 1
    domain = [last >= 0, finalized >= 0, recent >= finalized]
    results = {}

    def check(name, expected, *constraints):
        solver = z3.Solver()
        solver.add(*domain, *constraints)
        result = solver.check()
        require(result == expected, f'{name}: expected {expected}, got {result}')
        results[name] = str(result)

    check('settled_snapshot_exists', z3.sat, recent == last, finalized == last)
    check('any_fresh_epoch_with_only_snapshot_funding', z3.unsat,
          recent <= last, epoch > horizon, opening_gate(epoch, recent, finalized))
    check('all_snapshot_receipts_matured', z3.unsat, recent == last,
          finalized == last, opening_gate(first, recent, finalized))
    threshold = z3.And(recent >= last + 4, finalized >= last + 1)
    check('first_epoch_gate_differs_from_threshold', z3.unsat,
          z3.Xor(opening_gate(first, recent, finalized), threshold))
    check('both_thresholds_attained', z3.sat, recent == last + 4,
          finalized == last + 1, opening_gate(first, recent, finalized))
    check('one_epoch_short_on_recent', z3.unsat, recent == last + 3,
          finalized == last + 1, opening_gate(first, recent, finalized))
    check('one_epoch_short_on_finalized', z3.unsat, recent == last + 4,
          finalized == last, opening_gate(first, recent, finalized))

    # Exercise a sequential scanner separately from the symbolic horizon expression.
    fixtures = [([0], 6), ([0, 3, 6, 9], 15), ([0, 6, 12], 18)]
    observed = []
    for history, expected_horizon in fixtures:
        end = scan(set(history))
        require(end == expected_horizon, f'scan endpoint for {history}')
        observed.append({'historical_epochs': history, 'last_examined': end,
                         'first_fresh': end + 1})
    return {'z3': results, 'scan_fixtures': observed}


def native_signature(names, message):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    mechanism = next((name for name in names if name in enabled), None)
    require(mechanism is not None, f'no enabled mechanism among {names}')
    with oqs.Signature(mechanism) as signer, oqs.Signature(mechanism) as verifier:
        public = signer.generate_keypair()
        signature = signer.sign(message)
        require(verifier.verify(message, signature, public), f'{mechanism} verify')
    return mechanism, public, signature


def frame(data):
    length = len(data)
    require(length <= 65535, 'fixture exceeds two-byte CompactSize payload')
    prefix = bytes([length]) if length < 253 else b'\xfd' + length.to_bytes(2, 'little')
    return prefix + data


def fee_replay():
    # Synthetic one-input, one-output envelope. Native signatures authenticate
    # fixture messages. This is a serialization test, independent of script policy.
    version = (2).to_bytes(4, 'little')
    locktime = bytes(4)
    txin = hashlib.sha256(b'0413 fixture prevout').digest() + bytes(4) + b'\x00' + bytes.fromhex('fdffffff')
    program = b'\x51\x20' + hashlib.sha256(b'0413 fixture output').digest()
    txout = (10000).to_bytes(8, 'little') + frame(program)
    body = b'\x01' + txin + b'\x01' + txout
    stripped = version + body + locktime
    message = hashlib.sha256(b'0413 fee replay\x00' + stripped).digest()
    ml, public, signature = native_signature(['ML-DSA-44'], message)
    require((len(public), len(signature)) == (1312, 2420), 'ML-DSA framing')
    items = [signature, public, b'\x51', b'\xc0' + bytes(32)]
    witness = bytes([len(items)]) + b''.join(frame(item) for item in items)
    wire = version + b'\x00\x01' + body + witness + locktime
    weight = 3 * len(stripped) + len(wire)
    vsize = (weight + 3) // 4
    require((len(stripped), len(wire), weight, vsize) == (94, 3871, 4153, 1039), 'Turn 1442 child')

    # The benchmark gives the parent and replacement equal weight. Package
    # fees use each transaction's separately rounded virtual size.
    rows = []
    for inputs, replacement, reported_package, reported_fee in [
        (1, 8511, 12664, 25336), (4, 32886, 37039, 74088), (8, 65386, 69539, 139088)
    ]:
        package = replacement + weight
        fee = 8 * ((replacement + 3) // 4 + vsize)
        require((package, fee) == (reported_package, reported_fee), f'fee row {inputs}')
        rows.append({'escape_inputs': inputs, 'package_WU': package, 'package_fee_sat': fee})

    slh, slh_public, slh_sig = native_signature(
        ['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'], message)
    require((len(slh_public), len(slh_sig)) == (32, 7856), 'SLH-DSA framing')
    signature_delta = len(frame(slh_sig)) - len(frame(bytes(660)))
    require(signature_delta == 7929 - 733, 'Turn 1441 witness difference')
    return {'native_algorithms': [ml, slh], 'child_stripped_B': len(stripped),
            'child_wire_B': len(wire), 'child_WU': weight, 'child_vB': vsize,
            'equal_other_fields_escape_delta_WU': signature_delta, 'rows': rows}


def release_hashes():
    directory = ROOT / 'specs/releases'
    manifest = {}
    for line in (directory / 'SHA256SUMS.txt').read_text().splitlines():
        if line.strip():
            digest, label = line.split(None, 1)
            name = Path(label.strip().lstrip('*')).name
            require(name not in manifest, f'duplicate digest entry {name}')
            manifest[name] = digest.lower()
    result = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        actual = hashlib.sha256((directory / name).read_bytes()).hexdigest()
        require(manifest.get(name) == actual, f'manifest mismatch for {name}')
        result[name] = actual
    require(actual == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'public v0.7 identity')
    return result


def archive(fees, install):
    section = f'''{MARKER}
== When a restored wallet can use a fresh one-time key

SIT-BIP-0413 R8.10 quarantines every epoch through the last one examined during restore. Suppose the scan finds a last funded epoch L and then examines six consecutive unfunded epochs. The quarantine ends at L+6. The first fresh epoch is L+7.

For that epoch to pass both opening checks, the recent funding counter must reach at least L+4 and the finalized counter must reach at least L+1. Z3 checked this equivalence for arbitrary nonnegative epoch indices with the finalized counter at or below the recent counter. If both counters are reconstructed solely from funding visible at restore, even finalizing every such receipt leaves the first fresh epoch outside the opening gate. The calculation holds the restore horizon fixed. Whether a wallet can subsequently obtain qualifying receipts within the quarantine depends on its invoice and funding rules. The stateless spending path remains available for funded outputs with an escape leaf.

A fresh liboqs signature reproduced the 7,856-byte SLH-DSA field. Replacing the 660-byte one-time field adds {fees['equal_other_fields_escape_delta_WU']:,} WU when the remaining witness fields have equal lengths. An independent ML-DSA child serialization measured {fees['child_wire_B']:,} bytes, {fees['child_WU']:,} WU and {fees['child_vB']:,} vB. At 8 sat/vB the child adds 8,312 sat to the target fee when parent and replacement have equal weight. The calculation reproduced the one-, four- and eight-input package totals from Turn 1442. Relay acceptance and the time until a new qualifying receipt arrives remain unmeasured. The Turn 1443 Red-Team veto remains open in the Turn 1444 council record.
'''
    previous = DRAFT.read_bytes()
    encoded = section.encode('utf-8')
    if MARKER.encode() in previous:
        require(previous.count(MARKER.encode()) == 1 and encoded in previous, 'archive section differs')
        candidate = previous
    else:
        candidate = previous.rstrip(b'\r\n') + b'\n\n' + encoded
    with tempfile.TemporaryDirectory() as build:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            source = Path(handle.name)
        try:
            source.write_bytes(candidate)
            pdf = Path(build) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True)
            with pdf.open('rb') as handle:
                require(handle.read(5) == b'%PDF-', 'private build missing PDF header')
            if install and previous != candidate:
                os.chmod(source, stat.S_IMODE(DRAFT.stat().st_mode))
                require(DRAFT.read_bytes() == previous, 'archival source changed during build')
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return {'private_build': True, 'section_installed': install or encoded in previous}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    issuance = check_issuance()
    fees = fee_replay()
    hashes = release_hashes()
    archival = archive(fees, args.update_archive)
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'issuance': issuance,
                      'fee_replay': fees, 'release_sha256': hashes, 'archive': archival}, sort_keys=True))


if __name__ == '__main__':
    main()
