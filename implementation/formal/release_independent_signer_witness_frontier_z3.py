"""Verify grouped authorization witness sizes. Run with --archive to update the private draft."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from contextlib import ExitStack

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
ADOPTION = ROOT / 'specs/drafts/sit_bip_0413_r8_12_3_confirmed_dust_use_adoption.py'
FALCON = 'Falcon-padded-512'
ML = 'ML-DSA-44'
WIDTHS = {FALCON: (666, 897), ML: (2420, 1312)}
OWNERS = 64
PAYMENTS = 16
MARKER = '// release-editor: independent-signer-witness-frontier-v1'
END = '// end independent-signer-witness-frontier-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('fixture item exceeds supported range')


def stack_bytes(sig, key=None):
    items = [sig] if key is None else [sig, key]
    return compact(len(items)) + b''.join(compact(len(item)) + item for item in items)


def unpack(wire):
    # Independent reader for the one- and two-item witness profiles used here.
    if not wire or wire[0] not in (1, 2):
        raise ValueError('invalid stack count')
    pos = 1
    items = []
    for _ in range(wire[0]):
        if pos >= len(wire):
            raise ValueError('missing length')
        size = wire[pos]
        pos += 1
        if size == 253:
            if pos + 2 > len(wire):
                raise ValueError('short CompactSize')
            size = int.from_bytes(wire[pos:pos + 2], 'little')
            pos += 2
            if size < 253:
                raise ValueError('noncanonical CompactSize')
        elif size > 253:
            raise ValueError('oversize fixture item')
        if pos + size > len(wire):
            raise ValueError('short item')
        items.append(wire[pos:pos + size])
        pos += size
    if pos != len(wire):
        raise ValueError('trailing witness bytes')
    return items


def manifest(owner, change_last=False):
    # Fixed-width public records: payment index, amount in satoshis, destination digest.
    body = bytearray(b'Sitoshi/group-payment-fixture/v1\x00')
    body.extend(owner.to_bytes(2, 'little') + bytes([PAYMENTS]))
    for slot in range(PAYMENTS):
        index = (owner * PAYMENTS + slot).to_bytes(4, 'little')
        amount = 1000 + slot + int(change_last and slot == PAYMENTS - 1)
        body.extend(index + amount.to_bytes(8, 'little') + hashlib.sha256(b'dest' + index).digest())
    return hashlib.sha256(body).digest()


def sign_fixtures():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    missing = set(WIDTHS) - enabled
    require(not missing, 'required liboqs mechanisms unavailable: ' + repr(sorted(missing)))
    fixtures = {}
    for name, (sig_len, key_len) in WIDTHS.items():
        keys = set()
        for owner in range(OWNERS):
            with oqs.Signature(name) as signer:
                key = signer.generate_keypair()
                sig = signer.sign(manifest(owner))
            require((len(sig), len(key)) == (sig_len, key_len), 'unexpected widths: ' + name)
            require(key not in keys, 'duplicate generated key')
            keys.add(key)
            fixtures[name, owner] = (key, sig)
    return fixtures


def live_panels(fixtures):
    # Tuple order: ML signers, disclosed Falcon keys, disclosed ML keys.
    cases = [(0, 0, 0), (4, 0, 0), (5, 0, 0), (0, 7, 0), (0, 8, 0),
             (0, 9, 0), (0, 10, 0), (4, 1, 0), (4, 0, 1), (64, 0, 0)]
    rows = []
    with ExitStack() as context:
        verifiers = {n: context.enter_context(oqs.Signature(n)) for n in WIDTHS}
        for ml_count, disclose_f, disclose_m in cases:
            size = 0
            for owner in range(OWNERS):
                name = ML if owner < ml_count else FALCON
                disclose = owner < disclose_m if name == ML else owner - ml_count < disclose_f
                known_key, signature = fixtures[name, owner]
                wire = stack_bytes(signature, known_key if disclose else None)
                items = unpack(wire)
                require(len(items) == 1 + int(disclose), 'incorrect item count')
                key = items[1] if disclose else known_key
                require(key == known_key, 'owner key mismatch')
                verifier = verifiers[name]
                require(verifier.verify(manifest(owner), items[0], key), 'authorization rejected')
                require(not verifier.verify(manifest(owner, True), items[0], key), 'changed payment accepted')
                size += len(wire)
            rows.append({'ml': ml_count, 'falcon_keys': disclose_f, 'ml_keys': disclose_m,
                         'stack_bytes': size, 'verified_groups': OWNERS})
    expected = [42880, 49896, 51650, 49180, 50080, 50980, 51880, 50796, 51211, 155136]
    require([r['stack_bytes'] for r in rows] == expected, 'wire prediction mismatch')
    return rows


def prove(fixtures):
    base, delta = {}, {}
    for name in WIDTHS:
        key, sig = fixtures[name, 0]
        base[name] = len(stack_bytes(sig))
        delta[name] = len(stack_bytes(sig, key)) - base[name]
    m, fkey, mkey = z3.Ints('ml_signers disclosed_falcon disclosed_ml')
    domain = [m >= 0, m <= OWNERS, fkey >= 0, fkey <= OWNERS - m, mkey >= 0, mkey <= m]
    total = (OWNERS - m) * base[FALCON] + m * base[ML] + fkey * delta[FALCON] + mkey * delta[ML]
    findings = {}
    for limit, maximum_fkeys in ((50000, 7), (51200, 9)):
        def check(conditions, expected):
            solver = z3.Solver()
            solver.add(*domain, total < limit, *conditions)
            result = solver.check()
            require(result == expected, str((limit, conditions, result)))
            return str(result)
        findings[limit] = {
            'four_ml_known_keys': check([m == 4, fkey == 0, mkey == 0], z3.sat),
            'five_or_more_ml_any_disclosure': check([m >= 5], z3.unsat),
            'all_falcon_max_disclosed': maximum_fkeys,
            'max_attainable': check([m == 0, fkey == maximum_fkeys], z3.sat),
            'above_max': check([m == 0, fkey > maximum_fkeys], z3.unsat),
            'four_ml_one_falcon_key': check([m == 4, fkey == 1, mkey == 0],
                                            z3.sat if limit == 51200 else z3.unsat),
            'four_ml_one_ml_key': check([m == 4, mkey >= 1], z3.unsat)}
    return findings


def check_releases():
    directory = ROOT / 'specs/releases'
    expected = {f'Sitoshi-PQ-BTC-v0.{i}.pdf' for i in range(1, 8)}
    sums = {}
    for line in (directory / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, path = line.split(maxsplit=1)
        name = Path(path.strip().lstrip('*')).name
        if name in expected:
            require(name not in sums, 'duplicate checksum ' + name)
            actual = hashlib.sha256((directory / name).read_bytes()).hexdigest()
            require(actual == digest.lower(), 'checksum mismatch ' + name)
            sums[name] = actual
    require(set(sums) == expected, 'incomplete release manifest')
    require(sums['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'v0.7 digest mismatch')
    return sums


def archive(rows):
    sizes = {(r['ml'], r['falcon_keys'], r['ml_keys']): r['stack_bytes'] for r in rows}
    section = f'''{MARKER}
#pagebreak(weak: true)
= Independent signers and the recovery review

A fixture assigns 1,024 distinct payments to 64 signers. Each signer authorizes one fixed manifest of 16 payments. Each witness stack contains a signature and, when disclosed, the public key. The byte count includes the stack count and CompactSize item lengths. The verifier checks each signature against its owner's manifest and rejects a one-satoshi change to its final payment. These measurements cover authorization stacks. Transaction bodies, script paths and the mechanism for making keys available to the verifier require separate accounting. This fixture implements a research payment manifest and establishes no Bitcoin sighash or aggregate-proof rule.

With keys available, 60 padded Falcon-512 and four ML-DSA-44 signers use {sizes[4,0,0]:,} bytes. Replacing one more Falcon signer with ML-DSA raises the total to {sizes[5,0,0]:,} bytes. With 64 Falcon signers, seven disclosed keys use {sizes[0,7,0]:,} bytes and eight use {sizes[0,8,0]:,}. Under a strict 50 KiB budget, nine Falcon keys fit. For the four-ML-DSA mix, disclosing one Falcon key costs {sizes[4,1,0]:,} bytes in total. Disclosing one ML-DSA key costs {sizes[4,0,1]:,} bytes, 11 bytes over 50 KiB. Z3 checks attainability and excludes larger signer or disclosure counts under the stated profiles.

SIT-BIP-0413 R8.12.3 counts a receiving epoch as used after a confirmed output funds it with at least 330 satoshis. This wallet rule adds zero consensus bytes. Turn 1497 tested the rule against an independently implemented receiving policy and replayed all 20 simulation cells. Red-Team withdrew the 0413 veto at Turn 1491.

SIT-BIP-0501 remains under review. The Turn 1493 recovery model assigns the 30,720-byte per-recovery class to one holder batching at least 12 of their own seeds. Its single-seed figure is 268,282 bytes. Turn 1501 measured median Merkle openings of 443,429 bytes with independent queries and single-wallet groups, and 169,573 bytes with all 81 queries shared and all 12 wallets grouped. Both figures cover public fixture openings. Turn 1500 leaves a privacy veto open for cross-owner recovery following a snapshot restore. The measurements do not establish a complete private cross-owner proof.

Padded Falcon remains under review. In Turn 1499 the x86-64 wallet wrapper reproduced 256 signatures across four caller rounding modes. The result covers the tested liboqs build. Physical-signer leakage and the ARM64 disclosure-plus-insertion gate remain open.
{END}
'''
    original = DRAFT.read_bytes()
    encoded = section.encode('utf-8')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and encoded in original, 'existing archive section differs')
        return 'already recorded'
    # Compile a sibling source to preserve relative includes. Publish only the checked source.
    with tempfile.TemporaryDirectory() as temp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(original + b'\n\n' + encoded)
            shutil.copymode(DRAFT, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(temp) / 'private.pdf')], check=True, cwd=ROOT)
            require(DRAFT.read_bytes() == original, 'draft changed during compilation')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'private draft compiled and updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    fixtures = sign_fixtures()
    rows = live_panels(fixtures)
    bounds = prove(fixtures)
    sums = check_releases()
    # The adoption script reruns its Z3 lemmas, differential check and Monte Carlo gate.
    subprocess.run([sys.executable, '-B', str(ADOPTION)], check=True, cwd=ROOT)
    result = archive(rows) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'liboqs': oqs.oqs_version(), 'z3': z3.get_version_string(),
                      'panels': rows, 'strict_budgets': bounds, 'r8123_replay': 'passed',
                      'verified_release_sha256': sums, 'archive': result}, sort_keys=True))


if __name__ == '__main__':
    main()
