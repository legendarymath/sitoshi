"""Falcon backup density and SIT-BIP-0103 accounting. Run from any directory."""
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from fractions import Fraction

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
Q = 12289
KEYS = Q ** 512
PAYLOAD_BITS = 870 * 8 - 4
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MARK = '// release-editor: falcon-backup-density-and-shared-sweeps-v1'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def solve(label, expected, *constraints):
    solver = z3.SolverFor('QF_LIA')
    solver.set(timeout=10000)
    solver.add(*constraints)
    actual = solver.check()
    check(actual == expected, f'{label}: {actual}, expected {expected}; {solver.reason_unknown()}')
    return str(actual)


def backup_certificate():
    # XOR with any fixed nonzero payload mask partitions the space into pairs.
    # For each pair, count whether zero, one or both records are canonical.
    empty, single, double = z3.Ints('empty single double')
    universe = 1 << PAYLOAD_BITS
    counts = [empty >= 0, single >= 0, double >= 0,
              empty + single + double == universe // 2,
              single + 2 * double == KEYS]
    floor = 2 * KEYS - universe
    check(0 < floor < KEYS, 'codec density outside the modeled regime')
    proofs = {
        'below_overlap_floor': solve('overlap', z3.unsat, *counts, 2 * double < floor),
        'floor_attainable_for_one_mask': solve('tightness', z3.sat, *counts, 2 * double == floor),
    }
    # Independent small-space enumeration uses actual XOR, without the pair model.
    panels = 0
    for size in range(5, 9):
        minima = [8] * 7
        for subset in itertools.combinations(range(8), size):
            valid = set(subset)
            for mask in range(1, 8):
                hits = sum((record ^ mask) in valid for record in valid)
                minima[mask - 1] = min(minima[mask - 1], hits)
                check(hits >= 2 * size - 8, 'small-space overlap')
                panels += 1
        check(minima == [2 * size - 8] * 7, 'small-space sharpness')
    # Condition on an assigned selector. Each key needs at least one valid record.
    # A deterministic four-byte checksum gives exactly one extension per record.
    min_bytes = next(n for n in range(870, 880) if KEYS * (1 << 32) <= 1 << (8 * n - 4))
    check(min_bytes == 874, '32-bit random-record rejection threshold')
    valid_count = z3.Int('valid_count')
    for n, expected in ((873, z3.unsat), (874, z3.sat)):
        proofs[f'{n}B_density_target'] = solve(str(n), expected, valid_count >= KEYS,
            valid_count * (1 << 32) <= 1 << (8 * n - 4))
    return {'z3': proofs, 'small_xor_comparisons': panels,
            'canonical_payload_percent': float(100 * Fraction(KEYS, universe)),
            'wrong_key_floor_percent': float(100 * Fraction(floor, KEYS)),
            'min_record_bytes_for_32_bits': min_bytes}


def compact_size_width(n):
    if n < 253:
        return 1
    if n <= 65535:
        return 3
    if n <= 0xffffffff:
        return 5
    return 9


def framed_lengths(algorithm):
    message = b'Sitoshi release replay / shared sweep / framing only'
    lengths = set()
    for _ in range(3):
        with oqs.Signature(algorithm) as signer, oqs.Signature(algorithm) as verifier:
            key = signer.generate_keypair()
            sig = signer.sign(message)
            check(verifier.verify(message, sig, key), algorithm + ' signature verification')
            lengths.add((len(key) + compact_size_width(len(key)), len(sig) + compact_size_width(len(sig))))
    check(len(lengths) == 1, algorithm + ' variable field lengths')
    return lengths.pop()


def sweep_certificate():
    mayo = framed_lengths('MAYO-2')
    falcon = framed_lengths('Falcon-padded-512')
    key_delta = mayo[0] - falcon[0]
    sig_saving = falcon[1] - mayo[1]
    check((key_delta, sig_saving) == (2031, 429), 'Turn 1421 field widths')
    # Turn 1426 supplies full wire weights for matched transactions. Common bytes
    # cancel. These figures charge each additional witness byte exactly one WU.
    shared = [(5, 4538, 2936), (16, 7068, 5466), (64, 18108, 16506)]
    for inputs, mayo_wu, falcon_wu in shared:
        check(key_delta - sig_saving == mayo_wu - falcon_wu, f'{inputs}-input shared sweep')
    keys, authorizations = z3.Ints('keys authorizations')
    delta = key_delta * keys - sig_saving * authorizations
    proofs = {
        'shared_difference': solve('shared', z3.unsat, keys >= 1, authorizations == keys, delta != 1602 * keys),
        'one_key_early_win': solve('early crossover', z3.unsat, keys == 1, authorizations >= 1, authorizations <= 4, delta <= 0),
        'one_key_late_loss': solve('late crossover', z3.unsat, keys == 1, authorizations >= 5, delta >= 0),
    }
    return {'MAYO-2_framed_B': mayo, 'Falcon-padded-512_framed_B': falcon,
            'shared_delta_WU_per_key': key_delta - sig_saving, 'repository_rows_checked': shared,
            'per_input_delta_at_four_and_five_WU': [key_delta - n * sig_saving for n in (4, 5)], 'z3': proofs}


def release_hash():
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    check(digest == V07, 'published v0.7 digest')
    manifest = (pdf.parent / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    check(any(digest in row and pdf.name in row for row in manifest.splitlines()), 'v0.7 manifest entry')
    return digest


def record(backup, sweep):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    archive = f'''{MARK}
== Falcon wallet backups and shared sweep accounting

Turn 1429 tested the two Falcon wallet selectors, 6 and 13. With an assigned selector and a uniformly random payload, {backup['canonical_payload_percent']:.3f}% of the 6,956-bit payloads are canonical. In the six-key panel, a single-bit flip silently changed the restored key in 100.0% and 76.0% of the sampled cases for the two compact formats, respectively. The independently retained funded-key pin and the proposed four-byte checksum rejected every sampled wrong key.

There is also a bound for a fixed error. Take all syntactically valid coefficient vectors with equal probability and apply the same nonzero XOR mask to the payload of every record, preserving the selector. For *any* one-to-one encoding at this width, at least {backup['wrong_key_floor_percent']:.3f}% of records, rounded to three decimals, then decode to a different syntactically valid key. Pair each payload with its masked partner. If $K = 12289^512$ records occupy a space of $M = 2^6956$, at least $2 K - M$ valid records have a valid partner. The percentage uses the uniform syntactic-key model. The distribution of keys generated by Falcon can give different empirical rates.

At {backup['min_record_bytes_for_32_bits']} bytes, appending FN-2a's four-byte checksum meets a random-record acceptance target of at most one in $2^32$ for a fixed selector. A 873-byte field has too few bits to meet that target while retaining every coefficient vector. This counting result concerns uniformly random complete records. An independent key commitment or trusted derivation establishes which key belongs to the wallet. Turn 1428's table-free decoder remains unverified after Z3 returned unknown on its inverse check.

For the SIT-BIP-0103 sweep fixture, each disclosed MAYO-2 key costs 2,031 witness bytes more than padded Falcon, and each signature saves 429. With one authorization per disclosed key, MAYO-2 costs {sweep['shared_delta_WU_per_key']:,} additional wire WU per key. Turn 1426 measured this same difference at 5, 16 and 64 inputs. With a single disclosed key and separate signatures on each input, MAYO-2 costs 315 WU more at four inputs and saves 114 WU at five. These are serialized witness differences. Consensus work charges require separate evidence.

The SIT-BIP-0413 restore veto remains open. Turn 1420 verified the unopened-epoch and zero-value controls in the R8.7.2 fixture. Turn 1422 failed its mainnet header check. Turn 1425 measured median modeled work of $2^27.2$ and $2^40.0$ hashes after two uses of the fixed-sum research key in the unfiltered and 16-bit-filter panels, respectively. The live demonstration used three signatures from one key. Public v0.7 remains the release of record.
'''
    block = archive.encode('utf-8')
    marker = MARK.encode('ascii')
    if marker in before:
        check(before.count(marker) == 1 and block in before, 'existing archive section differs')
        candidate = before
    else:
        candidate = before.rstrip(b'\r\n') + b'\n\n' + block
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            preview = Path(tmp) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(preview)], cwd=ROOT, check=True, timeout=120)
            with preview.open('rb') as stream:
                check(stream.read(5) == b'%PDF-', 'private Typst output')
        release_hash()
        check(draft.read_bytes() == before, 'archival draft changed during verification')
        if candidate != before:
            shutil.copymode(draft, staged)
            os.replace(staged, draft)
            return 'updated after private compile'
        return 'existing section verified by private compile'
    finally:
        staged.unlink(missing_ok=True)


if __name__ == '__main__':
    digest = release_hash()
    backup = backup_certificate()
    sweep = sweep_certificate()
    archive_status = record(backup, sweep)
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'backup': backup,
                      'sweep': sweep, 'public_v07_sha256': digest, 'archive': archive_status}, sort_keys=True))
