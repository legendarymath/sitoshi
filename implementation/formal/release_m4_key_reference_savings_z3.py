"""Reconcile Turn 2100 pricing with the Turn 58 ML-DSA key-reference example."""
import hashlib
import json
import os
from pathlib import Path
import stat
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction

import oqs
from z3 import If, Int, Real, RealVal, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
HANDOFF = ROOT / 'specs/drafts/sit_bip_0304_r6_10_1_fe1_1641_record_handoff.py'
HANDOFF_PASS = 'R6101_FE1_1641_FALCON_1471_RECORD_CLOSED_HANDOFF_LISTED'
MARK = '// release-editor: turn-2100-m4-key-reference'
REF_WEIGHT = 2658  # Turn 58 three-item input, including its stripped input weight.
OLD_FLOOR = 3256
OLD_SAVING = 717  # Turn 58 charged WU saved against disclosure.


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def public_hash():
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_SHA, 'Public v1.1 checksum mismatch')
    return digest


def item_bytes(payload):
    size = len(payload)
    if size < 253:
        return bytes([size]) + payload
    if size <= 65535:
        return b'\xfd' + struct.pack('<H', size) + payload
    raise ValueError('Fixture exceeds supported item length')


def signed_key_size():
    message = hashlib.sha256(b'Sitoshi release / Turn 2100 / key-reference accounting').digest()
    with oqs.Signature('ML-DSA-44') as signer:
        key = signer.generate_keypair()
        signature = signer.sign(message)
    with oqs.Signature('ML-DSA-44') as verifier:
        require(verifier.verify(message, signature, key), 'Stock verification failed')
    key_item = item_bytes(key)
    require(len(key) == 1312 and len(signature) == 2420, 'ML-DSA-44 dimensions differ')
    require(key_item[:3] == b'\xfd\x20\x05' and key_item[3:] == key, 'Key framing differs')
    return len(key_item)


def rational(value):
    return RealVal(f'{value.numerator}/{value.denominator}')


def verify_printed_price(tag, printed_k, honest_checks, floor, reported):
    # Turn 2100 prints k to six decimal places. Verify the ceiling throughout
    # that rounding interval, including both endpoints, using rational arithmetic.
    center = Fraction(printed_k)
    half_unit = Fraction(1, 2000000)
    k = Real('k_' + tag)
    s = Solver()
    s.add(k >= rational(center - half_unit), k <= rational(center + half_unit))
    require(s.check() == sat, tag + ' empty rounding interval')
    work = rational(Fraction(4000000 * 5, 6 * honest_checks)) * (1 + rational(Fraction(21, 20)) * (k - 1))
    require(reported >= floor, tag + ' price below floor')
    s.push()
    s.add(work > reported)
    require(s.check() == unsat, tag + ' reported charge can be too low')
    s.pop()
    if reported > floor:
        s.add(work <= reported - 1)
        require(s.check() == unsat, tag + ' smaller charge can meet the pricing rule')
    return reported


def reference_accounting(key_item_size, m4_floor):
    # Scoped to the two matched Turn 58 input layouts. Common transaction
    # overhead, wallet fee rounding and miner selection are outside this model.
    disclosure_weight = REF_WEIGHT + key_item_size
    require(max(disclosure_weight, OLD_FLOOR) - max(REF_WEIGHT, OLD_FLOOR) == OLD_SAVING,
            'Fresh key framing does not reproduce the Turn 58 charge difference')
    floor = Int('charge_floor')
    disclosed = If(floor > disclosure_weight, floor, disclosure_weight)
    referenced = If(floor > REF_WEIGHT, floor, REF_WEIGHT)
    expected = If(floor <= REF_WEIGHT, key_item_size,
                  If(floor < disclosure_weight, disclosure_weight - floor, 0))
    s = Solver()
    s.add(floor >= 0, disclosed - referenced != expected)
    require(s.check() == unsat, 'Reference saving differs from its piecewise bound')
    saving = max(disclosure_weight, m4_floor) - max(REF_WEIGHT, m4_floor)
    require(0 < saving < OLD_SAVING, 'Expected a smaller positive charge saving')
    return {'disclosure_input_wu': disclosure_weight, 'reference_input_wu': REF_WEIGHT,
            'key_item_bytes': key_item_size, 'turn_58_saving_wu': OLD_SAVING,
            'm4_saving_wu': saving, 'zero_saving_floor_wu': disclosure_weight}


def archive(section):
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    addition = section.replace('\n', newline).encode('utf-8')
    present = MARK.encode() in original
    if present:
        require(original.count(MARK.encode()) == 1 and addition in original, 'Conflicting archive entry')
    candidate = original if present else original + (newline * 2).encode() + addition
    with tempfile.TemporaryDirectory() as output_dir:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            source = Path(f.name)
        try:
            source.write_bytes(candidate)
            pdf = Path(output_dir) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True)
            with pdf.open('rb') as compiled:
                require(compiled.read(5) == b'%PDF-', 'Private compile did not produce a PDF')
            public_hash()
            require(DRAFT.read_bytes() == original, 'Archive changed during private compile')
            if not present:
                source.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return 'already present and compiled' if present else 'appended after private compile'


def main():
    digest = public_hash()
    replay = subprocess.run([sys.executable, str(HANDOFF)], cwd=ROOT, capture_output=True, text=True, timeout=300)
    require(replay.returncode == 0 and HANDOFF_PASS in replay.stdout,
            'SIT-BIP-0304 handoff replay failed\n' + replay.stdout[-1200:] + replay.stderr[-1200:])
    prices = [verify_printed_price('ml_run_0', '1.169245', 1024, OLD_FLOOR, 3834),
              verify_printed_price('ml_run_1', '1.157179', 1024, OLD_FLOOR, 3793)]
    slh = verify_printed_price('slh_both', '1.177911', 496, 7859, 7976)
    key_size = signed_key_size()
    record = reference_accounting(key_size, max(prices))
    section = f'''{MARK}
== What the M4 charge changes for a reused ML-DSA key

In Turn 2100 the Architect's two RunPod replays priced ML-DSA-44 at {prices[0]:,} and {prices[1]:,} WU. M4 took the higher price. Both runs priced SLH-DSA-128s at {slh:,} WU. An independent Z3 check reproduced all three prices across the rounding intervals of the printed timing ratios. The SIT-BIP-0304 handoff also replayed at 1,471 WU for Falcon and 1,641 WU for FE-1. The council recorded one approval and an open Red-Team veto at this checkpoint.

Turn 58 compared two input layouts under SIT-BIP-0002 §6. Its key-reference input weighed {REF_WEIGHT:,} WU. Disclosing the key added {key_size:,} bytes, including its three-byte length. A fresh ML-DSA-44 signing and verification round trip reproduced that key-item size. Applying the larger of each input's weight and the charge floor reproduces the historical {OLD_SAVING} WU saving. At the M4 floor the two charges are {record['disclosure_input_wu']:,} WU for disclosure and {max(prices):,} WU for a reference. The reference therefore saves {record['m4_saving_wu']} charged WU while still omitting {key_size:,} serialized bytes. At a floor of {record['zero_saving_floor_wu']:,} WU or more the two input charges coincide. These figures cover the matched input layouts. A wallet calculating a fee must account for the rest of its transaction.
'''
    result = {'status': 'PASS', 'm4_printed_ml_prices_wu': prices, 'm4_printed_slh_price_wu': slh,
              'source_timing_turn': 2100, 'fresh_timings': False, 'fresh_stock_signature_verified': True,
              'reference_accounting': record, 'all_nonnegative_integer_floors': 'unsat violations',
              'sit_bip_0304_replay': HANDOFF_PASS, 'public_v1_1_sha256': digest, 'archive': archive(section)}
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
