import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BUDGET = 4_000_000
# Turn 28 honest-block check counts and Turn 41 ceiling charges.
# The last two fields are the independently recorded Turn 34 framed pair
# and Turn 41 relay saving when the key slot is serialized empty.
PROFILES = (
    ('ML-DSA-44', 1312, 2420, 1024, 3256, 3738, 1314),
    ('Falcon-padded-512', 897, 666, 2306, 1446, 1569, 899),
    ('SLH_DSA_PURE_SHA2_128S', 32, 7856, 496, 6721, 7892, 32),
)


def check(ok, explanation):
    if not ok:
        raise RuntimeError(explanation)


def compact_size(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('field exceeds CompactSize range')


def field(payload):
    return compact_size(len(payload)) + payload


def expect(want, *constraints):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    got = solver.check()
    check(got == want, f'expected {want}, got {got}: {solver.reason_unknown()}')
    return str(got)


def measure(profile):
    alg, pk_width, sig_width, honest, archived_floor, pair_bytes, relay_saving = profile
    message = b'Sitoshi release input weight fixture/' + alg.encode('ascii')
    with oqs.Signature(alg) as signer:
        key = signer.generate_keypair()
        signature = signer.sign(message)
        check(signer.verify(message, signature, key), f'{alg} positive signature control')
    check((len(key), len(signature)) == (pk_width, sig_width), f'{alg} profile widths')
    key_field, sig_field = field(key), field(signature)
    check(len(key_field + sig_field) == pair_bytes, f'{alg} Turn 34 framing replay')

    # One outpoint, an empty scriptSig and nSequence. The witness contains
    # only the two fields under study. Other R6 items can only add bytes.
    stripped_input = bytes(32) + (1).to_bytes(4, 'little') + field(b'') + bytes.fromhex('ffffffff')
    inline_witness = compact_size(2) + key_field + sig_field
    ref_witness = compact_size(2) + field(b'') + sig_field
    check(len(stripped_input) == 41, 'stripped input width')
    check(len(inline_witness) - len(ref_witness) == relay_saving, f'{alg} Turn 41 relay replay')
    inline = 4 * len(stripped_input) + len(inline_witness)
    reference = 4 * len(stripped_input) + len(ref_witness)
    floor = (5 * BUDGET + 6 * honest - 1) // (6 * honest)
    check(floor == archived_floor, f'{alg} Turn 41 ceiling replay')
    # The floor is a minimum total check charge. Only the shortfall adds WU.
    minimum = min(inline, max(reference, floor))
    count = z3.Int('input_count')
    cap = BUDGET // minimum
    return {
        'profile': alg, 'framed_pair_B': pair_bytes, 'replayed_relay_saving_B': relay_saving,
        'honest_checks': honest, 'floor_WU': floor, 'inline_lower_bound_WU': inline,
        'reference_lower_bound_WU': reference, 'min_charged_WU': minimum,
        'relaxed_count_cap': cap,
        'at_cap_in_relaxation': expect(z3.sat, count == cap, minimum * count <= BUDGET),
        'above_cap_in_relaxation': expect(z3.unsat, count > cap, minimum * count <= BUDGET),
    }


def prove(rows):
    slh = rows[-1]
    extra = z3.Int('additional_serialized_weight')
    positive_surcharge = expect(z3.unsat, extra >= 0,
                                slh['reference_lower_bound_WU'] + extra < slh['floor_WU'])
    # Clear the denominators of sum(n_i / H_i) exactly. Each counted input
    # has one PQ check, its own signature, and a full or empty key slot.
    denominator = math.lcm(*(row['honest_checks'] for row in rows))
    counts = z3.IntVector('checks', len(rows))
    weight = sum(n * row['min_charged_WU'] for n, row in zip(counts, rows))
    work = sum(n * (denominator // row['honest_checks']) for n, row in zip(counts, rows))
    above_target = expect(z3.unsat, *[n >= 0 for n in counts], weight <= BUDGET,
                          5 * work > 6 * denominator)
    return {'positive_SLH_reference_surcharge': positive_surcharge,
            'mixed_normalized_work_above_6_over_5': above_target}


def archive(rows):
    slh = rows[-1]
    marker = '// release-serialized-check-weight-v1'
    section = f'''{marker}
== What the SLH-DSA reference floor buys

SIT-BIP-0002 R6 charges a reference input the greater of its serialized input weight and the registered floor. Turn 41 measured reference savings of 817 WU and 1,314 relay bytes for ML-DSA-44, 458 WU and 899 bytes for Falcon-padded-512, and 32 WU and 32 bytes for SLH-DSA-SHA2-128s. A surcharge consumes block capacity without adding relay bytes.

For SLH-DSA the surcharge is always zero in this layout. A stripped input contributes at least 164 WU. The witness needs at least one byte for its item count, one for the empty key slot, and three to frame the 7,856-byte signature. Together these fields already cost {slh['reference_lower_bound_WU']:,} WU. A full key raises that lower bound to {slh['inline_lower_bound_WU']:,} WU. Both exceed the {slh['floor_WU']:,} WU floor.

At most {slh['relaxed_count_cap']} such SLH-DSA inputs fit within 4,000,000 WU before reserving room for the rest of the transaction and block. This is an upper bound. The fixture signs a test message and makes no claim that a funded block attains the count. The mixed-profile Z3 check uses one signature per input and bounds the sum of each profile's check count divided by its honest-block reference count. Elapsed verification time requires a separate measurement.

=== Wallet recovery and release status

Turn 42 funded 384 outputs on Bitcoin Core regtest. In the 20-address-gap fixture, gap-limited discovery missed 160,000 satoshis. The retained issued-address range recovered all 32 deposits with four seeds totaling 128 bytes. Turn 43's separate synthetic archive recovered all 256 live deposits with a current backup. Seven seeds occupied 224 bytes and took 498 child HMAC calls to expand. These are opening payloads. Total sweep weight also depends on transaction framing.

Turn 44 checked algorithm inheritance across four ordered inputs with two equal-width profiles. Council sign-off stands at 0/5. The Red-Team veto awaits a funded spend that exercises first disclosure, same-algorithm lookup, exact widths and the selected charge together.
'''
    original = DRAFT.read_bytes()
    block = section.encode('utf-8')
    if marker.encode() in original:
        check(original.count(marker.encode()) == 1 and block in original, 'existing archive section differs')
        return hashlib.sha256(original).hexdigest()
    candidate = original.rstrip(b'\r\n') + b'\n\n' + block
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        path = Path(stream.name)
    try:
        path.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as folder:
            pdf = Path(folder) / 'private-draft.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)],
                               check=True, timeout=45)
                rendered = pdf.read_bytes()
            else:
                import typst
                rendered = typst.compile(str(path), root=str(ROOT))
            check(rendered.startswith(b'%PDF-') and b'%%EOF' in rendered[-1024:], 'private render incomplete')
        shutil.copymode(DRAFT, path)
        check(DRAFT.read_bytes() == original, 'archival source changed during render')
        os.replace(path, DRAFT)
    finally:
        if path.exists():
            path.unlink()
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    rows = [measure(profile) for profile in PROFILES]
    result = {'profiles': rows, 'proofs': prove(rows), 'z3_version': z3.get_version_string(),
              'scope': 'Per-input serialization lower bounds and normalized check counts. Other transaction and block fields are omitted. No funded-spend or elapsed-time result.'}
    if args.update_draft:
        result['archival_typst_sha256'] = archive(rows)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
