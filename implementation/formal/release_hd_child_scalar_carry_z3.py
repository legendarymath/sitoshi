"""Check BIP32 child scalar reduction for the BIP86 recovery fixture."""
import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2**256 - 2**32 - 977
N = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
BASE = 2**64
SCRIPT = '5120a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c'
SURVEY = 'implementation/crypto/hd_recovery_account_scalar_link.py'
RETENTION = 'implementation/formal/release_confirmation_depth_retention_z3.py'
VERIFY = 'python3 implementation/formal/release_hd_child_scalar_carry_z3.py'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def formal_checks():
    results = {}

    def exclude(name, *constraints):
        solver = z3.Solver()
        solver.set(timeout=30000)
        solver.add(*constraints)
        status = solver.check()
        if status != z3.unsat:
            detail = solver.model() if status == z3.sat else solver.reason_unknown()
            raise RuntimeError(f'{name}: {status} {detail}')
        results[name] = str(status)

    a, b, digit, cin, cout = z3.Ints('a b digit cin cout')
    bounds = [a >= 0, a < BASE, b >= 0, b < BASE, digit >= 0, digit < BASE,
              cin >= 0, cin <= 1, cout >= 0, cout <= 1]
    total = a + b + cin
    residual = total - digit - BASE * cout
    exclude('field_row_accepts_an_inexact_integer_sum', *bounds,
            residual % P == 0, residual != 0)
    carry = z3.If(total >= BASE, 1, 0)
    low = total - BASE * carry
    exclude('valid_digit_inputs_have_no_canonical_split', *bounds,
            z3.Or(low < 0, low >= BASE, total != low + BASE * carry))

    # Apply the checked row four times. Include the final carry in the value.
    left, right, out = [[z3.Int(f'{prefix}{i}') for i in range(4)]
                        for prefix in ('left', 'right', 'out')]
    carries = [0] + [z3.Int(f'carry{i}') for i in range(1, 5)]
    rows = [left[i] + right[i] + carries[i] == out[i] + BASE * carries[i + 1]
            for i in range(4)]
    def value(words):
        return sum(word * BASE**i for i, word in enumerate(words))
    exclude('four_rows_lose_the_top_carry', *rows,
            value(left) + value(right) != value(out) + BASE**4 * carries[4])

    parent, tweak, child = z3.Ints('parent tweak child')
    subtract = z3.Bool('subtract_order')
    valid = [parent > 0, parent < N, tweak >= 0, tweak < N]
    summed = parent + tweak
    reference = z3.If(summed >= N, summed - N, summed)
    certificate = summed == child + z3.If(subtract, N, 0)
    exclude('accepted_child_differs_from_scalar_reduction', *valid,
            child > 0, child < N, certificate, child != reference)
    exclude('reference_reduction_falls_outside_scalar_range', *valid,
            z3.Or(reference < 0, reference >= N))
    exclude('nonzero_reference_lacks_a_reduction_certificate', *valid,
            reference != 0, summed != reference + z3.If(summed >= N, N, 0))
    exclude('zero_result_passes_nonzero_child_guard', *valid,
            reference == 0, child > 0, child < N, certificate)
    return results


def add_words(a, b):
    words = []
    carry = 0
    for i in range(4):
        x = (a >> (64 * i)) % BASE
        y = (b >> (64 * i)) % BASE
        carry, digit = divmod(x + y + carry, BASE)
        words.append(digit)
    return (*words, carry)


def decode_master(digest):
    scalar = int.from_bytes(digest[:32], 'big')
    if not 0 < scalar < N:
        raise ValueError('invalid master scalar')
    return scalar, digest[32:]


def child_scalar(parent, tweak):
    if not (0 < parent < N and 0 <= tweak < N):
        raise ValueError('invalid scalar input')
    child = (parent + tweak) % N
    if child == 0:
        raise ValueError('zero child scalar')
    offset = N if parent + tweak >= N else 0
    require(add_words(parent, tweak) == add_words(child, offset), 'limb certificate')
    return child


def controls():
    for tweak, parent, expected in [(0, 1, 1), (1, N - 1, None), (2, N - 1, 1),
                                    (N - 1, N - 1, N - 2), (N, 1, None),
                                    (1, BASE**3 - 1, BASE**3)]:
        try:
            got = child_scalar(parent, tweak)
        except ValueError as error:
            if str(error) not in ('invalid scalar input', 'zero child scalar'):
                raise
            got = None
        require(got == expected, 'child boundary control')
    for value in (0, N):
        try:
            decode_master(value.to_bytes(32, 'big') + bytes(32))
        except ValueError:
            continue
        raise ValueError('master boundary control')
    require(add_words(N - 1, N - 1)[-1] == 1, '257th bit coverage')


def compressed_public(scalar):
    # OpenSSL consumes an SEC1 key carrying the secp256k1 OID. All inputs are
    # derived from the published mnemonic, including intermediate scalars.
    sec1 = bytes.fromhex('302e0201010420') + scalar.to_bytes(32, 'big') + bytes.fromhex('a00706052b8104000a')
    cmd = ['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER', '-conv_form', 'compressed']
    result = subprocess.run(cmd, input=sec1, capture_output=True, check=True).stdout
    header = bytes.fromhex('3036301006072a8648ce3d020106052b8104000a032200')
    require(len(result) == len(header) + 33 and result.startswith(header), 'public key framing')
    point = result[len(header):]
    require(point[0] in (2, 3), 'compressed point prefix')
    return point


def fixture():
    mnemonic = ('abandon ' * 11 + 'about').encode('ascii')
    seed = hashlib.pbkdf2_hmac('sha512', mnemonic, b'mnemonic', 2048, dklen=64)
    scalar, chain = decode_master(hmac.digest(b'Bitcoin seed', seed, 'sha512'))
    for index in (0x80000056, 0x80000000, 0x80000000, 0, 0):
        key_data = (b'\x00' + scalar.to_bytes(32, 'big') if index >= 2**31
                    else compressed_public(scalar))
        digest = hmac.digest(chain, key_data + index.to_bytes(4, 'big'), 'sha512')
        scalar = child_scalar(scalar, int.from_bytes(digest[:32], 'big'))
        chain = digest[32:]
    internal = compressed_public(scalar)
    tag = hashlib.sha256(b'TapTweak').digest()
    tweak = int.from_bytes(hashlib.sha256(tag + tag + internal[1:]).digest(), 'big')
    even_scalar = scalar if internal[0] == 2 else N - scalar
    output = compressed_public(child_scalar(even_scalar, tweak))
    script = '5120' + output[1:].hex()
    require(script == SCRIPT, 'published BIP86 first receiving output')
    return script


def stage_draft():
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    section = '''== HD recovery candidate: linking child scalars to the BIP86 output

Turn 812 measured 32,601,222 bytes for a proof of the master chain code. Turn 816 checked the account scalar against its public point in a circuit with 5,890 wires including the constant. The recovery statement still needs to constrain each HMAC result along the derivation path. Its left half supplies the tweak and its right half supplies the next chain code.

The release check followed the published BIP86 first receiving path through three hardened and two public-index steps. It checked each child scalar using four 64-bit limbs and retained the carry above bit 255. Z3 verified that a range-checked addition row over the secp256k1 coordinate field gives the exact integer sum, and that the resulting reduction gives the unique valid child scalar. The fixture matched the published output script. A zero child tweak can preserve the parent scalar. A zero master scalar or a zero resulting child invalidates that derivation.

This check uses native HMAC and public-key calculations. A recovery proof must bind those calculations, the same scalar and chain code at each step, and the funded outpoint in one verified statement. End-to-end proof size and verifier cost remain open.

Turn 815 keeps the detached hybrid approval veto open. Its proposed wallet profile admits DEFAULT, ALL and ANYONECANPAY with ALL. The parent hybrid catalog entry remains merged. Ratification of a detached approval profile requires a separate Red-Team decision.
'''
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        base = draft.read_bytes()
        text = base.decode('utf-8')
        current = text.replace('\r\n', '\n')
        heading = section.splitlines()[0]
        if heading in current:
            require(current.count(heading) == 1 and section in current, 'existing draft section differs')
            return 'already staged'
        newline = '\r\n' if '\r\n' in text else '\n'
        candidate = Path(tmp) / draft.name
        candidate.write_bytes(base + ('\n\n' + section).replace('\n', newline).encode('utf-8'))
        # Compile beside the draft so its relative imports resolve as in production.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            neighbor = Path(f.name)
        try:
            shutil.copyfile(candidate, neighbor)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(neighbor), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True)
            require(draft.read_bytes() == base, 'draft changed during verification')
            shutil.copymode(draft, neighbor)
            os.replace(neighbor, draft)
        finally:
            neighbor.unlink(missing_ok=True)
    return 'staged in working draft'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-draft', action='store_true')
    args = parser.parse_args()
    checks = formal_checks()
    controls()
    script = fixture()
    survey = subprocess.run([sys.executable, str(ROOT / SURVEY)], cwd=ROOT, capture_output=True, text=True, check=True)
    receipt = json.loads(survey.stdout)
    require(receipt['schema'] == 'sitoshi/hd-recovery-account-scalar-link/1' and receipt['result'] == 'PASS', 'Turn 816 receipt')
    require(receipt['scriptPubKey'] == script and receipt['wires_including_constant'] == 5890, 'Turn 816 fixture agreement')
    require(receipt['wrong_account_parity_rejected'] is True and receipt['wrong_chain_code_changes_script'] is True, 'Turn 816 controls')
    subprocess.run([sys.executable, str(ROOT / RETENTION)], cwd=ROOT, check=True)
    print(json.dumps({'result': 'PASS', 'z3': checks, 'scriptPubKey': script,
                      'path': "m/86'/0'/0'/0/0", 'source_sha256': {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in (SURVEY, RETENTION)},
                      'draft': stage_draft() if args.stage_draft else 'replay only',
                      'scope': 'Scalar arithmetic plus one public BIP86 fixture. The HMAC, curve and funded-outpoint relations still need a composed proof.',
                      'verify_cmd': VERIFY}, sort_keys=True))


if __name__ == '__main__':
    main()
