"""Reconcile Turns 589 and 590. Use --archive to install the privately compiled text."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
REPLAY = ROOT / 'implementation/formal/release_block_weight_archive_replay.py'
MARKER = '// release-editor: signed-weight-fee-boundary-t589-t590'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def compact_size(value):
    if value < 253:
        return bytes([value])
    if value <= 65535:
        return b'\xfd' + value.to_bytes(2, 'little')
    if value <= 4294967295:
        return b'\xfe' + value.to_bytes(4, 'little')
    return b'\xff' + value.to_bytes(8, 'little')


def fixture_sizes(inputs, outputs, explicit):
    # Serialization fixtures only. Dummy signature bytes have no signing authority.
    check(inputs > 0 and outputs > 0 and 0 <= explicit <= inputs, 'invalid fixture')
    version = (2).to_bytes(4, 'little')
    txin = bytes(32) + bytes(4) + b'\x00' + b'\xff' * 4
    p2tr = b'\x51\x20' + bytes(32)
    txout = (1000).to_bytes(8, 'little') + compact_size(len(p2tr)) + p2tr
    body = compact_size(inputs) + txin * inputs + compact_size(outputs) + txout * outputs
    locktime = bytes(4)
    stripped = version + body + locktime
    default_item = b'\x01\x40' + bytes(64)
    all_item = b'\x01\x41' + bytes(64) + b'\x01'
    witness = all_item * explicit + default_item * (inputs - explicit)
    signed = version + b'\x00\x01' + body + witness + locktime
    return len(stripped), 3 * len(stripped) + len(signed)


def serial_checks():
    controls = {}
    for inputs, outputs in [(13, 1), (252, 1), (253, 1), (1, 252), (1, 253), (253, 253)]:
        unsigned, base = fixture_sizes(inputs, outputs, 0)
        check(base == 4 * unsigned + 2 + 66 * inputs, 'base weight')
        for explicit in range(inputs + 1):
            size, weight = fixture_sizes(inputs, outputs, explicit)
            check(size == unsigned and weight == base + explicit, 'mixed-mode quote')
        controls[inputs, outputs] = (unsigned, base)
    in_delta = controls[253, 1][0] - controls[252, 1][0]
    out_delta = controls[1, 253][0] - controls[1, 252][0]
    check((in_delta, out_delta) == (43, 45), 'Turn 590 unsigned byte deltas')
    check(controls[13, 1][1] == 3204, 'Turn 585 all-DEFAULT control')
    return in_delta, out_delta


def fee_checks():
    # The archived comparison is for one prior at exactly 400 sat/vB and v <= 805.
    # Compare integer sat/kvB rates. A model of every Core admission rule is out of scope.
    prior_fee, prior_vb = 320400, 801
    prior_rate = 1000 * prior_fee // prior_vb
    explicit, vsize, fee = z3.Ints('explicit vsize fee')
    weight = 3204 + explicit
    shape = [0 <= explicit, explicit <= 13, vsize == (weight + 3) / 4]
    rate_ok = (1000 * fee) / vsize > prior_rate
    increment_ok = fee >= prior_fee + vsize
    proofs = {}

    def prove(name, clauses, expected):
        solver = z3.Solver()
        solver.add(*clauses)
        result = solver.check()
        check(result == expected, f'{name}: {result}, expected {expected}')
        proofs[name] = str(result)

    # Evaluate the division only at concrete positive sizes to keep every query linear.
    for vb in range(801, 806):
        above_rate = z3.substitute(rate_ok, (vsize, z3.IntVal(vb)))
        step = prior_fee + vb
        minimum = max(step, (prior_rate + 1) * vb // 1000 + int(((prior_rate + 1) * vb) % 1000 != 0))
        prove(f'{vb} vB minimum attainable', shape + [vsize == vb, fee == minimum, above_rate, increment_ok], z3.sat)
        prove(f'{vb} vB lower fee excluded', shape + [vsize == vb, fee < minimum, above_rate, increment_ok], z3.unsat)
    fixed_fee = 322000
    # At this fee the last explicit hash-type byte is enough to change the rate verdict.
    rate_at_cap = 1000 * fixed_fee >= (prior_rate + 1) * vsize
    prove('322000 sat clears the increment for all mode counts', shape + [fixed_fee < prior_fee + vsize], z3.unsat)
    prove('322000 sat clears the prior rate exactly through twelve explicit bytes', shape + [rate_at_cap != (explicit <= 12)], z3.unsat)
    prove('thirteenth explicit byte reaches 805 vB', shape + [explicit == 13, vsize != 805], z3.unsat)
    check(1000 * 322000 // 805 == prior_rate and 1000 * 322001 // 805 > prior_rate, 'Turn 589 fee boundary')
    return proofs


ARCHIVE = '''
== Signed size and the previous sweep’s fee rate

SIT-BIP-0102 R5.4 remains the adopted v0.4 wallet rule. The R5.7 candidate can quote a Taproot key-path sweep before signing when the device knows the stripped transaction and each input carries one signature with no annex. If the stripped transaction occupies $U$ bytes, there are $n$ inputs, and $k$ signatures use an explicit hash-type byte, the signed weight is $4 U + 2 + 66 n + k$ WU. The two bytes are the witness marker and flag. Each default witness contributes a one-byte item count, a one-byte length and a 64-byte signature. The stripped size already includes both CompactSize counts. Turn 590 recorded 22 successful Core 28 admission checks across 11 shapes. At the 252-to-253 boundary, adding an input grew the stripped transaction by 43 bytes. Adding a 34-byte-script output at the output-count boundary grew it by 45 bytes.

Turn 589 tested a sweep replacing one 801-vB copy that paid 320,400 sat, with confirmed inputs and no descendants. The 805-vB replacement at 321,205 sat covered the incremental fee and Core refused it. At 322,000 sat it matched the prior rate of 400 sat/vB and Core again refused it. Core accepted 322,001 sat. For the 13-input, 3,204-WU default fixture, the formal check finds that a 322,000-sat ceiling clears both tested fee conditions through twelve explicit hash-type bytes. The thirteenth raises the signed size from 804 to 805 vB. This count is a deduction from the fixture. Turn 589 exercised four signing-mode pairs in both signing orders at each of two prior rates.

Descendant fees require separate evidence. In Turn 588, the R5.6 screen displayed four available fee bumps in each of four Core 28 sessions. Core admitted four, two, one and zero. The descendant-aware count matched the first three. The fourth involved a recipient spending its own output, so a signer quoting from its own release history must label the count as conditional.
'''


def archive():
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    section = (MARKER + '\n' + ARCHIVE).replace('\n', newline).encode('utf-8')
    if MARKER.encode() in original:
        check(original.count(MARKER.encode()) == 1 and section in original, 'existing archive section differs')
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n') + (newline * 2).encode() + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as source:
        source.write(candidate)
        staged = Path(source.name)
    try:
        with tempfile.TemporaryDirectory() as directory:
            private_pdf = Path(directory) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(private_pdf)], cwd=ROOT, check=True)
            check(private_pdf.read_bytes().startswith(b'%PDF-'), 'private compile produced no PDF')
        check(DRAFT.read_bytes() == original, 'draft changed during private build')
        if candidate != original:
            staged.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    input_delta, output_delta = serial_checks()
    proofs = fee_checks()
    subprocess.run([sys.executable, str(REPLAY)], cwd=ROOT, check=True)
    result = {'result': 'PASS', 'unsigned_boundary_delta_bytes': {'input': input_delta, 'output': output_delta}, 'z3': proofs, 'core_source': 'historical Turns 588 to 590', 'new_core_sessions': 0}
    if args.archive:
        result['privately_compiled_source_sha256'] = archive()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
