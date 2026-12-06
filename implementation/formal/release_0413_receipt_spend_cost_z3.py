"""Verify the marginal cost of spending an R8.11 recovery receipt.

The comparison adds one input to a payment with an existing change output.
Output count and script lengths stay fixed. Changing the change amount costs
zero bytes. All fees in the formal check use an integral sat/vB rate and
transaction-level vsize. The signature-only input is a lower-bound fixture.
Run with --archive to privately compile and install the verified draft note.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
SPEC = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
TITLE = 'Spending the recovery receipt after issuance resumes'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, fmt, limit in [(253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)]:
        if n < limit:
            return bytes([prefix]) + struct.pack(fmt, n)
    raise ValueError('CompactSize out of range')


def field(data):
    return compact(len(data)) + data


def stack(items):
    return compact(len(items)) + b''.join(field(item) for item in items)


def output(sats, slot):
    script = bytes.fromhex('5120') + hashlib.sha256(bytes([slot])).digest()
    return struct.pack('<Q', sats) + field(script)


def weight(witnesses, outputs):
    # Unique outpoints. Empty scriptSig, four-byte sequence, fixed locktime.
    inputs = [i.to_bytes(32, 'little') + bytes(5) + bytes.fromhex('fdffffff') for i in range(len(witnesses))]
    body = compact(len(inputs)) + b''.join(inputs) + compact(len(outputs)) + b''.join(outputs)
    version = struct.pack('<I', 2)
    lock = bytes(4)
    stripped = version + body + lock
    full = stripped
    if any(witnesses):
        full = version + b'\x00\x01' + body + b''.join(stack(w) for w in witnesses) + lock
    return 3 * len(stripped) + len(full)


def external_signatures():
    message = b'Sitoshi receipt cost, independent framing fixture'
    result = {}
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for label, names, sizes in [('SLH', ['SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple'], (32, 7856)), ('ML', ['ML-DSA-44'], (1312, 2420))]:
        name = next((name for name in names if name in enabled), None)
        require(name is not None, f'missing implementation for {label}')
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message)
        with oqs.Signature(name) as verifier:
            require(verifier.verify(message, sig, pk), name + ' valid fixture')
            require(not verifier.verify(message + b'!', sig, pk), name + ' changed message')
        require((len(pk), len(sig)) == sizes, name + ' key/signature widths')
        result[label] = (name, sig, pk)
    return result


def wire(signatures):
    ordinary = [output(50000, 1), output(20000, 2)]
    redirect = [ordinary[0], output(20000, 3)]
    separate = [ordinary[0], output(19670, 2), output(330, 3)]
    keypath = [bytes(64)]
    layouts = {name: weight([keypath], outs) for name, outs in [('ordinary', ordinary), ('redirect', redirect), ('separate', separate)]}
    require(layouts == {'ordinary': 616, 'redirect': 616, 'separate': 788}, 'Turn 1459 layout replay')
    rows = {}
    for label, (name, sig, pk) in signatures.items():
        sig_floor = 164 + len(stack([sig]))
        disclosed = 164 + len(stack([pk, sig]))
        two_fields = len(field(pk)) + len(field(sig))
        expected = {'SLH': (8024, 8057, 7892), 'ML': (2588, 3903, 3738)}[label]
        require((sig_floor, disclosed, two_fields) == expected, label + ' Turn 1449 framing and input weights')
        cases = 0
        for n in [1, 2, 251, 252, 253]:
            for has_witness in [False, True]:
                existing = [[] for _ in range(n)]
                if has_witness:
                    existing[0] = keypath
                prior = weight(existing, ordinary)
                count_delta = 4 * (len(compact(n + 1)) - len(compact(n)))
                activation = 0 if has_witness else 2 + n
                for added, minimum in [([sig], sig_floor), ([pk, sig], disclosed)]:
                    actual = weight(existing + [added], ordinary)
                    require(actual - prior == minimum + count_delta + activation, 'serialized marginal weight')
                    require((actual + 3) // 4 - (prior + 3) // 4 >= minimum // 4, 'serialized marginal vsize')
                    cases += 1
        rows[label] = {'mechanism': name, 'two_fields_B': two_fields, 'signature_input_floor_WU': sig_floor, 'disclosed_fixture_input_WU': disclosed, 'min_marginal_vB': sig_floor // 4, 'wire_comparisons': cases}
    return layouts, rows


def formal(rows):
    n, w, extra, rate = z3.Ints('old_inputs old_weight other_added_weight sat_per_vB')
    legacy = z3.Bool('first_witness_in_transaction')
    def cs_width(k):
        return z3.If(k < 253, 1, z3.If(k < 65536, 3, z3.If(k < 4294967296, 5, 9)))
    overhead = 4 * (cs_width(n + 1) - cs_width(n)) + z3.If(legacy, 2 + n, 0)
    def vb(k):
        return (k + 3) / 4
    domain = [n >= 1, n < 2**64 - 1, w >= 1, extra >= 0, rate >= 1]
    verdicts = {}
    def check(label, predicate, expected, assumptions=()):
        solver = z3.Solver()
        solver.add(*domain, *assumptions, predicate)
        verdict = solver.check()
        require(verdict == expected, f'{label} returned {verdict}')
        verdicts[label] = str(verdict)
    for label, row in rows.items():
        base = row['signature_input_floor_WU']
        cost = vb(w + overhead + base + extra) - vb(w)
        floor = row['min_marginal_vB']
        check(label + '_below_signature_floor', cost < floor, z3.unsat)
        check(label + '_signature_only_arithmetic_floor_attained', cost == floor, z3.sat, [n == 1, w == 616, extra == 0, z3.Not(legacy)])
        check(label + '_330_sat_covers_incremental_fee', 330 >= rate * cost, z3.unsat)
    # Both alternatives add the same outpoint to the same transaction. The
    # future key-path control carries one 64-byte default-sighash signature.
    slh = rows['SLH']['signature_input_floor_WU']
    control = 164 + len(stack([bytes(64)]))
    premium = vb(w + overhead + slh + extra) - vb(w + overhead + control)
    check('SLH_premium_over_64B_keypath_below_1948_vB', premium < 1948, z3.unsat)
    check('ignoring_input_count_growth_at_252', overhead == 0, z3.unsat, [n == 252])
    check('ignoring_first_witness_activation', overhead == 0, z3.unsat, [legacy])
    return verdicts


def verify_releases():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    checked = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        matches = [line for line in manifest.splitlines() if name in line]
        require(len(matches) == 1, 'missing or ambiguous manifest entry for ' + name)
        digest = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
        require(re.search(r'\b' + digest + r'\b', matches[0], re.I), 'release checksum ' + name)
        checked[name] = digest
    require(checked['Sitoshi-PQ-BTC-v0.7.pdf'] == V07, 'public v0.7 pin')
    return checked


def archive(layouts, rows):
    slh = rows['SLH']['min_marginal_vB']
    note = f'''\n\n== {TITLE}\n\nTurn 1459 mined the redirected-change layout at {layouts['redirect']} WU and the separate-receipt layout at {layouts['separate']} WU. In that regtest, spending the redirected output at depth two preserved the history entry. The original restore session could issue its first fresh epoch at depth 100. A second restore starts its own scan.\n\nA wallet choosing the receipt amount should also account for its eventual spending cost. Adding its outpoint to an existing payment costs at least 164 stripped-input WU. The 7,856-byte SLH signature needs a three-byte item length and at least one byte for the witness item count. Together these add at least {rows['SLH']['signature_input_floor_WU']:,} WU, or {slh:,} additional vB. At one sat/vB, spending a 330-sat receipt through this path adds at least {slh - 330:,} sat more in fees than it contributes in value. Redirecting existing change also has a future cost: against an otherwise identical input with a 64-byte key-path signature, the SLH path adds at least 1,948 vB.\n\nThese bounds assume the same other inputs and output script lengths, transaction-level vsize rounding, and an integral fee rate. The actual escape script, control block and any other witness data can raise the fee. The receipt can already serve its issuance purpose while unspent. A separately pre-funded ML-DSA-44 branch has a signature-only floor of {rows['ML']['min_marginal_vB']} vB under the same assumptions. R8.11 specifies the salted SLH branch. R811-F1 remains under Red-Team review.\n'''
    # Typst plain text can contain punctuation directly. Keep candidate beside
    # the draft so existing relative includes resolve from the same directory.
    original = SPEC.read_bytes()
    marker = ('== ' + TITLE).encode()
    encoded = note.encode('utf-8')
    if marker in original:
        require(encoded in original, 'existing receipt section differs; review before replacing')
        candidate = original
    else:
        candidate = original + encoded
    with tempfile.NamedTemporaryFile(dir=SPEC.parent, suffix='.typ', delete=False) as handle:
        tmp = Path(handle.name)
        handle.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as build:
            pdf = Path(build) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp), str(pdf)], check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private Typst output')
        require(SPEC.read_bytes() == original, 'draft changed during private build; retry against current copy')
        if candidate != original:
            shutil.copymode(SPEC, tmp)
            os.replace(tmp, SPEC)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    layouts, rows = wire(external_signatures())
    proofs = formal(rows)
    releases = verify_releases()
    if args.archive:
        archive(layouts, rows)
    print(json.dumps({'status': 'PASS', 'layouts_WU': layouts, 'input_cost': rows, 'z3': proofs, 'z3_version': z3.get_version_string(), 'release_sha256': releases, 'private_draft_checked': args.archive, 'scope': 'Independent serialization and conditional fee bounds. Regtest depth observations come from Turn 1459. The minimal witness is an arithmetic lower bound.'}, sort_keys=True))


if __name__ == '__main__':
    main()
