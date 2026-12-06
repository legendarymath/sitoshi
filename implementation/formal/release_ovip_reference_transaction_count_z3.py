"""Bound disclosure-bearing transaction counts for separately signed OV-Ip inputs."""
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
F5 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f5_merged_covering_literals.py'
RELEASE = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
POLICY_WU = 400_000
BLOCK_WU = 4_000_000
REFS = 1_000
MARKER = '// release-ovip-reference-transaction-count-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def compact_size(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError(n)


def field(data):
    return compact_size(len(data)) + data


def signed_fields(suite, expected_lengths):
    digest = os.urandom(32)
    with oqs.Signature(suite) as signer:
        key = signer.generate_keypair()
        sig = signer.sign(digest)
    with oqs.Signature(suite) as verifier:
        require(verifier.verify(digest, sig, key), suite + ' failed verification')
    require((len(key), len(sig)) == expected_lengths, suite + ' profile changed')
    return key, sig


def relaxed_wire_weight(key, sig, references):
    # Serialized length witness only. Empty scripts and placeholder outpoints
    # make this a lower bound. These bytes are never sent to a node.
    inputs = references + 1
    prevout_and_sequence = bytes(36) + field(b'') + bytes(4)
    output = bytes(8) + field(b'')
    stripped = (bytes(4) + compact_size(inputs) + prevout_and_sequence * inputs
                + compact_size(1) + output + bytes(4))
    empty_script_and_control = field(b'') + field(bytes(33))
    disclosure = compact_size(4) + field(sig) + field(key) + empty_script_and_control
    reference = compact_size(3) + field(sig) + empty_script_and_control
    return 4 * len(stripped) + 2 + len(disclosure) + references * len(reference)


def check(expected, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, f'expected {expected}, got {actual}')
    return str(actual)


def prove(key, sig, reference_price):
    disclosure_price = len(field(key)) + len(field(sig))
    require(disclosure_price == 321_441, 'T2339 disclosure width changed')
    # Version, counts, one minimal output, locktime and witness marker/flag.
    fixed = 4 * (4 + 1 + 1 + 9 + 4) + 2
    # Stripped input, witness count, script length and a minimal control field.
    per_input = 4 * 41 + 1 + 1 + 34
    first = disclosure_price + per_input
    ref = len(field(sig)) + per_input
    r, d = z3.Ints('reference_inputs disclosures')
    weight = fixed + first * d + ref * r
    cap = (POLICY_WU - fixed - first) // ref
    require(cap == 232, 'unexpected per-transaction upper bound')
    wire = {n: relaxed_wire_weight(key, sig, n) for n in (0, cap, cap + 1)}
    for n, measured in wire.items():
        require(measured == fixed + first + ref * n, 'wire and weight model disagree')
    require(wire[233] == 400_007, '233-input boundary changed')
    proofs = {
        'two_disclosures_in_one_transaction': check(z3.unsat, d >= 2, r >= 0, weight <= POLICY_WU),
        'more_than_232_reference_inputs': check(z3.unsat, d >= 1, r > cap, weight <= POLICY_WU),
        '232_reference_inputs_in_relaxation': check(z3.sat, d == 1, r == cap, weight <= POLICY_WU),
    }
    price_bound = d * disclosure_price + REFS * reference_price <= BLOCK_WU
    aggregate = [d >= 1, REFS <= d * cap, price_bound]
    proofs['at_most_four_transactions'] = check(z3.unsat, *aggregate, d <= 4)
    proofs['at_least_nine_transactions'] = check(z3.unsat, *aggregate, d >= 9)
    controls = {}
    for count in range(5, 9):
        q, extra = divmod(REFS, count)
        counts = [q + int(i < extra) for i in range(count)]
        rows = [relaxed_wire_weight(key, sig, n) for n in counts]
        require(sum(counts) == REFS and max(rows) <= POLICY_WU, 'split failed wire test')
        controls[count] = {'split': counts, 'largest_relaxed_tx_WU': max(rows),
                           'item_charges_WU': count * disclosure_price + REFS * reference_price,
                           'z3': check(z3.sat, *aggregate, d == count)}
    return {'one_disclosure_WU': disclosure_price, 'reference_charge_WU': reference_price,
            'one_disclosure_relaxed_wire_WU_by_reference_count': wire,
            'proofs': proofs, 'arithmetic_controls': controls}


def replay_f5():
    run = subprocess.run([sys.executable, str(F5)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
    lines = [line for line in run.stdout.splitlines() if line.startswith('PASS:')]
    require(run.returncode == 0 and lines, 'F5 replay failed\n' + run.stdout[-2000:])
    line = lines[-1]
    require(all(s in line for s in ('F5_TABLE_FROZEN', '21/21', '74cce98b2572762f')),
            'F5 receipt differs from T2337: ' + line)
    match = re.search(r'\bOV-Ip ref\s+(\d+)\b|\bOV-Ip\s+(\d+)\b', line)
    require(match is not None, 'missing OV-Ip price in F5 receipt')
    price = int(next(v for v in match.groups() if v is not None))
    require(price == 1146, 'OV-Ip price changed')
    return line, price


def public_hash():
    digest = hashlib.sha256(RELEASE.read_bytes()).hexdigest()
    entries = (RELEASE.parent / 'SHA256SUMS.txt').read_text().splitlines()
    require(digest == V13 and any(digest in row and RELEASE.name in row for row in entries),
            'public v1.3 does not match its manifest and pinned digest')
    return digest


def archive():
    section = '''// release-ovip-reference-transaction-count-v1
== How many transactions carry 1,000 OV-Ip reference inputs?

SIT-BIP-0002 requires each referenced key to appear in the same transaction. Consider a prospective relay policy that admits the proposed leaf and retains the 400,000 WU transaction limit. Each input in this calculation spends a separate Taproot output and performs one OV-Ip check. One disclosure carries 321,441 bytes of length-prefixed key and signature data. A second such disclosure already exceeds the transaction limit.

Even with an empty script, a minimal control block and a single minimal output, one disclosure and 233 reference inputs occupy at least 400,007 WU. At most 232 reference inputs can therefore share one transaction. Carrying 1,000 reference inputs requires at least five disclosure-bearing transactions. At the F5 price of 1,146 WU per reference, nine disclosures and those references alone cost 4,038,969 WU. The block budget therefore permits at most eight such transactions. The same key can be disclosed again in another transaction, so five transactions do not imply five distinct keys.

The release check verifies the byte counts by serialization and supplies integer allocations for five through eight transactions. Actual scripts, reference selectors, outputs, fees and block overhead still need a complete transaction fixture to establish reachability. Turn 2340 separately measured 401,692 WU and a tx-size rejection for six compressed OV-Is disclosures on stock Core. That fixture used a future leaf and an independent PQ signature check. F5 passed its arithmetic replay. Forward timing remains with Red-Team.
'''
    before = DRAFT.read_bytes()
    if MARKER.encode() in before:
        require(section.encode() in before.replace(b'\r\n', b'\n'), 'archival section differs')
        return 'already present'
    newline = b'\r\n' if b'\r\n' in before else b'\n'
    addition = ('\n\n' + section).encode().replace(b'\n', newline)
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release_ovip_count_',
                                     suffix='.typ', delete=False) as staged:
        staged.write(before + addition)
        candidate = Path(staged.name)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(tmp) / 'proof.pdf')], cwd=ROOT, check=True, timeout=150)
        require(DRAFT.read_bytes() == before, 'archival source changed during compilation')
        candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    digest = public_hash()
    f5, price = replay_f5()
    key, sig = signed_fields('OV-Ip', (321300, 135))
    ml_key, ml_sig = signed_fields('ML-DSA-44', (1312, 2420))
    ml_width = len(field(ml_key)) + len(field(ml_sig))
    require(ml_width == 3738, 'external ML-DSA control differs from T2339')
    report = prove(key, sig, price)
    report.update({'status': 'PASS', 'z3': z3.get_version_string(), 'F5_replay': f5,
                   'ML_DSA_44_two_fields_B': ml_width, 'public_v13_sha256': digest,
                   'scope': 'Necessary wire and item-charge bounds for one check per input. SAT splits are arithmetic controls. Default Core relay and CPU timing require separate evidence.',
                   'draft': archive()})
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
