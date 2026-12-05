"""Check reference identity, replay release evidence, and optionally update the private draft."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MARK = '// release-editor: r6-reference-identity-turn-40'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def query(solver, condition, expected):
    solver.push()
    try:
        solver.add(condition)
        actual = solver.check()
        require(actual == expected, f'expected {expected}, got {actual} for {condition}')
        return str(actual)
    finally:
        solver.pop()


def reference_identity():
    # A source index is a proof witness for lookup, not a new transaction field.
    # The two hypothetical registry entries deliberately agree on BOTH widths.
    n = 4
    alg = z3.IntVector('leaf_algorithm', n)
    key = z3.IntVector('committed_key_identity', n)
    inline = [z3.Bool(f'disclosure_{i}') for i in range(n)]
    source = z3.IntVector('resolved_input', n)
    pk_field = z3.IntVector('key_slot_payload', n)
    sig_field = z3.IntVector('signature_payload', n)
    solver = z3.Solver()
    solver.set(timeout=10000)
    for i in range(n):
        solver.add(alg[i] >= 0, alg[i] <= 1)
        same = [z3.And(alg[i] == alg[j], key[i] == key[j]) for j in range(i)]
        first = z3.Not(z3.Or(*same)) if same else z3.BoolVal(True)
        solver.add(inline[i] == first, pk_field[i] == z3.If(inline[i], 897, 0), sig_field[i] == 666)
        earlier = [z3.And(source[i] == j, inline[j], same[j]) for j in range(i)]
        lookup = z3.Or(*earlier) if earlier else z3.BoolVal(False)
        solver.add(z3.If(inline[i], source[i] == i, lookup))

    # Independently specify the expected owner as the earliest matching input.
    wrong_first = []
    wrong_domain = []
    for i in range(n):
        earliest = z3.IntVal(i)
        for j in reversed(range(i)):
            earliest = z3.If(z3.And(alg[j] == alg[i], key[j] == key[i]), j, earliest)
        wrong_first.append(source[i] != earliest)
        for j in range(n):
            wrong_domain.append(z3.And(source[i] == j, alg[i] != alg[j]))

    # One interleaved transaction has both profiles, one key identity and two references.
    # A verifier that simply forbids equal-width profiles would fail this positive control.
    control = z3.And(*([alg[i] == a for i, a in enumerate((0, 1, 0, 1))]
                      + [key[i] == 7 for i in range(n)]
                      + [source[i] == j for i, j in enumerate((0, 1, 0, 1))]
                      + [pk_field[i] == width for i, width in enumerate((897, 897, 0, 0))]))
    distinct_keys = z3.And(*([alg[i] == 0 for i in range(n)]
                            + [key[i] == k for i, k in enumerate((7, 8, 8, 7))]
                            + [source[i] == j for i, j in enumerate((0, 1, 1, 0))]))
    return {
        'equal_width_interleaving': query(solver, control, z3.sat),
        'distinct_keys_one_profile': query(solver, distinct_keys, z3.sat),
        'source_differs_from_first_matching_pair': query(solver, z3.Or(*wrong_first), z3.unsat),
        'source_algorithm_differs_from_leaf': query(solver, z3.Or(*wrong_domain), z3.unsat),
        'scope': 'Four ordered inputs, two profile IDs, arbitrary committed key identities. Lookup and witness framing only.'
    }


def debit_rule():
    # T is ceil(5B/(6H_i)). Leave it arbitrary so this check does not hard-code a registry.
    target, overhead, sig, candidate = z3.Ints('target overhead registered_sig candidate')
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(target > 0, overhead >= 0, sig > 0)
    debit = z3.If(sig + 32 >= target - overhead, sig + 32, target - overhead)
    smaller = z3.And(candidate < debit, candidate >= sig + 32, overhead + candidate >= target)
    return {
        'underpays_registered_signature_or_target': query(solver, z3.Or(debit < sig + 32, overhead + debit < target), z3.unsat),
        'smaller_debit_meets_both_requirements': query(solver, smaller, z3.unsat)
    }


def frame(payload):
    length = len(payload)
    if length < 253:
        return bytes([length]) + payload
    require(length <= 65535, 'fixture exceeds uint16 CompactSize range')
    return b'\xfd' + length.to_bytes(2, 'little') + payload


def replay_framing():
    # Reconstruct only the deterministic fields from Turn 34. Timing is outside this replay.
    cases = [('ML-DSA-44', 1312, 2420, 3738), ('Falcon-padded-512', 897, 666, 1569),
             ('SLH_DSA_PURE_SHA2_128S', 32, 7856, 7892)]
    result = {}
    for name, key_b, sig_b, expected in cases:
        with oqs.Signature(name) as profile:
            actual = (profile.details['length_public_key'], profile.details['length_signature'])
        require(actual == (key_b, sig_b), f'{name} profile capacities changed: {actual}')
        wire = frame(bytes(key_b)) + frame(bytes(sig_b))
        require(len(wire) == expected, f'{name} serialized field length changed')
        result[name] = len(wire)
    depth_one = frame(bytes(1 + 32))
    depth_zero = frame(bytes(1))
    require(len(depth_one) == 34 and len(depth_one) - len(depth_zero) == 32, 'P2MR control framing changed')
    return result


ARCHIVE = '''
// release-editor: r6-reference-identity-turn-40
= R6 key references and the release decision

*Council draft through Turn 40.* Public v0.1 remains the released specification. The council recorded zero approvals out of five and an open Red-Team veto.

== Proposed R6 validation order

+ Read the algorithm identifier and public-key commitment required by the spending leaf. In transaction input order, require the first use of that pair to disclose the matching public key. Each later use of the pair must carry the canonical empty key slot and resolve to that disclosure within the same transaction.
+ Retain the registered algorithm identifier with the disclosure. A reference inherits that identifier and its spending leaf must require the same identifier. Equal byte lengths do not establish identity. Width checks on a reference apply to the resolved key and the current input’s signature. Check both against the registered profile before calling its verifier. The empty slot is a reference marker.
+ Under the proposed SIT-BIP-0303 pricing option, charge each reference using the resolved profile. Let B be the block weight budget, H the profile’s calibrated full-key check count per honest reference block, and o the per-check overhead credited by that weight model. The minimum debit is `max(registered_signature_bytes + 32, ceil(5*B/(6*H)) - o)`. Implement the ceiling with integer arithmetic. The input must fund this debit even when its key comes from an earlier input. SIT-BIP-0302 remains a separately evaluated block-meter option.

== Evidence and remaining decision

Turn 40 signed 256 Falcon-padded-512 messages. Across 3,281 off-width signature candidates the raw backend accepted 256 and the R7 gate accepted zero. In its block model the maximum full-key Falcon count was 2,331 with shortened encodings permitted and 2,306 with R7. The mixed-work query above 1.2 times the honest reference returned UNSAT in both cases. These results apply to the tested Falcon-padded profile and the modeled work metric.

The release lookup fixture gives two hypothetical profiles the same 897-byte key width and 666-byte signature width. Across four ordered inputs, Z3 finds a valid interleaving with independent disclosures for both profiles. It rules out a reference resolving to any input other than the first matching algorithm and key identity. A separate arithmetic check establishes that the proposed debit is the smallest integer meeting both stated lower bounds. These checks assume the spending leaf’s identity and commitment have already been authenticated.

The Turn 34 serialization replay gives 3,738 bytes for framed ML-DSA-44 key and signature fields, 1,569 for Falcon-padded-512, and 7,892 for SLH-DSA-SHA2-128s. Its depth-one P2MR control field takes 34 bytes including framing, an increase of 32 bytes over depth zero. The receive-policy fixture used activation flags supplied by the test.

Turn 33 measured median arrival-order Falcon verification time of 91,826,886 ns for 2,306 checks and 101,997,846 ns for 2,559. The 1.11 bound describes normalized check counts. Timing covered distinct signed messages on the benchmark host. Turn 37 separately measured median fixed-width decode plus verify at 40,222 ns per Falcon field and 18,352 ns per ML-DSA field, rounded to the nearest nanosecond.

Turn 38 authenticated a 2,496-satoshi fee on a 32-input SIT-BIP-0103 review fixture. One shared funding parent required 1,495 witnessed parent bytes. Thirty-two separate parents required 5,184. Integration with the sweep signer and a physical wallet display remains open.

Release approval still requires the canonical R6 implementation to apply disclosure order, algorithm inheritance, exact registered widths and the selected charge together on the same serialized funded transactions. The Red-Team retains its veto pending that receipt.
'''


def update_draft():
    before = DRAFT.read_bytes()
    old_text = before.decode('utf-8')
    normalized = old_text.replace('\r\n', '\n')
    section = ARCHIVE.strip('\n')
    if MARK in normalized:
        require(normalized.count(MARK) == 1 and section in normalized, 'existing release section differs; preserve editor changes')
        return 'already recorded'
    newline = '\r\n' if b'\r\n' in before else '\n'
    after = before + (newline * 2 + section.replace('\n', newline) + newline).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(after)
        cli = shutil.which('typst')
        if cli:
            subprocess.run([cli, 'compile', '--root', str(ROOT), str(candidate), '-'], check=True, stdout=subprocess.DEVNULL, timeout=40)
        else:
            import typst
            require(typst.compile(str(candidate), root=str(ROOT)).startswith(b'%PDF-'), 'private draft failed to render')
        candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        require(DRAFT.read_bytes() == before, 'draft changed during render; rerun against current draft')
        os.replace(candidate, DRAFT)
        return 'rendered and appended'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v0.1 digest mismatch')
    migration = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    replay = subprocess.run([sys.executable, str(migration)], cwd=ROOT, text=True, capture_output=True, timeout=30)
    require(replay.returncode == 0, f'migration replay failed: {replay.stderr[-1200:]}')
    receipt = {'public_v01_sha256': PUBLIC_SHA, 'migration_replay_exit': replay.returncode,
               'migration_script_sha256': hashlib.sha256(migration.read_bytes()).hexdigest(),
               'lookup': reference_identity(), 'debit': debit_rule(), 'replayed_field_bytes': replay_framing(),
               'z3_version': z3.get_version_string()}
    if args.update_draft:
        receipt['archival_edit'] = update_draft()
    receipt['draft_sha256'] = hashlib.sha256(DRAFT.read_bytes()).hexdigest()
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
