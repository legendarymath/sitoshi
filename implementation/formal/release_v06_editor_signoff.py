"""Verify the v0.6 editorial record and typeset the archival draft before installing it."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import And, Distinct, Ints, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
PUBLIC = 'Sitoshi-PQ-BTC-v0.5.pdf'
PUBLIC_SHA = 'a2b4eecabc563b9d50d2738589db2390c55da209c84bac4a76f4d4de0c53ec85'
MIGRATION = 'implementation/formal/migration_destination_binding_z3.py'
ALTERNATIVES = 'specs/drafts/sit_bip_0102_v06_rt758_alternatives_replay.py'
MARKER = '// v06-editor-record-t762-t764'
SECTION = '''
= v0.6 editor’s record

== When two signed children spend the same output

A sweep wallet can retain both signed children even though an honest receiving node can hold only one. RB7c requires every child transaction ID in the wallet’s journal to appear in the receiver’s reply. If a child is missing, the wallet withholds the replacement fee quote.

Turn 762 replayed the Turn 758 case. The wallet had signed one child paying 2,806 sat and another paying 50,000 sat. The frozen rule withheld the quote when the coordinator held the cheaper child, when the receiver held the dearer child, and when the receiver held neither. The Turn 758 checker accepted either child as evidence for the spent output. Reading the cheaper child at the coordinator produced a quote 47,194 sat below the receiver’s requirement. The proposed RB7a amendment used the highest journaled fee and overquoted the receiver holding the cheaper child by 47,194 sat in the same-size case. The council retains RB7c and rejects RB7a for this profile.

The Turn 759 handoff records the cases where a quote was available. With the original sweep present and no child, the signer quoted 636 sat for the same-size replacement and 1,326 sat for the larger replacement. With the journaled 2,806 sat child present, those quotes rose to 3,442 and 4,862 sat. AC checks the fee of the signed transaction against the approved cap before submission. Turn 752 submitted at 3,442 sat and withheld at 3,443 sat. Admission still depends on the receiver’s current state.

== What the wallet must retain

Turn 760 archived a detached approval in each of three finalized PSBTs. The added field occupied 3,759 bytes for ML-DSA-44, 1,590 bytes for Falcon-padded-512 and 7,915 bytes for SLH-DSA-SHA2-128s. Each figure includes 27 bytes of framing. All three approvals verified against independently enrolled keys. Each PSBT extracted to the same 162-byte transaction.

Turn 764 tested what an archived identifier can establish. Core separately admitted two encodings of the same Taproot payment. Their signed transactions occupied 162 and 163 bytes and shared a txid. Their wtxids differed. A wallet that needs to identify the exact approved witness must also bind the witness, for example by recording its wtxid in the authenticated approval. Replaying the exact transaction requires access to its signed bytes.

Turn 763 measured the compact-block recovery payload for four two-input ML-DSA payments. The harness verified the PQ signatures and serialized the recovery messages. Core mined the regtest carriers. The figures below count the request and response payloads for missing transactions.

#table(columns: (2fr, 1fr, 1fr, 1fr), align: (left, right, right, right),
  [Key layout], [Saved signed bytes], [Signed again], [Empty cache],
  [Disclose at each input], [0 B], [30,706 B], [30,706 B],
  [Disclose once and reference], [0 B], [25,422 B], [25,422 B],
)

Keeping the original signed transactions gave four short-ID hits in each layout. Signing the payments again gave zero. All four transactions then had to be recovered. The key-reference layout reduced that recovery payload by 5,284 bytes across the four payments.
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay(path):
    result = subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT,
                            capture_output=True, text=True, timeout=180)
    require(result.returncode == 0, f'{path} failed\n{result.stdout[-3000:]}\n{result.stderr[-3000:]}')
    return result.stdout


def records(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from records(child)
    elif isinstance(value, list):
        for child in value:
            yield from records(child)


def verify_replay():
    output = replay(ALTERNATIVES)
    require('PASS SIT-BIP-0102 v0.6 RT758 alternatives replay' in output, 'alternatives replay did not finish')
    decoder = json.JSONDecoder()
    for line_start in (i for i, ch in enumerate(output) if ch == '{' and (i == 0 or output[i - 1] == '\n')):
        try:
            report, _ = decoder.raw_decode(output[line_start:])
        except ValueError:
            continue
        if isinstance(report, dict) and 'alternatives' in report.get('vectors', {}):
            break
    else:
        raise RuntimeError('missing structured alternatives replay')
    for key, count in [('rb7', 11), ('ac', 6), ('alternatives', 6)]:
        require(report['vectors'].get(key) == [count, count], f'incomplete {key} vectors')
    expected = dict.fromkeys(('coordinator_a', 'receiver_b', 'receiver_empty'), 'own_descendant_missing')
    require(any(row.get('frozen') == expected and row.get('rt_rb7_coordinator_gap') == -47194
                and row.get('rt_rb7_rb7r_gap') == 0 and row.get('rt_rb7a_receiver_a_gap') == 47194
                for row in records(report)), 'Turn 762 receiver or fee result changed')
    return report['vectors']


def prove_child_identity():
    # One honest mempool has at most one spender for the particular outpoint.
    # -1 represents no spender. Nonnegative integers represent distinct txids.
    child_a, child_b, occupant = Ints('child_a child_b occupant')
    base = Solver()
    base.add(child_a >= 0, child_b >= 0, Distinct(child_a, child_b), occupant >= -1)
    outcomes = {}
    def check(name, formula, expected):
        base.push()
        base.add(formula)
        actual = base.check()
        base.pop()
        require(actual == expected, f'{name}: {actual}')
        outcomes[name] = str(actual)
    check('empty_receiver', occupant == -1, sat)
    check('receiver_holds_a', occupant == child_a, sat)
    check('receiver_holds_b', occupant == child_b, sat)
    check('both_journal_ids_visible', And(occupant == child_a, occupant == child_b), unsat)
    return outcomes


def verify_public():
    require(hashlib.sha256((RELEASES / PUBLIC).read_bytes()).hexdigest() == PUBLIC_SHA, 'v0.5 PDF digest mismatch')
    entries = [line.split() for line in (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()]
    hashes = [fields[0].lower() for fields in entries if len(fields) == 2 and Path(fields[1].lstrip('*')).name == PUBLIC]
    require(hashes == [PUBLIC_SHA], 'v0.5 checksum manifest mismatch')


def archive():
    original = DRAFT.read_bytes()
    separator = '\r\n' if b'\r\n' in original else '\n'
    addition = ('\n\n' + MARKER + '\n' + SECTION.strip() + '\n').replace('\n', separator).encode('utf-8')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and addition in original, 'existing editorial section differs')
        candidate = original
    else:
        candidate = original + addition
    with tempfile.TemporaryDirectory() as scratch:
        pdf = Path(scratch) / 'editor-preview.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.editor-v06-', suffix='.typ', delete=False) as f:
            preview = Path(f.name)
        try:
            preview.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)], cwd=ROOT, check=True, timeout=180)
            with pdf.open('rb') as rendered:
                require(rendered.read(5) == b'%PDF-', 'invalid draft preview')
            verify_public()
            require(DRAFT.read_bytes() == original, 'archival source changed during verification')
            if candidate == original:
                return 'already archived'
            shutil.copymode(DRAFT, preview)
            os.replace(preview, DRAFT)
            return 'updated'
        finally:
            preview.unlink(missing_ok=True)


def main():
    verify_public()
    replay(MIGRATION)
    vectors = verify_replay()
    proof = prove_child_identity()
    # Reconcile Turn 763's measured response sizes with its four differential indexes.
    request = len(bytes(32) + bytes([4, 1, 0, 0, 0]))
    totals = [request + response for response in (30669, 25385)]
    require(totals == [30706, 25422] and totals[0] - totals[1] == 5284, 'compact-block payload reconciliation failed')
    require([27 + pk + sig for pk, sig in [(1312, 2420), (897, 666), (32, 7856)]] == [3759, 1590, 7915], 'PSBT field reconciliation failed')
    draft = archive()
    print(json.dumps({'result': 'PASS', 'migration_script_exit': 0, 'replayed_vectors': vectors, 'z3': proof,
                      'turn_763_reconciled_payload_bytes': totals, 'draft': draft, 'public_v05_sha256': PUBLIC_SHA,
                      'scope': 'One honest receiver view per outpoint. PSBT and relay measurements are from Turns 760, 763 and 764.'}))


if __name__ == '__main__':
    main()
