"""Check FE-1 reference compatibility by induction and record the release evidence."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3 as z

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation' / 'formal'
DRAFT = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs' / 'releases'
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def check(name, expected, *constraints):
    solver = z.Solver()
    solver.set(timeout=30000)
    solver.add(*constraints)
    result = solver.check()
    if result != expected:
        detail = solver.reason_unknown() if result == z.unknown else str(result)
        raise RuntimeError(f'{name}: expected {expected}, got {detail}')
    return str(result)


def induction():
    version = z.BitVecSort(8)
    commitment = z.BitVecSort(256)
    value = z.DeclareSort('CachedKeyMaterial')
    cell_type = z.Datatype('DisclosureCell')
    cell_type.declare('absent')
    cell_type.declare('enrolled', ('material', value))
    cell = cell_type.create()
    row = z.ArraySort(commitment, cell)
    table_type = z.ArraySort(version, row)
    c2, c4 = [z.BitVecVal(v, 8) for v in (0xc2, 0xc4)]
    empty = z.K(commitment, cell.absent)
    empty_table = z.K(version, empty)
    old = z.Const('old_row', row)
    new = z.Const('typed_table', table_type)
    leaf = z.Const('leaf', version)
    key = z.Const('commitment', commitment)
    payload = z.Const('payload', value)
    # This symbol stands for all identical per-input data seen by both validators.
    # Uninterpreted predicates quantify over every shared deterministic 0xc2 check.
    context = z.DeclareSort('InputContext')
    ctx = z.Const('ctx', context)
    disclosure_ok = z.Function('disclosure_ok', version, commitment, cell, value, context, z.BoolSort())
    reference_ok = z.Function('reference_ok', version, commitment, value, context, z.BoolSort())
    disclose = z.Bool('disclose')
    common = z.Bool('shared_input_checks')
    extra = z.Bool('upgraded_input_checks')

    def reference(ver, k, record):
        return z.And(cell.is_enrolled(record), reference_ok(ver, k, cell.material(record), ctx))

    def accepts(ver, record):
        return z.If(disclose, disclosure_ok(ver, key, record, payload, ctx), reference(ver, key, record))

    def put(table, ver, k, material):
        updated_row = z.Store(z.Select(table, ver), k, cell.enrolled(material))
        return z.Store(table, ver, updated_row)

    # The old validator skips the new leaf's authorization rule. Shared Taproot
    # and transaction checks still apply. Only successful disclosures affect state.
    known = z.Or(leaf == c2, leaf == c4)
    old_ok = z.And(common, z.Implies(leaf == c2, accepts(c2, z.Select(old, key))))
    new_ok = z.And(common, extra, z.Implies(known, accepts(leaf, z.Select(z.Select(new, leaf), key))))
    old_after = z.If(z.And(leaf == c2, disclose), z.Store(old, key, cell.enrolled(payload)), old)
    new_after = z.If(z.And(known, disclose), put(new, leaf, key, payload), new)
    invariant = z.Select(new, c2) == old
    checks = {
        'empty_transaction_projection_differs': check('base case', z.unsat, z.Select(empty_table, c2) != empty),
        'accepted_step_rejected_by_old': check('acceptance step', z.unsat, invariant, new_ok, z.Not(old_ok)),
        'accepted_step_changes_projection': check('state step', z.unsat, invariant, new_ok, z.Select(new_after, c2) != old_after),
        'new_leaf_write_changes_old_namespace': check('namespace isolation', z.unsat, z.Select(put(new, c4, key, payload), c2) != z.Select(new, c2)),
        'empty_transaction_resolves_reference': check('transaction reset', z.unsat, reference(c2, key, z.Select(empty, key))),
    }
    # Exercise both live namespaces with the identical lookup value. The abstract
    # payloads may differ. This checks the table even without a hash-domain assumption.
    left, right = z.Consts('left right', value)
    both = put(put(empty_table, c2, key, left), c4, key, right)
    a = z.Select(z.Select(both, c2), key)
    b = z.Select(z.Select(both, c4), key)
    checks['both_namespaces_resolve_distinct_payloads'] = check('live lookup control', z.sat, left != right, cell.material(a) == left, cell.material(b) == right, reference(c2, key, a), reference(c4, key, b))
    for ver, label in ((c2, 'c2'), (c4, 'c4')):
        checks[label + '_disclosure_can_advance_from_empty'] = check(label + ' reachability', z.sat, old == empty, new == empty_table, leaf == ver, disclose, old_ok, new_ok, new_after != new)
    return checks


def json_objects(output):
    # Historical scripts may emit banners or pretty-printed JSON before exiting.
    decoder = json.JSONDecoder()
    offset = 0
    while True:
        start = output.find('{', offset)
        if start < 0:
            return
        try:
            obj, size = decoder.raw_decode(output[start:])
        except ValueError:
            offset = start + 1
            continue
        yield obj
        offset = start + size


def dictionaries(obj):
    if isinstance(obj, dict):
        yield obj
        for item in obj.values():
            yield from dictionaries(item)
    elif isinstance(obj, list):
        for item in obj:
            yield from dictionaries(item)


def replay(filename, match):
    result = subprocess.run([sys.executable, str(FORMAL / filename)], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    if not any(match(item) for obj in json_objects(result.stdout) for item in dictionaries(obj)):
        raise ValueError(f'{filename} did not reproduce the recorded benchmark fields')
    return hashlib.sha256(result.stdout.encode()).hexdigest()


def external_frame(record):
    frame = record.get('SQIsign-p324-3')
    return isinstance(frame, dict) and frame.get('verified_frame_bytes') == 286 and frame.get('turn_938_count') == 28 and frame.get('counterexample_to_exact_limit') == 'unsat'


def original_scope(record):
    return record.get('distinct_fixture_digests') == 16 and record.get('admitted_key_counts_for_distinct_digests') == [16] and record.get('atomic_ledger_transition') == 'proved'


def release_hashes():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text().splitlines()
    hashes = {}
    for minor in range(1, 8):
        pdf = RELEASES / f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
        if not any(pdf.name in line and digest in line.lower().split() for line in manifest):
            raise ValueError(f'Checksum mismatch for {pdf.name}')
        hashes[pdf.name] = digest
    if hashes['Sitoshi-PQ-BTC-v0.7.pdf'] != V07:
        raise ValueError('Public v0.7 differs from the council receipt')
    return hashes


MARKER = '// release-editor-fe1-prefix-induction-and-sr1-native-receipt'
SECTION = '''

// release-editor-fe1-prefix-induction-and-sr1-native-receipt
= Falcon reference compatibility and the native seed-proof measurement

SIT-BIP-0304 R2 indexes each transaction's disclosed keys by leaf version and commitment. Consider a validator that already enforces 0xc2. At transaction entry, both validators have an empty 0xc2 table. A successful 0xc2 disclosure applies the same update to both tables. A 0xc4 disclosure writes only the 0xc4 table, even when its lookup bytes equal a 0xc2 commitment. A reference reads its own table and leaves both tables intact. By induction, every prefix accepted by R2 passes the older validator's modeled authorization checks and leaves its complete 0xc2 table equal to the upgraded validator's 0xc2 table.

The release check uses arbitrary cached key material and a shared deterministic 0xc2 verification predicate. It assumes identical common transaction checks, transaction-local initialization, and writes on successful disclosures. Turn 1090 tested the Python R2 implementation over the 4,368-transaction corpus. The induction result extends the reference-table model to arbitrary lengths. Matching a production validator's parsing, signature checks, and resource accounting to that model remains an implementation obligation. Independent Red-Team clearance remains open.

Turn 1091 isolated leaf-version handling with a SHA-256 preimage. Stock Core policy declined the reserved 0xc2 and 0xc4 witnesses in that fixture. The confirmed block included spends through all three tested leaf versions. This measures reserved-leaf policy and block acceptance. FE-1 signature enforcement requires an upgraded validator.

For SIT-BIP-0501 R4, Turn 1093 serialized a 3,069,318-byte proof of the two-compression BIP-32 master HMAC relation with 219 repetitions. Packed AND transcripts occupied 3,038,406 bytes. Five fresh verifier processes on one pinned core gave a median of 298.068285 ms for verification and 305.384583 ms including circuit construction and input I/O. The transcript binds a public payment-context digest. Turn 1074's funded BIP-86 spend used a 3,272,776-byte proof under a different statement. The R4 measurement supersedes its 3,070,420-byte layout estimate. Spend eligibility for this native fixture, formal zero knowledge, and quantum soundness remain open.
'''


def archive():
    original = DRAFT.read_bytes()
    addition = SECTION.encode('utf-8')
    if MARKER.encode() in original:
        if addition not in original:
            raise ValueError('Existing archive section differs. Preserve the editorial change for review.')
        candidate = original
    else:
        candidate = original + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
        path = Path(staged.name)
        staged.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as build:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(build) / 'draft-check.pdf')], cwd=ROOT, check=True)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Archival draft changed during compilation')
        if candidate != original:
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    checks = induction()
    replays = {
        'release_pq_frame_overhead_z3.py': replay('release_pq_frame_overhead_z3.py', external_frame),
        'release_ots_key_reference_scope_z3.py': replay('release_ots_key_reference_scope_z3.py', original_scope),
    }
    hashes = release_hashes()
    draft_hash = archive()
    print(json.dumps({'status': 'PASS', 'z3_version': z.get_version_string(), 'induction': checks, 'historical_replay_stdout_sha256': replays, 'public_pdf_sha256': hashes, 'compile_checked_draft_sha256': draft_hash, 'scope': 'Reference-table refinement under shared 0xc2 and common validation. Native implementation correspondence, block work, and independent veto clearance remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
