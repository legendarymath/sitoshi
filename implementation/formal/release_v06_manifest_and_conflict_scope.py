'''Reconcile the v0.5 archive and verify the scope of the v0.6 wallet fee evidence.'''
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

from z3 import And, Bool, If, Int, Or, Solver, Xor, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
RELEASES = ROOT / 'specs/releases'
MANIFEST = RELEASES / 'SHA256SUMS.txt'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
V05 = 'Sitoshi-PQ-BTC-v0.5.pdf'
# These four complete bindings were printed by the Turn 730 verifier.
PRIOR = {
    'Sitoshi-PQ-BTC-v0.1.pdf': '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018',
    'Sitoshi-PQ-BTC-v0.2.pdf': 'ad9530ed54ec755652e774a51a1c9d74ef3d34350e0fecfb1ea1b27775430e10',
    'Sitoshi-PQ-BTC-v0.3.pdf': '68fb7f283bfe5d85efb4c7e6cef1098a1c501030f34d3e9edddb1431585a70de',
    'Sitoshi-PQ-BTC-v0.4.pdf': 'a007549d3a7e4404e0aaf2657e11b811fb5f5e9bbe91a65c0a5ee16764a8d3a4',
}
MARKER = '// Release editor: v0.6 peer observations, turns 721-729'
NOTE = '''// Release editor: v0.6 peer observations, turns 721-729
== Where a sweep fee quote applies

SIT-BIP-0102 R5.4 governs spending. The replacement-fee display helps a signer review a proposed fee against the user's approved cap. Turn 706 reproduced the published v0.5 quote in six wallet cases. Turns 715 and 716 identified two limits on that result. Raising a peer's incremental relay rate from 1,000 to 1,001 sat/kvB raised one threshold from 2,111 to 2,112 sat. At a mempool floor of 5,000 sat/kvB, a growing sweep quoted at 1,837 sat required 1,995 sat.

In Turn 721, the original sweep had one 111 vB child paying 2,462 sat. Replacing the pair with a 399 vB sweep required 3,199 sat at the low floor and 3,591 sat at 9,000 sat/kvB. Including the child's fee alone left a 392 sat shortfall on the congested peer. Turn 727's candidate quoted 4,389 sat in both growing-sweep cases. Core 28 admitted that quote in both cases, with a 798 sat margin in the congested case. The signer still needs the user's authorization for the fee it will sign.

The identity of the payments being replaced also matters. In Turn 724 the same signed sweep needed 399 sat before the peer received the original and 1,837 sat afterward. In Turn 728 the original's descendant count remained one, counting itself, while a second payment spent an added input. The six-input lookup then returned two distinct spenders. Turn 729 withheld the single-conflict display in that state. A wallet using Turn 727's single-conflict calculation must check the spender of every proposed input at the receiving peer. The calculation also depends on that peer's fee settings and the fees and size of the original's descendants. A read describes one peer at the time of review.

== P2MR deposit recovery

Turn 719 distinguished Taproot and P2MR deposits with the same 32-byte payload by matching the complete output script after a branch change. Turn 725 separately recovered every membership path for balanced trees of two, four and eight distinct known leaves. In the eight-leaf fixture a 10-byte layout record over stable inventory indices replaced a search over 40,320 orders. Recovery from that record requires the corresponding leaf inventory.
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def append_record(original, text):
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    separator = b'' if not original or original.endswith(b'\n') else newline
    return original + separator + text.encode('utf-8').replace(b'\n', newline)


def manifest_candidate(original):
    records = {}
    for line in original.decode('ascii').splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r'([0-9a-fA-F]{64}) [ *](Sitoshi-PQ-BTC-v[0-9]+\.[0-9]+\.pdf)', line)
        require(match is not None, f'Unrecognized release manifest line: {line!r}')
        digest, name = match.groups()
        require(name not in records, f'Duplicate release binding: {name}')
        records[name] = digest.lower()
    for name, digest in PRIOR.items():
        require(records.get(name) == digest, f'Prior release binding changed: {name}')
    pdf = (RELEASES / V05).read_bytes()
    actual = hashlib.sha256(pdf).hexdigest()
    require(len(pdf) == 466032 and actual.startswith('a2b4eecabc56'), 'v0.5 bytes disagree with published size or digest prefix')
    if V05 in records:
        require(records[V05] == actual, 'Existing full v0.5 checksum disagrees with PDF; preserving both for review')
        candidate, source = original, 'matched existing full manifest digest'
    else:
        candidate = append_record(original, f'{actual}  {V05}\n')
        source = 'full digest computed from archived PDF; historical checks available here are size and digest prefix'
    # Independently hash the files with the standard public download verification command.
    checked = subprocess.run(['sha256sum', '--check', '--strict', '-'], cwd=RELEASES, input=candidate, stdout=subprocess.PIPE, check=True)
    return candidate, {'file': V05, 'bytes': len(pdf), 'sha256': actual, 'binding_source': source, 'checks': checked.stdout.decode().splitlines()}


def fee_receipt():
    # Turn 721's single direct conflict. All sampled rates here produce integral fees.
    original_fee, original_vb = 338, 169
    package_fee, package_vb = original_fee + 2462, original_vb + 111
    q = 1000 * original_fee // original_vb
    q_package = 1000 * package_fee // package_vb
    rows = []
    for floor, size, observed, candidate in [(1000, 169, 2969, 2969), (1000, 399, 3199, 4389), (9000, 169, 2969, 2969), (9000, 399, 3591, 4389)]:
        package_plus_increment = package_fee + size
        strict_rate = ((q + 1) * size + 999) // 1000
        required = max(package_plus_increment, strict_rate, floor * size // 1000)
        quote = max(package_plus_increment, strict_rate, ((max(q, q_package) + 1000) * size + 999) // 1000)
        require((required, quote) == (observed, candidate), f'Fee receipt mismatch at {floor} sat/kvB, {size} vB')
        rows.append({'floor_sat_per_kvb': floor, 'replacement_vb': size, 'core_minimum_sat': required, 'candidate_sat': quote})
    return rows


def conflict_proof():
    # Turn 728 shape. Two original inputs already conflict. Each of four added
    # inputs can have a different spender. Zero means free, one means original.
    owners = [1, 1] + [Int(f'spender_{i}') for i in range(2, 6)]
    unspent = [Bool(f'chain_unspent_{i}') for i in range(6)]
    solver = Solver()
    solver.add(*(owner >= 0 for owner in owners[2:]))
    # A streaming implementation can discard each input after updating these flags.
    saw_original, blocked = False, False
    for owner, available in zip(owners, unspent):
        saw_original = Or(saw_original, owner == 1)
        blocked = Or(blocked, owner > 1, ~available)
    stream_ok = And(saw_original, ~blocked)
    # Independent specification: every chain coin exists and every occupied
    # input names the original. Presence is guaranteed by the two fixed inputs.
    exact_scope = And(*unspent, *(Or(owner == 0, owner == 1) for owner in owners))
    solver.push()
    solver.add(Xor(stream_ok, exact_scope))
    require(solver.check() == unsat, 'Six-input streaming scope diverges from the full-input rule')
    solver.pop()
    # Keep all six coins chain-unspent. One extra mempool spender must defeat
    # an original-only check even when the original itself has no descendants.
    solver.add(*unspent, sum(If(owner > 1, 1, 0) for owner in owners[2:]) == 1, ~stream_ok)
    require(solver.check() == sat, 'Missing second-conflict control')
    model = solver.model()
    return {'scope_disagreement': 'unsat', 'second_conflict_control': 'sat', 'added_input_spender_classes': [model.eval(owner).as_long() for owner in owners[2:]], 'scope': 'six inputs at one fixed peer snapshot; conflict identity and chain availability only'}


def draft_candidate(before):
    existing = before.decode('utf-8').replace('\r\n', '\n')
    if MARKER in existing:
        require(existing.count(MARKER) == 1 and NOTE in existing, 'Draft already has a different peer-observations section')
        return before
    return append_record(before, '\n' + NOTE)


def check_typst(candidate):
    # Use a sibling source so all relative includes resolve as in the working draft.
    with tempfile.TemporaryDirectory() as output:
        with tempfile.NamedTemporaryFile(suffix='.typ', dir=DRAFT.parent, delete=False) as handle:
            source = Path(handle.name)
        try:
            source.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(output) / 'private-check.pdf')], cwd=ROOT, check=True)
        finally:
            source.unlink(missing_ok=True)


def install(path, before, after):
    require(path.read_bytes() == before, f'Concurrent edit to {path.name}; preserving it')
    if before == after:
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(after)
        staged.chmod(stat.S_IMODE(path.stat().st_mode))
        os.replace(staged, path)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true', help='install verified manifest and working-draft edits')
    args = parser.parse_args()
    before_manifest, before_draft = MANIFEST.read_bytes(), DRAFT.read_bytes()
    manifest, publication = manifest_candidate(before_manifest)
    draft = draft_candidate(before_draft)
    external = 'implementation/formal/migration_destination_binding_z3.py'
    subprocess.run([sys.executable, external], cwd=ROOT, check=True)
    fees, scope = fee_receipt(), conflict_proof()
    check_typst(draft)
    if args.apply:
        install(MANIFEST, before_manifest, manifest)
        install(DRAFT, before_draft, draft)
    require(MANIFEST.read_bytes() == manifest and DRAFT.read_bytes() == draft, 'Verified edits await --apply')
    replay_manifest, replay = manifest_candidate(MANIFEST.read_bytes())
    require(replay_manifest == manifest and replay['sha256'] == publication['sha256'], 'Manifest replay did not converge')
    require(draft_candidate(DRAFT.read_bytes()) == draft, 'Draft replay did not converge')
    print(json.dumps({'result': 'PASS', 'publication': publication, 'external_z3_exit_0': external, 'turn_721_and_727': fees, 'original_z3': scope, 'draft': str(DRAFT.relative_to(ROOT)), 'public_pdf_created': False}, sort_keys=True))


if __name__ == '__main__':
    main()
