"""Verify the context-vector and cumulative-approval evidence before updating the archive."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

from z3 import If, Ints, Or, Solver, get_version_string, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
CONTEXT = Path('implementation/crypto/acvp_pure_signature_replay.py')
REPLAYS = (
    'implementation/formal/migration_destination_binding_z3.py',
    'implementation/formal/first_use_input_budget_z3.py',
    'implementation/formal/release_block_weight_archive_replay.py',
)
BEGIN = '// BEGIN release-editor context and cumulative approval evidence'
END = '// END release-editor context and cumulative approval evidence'
SECTION = '''== Signing contexts and cumulative wallet approval

Turn 307 replayed NIST external pure-mode signature-verification vectors. The native ML-DSA-44 provider accepted 3 published positives and rejected 12 negatives. All 3 positives had a nonempty context and failed verification when only the context changed. The native pure SLH-DSA-SHA2-128s path accepted 2 published positives and rejected 12 negatives across the wallet and provider. The wallet rejected 4 cases at its width check and submitted 10 to the provider. Both positive cases used nonempty contexts and failed after a context change. These results qualify the tested verification paths on these vectors. Qualification of a legacy SPHINCS+ provider requires a separate replay.

R6.12 defines the exposure of a signature in terms of the input value left uncommitted to approved payments. Turn 308 tested eight distinct inputs against one approval of 10,000 sat. Applying that cap independently to each signature admitted 80,000 sat of aggregate exposure. For one approval covering multiple coins, track each live outpoint across sessions and reserve the largest exposure of any signature released for that outpoint. Before releasing another signature, add only the increase in that maximum and require the total to fit the approval. Persist the reservation before handing out the signature. Spending a coin frees its reservation only while its earlier signatures remain unusable. A wallet that relies on chain state must account for a disconnect that makes the coin spendable again.

The accompanying Z3 check proves the reservation update preserves the cap from any valid ledger state, starting with an empty ledger. It assumes serialized updates, correctly computed per-outpoint exposures and a complete record of live signatures. Crash recovery, concurrent devices and chain rollback require wallet implementation tests. This rule governs signature release. All seven consensus hash types retain their R6.10 semantics.

Turn 306 defines the native adoption receipt for SIT-BIP-0002. It requires spend verdicts on all 77 published R6.11 cases from their transactions and witnesses, all 14 R6.10 digest cells, and detection of all 23 specified verifier mutations. The 12 held-out native digest matches in Turn 299 establish a separate result. The council recorded 4 of 5 approvals at Turn 309.
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prove_reservation():
    # rest sums every other live outpoint. The selected outpoint may be new (old = 0).
    rest, old, proposed, cap = Ints('rest old proposed cap')
    before = rest + old
    debit = If(proposed > old, proposed - old, 0)
    reserved = If(proposed > old, proposed, old)
    after = rest + reserved
    legal = [rest >= 0, old >= 0, proposed >= 0, before <= cap]
    allowed = debit <= cap - before
    cases = {
        'empty_ledger_cannot_exceed_nonnegative_cap': ([cap >= 0, 0 > cap], unsat),
        'increment_equals_change_in_distinct_outpoint_sum': (legal + [before + debit != after], unsat),
        'accepted_update_breaks_cap_or_loses_live_coverage': (legal + [allowed, Or(after > cap, reserved < old, reserved < proposed)], unsat),
        'increase_to_exact_cap_is_reachable': (legal + [allowed, proposed > old, after == cap, rest > 0], sat),
        'lower_repeat_at_full_cap_costs_zero': (legal + [before == cap, proposed < old, Or(debit != 0, after != before)], unsat),
        'one_sat_increase_at_full_cap_is_refused': (legal + [before == cap, proposed == old + 1, allowed], unsat),
    }
    results = {}
    for name, (constraints, expected) in cases.items():
        solver = Solver()
        solver.add(*constraints)
        actual = solver.check()
        require(actual == expected, f'{name}: expected {expected}, got {actual}')
        results[name] = str(actual)
    return results


def run_replay(root, relative, env):
    path = root / relative
    source = digest(path.read_bytes())
    result = subprocess.run([sys.executable, str(path)], cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=600)
    if result.returncode:
        tail = (result.stderr or result.stdout)[-2000:].decode(errors='replace')
        raise RuntimeError(f'{relative} exited {result.returncode}: {tail}')
    require(result.stdout.strip(), f'{relative} returned an empty receipt')
    return result.stdout, {'source_sha256': source, 'stdout_sha256': digest(result.stdout)}


def report_objects(raw):
    # The replay may print a JSON report followed by a human-readable PASS line.
    text = raw.decode()
    decoder = json.JSONDecoder()
    start = text.find('{')
    while start >= 0:
        try:
            obj, end = decoder.raw_decode(text, start)
        except ValueError:
            start = text.find('{', start + 1)
            continue
        yield obj
        start = text.find('{', end)


def suite_dicts(obj, suite):
    if isinstance(obj, dict):
        if suite in obj:
            yield obj[suite]
        for value in obj.values():
            yield from suite_dicts(value, suite)
    elif isinstance(obj, list):
        for value in obj:
            yield from suite_dicts(value, suite)


def verify_contexts(raw):
    reports = list(report_objects(raw))
    expected = [
        ('ML-DSA-sigVer-FIPS204', 'ML-DSA-44', '2a9b7fcbefdd8e69dd6fbe6b4abb7130d855e8429aaa6f4904385e68b7e63d3a', 3, 15, 0, [1312, 2420]),
        ('SLH-DSA-sigVer-FIPS205', 'SLH_DSA_PURE_SHA2_128S', '4e7beb1233e47baa0acdd36417c66c45811aa40a4e32ffdb1a35d93b13b289fb', 2, 10, 4, [32, 7856]),
    ]
    receipts = {}
    for suite, provider, prompt_hash, positives, submitted, gated, widths in expected:
        matches = [row for obj in reports for row in suite_dicts(obj, suite) if isinstance(row, dict) and row.get('prompt_sha256') == prompt_hash]
        require(len(matches) == 1, f'{suite}: missing or ambiguous Turn 307 prompt')
        row = matches[0]
        profiles = [p for p in row['profiles_tested'] if p['provider'] == provider and p['path'] == 'native pure']
        require(len(profiles) == 1, f'{provider}: missing or ambiguous native path')
        profile = profiles[0]
        counts = profile['counts']
        wanted = {'published_accept': positives, 'positive_nonempty_context': positives, 'changed_context_rejected': positives, 'published_reject': 12, 'submitted_to_provider': submitted}
        require(all(counts.get(k) == v for k, v in wanted.items()), f'{provider}: vector counts changed')
        require(counts.get('rejected_by_wallet_width_gate', 0) == gated, f'{provider}: width gate count changed')
        require(profile['failure_count'] == 0 and profile['positive_pk_sig_bytes'] == [widths], f'{provider}: verdict or width mismatch')
        receipts[provider] = {'prompt_sha256': prompt_hash, 'answers_sha256': row['answers_sha256'], 'counts': counts}
    return receipts


def candidate_bytes(original):
    section = (BEGIN + '\n' + SECTION.rstrip() + '\n' + END).encode()
    if BEGIN.encode() in original or END.encode() in original:
        require(original.count(BEGIN.encode()) == original.count(END.encode()) == 1 and section in original, 'existing archive section differs; review before editing')
        return original
    return original + b'\n\n' + section + b'\n'


def main():
    target = ROOT / DRAFT
    original = target.read_bytes()
    candidate = candidate_bytes(original)
    ledger = prove_reservation()
    env = dict(os.environ, SOURCE_DATE_EPOCH='1735689600', PYTHONDONTWRITEBYTECODE='1')
    env.pop('PYTHONOPTIMIZE', None)
    with tempfile.TemporaryDirectory(prefix='sitoshi-release-') as tmp:
        scratch = Path(tmp)
        for directory in ('implementation', 'benchmarks', 'specs'):
            shutil.copytree(ROOT / directory, scratch / directory, ignore=shutil.ignore_patterns('__pycache__', '.venv'))
        replay = {}
        for relative in REPLAYS:
            _, replay[relative] = run_replay(scratch, relative, env)
        output, replay[str(CONTEXT)] = run_replay(scratch, CONTEXT, env)
        profiles = verify_contexts(output)
        (scratch / DRAFT).write_bytes(candidate)
        pdf_hashes = []
        for name in ('first.pdf', 'second.pdf'):
            pdf = scratch / name
            subprocess.run(['typst', 'compile', '--root', str(scratch), str(scratch / DRAFT), str(pdf)], cwd=scratch, env=env, check=True, timeout=120)
            data = pdf.read_bytes()
            require(data.startswith(b'%PDF-') and data.rstrip().endswith(b'%%EOF'), 'incomplete private PDF')
            pdf_hashes.append(digest(data))
        require(pdf_hashes[0] == pdf_hashes[1], 'private PDF build hashes differ')
    require(target.read_bytes() == original, 'draft changed during verification')
    if candidate != original:
        with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as handle:
            staged = Path(handle.name)
        try:
            staged.write_bytes(candidate)
            staged.chmod(stat.S_IMODE(target.stat().st_mode))
            os.replace(staged, target)
        finally:
            staged.unlink(missing_ok=True)
    print(json.dumps({'draft': str(DRAFT), 'draft_sha256': digest(candidate), 'private_pdf_sha256': pdf_hashes, 'replays': replay, 'native_pure_vectors': profiles, 'reservation_proof': ledger, 'z3': get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()
