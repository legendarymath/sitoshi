"""Replay the v1.0 release evidence and install its decision in the archival draft."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
PREVIOUS = 'Sitoshi-PQ-BTC-v0.9.pdf'
PREVIOUS_SHA = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
MARKER = '// sitoshi-v1-w33-disposition-receipt'
# The values are the six-decimal displays from the executed Turn 1923 ledger.
EXPECTED = {358: '0.191946', 376: '0.289971', 406: '0.383895', 421: '0.242939', 488: '1.188910'}
REPLAYS = (
    'implementation/formal/release_mldsa44_hint_reference_crossover_z3.py',
    'implementation/formal/release_sr1h_scalar_range_prefix_deficits_z3.py',
    'implementation/crypto/mldsa44_seed_restore_direct_ring_interop.py',
    'implementation/crypto/slh128s_seed_backup_xmss_root_interop.py',
)
LEDGER = 'implementation/redteam/community_t005_brake_disposition_ledger_w33.py'


def run(args):
    env = os.environ.copy()
    env.pop('PYTHONOPTIMIZE', None)
    result = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = result.stdout.decode('utf-8', errors='replace')
    if result.returncode:
        raise RuntimeError(f'{args} exited {result.returncode}\n{output[-4000:]}')
    return output


def check_previous_release():
    digest = hashlib.sha256((RELEASES / PREVIOUS).read_bytes()).hexdigest()
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines()
    if digest != PREVIOUS_SHA or not any(PREVIOUS in row and digest in row.lower() for row in manifest):
        raise ValueError('The public v0.9 PDF and its manifest must match the archived SHA-256')


def replay():
    output = run([sys.executable, LEDGER])
    observations = {}
    for shard, expected in EXPECTED.items():
        pattern = rf'\b{shard}: uncharged [^\r\n]*?\bW3\.3 ([0-9]+\.[0-9]+) claim\b'
        values = set(re.findall(pattern, output))
        if values != {expected}:
            raise ValueError(f'T-005 shard {shard}: expected {expected}, read {sorted(values)}')
        observations[shard] = expected
    for relative in REPLAYS:
        result = run([sys.executable, relative])
        if '/crypto/' in relative and not re.search(r'"status"\s*:\s*"PASS"', result):
            raise ValueError(f'{relative} returned without a passing benchmark receipt')
    return observations


def release_note(rows):
    cells = '\n'.join(f'  [{shard}], [{value}×],' for shard, value in sorted(rows.items()))
    return MARKER + '''
= v1.0 release decision

The council approved W3.3 with five votes. Turn 1911 withdrew the W3.3 veto. Turn 1923 resolved the five T-005 findings carried into release review. This decision supersedes earlier entries awaiting receipts for shards 406 and 421.

For SIT-BIP-0002, the per-check charges are 3,256 WU for ML-DSA-44, 1,446 WU for Falcon and 7,859 WU for SLH-DSA-SHA2-128s. The two server panels reviewed at Turn 1911 required 6,833 and 6,761 WU for SLH-DSA. The adopted charge leaves 1,026 WU above the larger measured floor. Those measurements apply to the tested host and layouts.

== Core dispositions for T-005

Each row gives the maximum normalized work in the Core model at that shard’s reported block weight. The unit is the model’s full-block honest-work reference. The five rows have different weight budgets. Turn 1923 also gives a 1.19971× bound at 4,000,000 WU for the modeled PQ checks, with ML-DSA-44 setting the limiting work density. This calculation uses the reference costs in the ledger. End-to-end verification times on other processors require measurements there.

#table(columns: (auto, auto), align: (left, right),
  table.header([T-005 shard], [Maximum normalized work]),
''' + cells + '''
)

== Wallet and verifier results

Four public ML-DSA-44 fixtures restored from 32-byte seeds reproduced the 1,312-byte public key and 2,560-byte expanded signing key byte for byte. Each restored key signed a payment digest that verified under the original public key (Turn 1920). Four SLH-DSA fixtures restored from 48-byte seeds reproduced the receiving keys and exact 7,856-byte deterministic payment signatures (Turn 1913). These tests cover raw key material on the measured liboqs build. Wallet metadata, device latency and physical leakage remain open.

Turn 1922 compared two scalar Falcon verifiers on the same signed 32-input sweeps. With 16 distinct keys, expanding each key on first use took a median paired 0.865875× the CPU time of expanding it on every input and was faster in all 18 pairs. With 32 distinct keys the ratio was 0.997534× and first-use expansion won 10 of 18 pairs. The first expansion was included in each sweep.

== Candidates outside the release rules

Turn 1917 withdrew the original MAYO-F1 timing interpretation. The Falcon-anchored MAYO-2 estimate was 781–782 WU, while the ML-DSA anchor gave 3,861 WU. Under the Falcon-anchored estimate, MAYO-2 won through nine distinct keys in a 32-input sweep. Its literal-byte advantage ended at six keys. The council has assigned MAYO-2 no consensus charge.

FE-1 remains under review. Turn 1924 verified the R6.5.3 profile check through 3,585 bytes. It rejected the test decoder with a change in slope after 1,484 bytes. A sparse profile relies on the stated bound between measured lengths. The passing gate tests the review procedure and leaves FE-1 admission open.
'''


def install(rows):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    note = release_note(rows)
    if MARKER in source:
        if source.count(MARKER) != 1 or note not in source:
            raise ValueError('A different v1.0 decision already occupies the release marker')
        candidate = original
    else:
        candidate = original + ('\n\n#pagebreak()\n' + note).encode('utf-8')
    # Keep the candidate beside the draft so relative Typst imports resolve identically.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'candidate.pdf'
            run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)])
            with pdf.open('rb') as document:
                if document.read(5) != b'%PDF-':
                    raise ValueError('Typst produced no readable PDF header')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('The archival draft changed during verification')
        if candidate != original:
            staged.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


if __name__ == '__main__':
    check_previous_release()
    rows = replay()
    draft_sha = install(rows)
    print(json.dumps({'status': 'PASS', 'shard_maxima_displayed': rows, 'passed_replays': REPLAYS, 'archival_source_sha256': draft_sha, 'previous_public_pdf_sha256': PREVIOUS_SHA}, sort_keys=True))
