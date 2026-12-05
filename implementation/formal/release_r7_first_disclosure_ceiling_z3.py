"""Verify the ML-DSA input ceilings for the Turn 58 framing and Turn 115 prices."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_DIGEST = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
BUDGET = 3995672  # Turn 106 comparison budget, available here for modeled inputs.
REFERENCE_WU = 2658  # Turn 58 three-item ML-DSA reference.
KEY_BYTES = 1312
MARKER = '// release-r7-first-disclosure-ceiling-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def compact_size_width(value):
    if not 0 <= value < 2**64:
        raise ValueError(value)
    return 1 if value < 253 else 3 if value <= 65535 else 5 if value <= 2**32 - 1 else 9


def proof(label, expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'{label}: expected {expected}, got {result}')
    return str(result)


def check_revision(name, floor, published_reference_count):
    key_field = compact_size_width(KEY_BYTES) + KEY_BYTES
    full = max(REFERENCE_WU + key_field, floor)
    ref = max(REFERENCE_WU, floor)
    require(BUDGET // ref == published_reference_count, f'{name} reference benchmark mismatch')
    premium = full - ref
    require(premium > 0, 'model requires a positive disclosure premium')

    # Each group is one enrolled key in one transaction. A group has at least
    # one full input. Separate transactions using the same key start new groups.
    disclosures, references, groups = z3.Ints('disclosures references groups')
    inputs = disclosures + references
    charged = full * disclosures + ref * references
    wallet = [groups >= 1, disclosures >= groups, references >= 0]
    cap = (BUDGET - premium) // ref
    group_cap = min(cap, (BUDGET - cap * ref) // premium)
    require(group_cap >= 1, 'budget cannot hold the first disclosure')
    checks = {
        'wallet_above_input_ceiling': proof('wallet upper bound', z3.unsat, *wallet, charged <= BUDGET, inputs > cap),
        'one_group_at_ceiling': proof('one disclosed key', z3.sat, *wallet, groups == 1, disclosures == 1, inputs == cap, charged <= BUDGET),
        'max_groups_at_ceiling': proof('group endpoint', z3.sat, *wallet, groups == group_cap, disclosures == groups, inputs == cap, charged <= BUDGET),
        'more_groups_at_ceiling': proof('group upper bound', z3.unsat, *wallet, groups > group_cap, inputs == cap, charged <= BUDGET),
        'insufficient_budget_for_group_minimum': proof('minimum weight for fixed input and group counts', z3.unsat, *wallet, charged < inputs * ref + groups * premium),
        'each_group_disclosed_once_attains_minimum': proof('tight minimum', z3.unsat, *wallet, disclosures == groups, charged != inputs * ref + groups * premium),
    }
    # Independent enumeration uses full and reference item prices directly.
    best = max(d + (BUDGET - d * full) // ref for d in range(1, BUDGET // full + 1))
    endpoint = max(d for d in range(1, best + 1) if d * full + (best - d) * ref <= BUDGET)
    require((cap, group_cap) == (best, endpoint), f'{name} enumeration disagrees with solver bounds')
    return {'reference_WU': ref, 'disclosure_WU': full, 'premium_WU': premium,
            'reference_only_count': published_reference_count, 'wallet_input_ceiling': cap,
            'max_tx_key_groups_at_ceiling': group_cap,
            'one_group_weight_at_ceiling_WU': full + (cap - 1) * ref,
            'one_group_next_input_excess_WU': full + cap * ref - BUDGET, 'z3': checks}


def replay_migration(directory):
    # Run the existing external migration proofs in a disposable repository layout.
    # This also isolates any benchmark JSON the original scripts write by default.
    formal = directory / 'implementation/formal'
    shutil.copytree(ROOT / 'implementation/formal', formal, ignore=shutil.ignore_patterns('__pycache__'))
    (directory / 'benchmarks').mkdir()
    receipts = {}
    for name in ('migration_race_z3.py', 'migration_destination_binding_z3.py'):
        run = subprocess.run([sys.executable, str(formal / name)], cwd=directory,
                             capture_output=True, text=True, timeout=120)
        require(run.returncode == 0, f'{name} failed\n{run.stdout[-1500:]}\n{run.stderr[-1500:]}')
        receipts[name] = {'exit_code': run.returncode, 'stdout_sha256': hashlib.sha256(run.stdout.encode()).hexdigest(),
                          'result_tail': run.stdout.strip()[-650:]}
    return receipts


def archive_text(r68, r7):
    return f'''{MARKER}
== ML-DSA key disclosure under R6.8 and R7
Turn 115 measured R7 check floors of 266 WU for ML-DSA-44, 551 WU for Falcon-padded-512 and 6,721 WU for SLH-DSA-SHA2-128s. It reported a host-calibrated margin of 8.484. R7 remains under review.

Under the Turn 58 framing, a reference input weighs {REFERENCE_WU:,} WU. Full disclosure adds the {KEY_BYTES:,}-byte key and its three-byte length. R6.8 charges {r68['reference_WU']:,} WU for the reference and {r68['disclosure_WU']:,} WU for disclosure. R7 charges {r7['reference_WU']:,} and {r7['disclosure_WU']:,} WU respectively.

In the {BUDGET:,} WU input budget from Turn 106, the reference-only arithmetic gives {r68['reference_only_count']:,} inputs under R6.8 and {r7['reference_only_count']:,} under R7. Requiring at least one disclosure brings those ceilings to {r68['wallet_input_ceiling']:,} and {r7['wallet_input_ceiling']:,}. At the R7 ceiling, at most {r7['max_tx_key_groups_at_ceiling']} transaction–key pairs fit. Using the same key in a second transaction incurs a second disclosure. With one key in one transaction, the next R7 input exceeds the budget by {r7['one_group_next_input_excess_WU']:,} WU.

Each modeled input performs one ML-DSA check and uses the cited input framing. Z3 checked the upper bounds, and integer enumeration reproduced the endpoints. The budget covers input charges only. Outputs, transaction overhead, and transport policy must be accounted for separately when constructing a payment or block.
'''


def render_and_record(section, directory, record):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    section = section.strip()
    existing = text.replace('\r\n', '\n')
    require(MARKER not in existing or (existing.count(MARKER) == 1 and section in existing), 'existing archival entry differs; review before replacing it')
    candidate = original if MARKER in existing else original.rstrip(b'\r\n') + b'\n\n' + section.encode('utf-8') + b'\n'
    fd, path = tempfile.mkstemp(prefix='release-r7-', suffix='.typ', dir=DRAFT.parent)
    source = Path(path)
    try:
        with os.fdopen(fd, 'wb') as staged:
            staged.write(candidate)
        rendered = directory / 'archival-preview.pdf'
        if shutil.which('typst'):
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(rendered)], check=True, timeout=120)
        else:
            import typst
            typst.compile(str(source), output=str(rendered), root=str(ROOT))
        pdf = rendered.read_bytes()
        require(pdf.startswith(b'%PDF-') and b'%%EOF' in pdf[-1024:], 'archival render incomplete')
        require(DRAFT.read_bytes() == original, 'archival source changed during verification')
        if record and candidate != original:
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
        if record:
            require(DRAFT.read_bytes() == candidate, 'recorded source differs from rendered source')
        return {'rendered_source_sha256': hashlib.sha256(candidate).hexdigest(), 'archival_entry_recorded': record}
    finally:
        if source.exists():
            source.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public_digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(public_digest == PUBLIC_DIGEST, 'public v0.1 digest mismatch')
    require(compact_size_width(KEY_BYTES) == 3, 'incorrect key field width')
    r68 = check_revision('R6.8', 3256, 1227)
    r7 = check_revision('R7', 266, 1503)
    require(r68['premium_WU'] == 717 and r7['premium_WU'] == 1315, 'Turn 58 framing mismatch')
    with tempfile.TemporaryDirectory() as scratch:
        directory = Path(scratch)
        migration = replay_migration(directory)
        archive = render_and_record(archive_text(r68, r7), directory, args.record)
    print(json.dumps({'z3_version': z3.get_version_string(), 'input_budget_WU': BUDGET, 'r68': r68, 'r7': r7,
                      'external_migration_replays': migration, 'public_v01_sha256': public_digest, 'archive': archive}, indent=2))
    print('PASS reference benchmark reproduction, first-disclosure bounds, migration replays and archival render')


if __name__ == '__main__':
    main()
