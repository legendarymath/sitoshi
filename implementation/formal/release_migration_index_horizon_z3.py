"""Check the pre-connect migration index horizon and optionally archive the result."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIN_AGE, MAX_AGE = 144, 2016
BLOCK_WU = 4_000_000
MARKER = '// Release editor: migration index horizon, evidence through turn 262'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prove(name, constraints, expected):
    solver = z3.Solver()
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, f'{name}: expected {expected}, got {actual}')
    return str(actual)


def measure():
    # Size fixture only. The 34-byte script carries a 32-byte payload.
    script = bytes([0x6a, 32]) + bytes(range(32))
    serialized_output = bytes(8) + bytes([len(script)]) + script
    weight = 4 * len(serialized_output)
    per_block, slack = divmod(BLOCK_WU, weight)
    require((len(serialized_output), per_block) == (43, 23255), 'Turn 253 output bound differs')

    # At candidate height h, the latest confirmed block has height h-1.
    ages = range(1, MAX_AGE + 1)
    mature = sum(MIN_AGE <= age <= MAX_AGE for age in ages)
    young = sum(age < MIN_AGE for age in ages)
    require(mature + young == MAX_AGE, 'retained heights must partition exactly')
    retained = per_block * MAX_AGE
    require(retained == 46882080, 'Turn 253 retention bound differs')

    h, c, n = z3.Ints('candidate_height commitment_height output_count')
    def eligible(height):
        return z3.And(height - MAX_AGE <= c, c <= height - MIN_AGE)

    # Prove the contribution of one occurrence. Summing occurrences preserves
    # multiplicity even when identical commitments appear at different heights.
    before = z3.If(eligible(h), 1, 0)
    after = z3.If(eligible(h + 1), 1, 0)
    enters = z3.If(c == h + 1 - MIN_AGE, 1, 0)
    expires = z3.If(c == h - MAX_AGE, 1, 0)
    proofs = {
        'eligible_recurrence_counterexample': prove('one-block update', [h >= 0, c >= 0, after != before + enters - expires], z3.unsat),
        'carrier_ceiling_feasible_in_output_only_model': prove('exact capacity', [n == per_block, n * weight <= BLOCK_WU], z3.sat),
        'larger_carrier_count': prove('larger capacity', [n > per_block, n * weight <= BLOCK_WU], z3.unsat),
    }
    for age, expected in [(143, z3.unsat), (144, z3.sat), (2016, z3.sat), (2017, z3.unsat)]:
        proofs[f'eligible_at_age_{age}'] = prove(f'age {age}', [c >= 0, h - c == age, eligible(h)], expected)
    return dict(output_bytes=len(serialized_output), per_block=per_block, unused_output_only_wu=slack,
                mature_heights=mature, young_heights=young, mature_records=mature * per_block,
                young_records=young * per_block, retained_records=retained, proofs=proofs)


def replay(filename, required_text):
    source = ROOT / 'implementation/formal' / filename
    result = subprocess.run([sys.executable, str(source)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    require(result.returncode == 0 and required_text in result.stdout,
            f'{filename} missing passing receipt: {result.stdout[-1600:]}')
    return {'file': filename, 'source_sha256': digest(source.read_bytes()), 'exit_code': result.returncode}


def amendment(m):
    return f'''{MARKER}
== Migration commitments at a block boundary

Turn 255 verified that a commitment can authorize an opening at ages 144 through 2,016 blocks inclusive. A validator checking a candidate block at height $h$ consults confirmed heights from $h - 2016$ through $h - 144$. On advancing one block, height $h - 2016$ expires and height $h - 143$ becomes eligible. The release check proves this update for each occurrence of a commitment, including repeated commitments.

At the full horizon, {m['mature_heights']:,} confirmed heights are eligible and {m['young_heights']:,} younger heights still need retention. A serialized 43-byte output costs 172 weight units. Applying the Turn 253 output-only ceiling of {m['per_block']:,} records per block gives at most {m['mature_records']:,} eligible records and {m['young_records']:,} younger records. Both draw on the same {m['retained_records']:,}-record allowance. Transaction overhead reduces achievable occupancy. An implementation's peak memory also depends on its record layout, lookup structure and undo storage.

Migration remained under review at turn 262. Turn 259 tested an economic model for a committed fee anchor. Package relay and replacement still needed a regtest receipt. Turn 261 reverted before completing its canonical vectors. The height calculation here applies to the verified Turn 255 maturity rule.
'''


def archive(m, install):
    original = DRAFT.read_bytes()
    addition = amendment(m).encode('utf-8')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and addition in original,
                'existing archival section differs; preserve it for review')
        candidate = original
    else:
        candidate = original + b'\n\n' + addition
    # Keep the temporary source beside the draft so relative imports resolve.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        stage = Path(handle.name)
        handle.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as out:
            pdf = Path(out) / 'private-proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)],
                           cwd=ROOT, check=True, timeout=150)
            rendered = pdf.read_bytes()
            require(rendered.startswith(b'%PDF-'), 'private render missing PDF signature')
        require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'archived v0.1 digest differs')
        require(DRAFT.read_bytes() == original, 'draft changed during render')
        if install and candidate != original:
            os.chmod(stage, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(stage, DRAFT)
        return {'candidate_source_sha256': digest(candidate), 'private_render_sha256': digest(rendered),
                'v01_pdf_sha256': PUBLIC_SHA, 'installed': install and DRAFT.read_bytes() == candidate}
    finally:
        if stage.exists():
            stage.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    metrics = measure()
    print(json.dumps({'horizon': metrics, 'z3': z3.get_version_string()}, sort_keys=True), flush=True)
    replays = [replay('migration_destination_binding_z3.py', 'different_destination'),
               replay('first_use_input_budget_z3.py', 'all_inputs_can_fund_full_debit')]
    print(json.dumps({'existing_proposal_and_sitoshi_replays': replays}), flush=True)
    print(json.dumps(archive(metrics, args.update_draft), sort_keys=True), flush=True)
    print('PASS migration retention partition, inclusive boundaries, formal replays and private render')


if __name__ == '__main__':
    main()
