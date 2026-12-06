"""Replay Falcon F4 and FE-1 R6.9 and check how residual block weight is priced.

Default mode verifies without editing. --update-draft also compiles a candidate
archival draft and installs its source after all checks pass. No timing rerun.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
PANEL = ROOT / 'implementation/consensus/falcon512_portable_prefix_payment_panel.py'
PANEL_SHA = '15647d41e4d4324ed4829f8f7f03a4b38754980c1d7462f6efdd9122df3719a5'
F4 = 'specs/drafts/sit_bip_0002_fn_dsa_f4_verifier_schedule_envelope.py'
R69 = 'specs/drafts/sit_bip_0304_r6_9_fe1_charge_of_record_freeze.py'
BLOCK = 4_000_000
LIMIT = F(13836, 5)
FALCON = 1468
FE = 1636
ALPHA = F(3459, 5_000_000)
SR_RESERVE = 2_560_000
SR_MIN_CARRIER = 2_563_861
# Block weights and printed ratios in the supplied T-005 digest. These are
# report metadata. A model comparison supplies no execution trace for a shard.
REPORTS = {354: (3200000, '1100.8310750959613'), 443: (2560000, '82.83063649898558'), 414: (1280000, '51507796.33698228'), 524: (40145, '4181.492353233337'), 396: (750000, '62.5')}
BEGIN = '// BEGIN release-falcon-residual-and-fe1-record'
END = '// END release-falcon-residual-and-fe1-record'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(rel, expected):
    path = ROOT / rel
    before = sha(path)
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=60)
    output = result.stdout + '\n' + result.stderr
    require(result.returncode == 0, f'{rel} exited {result.returncode}: {output[-1800:]}')
    require(sha(path) == before, f'{rel} changed during replay')
    for name, verdict in expected.items():
        pattern = r'''['"]''' + re.escape(name) + r'''['"]\s*:\s*['"]''' + verdict + r'''['"]'''
        require(re.search(pattern, output) is not None, f'{rel} did not report {name}={verdict}')
    return {'source': rel, 'sha256': before, 'verified_solver_results': expected}


def q(value):
    value = F(value)
    return z3.RealVal(f'{value.numerator}/{value.denominator}')


def prove(name, *constraints):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    result = solver.check()
    require(result == z3.unsat, f'{name}: expected unsat, got {result}')
    return str(result)


def check_models():
    count, residual = divmod(BLOCK, FALCON)
    homogeneous = LIMIT / count
    mixed = LIMIT * FALCON / BLOCK
    trigger = mixed - 1
    require((count, residual) == (2724, 1168), 'Falcon packing drift')
    require(trigger == F(19453, 1250000), 'R6.9 trigger normalization drift')
    require(homogeneous - mixed == LIMIT * residual / (BLOCK * count), 'residual identity failed')
    # A fully priced residual consumes exactly the gap between the two budgets.
    require(count * mixed + residual * LIMIT / BLOCK == LIMIT, 'mixed endpoint not tight')
    fe_work = 1602 + F(3, 2) * trigger / ALPHA
    require(FE - 1 < fe_work <= FE, 'FE-1 ceiling disagrees with R6.9')

    n, filler = z3.Ints('falcon_count filler_wu')
    other_time = z3.Real('other_time_in_falcon_checks')
    safe = {'falcon_only_bound': prove('homogeneous', n >= 0, n * FALCON <= BLOCK, n * q(homogeneous) > q(LIMIT)),
            'falcon_with_priced_residual': prove('mixed', n >= 0, filler >= 0, n * FALCON + filler <= BLOCK, other_time <= filler * q(LIMIT / BLOCK), n * q(mixed) + other_time > q(LIMIT))}

    # Work below is in WU-equivalents. R6.9 supplies the FE-1 term. R10.5
    # supplies the per-carrier reserve. The remaining work must be metered by
    # its own rule. The carrier minimum is an independent fit test, so its
    # transaction bytes are never subtracted a second time from the budget.
    fe, sr, rest = z3.Ints('fe_count sr_carriers other_charged_wu')
    actual_rest, actual_sr = z3.Reals('other_work_wueq sr_work_wueq')
    work = fe * q(fe_work) + actual_rest + actual_sr
    report_results = {}
    for shard, (weight, printed_ratio) in REPORTS.items():
        conditions = [fe >= 0, sr >= 0, rest >= 0, FE * fe + SR_RESERVE * sr + rest <= weight, SR_MIN_CARRIER * sr <= weight, actual_rest >= 0, actual_rest <= rest, actual_sr >= 0, actual_sr <= SR_RESERVE * sr]
        safe[f'shard_{shard}_proportional_ceiling'] = prove(f'shard {shard}', *conditions, work > weight)
        ceiling = F(6 * weight, 5 * BLOCK)
        require(F(printed_ratio) > ceiling, f'shard {shard} comparison changed')
        report_results[shard] = {'weight': weight, 'reported_ratio': printed_ratio, 'conditional_ceiling': str(ceiling), 'carrier_weight_permits_one': weight >= SR_MIN_CARRIER}
    require([s for s, row in report_results.items() if row['carrier_weight_permits_one']] == [354], 'carrier fit drift')
    return {'falcon_checks': count, 'residual_wu': residual, 'falcon_only_factor': str(homogeneous), 'mixed_factor': str(mixed), 'fe1_charge': FE, 'fe1_modeled_wu_equivalent': str(fe_work), 'community_reports': report_results, 'z3': safe}


SECTION = '''= Falcon verification margins and the current FE-1 charge

At 1,468 WU per stock Falcon check, 2,724 checks occupy 3,998,832 WU. Turn 2067 divides the allowance of 2,767.2 check-equivalents by 2,724, giving 1.5859% headroom for a Falcon-only block. If other checks fill the remaining 1,168 WU and use their full proportional allowance, each Falcon check has 1.55624% headroom. This second figure assumes the other work is correctly priced. Both figures use the same reference verifier.

Turn 2057 measured the complete verifier on 192 signed payment digests. Relative to a one-block initial SHAKE read, the paired medians were 0.997079 for eight blocks, 1.009160 for nine, and 1.038887 for ten. Eight blocks won 23 of 24 rounds. F4 admits the one- and eight-block schedules on its tested model. Nine blocks exceed the allowance when F4 includes its derived grinding term. Ten exceed it on schedule time alone. These are host measurements. Qualification on other architectures remains open.

For FE-1 tapleaf 0xc4, apply the R6.9 charge of 1,636 WU. The earlier five-report G3 calculation at 1,625 WU documents a historical conformance threshold. Current report comparisons use the 1.5-times trigger reserve and round the resulting FE-1 work up to 1,636 WU. Under the modeled charge for every component, all five T-005 reported ratios exceed their weight-specific ceilings. Only shard 354 has enough weight for the smallest SR-1 carrier. These comparisons classify the submitted numbers under the model. They do not establish what code each community submission executed.

Turn 2059 recorded both price and port gate decisions. Turn 2064 subsequently found that the jobs shared 16 physical cores. Across the idle and loaded arms, Red-Team reported 1.3230% and 1.6388%, respectively, against the 1.55624% trigger. The SMT finding remains open. The static pricing replay supplies no independent timing or physical-core isolation evidence.
'''


def update_draft():
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    block = (BEGIN + '\n' + SECTION + END).replace('\n', newline).encode('utf-8')
    start, stop = BEGIN.encode(), END.encode()
    require(original.count(start) == original.count(stop) <= 1, 'ambiguous archive markers')
    if start in original:
        a, b = original.index(start), original.index(stop)
        require(a < b, 'reversed archive markers')
        candidate = original[:a] + block + original[b + len(stop):]
    else:
        candidate = original + (newline * 2).encode() + block + newline.encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as src:
        tmp = Path(src.name)
    try:
        tmp.write_bytes(candidate)
        os.chmod(tmp, DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as out:
            pdf = Path(out) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp), str(pdf)], cwd=ROOT, check=True, timeout=90)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compilation produced no PDF')
        require(DRAFT.read_bytes() == original, 'draft changed during verification; retry against the new source')
        require(sha(PUBLIC) == PUBLIC_SHA, 'published artifact changed during verification')
        if candidate == original:
            return 'already current; compiled'
        os.replace(tmp, DRAFT)
        return 'updated and compiled'
    finally:
        if tmp.exists():
            tmp.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(sha(PUBLIC) == PUBLIC_SHA, 'public v1.1 SHA-256 mismatch')
    require(sha(PANEL) == PANEL_SHA, 'Turn 2057 benchmark source mismatch')
    receipts = [replay(F4, {'Z1_ref_no_grind': 'unsat', 'Z2_ref_grind': 'unsat', 'Z3_8blk_grind': 'unsat', 'Z4_9blk_grind': 'sat', 'Z5_10blk_no_grind': 'sat'}), replay(R69, {'Z1_mixed_1636': 'unsat', 'Z2_fe_only_1635': 'sat', 'Z3_fe_only_1636': 'unsat'})]
    models = check_models()
    for receipt in receipts:
        require(sha(ROOT / receipt['source']) == receipt['sha256'], 'replayed source changed')
    archive = update_draft() if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'models': models, 'decision_replays': receipts, 'timings_remeasured': False, 'smt_finding': 'OPEN', 'archive': archive, 'public_v1_1_sha256': PUBLIC_SHA}, sort_keys=True))


if __name__ == '__main__':
    main()
