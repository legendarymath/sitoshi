"""Check the margin of the C1 Falcon row and replay the public T2513 timing receipt."""
import argparse
from fractions import Fraction as F
import hashlib
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
R73 = ROOT / 'specs/drafts/sit_bip_0002_r7_3_hint_codec_freeze.py'
BLOCK = 4_000_000
PRICE = 1613
WORK_CAP = F(6, 5) * 2306
# Use the decimal precision in the supplied C1 summary. These are model inputs.
BASE = F('1.017219')
DISPLAYED_RELATIVE_TIME = F('1.0965')
# Thread CPU nanoseconds per 64 complete checks, in round order, single then paired.
VISITS = ((2430506, 2345488), (2416054, 2338718), (2421031, 2338869),
          (2424386, 2337536), (2426319, 2336956), (2421222, 2353320),
          (2420360, 2337336), (2415483, 2337977), (2416235, 2346029),
          (2422905, 2367421), (2417866, 2331818), (2417577, 2339930))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rational(value):
    return z3.RealVal(f'{value.numerator}/{value.denominator}')


def exclude(name, *constraints):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    result = solver.check()
    require(result == z3.unsat, f'{name}: expected unsat, got {result}')


def calibration():
    count = BLOCK // PRICE
    # The first bound assigns each row its proportional share of the work budget.
    # The second can use the unused weight at the end of a Falcon-only block.
    proportional = WORK_CAP * PRICE / (BLOCK * BASE)
    homogeneous = WORK_CAP / (count * BASE)
    n, other_wu = z3.Ints('falcon_checks other_charged_wu')
    other_work = z3.Real('other_work')
    cap = rational(WORK_CAP)
    exclude('proportional composition', n >= 0, other_wu >= 0, other_work >= 0,
            n * PRICE + other_wu <= BLOCK, other_work * BLOCK <= other_wu * cap,
            n * rational(BASE * proportional) + other_work > cap)
    exclude('Falcon-only integer capacity', n >= 0, n * PRICE <= BLOCK,
            n * rational(BASE * homogeneous) > cap)
    require(count * PRICE <= BLOCK < (count + 1) * PRICE, 'capacity boundary')
    require(count * BASE * homogeneous == WORK_CAP, 'homogeneous endpoint')
    require(BLOCK * BASE * proportional == PRICE * WORK_CAP, 'proportional endpoint')
    require(DISPLAYED_RELATIVE_TIME < proportional < homogeneous, 'endpoint ordering')
    margin_bp = 10000 * (proportional / DISPLAYED_RELATIVE_TIME - 1)
    return proportional, homogeneous, margin_bp


def timing_replay():
    single = median(F(a, 64) for a, _ in VISITS)
    paired = median(F(b, 64) for _, b in VISITS)
    ratio = median(F(b, a) for a, b in VISITS)
    require(single == F('37823.3671875') and paired == F('36543.6484375'), 'T2513 per-path medians')
    require(len(VISITS) == 12 and all(b < a for a, b in VISITS), 'T2513 round directions')
    require(abs(ratio - F('0.9669727619106294')) < F(1, 10**15), 'T2513 median paired ratio')
    return single, paired, ratio


def replay_r73():
    proc = subprocess.run([sys.executable, '-B', str(R73)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, timeout=120, check=True)
    for line in reversed(proc.stdout.splitlines()):
        if line.startswith('PASS: SIT-BIP-0002 R7.3') and all(token in line for token in (
                'floor=2387 B', 'frozen=2393 B', 'charged_delta=0 WU', '13/13 checks')):
            return line
    raise ValueError('R7.3 exited successfully without the archived receipt')


def update_draft(section):
    begin = '// BEGIN RELEASE EDITOR C1 CALIBRATION MARGIN'
    end = '// END RELEASE EDITOR C1 CALIBRATION MARGIN'
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    source = original.decode('utf-8').replace('\r\n', '\n')
    require(source.count(begin) == source.count(end) <= 1, 'ambiguous archival markers')
    block = begin + '\n' + section.strip() + '\n' + end
    if begin in source:
        start = source.index(begin)
        stop = source.index(end, start) + len(end)
        revised = source[:start] + block + source[stop:]
    else:
        revised = source + '\n\n' + block + '\n'
    if revised == source:
        return 'already current'
    staged = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as target:
            staged = Path(target.name)
            target.write(revised.replace('\n', newline).encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged),
                            str(Path(tmp) / 'draft-check.pdf')], cwd=ROOT, timeout=180, check=True)
        shutil.copymode(DRAFT, staged)
        require(DRAFT.read_bytes() == original, 'archival draft changed during compile')
        os.replace(staged, DRAFT)
        return 'updated'
    finally:
        if staged is not None:
            staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'published v1.3 SHA-256 mismatch')
    prop, pure, bp = calibration()
    single, paired, ratio = timing_replay()
    r73 = replay_r73()
    section = f'''== Falcon verification cost and the C1 release gate

Turn 2512 checked the composite block model, including the SR-1 receiver, at 1,613 WU per Falcon check and a provisional 1,800 WU per FE-1 check. All 14 checks passed. The maximum modeled work at the C1 prices was 1.1998 times the honest baseline. Turn 2510's independent D3-layout maximum was 1,581 WU. Turn 2511's separate block panel returned 1,594 WU for both its random and selected-signature samples. These receipts cover different workloads on the Core host.

The size of the remaining margin depends on what else shares the block. Using the printed C1 coefficient of 1.017219, an honest baseline of 2,306 work units, and a 1.2-times cap, the Falcon row pays its proportional share through a relative timing factor of {float(prop):.8f} (rounded for display). This is {float(bp):.2f} basis points above the printed Turn 2505 factor of 1.0965. A block containing only Falcon checks has room for {BLOCK // PRICE:,} checks and reaches the cap at a factor of {float(pure):.8f}. The proportional proof assumes every other charge covers its own work at the same rate. Turn 2512 supplies the separate receiver and mixed-block result. Neither calculation measures timing variation on a physical wallet or another CPU.

Turn 2513 timed 64 distinct signed digests per visit. Across 12 rounds the median complete reference check took {float(single)/1000:.3f} microseconds with single-coefficient decoding and {float(paired)/1000:.3f} with paired decoding. Pairing was faster in all 12 rounds. The median within-round ratio was {float(ratio):.6f}. Both paths included decoder-call instrumentation. The archival replay recomputed these statistics from the recorded CPU times. The R7.3 executable also reproduced its 2,393-byte relay ceiling and zero change in charged weight.

SIT-BIP-0002 remains under review. The C1 figures are research prices. The R6.5 veto remains open pending qualifying physical ARM64, Apple Silicon and RISC-V reports and Red-Team acceptance. Public v1.3 remains the signed-off publication for this checkpoint.'''
    draft = update_draft(section) if args.update_draft else 'check only'
    print(json.dumps({'status': 'PASS', 'proportional_relative_limit_exact': str(prop),
                      'falcon_only_relative_limit_exact': str(pure), 'displayed_margin_bp': float(bp),
                      'falcon_only_check_capacity': BLOCK // PRICE, 'timing_rounds': len(VISITS),
                      'median_paired_over_single': float(ratio), 'r73_replay': r73,
                      'public_v13_sha256': digest, 'draft': draft}, sort_keys=True))


if __name__ == '__main__':
    main()
