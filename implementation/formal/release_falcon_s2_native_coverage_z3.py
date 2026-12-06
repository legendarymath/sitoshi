"""Replay the published S2 timing rows and the independent R6.10.1 price check."""
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

from z3 import Ints, RealVal, Solver, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
HANDOFF = ROOT / 'specs/drafts/sit_bip_0304_r6_10_1_fe1_1641_record_handoff.py'
RELEASES = ROOT / 'specs/releases'
PUBLIC = RELEASES / 'Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_HASH = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'

# Transcribed from the seven numbered rows and the capability line of T2082 stdout.
# The K label identifies an arm. The separate native flag records its implementation.
ROWS = (('A', '1.32709'), ('N', '1.62982'), ('K', '1.63165'),
        ('D', '1.61409'), ('N', '1.62926'), ('K', '1.63498'), ('A', '1.32477'))
NATIVE_FLAGS = {'N': True, 'K': False}
ARCHIVED_MAX_PCT = F('1.63978')
HALF_LAST_DIGIT_PCT = F('0.000005')
WEIGHT = 4_000_000
ALPHA = F(3459, 5_000_000)
SPREAD = F(105, 100)
FALCON = 1471
FE = 1641
FE_BASE = 1602
FE_FACTOR = F(3, 2)


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def ceil(value):
    return -(-value.numerator // value.denominator)


def zrat(value):
    return RealVal(f'{value.numerator}/{value.denominator}')


def public_hash():
    observed = digest(PUBLIC)
    lines = (RELEASES / 'SHA256SUMS.txt').read_text().splitlines()
    require(observed == PUBLIC_HASH, 'v1.1 PDF digest differs from the published receipt')
    require(any(observed in line and PUBLIC.name in line for line in lines), 'v1.1 manifest entry differs')
    return observed


def replay_prices():
    peaks = {arm: max(F(value) for label, value in ROWS if label == arm) for arm in 'ANKD'}
    require(peaks['N'] == F('1.62982') and peaks['K'] == F('1.63498'), 'transcribed panel maximum differs')
    half = HALF_LAST_DIGIT_PCT
    require(max(peaks.values()) + half < ARCHIVED_MAX_PCT - half, 'printed precision cannot distinguish the maxima')
    g_mix = FALCON * ALPHA - 1
    trigger_pct = 100 * g_mix / SPREAD
    lo, hi = [(ARCHIVED_MAX_PCT + offset) * SPREAD / 100 for offset in (-half, half)]
    # Treat both rounding endpoints as possible. All prices below are monotone in delta.
    for robust in (lo, hi):
        require(ceil((1 + robust) / ALPHA) == FALCON, 'rounding changes Falcon price')
        require(FE_BASE + ceil(FE_FACTOR * robust / ALPHA) == 1640, 'rounding changes measured FE-1 price')
    coupled = FE_BASE + ceil(FE_FACTOR * g_mix / ALPHA)
    require(coupled == FE and hi < g_mix, 'coupled price or trigger differs')

    # One-block baseline reader. Other work is assumed to cost at most ALPHA per WU.
    # Use the upper endpoint for Falcon and the full coupled allowance for FE-1.
    falcon, fe, other = Ints('falcon fe other_wu')
    budget = Solver()
    budget.set(timeout=10000)
    budget.add(falcon >= 0, fe >= 0, other >= 0, FALCON * falcon + FE * fe + other <= WEIGHT)
    work = falcon * zrat(1 + hi) + fe * zrat(FE_BASE * ALPHA + FE_FACTOR * g_mix) + other * zrat(ALPHA)
    budget.add(work > zrat(WEIGHT * ALPHA))
    result = budget.check()
    require(result == unsat, f'rounded mixed-block work check returned {result}')
    return {'observed_peak_pct_by_arm': {arm: float(value) for arm, value in peaks.items()},
            'native_flags_from_stdout': NATIVE_FLAGS, 'raw_trigger_pct_exact': str(trigger_pct),
            'minimum_headroom_pp_after_rounding': float(trigger_pct - ARCHIVED_MAX_PCT - half),
            'falcon_wu': FALCON, 'fe_measured_wu': 1640, 'fe_coupled_wu': coupled,
            'one_block_reader_mixed_work_above_limit': str(result)}


def replay_handoff():
    run = subprocess.run([sys.executable, str(HANDOFF)], cwd=ROOT, capture_output=True,
                         text=True, timeout=90)
    log = run.stdout + '\n' + run.stderr
    verdict = 'R6101_FE1_1641_FALCON_1471_RECORD_CLOSED_HANDOFF_LISTED'
    require(run.returncode == 0 and 'PASS: 0304-R6.10.1' in log and verdict in log,
            'R6.10.1 replay failed: ' + log[-2500:])
    return {'source_sha256': digest(HANDOFF), 'verdict': verdict}


SECTION = '''== Falcon sibling-load evidence from Turn 2082

Turn 2082 ran seven timing panels. The two native Falcon panels processed 26,515.4 and 26,226.8 verifications per second per sibling thread. The measured overhead on the timed verifier was 1.62982% and 1.62926%, respectively. The two Keccak panels measured 1.63165% and 1.63498%. The run reported `native falcon True` and `native keccak False`. Native Keccak timing therefore remains unverified by this run.

The earlier 1.63978% observation still sets the largest measured overhead in this series. Allowing half a unit in the last printed decimal place on either side of that observation preserves the Falcon charge of 1,471 WU and the measured-delta FE-1 price of 1,640 WU. The adopted FE-1 rule prices the full Falcon allowance and gives 1,641 WU. For the baseline one-block reader, Z3 excludes excess modeled work across mixtures of Falcon, FE-1 and other work charged at its assumed rate. The calculation uses archived timings. Turn 2082 reported an empty list of blocking findings within its gate. The council separately recorded one approval and an open Red-Team veto at Turn 2083.
'''


def archive():
    original = DRAFT.read_bytes()
    section = SECTION.encode('utf-8')
    heading = section.splitlines()[0]
    if heading in original:
        require(original.count(heading) == 1 and section in original, 'existing S2 section differs')
        candidate = original
    else:
        candidate = original + b'\n\n' + section
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        pdf = Path(tmp) / 'preview.pdf'
        # Keep the Typst source beside the real draft so its relative imports resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            staged = Path(stream.name)
        try:
            staged.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                           cwd=ROOT, check=True, timeout=120)
            with pdf.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'private compile produced no PDF header')
            require(DRAFT.read_bytes() == original, 'draft changed during the private compile')
            if candidate != original:
                shutil.copymode(DRAFT, staged)
                staged.replace(DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    receipt = {'evidence': 'Turn 2082 supplied stdout rows and capability flags',
               'timings_remeasured': False, 'public_v1_1_sha256': public_hash(),
               'price_replay': replay_prices(), 'r6101_replay': replay_handoff()}
    receipt['archival_draft_sha256'] = archive()
    print(json.dumps({'status': 'PASS', **receipt}, sort_keys=True))


if __name__ == '__main__':
    main()
