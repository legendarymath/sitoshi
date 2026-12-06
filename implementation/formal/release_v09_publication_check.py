"""Check the approved v0.9 source and release inputs. Use --published on the finished artifact."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from statistics import median

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
SOURCE_SHA256 = 'b32981207215552af03c547b1b2d8bd3c8ab5470ac24e674ab01f6c0488d6744'
SCOPE_AUDIT = ROOT / 'implementation/redteam/sit_bip_0304_r63_f2_f4_normalization_fd1_ratio_and_check_mode_audit.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_manifest(last_version):
    entries = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        checksum, filename = line.split(maxsplit=1)
        name = Path(filename.lstrip('*')).name
        require(re.fullmatch(r'[0-9a-fA-F]{64}', checksum), f'Invalid SHA-256 for {name}')
        require(name not in entries, f'Duplicate manifest entry for {name}')
        entries[name] = checksum.lower()
    checked = {}
    for version in range(1, last_version + 1):
        path = RELEASES / f'Sitoshi-PQ-BTC-v0.{version}.pdf'
        actual = digest(path)
        require(entries.get(path.name) == actual, f'Manifest mismatch or missing entry for {path.name}')
        checked[path.name] = actual
    return checked


def check_binding_mix():
    # Turn 1677's binding mix at the recorded FD-1 cost. The full five-row search is separate.
    fe_count, stock_count, ml_count = 2506, 6, 1
    weight = 1018 + fe_count * 1591 + stock_count * 1446 + ml_count * 3256
    require(4000000 - weight == 4, 'Binding mix has the wrong weight')
    work_limit = Fraction(6 * 2306, 5)
    other_work = stock_count + ml_count * Fraction(2306, 1024)
    ceiling = (work_limit - other_work) / fe_count
    require(ceiling == Fraction(7062907, 6415360), 'Exact ceiling changed')
    cost = z3.Real('fe_cost')
    solver = z3.Solver()
    solver.add(cost > z3.Q(ceiling.numerator, ceiling.denominator))
    solver.add(fe_count * cost + z3.Q(other_work.numerator, other_work.denominator) <= z3.Q(work_limit.numerator, work_limit.denominator))
    require(solver.check() == z3.unsat, 'A larger FE-1 cost fits the binding mix')
    return str(ceiling)


def check_recorded_timings():
    # Raw CLOCK_THREAD_CPUTIME_ID pairs from Turn 1672, in their original order.
    scalar = [39336164, 39376825, 39361912, 39328993, 39383475, 39379269, 39342504, 39340410]
    prefix = [1903725, 1859800, 1881583, 1859820, 1882404, 1856875, 1895974, 1856765]
    ratios = [Fraction(p, s) for p, s in zip(prefix, scalar)]
    measured = median(ratios)
    require(all(r < 1 for r in ratios), 'Paired timing win count changed')
    require(round(measured * 1000000) == 47543, 'Published timing ratio does not reproduce')
    return float(measured)


def check_release_scope():
    # Use the Core audit that issued the final scope decision. Its process status alone is insufficient.
    result = subprocess.run([sys.executable, str(SCOPE_AUDIT)], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    approved = re.search(r'v0\.9 blockers\s*[:=]?\s*0\s*(?:->|→)\s*APPROVE\b', result.stdout, re.I)
    if result.returncode or not approved:
        raise RuntimeError('Core audit did not confirm zero v0.9 blockers and APPROVE\n' + result.stdout[-4000:])


def check_pdf(path):
    data = path.read_bytes()
    require(data.startswith(b'%PDF-') and data.rstrip().endswith(b'%%EOF'), f'Incomplete PDF at {path}')
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--published', action='store_true', help='Require v0.9 on disk and verify its recorded SHA-256')
    args = parser.parse_args()
    require(digest(DRAFT) == SOURCE_SHA256, 'Draft differs from the Turn 1677 source')
    checked = verify_manifest(9 if args.published else 8)
    if args.published:
        path = RELEASES / 'Sitoshi-PQ-BTC-v0.9.pdf'
        artifact = check_pdf(path)
        require(artifact['sha256'] == checked[path.name], 'Release PDF changed during verification')
        print(json.dumps({'status': 'PASS', 'artifact': path.name, **artifact, 'manifest_entries_verified': len(checked)}))
        return
    ceiling = check_binding_mix()
    ratio = check_recorded_timings()
    check_release_scope()
    require(digest(DRAFT) == SOURCE_SHA256, 'Source changed during the scope audit')
    with tempfile.TemporaryDirectory(prefix='sitoshi-v09-release-') as tmp:
        candidate = Path(tmp) / 'candidate.pdf'
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(DRAFT), str(candidate)], cwd=ROOT, check=True)
        artifact = check_pdf(candidate)
    require(digest(DRAFT) == SOURCE_SHA256, 'Source changed during compilation')
    print(json.dumps({'status': 'PASS', 'stage': 'prepublication', 'source_sha256': SOURCE_SHA256, 'previous_pdfs_verified': len(checked), 'v09_scope_blockers': 0, 'binding_mix_ceiling': ceiling, 'turn_1672_median_paired_ratio': ratio, 'private_compile': artifact}))


if __name__ == '__main__':
    main()
