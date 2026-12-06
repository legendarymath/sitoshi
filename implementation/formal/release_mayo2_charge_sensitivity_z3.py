"""Reconcile Turn 1909 field sizes with Turn 1914's measured timing direction.

Run without arguments for the integer proof. --archive also replays the two
source-pinned release checks, verifies public v0.9, and typesets the draft.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_SHA = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
MARK = '// release-mayo2-charge-sensitivity-1914'
NOTE = '''

// release-mayo2-charge-sensitivity-1914
== MAYO-2 verification time and shared-key spend weight

Turn 1914 measured MAYO-2 verification time at 0.542 times Falcon-padded-512 verification time on one server. Scaling Falcon’s 1,446 WU floor by the measured ratio gave an estimated MAYO-2 floor of 784 WU. This estimate includes Python binding overhead. A consensus charge would require the W3 calibration panel.

Turn 1910 mined 32-input sweeps on regtest. MAYO-2 used less transaction weight through six distinct funding keys. Falcon used less from seven keys onward. For a separate charged-weight comparison, apply a floor to each check in the Turn 1909 field framing. At either 783 or 784 WU for MAYO-2 and 1,446 WU for Falcon, MAYO-2 costs less through nine keys and Falcon costs less from ten. At a MAYO-2 floor of at least 1,446 WU, Falcon costs less for every positive number of payments and distinct keys in this model. MAYO-2 remains a research comparator.
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def exclude(label, *constraints):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    result = solver.check()
    if result != z3.unsat:
        detail = solver.model() if result == z3.sat else solver.reason_unknown()
        raise ValueError(f'{label}: {result} {detail}')


def charge(n, k, disclosure, reference, floor):
    return k * max(disclosure, floor) + (n - k) * max(reference, floor)


def verify_comparison():
    n, k = z3.Ints('payments distinct_keys')
    # Turn 1909 counts one disclosure per distinct key in both layouts.
    mayo = (2931 + 240, 240)
    falcon = (900 + 669, 669)
    domains = [k >= 1, n >= k]
    difference = charge(n, k, *mayo, 0) - charge(n, k, *falcon, 0)
    exclude('literal field difference', *domains, difference != 2031*k - 429*n)
    exclude('regtest crossover', *domains, n == 32, (difference < 0) != (k <= 6))
    edges = {}
    for floor in (783, 784):
        delta = charge(n, k, *mayo, floor) - charge(n, k, *falcon, 1446)
        exclude(f'charged crossover at {floor}', *domains, n == 32,
                z3.Or(z3.And(k <= 9, delta >= 0), z3.And(k >= 10, delta <= 0)))
        edges[floor] = {keys: charge(32, keys, *mayo, floor) - charge(32, keys, *falcon, 1446) for keys in (9, 10)}
    # At any higher MAYO floor each item charge is monotone. Prove the
    # per-item step and the strict total at the lower endpoint separately.
    c = z3.Int('candidate_floor')
    for field in mayo:
        exclude('monotone item charge', c >= 1446, z3.If(c > field, c, field) < max(1446, field))
    exclude('strict Falcon advantage', *domains, charge(n, k, *mayo, 1446) <= charge(n, k, *falcon, 1446))
    return edges


def verify_archive():
    if digest(PUBLIC.read_bytes()) != PUBLIC_SHA:
        raise ValueError('public v0.9 digest mismatch')
    manifest = (PUBLIC.parent / 'SHA256SUMS.txt').read_text().splitlines()
    if not any(PUBLIC_SHA in line.split() and PUBLIC.name in line for line in manifest):
        raise ValueError('v0.9 manifest entry missing')
    for name, (expected_source, expected_stdout) in REPLAYS.items():
        path = FORMAL / name
        if digest(path.read_bytes()) != expected_source:
            raise ValueError(f'{name}: source digest mismatch')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=60)
        if digest(run.stdout) != expected_stdout:
            raise ValueError(f'{name}: replay output differs')
    original = DRAFT.read_bytes()
    note = NOTE.encode('utf-8')
    if MARK.encode() in original and original.count(note) != 1:
        raise ValueError('existing archival section differs; review before editing')
    candidate = original if note in original else original + note
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        temp = Path(handle.name)
        handle.write(candidate)
    try:
        temp.chmod(DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=90)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('archival draft changed during verification')
        if candidate != original:
            temp.replace(DRAFT)
    finally:
        temp.unlink(missing_ok=True)
    return digest(DRAFT.read_bytes())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    report = {'mayo_minus_falcon_wu_at_9_and_10_keys': verify_comparison(), 'z3_version': z3.get_version_string()}
    if args.archive:
        report.update(draft_sha256=verify_archive(), public_v09_sha256=PUBLIC_SHA, pinned_replays=list(REPLAYS))
    print(json.dumps(dict(report, status='PASS'), sort_keys=True))
