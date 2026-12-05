"""Verify which full-window count covers a one-record gap in Hourglass R18."""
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
WINDOW = 2016
MISSING = 588
CANONICAL = 'implementation/redteam/sit_bip_0401_r18_r16_composed_depth_audit.py'
REPLICA = 'specs/drafts/sit_bip_0401_r18_cp_lookup.py'
MIGRATION = 'implementation/formal/migration_destination_binding_z3.py'
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
PUBLIC = Path('specs/releases/Sitoshi-PQ-BTC-v0.1.pdf')
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
START = '// BEGIN release audit R18 table identity'
END = '// END release audit R18 table identity'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(work, rel, records):
    proc = subprocess.run([sys.executable, str(work / rel)], cwd=work,
                          capture_output=True, text=True, timeout=900)
    output = proc.stdout + '\n' + proc.stderr
    require(proc.returncode == 0, f'{rel} failed\n{output[-3000:]}')
    records[rel] = {'source_sha256': sha((work / rel).read_bytes()), 'exit_code': proc.returncode}
    return output


def replay_tables(work, records):
    migration = replay(work, MIGRATION, records)
    require(records[MIGRATION]['source_sha256'] == 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
            'Migration binding source differs from the verified Turn 195 fixture')
    records[MIGRATION]['output_sha256'] = sha(migration.encode())
    audited = replay(work, CANONICAL, records)
    match = re.search(r'PASS R18: r16 table ok \(step_from_key\);\s*Z0/Z80/cap\s*=\s*(\d+)/(\d+)/(\d+)', audited)
    require(match is not None, 'Missing audited R16 table receipt')
    canonical = tuple(map(int, match.groups()))
    replayed = replay(work, REPLICA, records)
    match = re.search(r'"r16_replica"\s*:\s*', replayed)
    require(match is not None and 'identity@2016 ok' in replayed, 'Missing R18 replica receipt')
    row, _ = json.JSONDecoder().raw_decode(replayed[match.end():])
    replica = (row['z0'], row['z80'], row['kmax'])
    require(canonical == (8, 13, 588) and replica == (8, 12, 604),
            f'Table receipts changed. Audited {canonical}, replica {replica}')
    return canonical, replica


def prove_one_more_trial():
    # At the interior one-sided CP endpoint, F_n(k,p) = alpha. For k < n,
    # both adjacent binomial masses are positive. Adding an independent
    # Bernoulli trial gives these two CDFs by conditioning on the new trial.
    p, alpha, mass_k, mass_next = z3.Reals('p alpha mass_k mass_next')
    solver = z3.SolverFor('QF_NRA')
    solver.add(p > 0, p < 1, alpha > 0, alpha < 1, mass_k > 0, mass_next > 0)
    lower_row = alpha - p * mass_k
    next_row = alpha + (1 - p) * mass_next
    require(solver.check() == z3.sat, 'Inconsistent endpoint assumptions')
    solver.add(z3.Or(lower_row >= alpha, next_row <= alpha))
    require(solver.check() == z3.unsat, 'One-trial CDF ordering failed')
    # F_N(j,p) decreases strictly in p for j < N and increases in j.
    # Thus k+1 is the least full-window count covering CP(k,N-1).


def tail_sign(n, k, numerator, denominator):
    """Sign of BinomialCDF(k; n, p) minus 1/1000 using integers only."""
    require(0 < numerator < denominator and 0 <= k < n, 'Invalid CDF arguments')
    complement = denominator - numerator
    term = complement ** n
    total = term
    for i in range(k):
        term, remainder = divmod(term * (n - i) * numerator, (i + 1) * complement)
        require(remainder == 0, 'Inexact binomial recurrence')
        total += term
    delta = 1000 * total - denominator ** n
    return (delta > 0) - (delta < 0)


def certify_fixture():
    denominator = 1 << 20
    low, high = 0, denominator
    while high - low > 1:
        mid = (low + high) // 2
        if tail_sign(WINDOW - 1, MISSING, mid, denominator) > 0:
            low = mid
        else:
            high = mid
    require(tail_sign(WINDOW - 1, MISSING, low, denominator) > 0 and
            tail_sign(WINDOW - 1, MISSING, high, denominator) <= 0,
            'Failed to enclose the partial-window endpoint')
    require(tail_sign(WINDOW, MISSING, low, denominator) < 0 and
            tail_sign(WINDOW, MISSING + 1, high, denominator) > 0,
            'The adjacent full-window endpoints did not separate')
    return {'partial_endpoint_lower_numerator': low, 'partial_endpoint_upper_numerator': high,
            'denominator': denominator, 'least_full_window_count': MISSING + 1}


def check_advice(canonical, replica, equivalent):
    first, last = canonical[2] + 1, replica[2]
    count = z3.Int('full_window_count')
    solver = z3.Solver()
    solver.add(count >= 0, count <= WINDOW)
    availability_differs = z3.Xor(count <= canonical[2], count <= replica[2])
    solver.add(availability_differs != z3.And(count >= first, count <= last))
    require(solver.check() == z3.unsat, 'Unexpected numeric-advice boundary')
    require(first <= equivalent <= last, 'Partial fixture misses the disputed counts')
    return {'first': first, 'last': last, 'number_of_counts': last - first + 1,
            'audited_table_advice_for_fixture': 'full validation',
            'replica_table_advice_for_fixture': 'numeric depth'}


def render(work, target):
    cli = shutil.which('typst')
    if cli:
        subprocess.run([cli, 'compile', '--root', str(work), str(work / DRAFT), str(target)],
                       cwd=work, check=True, timeout=120)
    else:
        import typst
        typst.compile(str(work / DRAFT), output=str(target), root=str(work))
    data = target.read_bytes()
    require(data.startswith(b'%PDF-') and b'%%EOF' in data[-1024:], 'Incomplete draft PDF')
    return sha(data)


def archive(work, canonical, replica, certificate, gap, update):
    original = (ROOT / DRAFT).read_bytes()
    source = original.decode('utf-8')
    section = '\n'.join([
        START,
        '== Hourglass R18 and the choice of confirmation table',
        f'Turn 197 audited the R16 table used by the wallet. It assigns depth {canonical[1]} at 80 omissions and publishes numeric advice through count {canonical[2]}. Turn 205 rebuilt the table for R18. Its corresponding values are {replica[1]} and {replica[2]}. Both give depth {canonical[0]} at zero omissions. The full-window identity check in Turn 205 uses the rebuilt table.',
        '',
        f'At a one-sided confidence level of 99.9%, take {MISSING} omissions among {WINDOW-1} decisive blocks. An exact integer evaluation of the binomial distribution places the upper endpoint strictly between the full-window endpoints for counts {MISSING} and {certificate["least_full_window_count"]}. The latter is the least equivalent count. The audited table calls for full validation there. The reconstruction still supplies a numeric depth. The two tables differ on the availability of numeric advice for counts {gap["first"]} through {gap["last"]}, inclusive.',
        '',
        'The confidence calculation assumes independent Bernoulli observations in the decisive sample. Turn 203 closed the paid-feerate pinning finding and kept the veto on selective omission evidence. In its 10% fixture with the 5% floor, the modeled annual loss was 0.49689 with R17 selection and 0.00004631 when every omission counted. Turn 205 tested sample size under independent selection. The council still needs to name the governing table and resolve how observations enter the sample before adopting wallet depth advice.',
        END])
    require(source.count(START) == source.count(END) <= 1, 'Unpaired archival markers')
    if START in source:
        begin, finish = source.index(START), source.index(END)
        require(begin < finish, 'Archival markers reversed')
        updated = source[:begin] + section + source[finish + len(END):]
    else:
        updated = source + '\n\n' + section + '\n'
    data = updated.encode('utf-8')
    (work / DRAFT).write_bytes(data)
    rendered = render(work, work / 'r18-archival-preview.pdf')
    if update and data != original:
        dest = ROOT / DRAFT
        with tempfile.NamedTemporaryFile(dir=dest.parent, delete=False) as staged:
            staging_path = Path(staged.name)
        try:
            staging_path.write_bytes(data)
            shutil.copymode(dest, staging_path)
            require(dest.read_bytes() == original, 'Archival source changed during rendering')
            os.replace(staging_path, dest)
        finally:
            staging_path.unlink(missing_ok=True)
    return {'rendered_pdf_sha256': rendered, 'typ_source_sha256': sha(data), 'update_requested': update}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    public_hash = sha((ROOT / PUBLIC).read_bytes())
    manifest = (ROOT / PUBLIC.parent / 'SHA256SUMS.txt').read_text().splitlines()
    require(public_hash == PUBLIC_HASH and any(line.split() and line.split()[0] == public_hash
            and line.rstrip().endswith(PUBLIC.name) for line in manifest), 'Public v0.1 checksum mismatch')
    with tempfile.TemporaryDirectory(prefix='sitoshi-r18-table-') as tmp:
        work = Path(tmp)
        for directory in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / directory, work / directory, ignore=shutil.ignore_patterns('__pycache__'))
        records = {}
        canonical, replica = replay_tables(work, records)
        prove_one_more_trial()
        certificate = certify_fixture()
        gap = check_advice(canonical, replica, certificate['least_full_window_count'])
        draft = archive(work, canonical, replica, certificate, gap, args.update_draft)
        print(json.dumps({'z3_version': z3.get_version_string(), 'replays': records,
                          'table_fields': ['depth_at_zero', 'depth_at_80', 'last_numeric_count'],
                          'turn197': canonical, 'turn205': replica, 'one_missing_block': certificate,
                          'advice_difference': gap, 'draft': draft, 'public_v01_sha256': public_hash,
                          'scope': 'Endpoint ordering and table compatibility. Population coverage requires a justified sampling model.'},
                         indent=2, sort_keys=True))
    print('PASS external migration replay, Hourglass table replays, one-record endpoint and archival render')


if __name__ == '__main__':
    main()
