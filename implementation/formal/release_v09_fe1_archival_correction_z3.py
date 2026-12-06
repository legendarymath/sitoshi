"""Correct historical FE-1 limits and check the actual release draft on the Core pod."""
import hashlib
import json
import math
import os
import re
import stat
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
AUDIT = ROOT / 'implementation/redteam/sit_bip_0001_v09_approve_gate_fe1_integer_floor_audit.py'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
PUBLIC_SHA = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
OLD = '2301/2090'
LIMIT = '7062907/6415360'
CAPACITY = 4_000_000
OVERHEAD = 1018
STOCK_HONEST = (2306, 1024, 496)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def work_check(label, weights, times, capacity, expected):
    counts = [z3.Int(f'{label}_{i}') for i in range(len(weights))]
    scale = math.lcm(5, *(t.denominator for t in times))
    units = [t.numerator * (scale // t.denominator) for t in times]
    solver = z3.Solver()
    solver.set(timeout=120000)
    solver.add(*(n >= 0 for n in counts))
    solver.add(sum(w * n for w, n in zip(weights, counts)) <= capacity)
    solver.add(sum(u * n for u, n in zip(units, counts)) > 6 * scale // 5)
    result = solver.check()
    require(result == expected, f'{label}: expected {expected}, got {result}')
    return str(result)


def verify_work():
    stock_cost = tuple((5 * CAPACITY + 6 * h - 1) // (6 * h) for h in STOCK_HONEST)
    require(stock_cost == (1446, 3256, 6721), 'Stock charge mismatch')
    stock_time = tuple(Fraction(1, h) for h in STOCK_HONEST)
    results = {'stock_rows_over_budget': work_check('stock', stock_cost, stock_time, CAPACITY, z3.unsat)}
    weights = (1591,) + stock_cost
    candidate = Fraction(LIMIT)
    for label, ratio, expected in [('mixed_at_limit', candidate, z3.unsat), ('mixed_at_old_limit', Fraction(OLD), z3.sat)]:
        times = (ratio / STOCK_HONEST[0],) + stock_time
        results[label] = work_check(label, weights, times, CAPACITY - OVERHEAD, expected)
    binding = (2506, 6, 1, 0)
    weight = OVERHEAD + sum(n * w for n, w in zip(binding, weights))
    stock_work = sum(n * t for n, t in zip(binding[1:], stock_time))
    exact = (Fraction(6, 5) - stock_work) * STOCK_HONEST[0] / binding[0]
    require(weight == 3999996 and exact == candidate, 'Binding block failed exact replay')
    return results, weight


def edit_draft(source):
    # Place the visible qualification outside an inline Typst raw or math span.
    spans = re.compile(r'(`+)[^`\n]*?\1|\$[^$\n]*\$|' + re.escape(OLD))
    qualification = ' (historical three-row calculation. The old limit exceeds the 1.2× mixed-block budget. With FD-1 held at zero, the FE-1 ceiling is ' + LIMIT + ' stock Falcon time units.)'
    changed = []
    lines = source.splitlines(keepends=True)
    for i, line in enumerate(lines):
        if OLD not in line or 'exceed' in line.lower():
            continue
        for match in spans.finditer(line):
            if OLD in match.group():
                lines[i] = line[:match.end()] + qualification + line[match.end():]
                changed.append(i + 1)
                break
    return ''.join(lines), changed


def run_release_gate():
    run = subprocess.run([sys.executable, str(AUDIT)], cwd=ROOT, capture_output=True, text=True, timeout=300)
    summaries = [s for s in run.stdout.splitlines() if s.startswith('PASS:') and 'typ stale' in s]
    require(run.returncode == 0 and summaries, 'Turn 1647 gate failed or summary missing: ' + (run.stdout + run.stderr)[-2000:])
    summary = summaries[-1]
    require('Turn 1645 blockers []' in summary, summary)
    require(re.search(r'typ stale 2301/2090 lines 0\b', summary), summary)
    vote = summary.rsplit('vote ', 1)[-1].strip().upper()
    require('APPROV' in vote and 'VETO' not in vote and 'vote ' in summary, summary)
    return summary


def write_if_current(expected, replacement):
    mode = stat.S_IMODE(DRAFT.stat().st_mode)
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.fe1-edit-', delete=False) as stream:
        pending = Path(stream.name)
        try:
            stream.write(replacement)
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        pending.chmod(mode)
        require(DRAFT.read_bytes() == expected, 'The private draft changed during verification')
        os.replace(pending, DRAFT)
    finally:
        pending.unlink(missing_ok=True)


def main():
    require(sha(PUBLIC.read_bytes()) == PUBLIC_SHA, 'Published v0.8 SHA-256 mismatch')
    proofs, weight = verify_work()
    before = DRAFT.read_bytes()
    text, changed = edit_draft(before.decode('utf-8'))
    after = text.encode('utf-8')
    require(OLD in text and LIMIT in text, 'Historical or corrected timing limit missing')
    audit_sha = sha(AUDIT.read_bytes())
    with tempfile.TemporaryDirectory(prefix='sitoshi-fe1-proof-') as output:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.fe1-proof-', suffix='.typ', delete=False) as stream:
            trial = Path(stream.name)
            stream.write(after)
        try:
            pdf = Path(output) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(trial), str(pdf)], cwd=ROOT, check=True, timeout=120)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Missing private PDF proof')
        finally:
            trial.unlink(missing_ok=True)
    installed = False
    try:
        if after != before:
            write_if_current(before, after)
            installed = True
        summary = run_release_gate()
        require(DRAFT.read_bytes() == after, 'Gate input changed during replay')
        require(sha(AUDIT.read_bytes()) == audit_sha, 'Red-Team gate changed during replay')
        require(sha(PUBLIC.read_bytes()) == PUBLIC_SHA, 'Published v0.8 digest changed')
    except BaseException:
        if installed and DRAFT.read_bytes() == after:
            write_if_current(after, before)
        raise
    print(json.dumps({'status': 'PASS', 'corrected_source_lines': changed, 'draft_before_sha256': sha(before), 'draft_after_sha256': sha(after), 'red_team_gate_sha256': audit_sha, 'red_team_summary': summary, 'z3_version': z3.get_version_string(), 'z3': proofs, 'binding_weight_WU': weight, 'FE1_limit_with_FD1_zero': LIMIT, 'v08_sha256': PUBLIC_SHA, 'public_release': False}))


if __name__ == '__main__':
    main()
