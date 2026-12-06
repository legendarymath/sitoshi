"""Exact wire/expansion limits for the full-width binary-tree layout in SR-1H R9.

Run with --record to typeset and append the verified result to the working draft.
The model counts correction columns and expanded leaf bytes. It assigns no wire
cost to commitments, framing, or the first column. The expansion budget is the
Turn 1700 tau=16 component measurement. It is not a Bitcoin consensus limit.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation' / 'formal'
DRAFT = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
BITS = 120
ROW_BITS = 204150
ROW = (ROW_BITS + 7) // 8
TARGET = 30000
OBSERVED = {11: 548479867, 13: 208719901, 16: 77986064}
CAP = OBSERVED[16]
MARK = '// release-sr1h-vole-width-frontier-v1'
END = '// end-release-sr1h-vole-width-frontier-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def balanced(trees):
    small, extra = divmod(BITS, trees)
    return [small] * (trees - extra) + [small + 1] * extra


def costs(depths, width):
    require(all(d >= 1 for d in depths) and sum(depths) == BITS, 'invalid challenge partition')
    leaves = sum((1 << d) - 1 for d in depths)
    return {'trees': len(depths), 'row_bytes': width, 'expanded_leaves': leaves,
            'expanded_bytes': width * leaves, 'correction_bytes': width * (len(depths) - 1)}


def feasible(width, wire_cap, expansion_cap, witness=None):
    # A depth whose single tree exceeds the cap cannot occur in a feasible partition.
    # Counts at each remaining depth cover every partition, including unbalanced ones.
    depths = [d for d in range(1, BITS + 1) if width * ((1 << d) - 1) <= expansion_cap]
    if not depths:
        return 'unsat'
    count = {d: z3.Int(f'count_{d}') for d in depths}
    s = z3.SolverFor('QF_LIA')
    s.set(timeout=30000)
    for d, n in count.items():
        s.add(n >= 0, n <= BITS // d)
    s.add(z3.Sum([d * n for d, n in count.items()]) == BITS)
    s.add(width * (z3.Sum(list(count.values())) - 1) <= wire_cap)
    s.add(z3.Sum([width * ((1 << d) - 1) * n for d, n in count.items()]) <= expansion_cap)
    if witness is not None:
        require(set(witness).issubset(depths), 'certificate has an over-budget tree')
        for d, n in count.items():
            s.add(n == witness.count(d))
    result = s.check()
    if result == z3.unknown:
        raise RuntimeError('inconclusive solver result: ' + s.reason_unknown())
    return str(result)


def certify():
    measured = {t: costs(balanced(t), ROW) for t in OBSERVED}
    require({t: r['expanded_bytes'] for t, r in measured.items()} == OBSERVED,
            'expanded byte counts disagree with the Turn 1700 receipt')
    # Independent integer calculation. At fixed tree count, moving one bit from
    # depth b to depth a with b >= a+2 strictly reduces the sum of leaf counts.
    candidates = []
    for trees in range(1, BITS + 1):
        leaves = costs(balanced(trees), 1)['expanded_leaves']
        width = CAP // leaves
        if trees > 1:
            width = min(width, TARGET // (trees - 1))
        candidates.append((width, trees))
    best = max(w for w, _ in candidates)
    winners = [t for w, t in candidates if w == best]
    require((best, winners) == (3000, [11]), 'width or maximizing tree count changed')
    compact = costs(balanced(winners[0]), best)
    full = min((r for t in range(1, BITS + 1) for r in [costs(balanced(t), ROW)]
                if r['expanded_bytes'] <= CAP), key=lambda r: r['correction_bytes'])
    require((full['trees'], full['correction_bytes']) == (16, 382785), 'full-width endpoint changed')
    # Both resource costs are nondecreasing in width. Excluding best+1 also
    # excludes every larger integer width under these same budgets.
    checks = {
        'maximum_width_witness': feasible(best, TARGET, CAP, balanced(11)),
        'one_more_row_byte': feasible(best + 1, TARGET, CAP),
        'minimum_wire_witness': feasible(ROW, full['correction_bytes'], CAP, balanced(16)),
        'one_fewer_wire_byte': feasible(ROW, full['correction_bytes'] - 1, CAP),
    }
    require(list(checks.values()) == ['sat', 'unsat', 'sat', 'unsat'], repr(checks))
    return {'turn_1700_reconstructed': measured, 'max_width_endpoint': compact,
            'current_width_endpoint': full, 'solver_checks': checks, 'z3': z3.get_version_string()}


def replay(name):
    path = FORMAL / name
    proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True,
                          text=True, timeout=180, env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'})
    if proc.returncode:
        raise RuntimeError(name + ' failed\n' + (proc.stdout + proc.stderr)[-2400:])
    return {'file': name, 'exit_code': proc.returncode,
            'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest()}


def record(result):
    small = result['max_width_endpoint']
    full = result['current_width_endpoint']
    section = '\n'.join([
        MARK, '== SIT-BIP-0501 R9 recovery proof budget', '',
        'Turn 1700 measured verifier column reconstruction for a 204,150-bit row. At 11, 13 and 16 trees it expanded 548,479,867, 208,719,901 and 77,986,064 bytes respectively. The last measurement supplies the comparison budget below. It measures one verifier component.', '',
        'The model distributes 120 challenge bits among binary trees of positive integer depth. A tree of depth d expands one full witness row for each of its 2^d minus one opened leaves. Each tree after the first sends one full row on the wire. The model assigns zero bytes to the first correction column, commitments and framing.', '',
        f"With a 30,000-byte wire budget, the largest row is {small['row_bytes']:,} bytes. Eleven trees attain the bound with ten depths of 11 and one depth of 10, expanding {small['expanded_bytes']:,} bytes. Z3 excludes every allocation at 3,001 bytes. Increasing the width increases expansion and can only increase the wire charge.", '',
        f"At the measured row width of {ROW:,} bytes, the same expansion budget requires at least {full['correction_bytes']:,} correction bytes. Eight trees of depth 7 and eight of depth 8 attain that minimum. A complete proof also needs its authentication and opening data.", '',
        'These limits apply to full-width rows with one unopened leaf per tree. The 120 bits describe the challenge allocation. End-to-end proof size, verification time and soundness remain open. Turn 1697 also identified disclosure of account signing material in the tested payment profile. SIT-BIP-0501 remains under review.', END])
    # Use a private compile and replace only the draft that was read. Preserve
    # its existing bytes, including line endings, up to the appended section.
    before = DRAFT.read_bytes()
    block = section.encode('utf-8')
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and block in before, 'archival section differs')
        return 'already recorded'
    updated = before + b'\n\n' + block + b'\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(updated)
        candidate.chmod(DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private typeset produced no PDF')
        require(DRAFT.read_bytes() == before, 'draft changed during private compile')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'recorded after private compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    result = certify()
    result['formal_replays'] = [replay('release_mldsa44_hint_reference_crossover_z3.py'),
                                replay('release_sr1_opened_view_byte_budget_z3.py')]
    result['archive'] = record(result) if args.record else 'check only'
    result.update(status='PASS', public_release_requested=False, serialized_vole_proof_bytes=None)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
