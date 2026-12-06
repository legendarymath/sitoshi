"""Derive the exact two-cost region for the three-row R6.2 block model."""
import argparse
import hashlib
import itertools
import json
import math
import os
import stat
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
V08 = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
ARCHITECT = 'specs/drafts/sit_bip_0304_r6_2_portable_gate_d_limits.py'
STOCK = 'implementation/formal/release_r65_mixed_row_work_bound_z3.py'
CAP = 4_000_000 - 1_018
WE, WD, WS = 1591, 1780, 1446
LIMIT = F(6 * 2306, 5)
OLD_D = F(5041162, 4840145)
OLD_E = F(2301, 2090)
AXES = [(-1, 0, 0), (0, -1, 0)]
MARK = '// release-fe1-fd1-joint-limits-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(rel):
    p = ROOT / rel
    source_hash = digest(p)
    proc = subprocess.run([sys.executable, str(p)], cwd=ROOT, capture_output=True, text=True, timeout=100)
    require(proc.returncode == 0, rel + '\n' + (proc.stdout + proc.stderr)[-3000:])
    require(digest(p) == source_hash, 'Source changed during replay: ' + rel)
    return {'path': rel, 'sha256': source_hash, 'exit_code': proc.returncode}


def plane(row):
    e, d, s = row
    require(min(row) >= 0 and WE*e + WD*d + WS*s <= CAP, 'Unreachable block')
    a, b, c = 5*e, 5*d, LIMIT.numerator - 5*s
    g = math.gcd(math.gcd(a, b), c)
    return (a//g, b//g, c//g)


def corners(planes):
    result = set()
    for (a,b,c), (h,k,l) in itertools.combinations(planes, 2):
        det = a*k - b*h
        if det == 0:
            continue
        x, y = F(c*k - b*l, det), F(a*l - c*h, det)
        if all(i*x + j*y <= rhs for i,j,rhs in planes):
            result.add((x,y))
    return sorted(result)


class Blocks:
    def __init__(self):
        # For each (FE-1, FD-1) count pair, fill remaining weight with stock checks.
        # Stock work is positive and fixed to one, so this covers every smaller fill.
        es = np.arange(CAP//WE + 1, dtype=np.int64)
        lengths = (CAP - WE*es)//WD + 1
        self.e = np.repeat(es, lengths)
        self.d = np.arange(self.e.size, dtype=np.int64) - np.repeat(np.cumsum(lengths) - lengths, lengths)
        self.s = (CAP - WE*self.e - WD*self.d)//WS
        require(self.e.size == sum(1 + (CAP - WE*i)//WD for i in range(CAP//WE + 1)), 'Packing count mismatch')
        self.cache = {}

    def worst(self, point):
        if point in self.cache:
            return self.cache[point]
        x, y = point
        den = math.lcm(x.denominator, y.denominator)
        p, q = int(x*den), int(y*den)
        require(min(p,q) >= 0 and p*(CAP//WE) + q*(CAP//WD) + den*(CAP//WS) < 2**63, 'Integer score range')
        scores = self.e*p + self.d*q + self.s*den
        i = int(np.argmax(scores))
        row = (int(self.e[i]), int(self.d[i]), int(self.s[i]))
        value = F(int(scores[i]), den)
        require(value == x*row[0] + y*row[1] + row[2], 'Score replay mismatch')
        self.cache[point] = (row, value)
        return row, value


def frontier(blocks):
    # Start with the two single-algorithm blocks. Every added inequality comes
    # from a reachable block, so no safe CPU point can be cut away.
    cuts = {plane(r): r for r in [(CAP//WE,0,0), (0,CAP//WD,0)]}
    while True:
        points = corners(AXES + list(cuts))
        require(len(points) >= 3, 'Expected a bounded region with positive area')
        pending = {}
        for point in points:
            row, value = blocks.worst(point)
            if value > LIMIT:
                key = plane(row)
                require(key not in cuts, 'A retained corner violates its own constraint')
                pending[key] = row
        if not pending:
            break
        cuts.update(pending)
    # Linear work is bounded throughout this polygon if bounded at every corner.
    edges = {k:r for k,r in cuts.items() if sum(k[0]*x + k[1]*y == k[2] for x,y in points) >= 2}
    require(corners(AXES + list(edges)) == points, 'Dropping redundant planes moved a corner')
    return dict(sorted(edges.items())), points


def rational(v):
    return z3.RealVal(str(v.numerator) + '/' + str(v.denominator))


def certify(edges, points):
    x, y = z3.Reals('fe1_work fd1_work')
    def holds(k):
        a,b,c = k
        return a*x + b*y <= c
    # Generate the polygon independently as the convex hull of its verified corners.
    w = [z3.Real('w_' + str(i)) for i in range(len(points))]
    hull = z3.And(*[v >= 0 for v in w], sum(w) == 1,
                  x == sum(v*rational(p[0]) for v,p in zip(w,points)),
                  y == sum(v*rational(p[1]) for v,p in zip(w,points)))
    planes = AXES + list(edges)
    # A rational polygon with nonempty interior is bounded here if each positive
    # coordinate is bounded on its nonnegative axis by a retained packing.
    require(any(a > 0 for a,b,c in edges) and any(b > 0 for a,b,c in edges), 'Unbounded CPU coordinate')
    solver = z3.Solver()
    solver.add(hull, z3.Not(z3.And(*map(holds, planes))))
    require(solver.check() == z3.unsat, 'Convex combination violates a published limit')
    for k in edges:
        solver = z3.Solver()
        solver.add(*[holds(j) for j in planes if j != k], z3.Not(holds(k)))
        require(solver.check() == z3.sat, 'Published a redundant row')
    old_slice = min((F(c) - b*OLD_D)/a for a,b,c in edges if a)
    require(old_slice == OLD_E and all(a*OLD_E + b*OLD_D <= c for a,b,c in edges), 'Turn 1620 slice mismatch')
    require(plane((2508,0,6)) in edges and OLD_E*2508 + 6 == LIMIT, 'Binding block mismatch')
    max_d = min((F(c) - a*OLD_E)/b for a,b,c in edges if b)
    require(max_d >= OLD_D, 'Archived FD-1 cost falls outside the reproduced slice')
    return max_d


def archive(rows, max_d):
    cells = '\n'.join('  [{0}], [{1}], [{2}],'.format(*r) for r in rows)
    section = '\n'.join([MARK, '== FE-1 and FD-1 verification costs on a second CPU', '',
        'The R6.2 model reserves 1,018 WU per block and assigns 1,591, 1,780 and 1,446 WU to FE-1, FD-1 and stock-floor checks. Let $x$ be the larger FE-1 disclosure or reference cost and $y$ the FD-1 cost, in units where a stock-floor check costs one. The honest-work baseline is 2,306 in these units.', '',
        'For each row $(e,d,s)$ below, require $e x + d y + s <= 13836/5$. Passing every row is necessary and sufficient for this three-row work model. Each listed mix fits in a block. The verifier maximizes stock fill for every feasible pair of FE-1 and FD-1 counts and evaluates every corner using exact integer arithmetic.', '',
        '#table(columns: 3, table.header([FE-1 checks], [FD-1 checks], [Stock-floor checks]),', cells, ')', '',
        'At the recorded FD-1 cost of 5041162/4840145, the FE-1 limit is 2301/2090. At that exact FE-1 limit, the largest admissible FD-1 cost is ' + str(max_d) + '. CPU timings and the separate gate on auxiliary work must be checked on the target platform. The ARM64 timing gate remains open.', ''])
    original = DRAFT.read_bytes()
    encoded = section.encode()
    existing = original.replace(b'\r\n', b'\n')
    if MARK.encode() in existing:
        require(existing.count(MARK.encode()) == 1 and encoded in existing, 'Existing archive section differs')
        return 'already recorded'
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.joint-work-', suffix='.typ', delete=False) as out:
        candidate = Path(out.name)
    try:
        candidate.write_bytes(original + 2*newline + encoded.replace(b'\n', newline))
        with tempfile.TemporaryDirectory() as temp:
            subprocess.run(['typst','compile','--root',str(ROOT),str(candidate),str(Path(temp)/'private.pdf')], cwd=ROOT, check=True, timeout=90)
        os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
        require(DRAFT.read_bytes() == original and digest(PDF) == V08, 'Archive changed during typesetting')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'privately typeset and recorded'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(digest(PDF) == V08, 'Published v0.8 SHA-256 mismatch')
    receipts = [replay(rel) for rel in (ARCHITECT, STOCK)]
    blocks = Blocks()
    edges, points = frontier(blocks)
    max_d = certify(edges, points)
    rows = list(edges.values())
    evidence = [{'fe1':e,'fd1':d,'stock':s,'total_WU':1018 + WE*e + WD*d + WS*s} for e,d,s in rows]
    print(json.dumps({'status':'PASS','count_pairs':int(blocks.e.size),'binding_blocks':evidence,
        'vertices':[[str(x),str(y)] for x,y in points], 'fd1_limit_at_fe1_2301_over_2090':str(max_d),
        'replays':receipts,'z3':z3.get_version_string(),'published_v08_sha256':V08,
        'archive':archive(rows,max_d) if args.archive else 'verification only',
        'scope':'Static three-row charge model with fixed honest baseline and stock unit. ARM64 timing pending.',
        'public_release':False}, sort_keys=True))


if __name__ == '__main__':
    main()
