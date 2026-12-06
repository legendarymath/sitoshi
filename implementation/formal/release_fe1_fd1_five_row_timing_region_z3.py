"""Reproduce the FE-1 timing polygon and certify its extension to all stock R6.5 rows."""
import argparse
import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import numpy as np
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
PUBLIC_HASH = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
REPLAYS = {
    'implementation/formal/release_r65_mixed_row_work_bound_z3.py': '340a2347d5d8ac6a4ead079810a4ea3ef8bb18aa10536a8893c998d640ba16ec',
    'specs/drafts/sit_bip_0304_r6_2_portable_gate_d_limits.py': 'e8085c240d3c5e1dc436b196ffb62ac76db9c0c50720843b641d46fccdc219b0',
}
BLOCK = 4_000_000
FIXED = 1018
ROOM = BLOCK - FIXED
FE_WU, FD_WU = 1591, 1780
FALCON_H = 2306
LIMIT = F(6 * FALCON_H, 5)
# Each H is the honest per-block check count in the archived R6.5 model.
STOCK = [('Falcon', 1446, 2306), ('ML-DSA-44', 3256, 1024), ('SLH-DSA', 6721, 496)]
UNIT = math.lcm(*(F(FALCON_H, h).denominator for _, _, h in STOCK))
PUBLISHED = {tuple(map(F, pair.split())) for pair in (
    '0 0', '0 6793/5515', '18088/16545 6793/5515', '15271/13872 142387/115600',
    '149749/136020 670153/544080', '7104786/6453415 7948782/6453415',
    '207359/188348 1159943/941740', '178963/162555 40037/32511',
    '55229/50165 61559/50165', '2301/2090 0', '2301/2090 1256/1045')}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay_baselines():
    require(digest(PUBLIC) == PUBLIC_HASH, 'Published v0.8 checksum differs')
    for name, expected in REPLAYS.items():
        source = ROOT / name
        require(digest(source) == expected, 'Baseline source differs: ' + name)
        subprocess.run([sys.executable, '-B', str(source)], cwd=ROOT, check=True, timeout=90)


def stock_envelope():
    # best[b] is maximum stock work achievable with AT MOST b WU. Units are exact.
    best = np.zeros(ROOM + 1, dtype=np.int64)
    rows = [(weight, int(UNIT * F(FALCON_H, h))) for _, weight, h in STOCK]
    for weight, gain in rows:
        cost, work = weight, gain
        while cost <= ROOM:
            np.maximum(best[cost:], best[:-cost] + work, out=best[cost:])
            cost *= 2
            work *= 2
    # Independent optimality check: remove one check from an optimal nonempty mix.
    recurrence = np.zeros_like(best)
    for weight, gain in rows:
        np.maximum(recurrence[weight:], best[:-weight] + gain, out=recurrence[weight:])
    require(np.array_equal(best, recurrence), 'Stock work fails its one-check recurrence')
    return best


def candidate_counts():
    counts = np.arange(ROOM // FE_WU + 1, dtype=np.int64)
    lengths = (ROOM - FE_WU * counts) // FD_WU + 1
    fe = np.repeat(counts, lengths)
    offsets = np.cumsum(lengths) - lengths
    fd = np.arange(fe.size, dtype=np.int64) - np.repeat(offsets, lengths)
    remaining = ROOM - FE_WU * fe - FD_WU * fd
    require(int(remaining.min()) >= 0 and fe.size == 2825822, 'Turn 1632 count domain differs')
    return fe, fd, remaining


def clip(vertices, cut):
    a, b, limit = cut
    result = []
    for p, q in zip(vertices, vertices[1:] + vertices[:1]):
        dp = a * p[0] + b * p[1] - limit
        dq = a * q[0] + b * q[1] - limit
        if (dp > 0) != (dq > 0):
            t = dp / (dp - dq)
            result.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
        if dq <= 0:
            result.append(q)
    return list(dict.fromkeys(result))


def timing_region(fe, fd, stock_work):
    @lru_cache(maxsize=None)
    def worst(point):
        x, y = point
        scale = math.lcm(x.denominator, y.denominator, UNIT)
        a, b = int(scale * x), int(scale * y)
        stock_factor = scale // UNIT
        bound = int(fe.max()) * a + int(fd.max()) * b + int(stock_work.max()) * stock_factor
        require(0 <= bound < 2**63, 'Objective exceeds exact int64 range')
        scores = fe * a + fd * b + stock_work * stock_factor
        i = int(np.argmax(scores))
        cut = (int(fe[i]), int(fd[i]), LIMIT - F(int(stock_work[i]), UNIT))
        return F(int(scores[i]), scale), cut

    # Pure FE-1 and pure FD-1 each rule out a coordinate of 2.
    require(all(2 * (ROOM // w) > LIMIT for w in (FE_WU, FD_WU)), 'Initial rectangle too small')
    vertices = [(F(0), F(0)), (F(2), F(0)), (F(2), F(2)), (F(0), F(2))]
    cuts = []
    while True:
        violated = []
        for point in vertices:
            work, cut = worst(point)
            if work > LIMIT and cut not in violated:
                violated.append(cut)
        if not violated:
            break
        for cut in violated:
            require(cut not in cuts, 'Repeated violated inequality')
            vertices = clip(vertices, cut)
            cuts.append(cut)
        require(len(vertices) >= 3, 'No two-dimensional admissible region')
    # Each cut came from a feasible count pair and an attainable stock optimum.
    # Every feasible mix has affine work, hence attains its polygon maximum at a vertex.
    return vertices, cuts, worst


def rational(value):
    return z3.Q(value.numerator, value.denominator)


def compare_regions(old_cuts, new_cuts, displaced):
    x, y = z3.Reals('fe1_time fd1_time')

    def inside(cuts):
        return z3.And(x >= 0, y >= 0, x <= 2, y <= 2,
                      *[a * x + b * y <= rational(rhs) for a, b, rhs in cuts])

    old, new = inside(old_cuts), inside(new_cuts)
    answers = []
    for condition in (z3.And(new, z3.Not(old)), z3.And(old, z3.Not(new))):
        solver = z3.SolverFor('QF_LRA')
        solver.add(condition)
        answers.append(solver.check())
    require(answers[0] == z3.unsat, 'Adding verification rows enlarged the timing region')
    require(answers[1] == (z3.sat if displaced else z3.unsat), 'Z3 and vertex replay disagree')
    return [str(answer) for answer in answers]


def archive(vertices, displaced):
    start = '// BEGIN verified FE-1 five-row timing region'
    end = '// END verified FE-1 five-row timing region'
    pairs = '\n'.join('- FE-1 ' + str(x) + ', FD-1 ' + str(y) + '.' for x, y in sorted(vertices))
    text = ('\n\n' + start + '\n== FE-1 and FD-1 timing limits with three stock signature rows\n'
            'Turn 1632 measured admissibility in a three-row charge model. The release replay reproduced all 11 vertices. '
            'Adding the adopted ML-DSA-44 and SLH-DSA-SHA2-128s floors excludes ' + str(len(displaced)) + ' of those vertices. '
            'The enumeration reserves 1,018 WU once per block and tests all 2,825,822 FE-1 and FD-1 count pairs. '
            'At each remaining weight it uses the greatest attainable stock work under the three R6.5 charges.\n\n'
            'Both coordinates express per-check CPU time in units of one stock Falcon check on the same CPU. '
            'The convex hull of the following points is the exact admissible region under the recorded honest baselines. '
            'A CPU measurement must use both coordinates together. ARM64 timing remains pending. The model prices checks at their row floors. '
            'Transaction framing and other validation work require separate accounting.\n\n' + pairs + '\n' + end + '\n')
    before = DRAFT.read_bytes()
    source = before.decode('utf-8')
    if start in source or end in source:
        require(source.count(start) == source.count(end) == 1 and text.strip() in source,
                'Existing archival entry differs from replay')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent, prefix='.fe-five-') as work:
        # Keep the candidate in the draft directory so relative Typst imports resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as candidate:
            path = Path(candidate.name)
        try:
            path.write_bytes(before + text.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(work) / 'private.pdf')],
                           cwd=ROOT, check=True, timeout=120)
            require(DRAFT.read_bytes() == before, 'Draft changed during private typesetting')
            require(digest(PUBLIC) == PUBLIC_HASH, 'Public archive checksum differs')
            os.replace(path, DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return 'privately typeset and recorded'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replay_baselines()
    fe, fd, remaining = candidate_counts()
    old, old_cuts, _ = timing_region(fe, fd, UNIT * (remaining // STOCK[0][1]))
    require(set(old) == PUBLISHED, 'Published three-row polygon did not reproduce')
    new, new_cuts, worst = timing_region(fe, fd, stock_envelope()[remaining])
    displaced = sorted(p for p in old if worst(p)[0] > LIMIT)
    inclusion = compare_regions(old_cuts, new_cuts, displaced)
    entry = archive(new, displaced) if args.archive else 'replay only'
    print(json.dumps({'status': 'PASS', 'three_row_vertices_reproduced': len(old),
                      'candidate_count_pairs': int(fe.size), 'stock_residual_budgets_checked': ROOM + 1,
                      'five_row_vertices_FE1_FD1': [[str(x), str(y)] for x, y in sorted(new)],
                      'excluded_old_vertices_FE1_FD1': [[str(x), str(y)] for x, y in displaced],
                      'z3_new_outside_old_then_old_outside_new': inclusion, 'z3_version': z3.get_version_string(),
                      'replayed_source_sha256': REPLAYS, 'v08_sha256': PUBLIC_HASH,
                      'archive': entry, 'public_release': False, 'hardware_timing_measured': False}))


if __name__ == '__main__':
    main()
