"""Reproduce two R13 depth benchmarks and check their dependence on relay evidence.

Run from any directory. Pass --update-archive to install the rendered draft.
The five unknowns are a constructed audit fixture. No relay frequency is estimated.
"""
import argparse
import hashlib
import itertools
import json
import shutil
import subprocess
import sys
import tempfile
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
N = 2016
YEAR = 52560
SCALE = 10**6
MARGIN = F(1, 20)
TARGET = F(1, 1000)
BEGIN = '// BEGIN release_hourglass_relay_evidence_z3'
END = '// END release_hourglass_relay_evidence_z3'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def score_check():
    # All blocks omit the canary. For the five unresolved blocks the chain
    # establishes the fee, but the observer lacks the standalone relay history.
    qualified = [z3.Bool(f'qualified_{i}') for i in range(5)]
    score = z3.Sum([z3.If(q, 0, 1) for q in qualified])
    solver = z3.Solver()
    solver.add(z3.Or(score < 0, score > 5))
    check(solver.check() == z3.unsat, 'score escaped its evidence interval')
    counts = [0] * 6
    for history in itertools.product((False, True), repeat=5):
        expected = history.count(False)
        solver = z3.Solver()
        solver.add(*[q == observed for q, observed in zip(qualified, history)])
        check(solver.check() == z3.sat, 'inconsistent completion')
        solver.add(score != expected)
        check(solver.check() == z3.unsat, 'score disagreed with direct count')
        counts[expected] += 1
    check(counts == [comb(5, j) for j in range(6)], 'incomplete enumeration')
    return counts


def share_bracket(k):
    # Invert Pr_p[X <= k] = 1/40. Compare integers before rounding p to ppm.
    low, high = 0, SCALE
    denominator = SCALE**N
    while high - low > 1:
        p = (low + high) // 2
        tail = sum(comb(N, j) * p**j * (SCALE-p)**(N-j) for j in range(k+1))
        if 40 * tail >= denominator:
            low = p
        else:
            high = p
    return F(low, SCALE), F(high, SCALE)


@lru_cache(maxsize=None)
def per_attempt(q, depth):
    # Start with the origin block. A tie continues the first-seen race.
    @lru_cache(maxsize=None)
    def reach(remaining, lead):
        if lead < 0:
            return F(0)
        if remaining == 0:
            return F(1)
        return q * reach(remaining-1, lead+1) + (1-q) * reach(remaining, lead-1)
    return reach(depth-1, 1)


def annual_bounds(shares, depth):
    # R13 uses 1-(1-P)^(YEAR*h). Bound the real exponent from both sides.
    # For the lower integer count use two terms of inclusion-exclusion.
    # For the upper integer count use the union bound. P increases with q
    # by coupling each block draw to the same uniform random number.
    low, high = shares
    n_low = YEAR * low // 1
    n_high = -((-YEAR * high) // 1)
    p_low = per_attempt(low + MARGIN, depth)
    p_high = per_attempt(high + MARGIN, depth)
    return max(F(0), n_low*p_low - comb(n_low, 2)*p_low**2), min(F(1), n_high*p_high)


def depth_certificate(k):
    shares = share_bracket(k)
    rows = []
    for depth in range(6, 13):
        low, high = annual_bounds(shares, depth)
        rows.append({'depth': depth, 'annual_lower': str(low), 'annual_upper': str(high)})
        if high <= TARGET:
            return {'score': k, 'share_upper_limit_bracket_ppm': [int(p*SCALE) for p in shares], 'first_passing_depth': depth, 'bounds': rows}
        check(low > TARGET, f'interval too wide to classify score {k}, depth {depth}')
    raise ValueError(f'no certified depth for score {k}')


def replay():
    binding = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    subprocess.run([sys.executable, str(binding)], cwd=ROOT, check=True)
    p = per_attempt(F(1, 20), 6)
    check(p == F('0.0000340936130859375'), 'Turn 150 per-attempt replay')
    check(per_attempt(F(3, 100), 6) == F(143159283885771, 50000000000000000000), 'Turn 143 race replay')
    with localcontext() as ctx:
        ctx.prec = 55
        per = Decimal(p.numerator) / Decimal(p.denominator)
        annual = 1 - (1-per)**(YEAR//20)
        check(abs(annual - Decimal('0.085702750916865')) < Decimal('1e-12'), 'fixed-template annual replay')
    return str(annual)


def archive(rows, install):
    depths = ', '.join(str(r['first_passing_depth']) for r in rows)
    section = '\n'.join([BEGIN,
        '= Hourglass R13 and incomplete relay records',
        'R13 counts a canary inclusion, a coinbase-only block, or a block offering no qualifying low-fee transaction toward its score. To credit an omission, the reviewer needs evidence that a qualifying transaction was publicly relayed on its own. A confirmed transaction records its inclusion. Its earlier standalone relay history requires a separate observation.',
        '',
        'In the audit fixture, all 2,016 blocks omit the canary. The reviewer has evidence of a qualifying transaction for 2,011 blocks. Each of the remaining five contains a low-fee transaction with unresolved relay history. The 32 possible assignments give scores from 0 through 5. In increasing score order, the reproduced confirmation depths are ' + depths + '. The assignments enumerate compatible histories and carry no probability weights.',
        '',
        'These depths use a single review, a one-sided 97.5% binomial upper limit, a 5% assumed share extending unchecked blocks in addition to the origin share, and the fixed-template annual model with a loss target of 0.001. An archive can report the score interval and the depth at its upper endpoint. Interpreting that depth as a risk bound still requires the R13 miner-behavior assumptions, including that the opportunity attributed to a miner was available to it.',
        '',
        'Turn 167 also tested the extension assumption. In its modeled 10% header-trusting scenario, the reported violation rates were 1.0 with a 5% allowance and 0.00942 with a 10% allowance. These are simulation results for that scenario. Miner readiness and the deployment veto remain open.',
        '',
        '= ML-DSA key references under parallel verification',
        'Turn 166 timed key resolution and verification for 512 signed messages in 16 transactions. At 1, 2, 4 and 8 workers, the reported reference-to-full-key wall-time ratios were 0.9945, 0.9790, 0.9738 and 0.9933. The R6.8 reference saves 1,315 relay bytes per referenced input in the Turn 58 framing. Turn 166 supplies no basis for a consensus verification discount on other implementations or hardware.', END])
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    check(text.count(BEGIN) == text.count(END) and text.count(BEGIN) <= 1, 'ambiguous archive markers')
    if BEGIN in text:
        start = text.index(BEGIN)
        stop = text.index(END, start) + len(END)
        candidate = text[:start] + section + text[stop:]
    else:
        candidate = text + '\n\n' + section + '\n'
    data = candidate.encode('utf-8')
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        work = Path(tmp)
        # Keep the source beside the real draft so relative includes resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            path = Path(f.name)
        try:
            shutil.copymode(DRAFT, path)
            path.write_bytes(data)
            pdf = work / 'archive.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], check=True)
                rendered = pdf.read_bytes()
            else:
                import typst
                rendered = typst.compile(str(path), root=str(ROOT))
            check(rendered.startswith(b'%PDF-'), 'archival render failed')
            check(DRAFT.read_bytes() == original, 'archival draft changed during verification')
            if install and data != original:
                path.replace(DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    check(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v0.1 checksum mismatch')
    annual = replay()
    counts = score_check()
    rows = [depth_certificate(k) for k in range(6)]
    depths = [r['first_passing_depth'] for r in rows]
    check(depths[0] == 7 and depths[5] == 8, 'Turn 167 endpoints did not reproduce')
    check(depths == sorted(depths), 'depth decreased within evidence interval')
    digest = archive(rows, args.update_archive)
    print(json.dumps({'compatible_histories_by_score': counts, 'annual_replay': annual, 'depth_certificates': rows, 'archival_candidate_sha256': digest, 'public_v01_sha256': PUBLIC_SHA}, indent=2))
    print('PASS migration binding, race benchmarks, R13 depth endpoints, relay evidence interval and archival render')


if __name__ == '__main__':
    main()
