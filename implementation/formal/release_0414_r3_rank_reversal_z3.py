"""Check wire-compatible deficit scanning for the SIT-BIP-0414 R3 radix-4 profile."""
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
CHAINS = 128
CAP = 3
TARGET = 241
DEFICIT = CAP * CHAINS - TARGET
RANK_LIMIT = 1 << 240
ARCHIVE_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARKER = '// release-0414-r3-full-layer-rank-reversal'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def coefficient(rows, n, total):
    return rows[n][total] if 0 <= total <= CAP * n else 0


def coefficient_rows():
    rows = [[1]]
    for n in range(1, CHAINS + 1):
        row = [sum(coefficient(rows, n - 1, total - digit) for digit in range(CAP + 1))
               for total in range(CAP * n + 1)]
        require(row == row[::-1], f'complement symmetry at {n} chains')
        require(sum(row) == 4 ** n, f'layer partition at {n} chains')
        require(max(row).bit_length() <= 256, f'coefficient width at {n} chains')
        rows.append(row)
    return rows


def independent_count(n, total):
    if n == 0:
        return int(total == 0)
    if not 0 <= total <= CAP * n:
        return 0
    # Coefficient of x^total in (1-x^4)^n / (1-x)^n.
    return sum((-1) ** j * math.comb(n, j) * math.comb(total - 4 * j + n - 1, n - 1)
               for j in range(min(n, total // 4) + 1))


def decode(rows, n, total, rank):
    require(0 <= rank < coefficient(rows, n, total), 'rank outside layer')
    digits = []
    probes = 0
    for remaining in range(n - 1, -1, -1):
        for digit in range(CAP + 1):
            probes += 1
            width = coefficient(rows, remaining, total - digit)
            if rank < width:
                digits.append(digit)
                total -= digit
                break
            rank -= width
        else:
            raise RuntimeError('rank missed every branch')
    require((total, rank) == (0, 0), 'nonzero terminal state')
    return tuple(digits), probes


def formal_checks():
    widths = z3.Ints('w0 w1 w2 w3')
    rank = z3.Int('rank')
    size = sum(widths)
    reflected = size - 1 - rank
    results = {}
    for digit, width in enumerate(widths):
        before = sum(widths[:digit])
        after = sum(widths[digit + 1:])
        solver = z3.Solver()
        solver.add(*(w >= 0 for w in widths))
        solver.add(before <= rank, rank < before + width)
        require(solver.check() == z3.sat, f'empty control for digit {digit}')
        # In deficit order the same branch starts after all larger digits.
        solver.add(z3.Or(reflected < after, reflected >= after + width,
                         reflected - after != width - 1 - (rank - before)))
        result = solver.check()
        require(result == z3.unsat, f'branch reflection failed for digit {digit}')
        results[str(digit)] = str(result)
    # Branch reflection preserves the invariant recursively. At the singleton
    # terminal layer its unique rank is zero in both directions.
    digits = z3.IntVector('opening', CHAINS)
    solver = z3.Solver()
    solver.add(*(z3.And(d >= 0, d <= CAP) for d in digits), z3.Sum(digits) == TARGET)
    require(solver.check() == z3.sat, 'empty radix-4 profile')
    forward = z3.Sum([1 + d for d in digits])
    backward = z3.Sum([1 + CAP - d for d in digits])
    solver.add(z3.Or(forward != 369, backward != 271, forward - backward != 98))
    result = solver.check()
    require(result == z3.unsat, 'digit-probe count changed')
    return {'branch_residual_violation': results, 'probe_count_violation': str(result)}


def exercise(rows):
    for n, row in enumerate(rows):
        for total, count in enumerate(row):
            require(count == independent_count(n, total), f'coefficient mismatch at {(n, total)}')
    # Exhaust every rank against lexicographic enumeration on small trees.
    small_cases = 0
    for n in range(1, 6):
        ordinal = [0] * (CAP * n + 1)
        for expected in itertools.product(range(CAP + 1), repeat=n):
            total = sum(expected)
            rank = ordinal[total]
            ordinal[total] += 1
            size = coefficient(rows, n, total)
            direct, _ = decode(rows, n, total, rank)
            deficits, _ = decode(rows, n, CAP * n - total, size - 1 - rank)
            require(direct == expected == tuple(CAP - d for d in deficits), 'small oracle mismatch')
            small_cases += 1
    size = coefficient(rows, CHAINS, TARGET)
    require(size > RANK_LIMIT, 'full layer must extend beyond the 240-bit payment domain')
    ranks = {0, 1, RANK_LIMIT - 2, RANK_LIMIT - 1}
    # Cover both sides of every reachable first-digit boundary.
    boundary = 0
    for digit in range(CAP + 1):
        boundary += coefficient(rows, CHAINS - 1, TARGET - digit)
        ranks.update(r for r in (boundary - 1, boundary, boundary + 1) if 0 <= r < RANK_LIMIT)
    for index in range(512):
        digest = hashlib.sha256(b'Sitoshi R3 rank reversal vectors' + index.to_bytes(4, 'big')).digest()
        ranks.add(int.from_bytes(digest[:30], 'big'))
    vector_hash = hashlib.sha256()
    for rank in sorted(ranks):
        direct, original_probes = decode(rows, CHAINS, TARGET, rank)
        deficits, deficit_probes = decode(rows, CHAINS, DEFICIT, size - 1 - rank)
        require(direct == tuple(CAP - d for d in deficits), 'payment opening mismatch')
        require((original_probes, deficit_probes) == (369, 271), 'unexpected probe count')
        vector_hash.update(rank.to_bytes(30, 'big') + bytes(direct))
    first, _ = decode(rows, CHAINS, TARGET, 0)
    for wrong_rank in (0, RANK_LIMIT - 1):
        wrong, _ = decode(rows, CHAINS, DEFICIT, wrong_rank)
        require(first != tuple(CAP - d for d in wrong), 'wrong rank convention passed control')
    return {'full_layer_size': str(size), 'reflected_rank_bits_at_zero': (size - 1).bit_length(),
            'small_exhaustive_codewords': small_cases, 'production_ranks': len(ranks),
            'coefficient_entries': sum(map(len, rows)), 'wrong_conventions_rejected': 2,
            'rank_opening_sha256': vector_hash.hexdigest()}


def archive_identity():
    releases = ROOT / 'specs/releases'
    pdf = releases / 'Sitoshi-PQ-BTC-v1.3.pdf'
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    require(digest == ARCHIVE_SHA, 'v1.3 PDF digest mismatch')
    manifest = (releases / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    require(any(digest in line.lower() and pdf.name in line for line in manifest.splitlines()),
            'v1.3 manifest entry missing')
    return digest


def replay_w5():
    script = ROOT / 'implementation/formal/release_w5_p2mr_block_framing_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, check=True,
                         stdout=subprocess.PIPE, text=True)
    decoder = json.JSONDecoder()
    for line_start in range(len(run.stdout)):
        if run.stdout[line_start] != '{':
            continue
        try:
            report, _ = decoder.raw_decode(run.stdout, line_start)
        except ValueError:
            continue
        if report.get('status') != 'PASS' or 'limits' not in report:
            continue
        limits = report['limits']
        targets = {'FA': 1951, 'ML': 911, 'SLH': 139}
        for scheme, target in targets.items():
            row = limits[scheme]
            require((row['payments'], row['at_limit'], row['any_larger']) == (target, 'sat', 'unsat'),
                    f'W5 capacity mismatch for {scheme}')
        return targets
    raise RuntimeError('W5 produced no passing capacity receipt: ' + run.stdout[-1000:])


def update_draft(layer):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    section = f'''{MARKER}
== SIT-BIP-0414 R3 payment rank and verifier scan order

A radix-4 R3 payment selects a rank $r$ from a 240-bit digest prefix. Its 128 chain digits sum to 241. Let $N$ count all length-128 radix-4 strings with that sum. A verifier scanning deficits in ascending order starts at rank $N - 1 - r$ in the layer with digit sum 143. It subtracts each decoded deficit from 3 to recover the original chain digit. The full layer has {layer['full_layer_size']} members. Reflecting rank zero requires {layer['reflected_rank_bits_at_zero']} bits of workspace for the reflected integer.

The two orders assign equal widths to corresponding branches. Their residual ranks sum to the branch width minus one after every digit, preserving all 128 opening positions. A linear scan testing candidates from zero through the selected value takes exactly 369 probes in digit order and 271 in deficit order. Both counts include the successful probe at each position. Reflecting around the largest 240-bit input selects different openings even at rank zero.

The 98-probe reduction applies to this decoder. Turn 2235 priced the profile at 6,095 WU against 4,864 WU declared under its host calibration. Repricing still needs full-verifier measurements on the supported consumer paths. A restored wallet still needs the stateless sibling for a fresh payment choice.
'''
    original = draft.read_bytes()
    existing = original.decode('utf-8').replace('\r\n', '\n')
    if MARKER in existing:
        require(existing.count(MARKER) == 1 and section in existing, 'archival section differs')
        return 'already present'
    append = '\n\n' + section
    if b'\r\n' in original:
        append = append.replace('\n', '\r\n')
    with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='release-rank-order-', suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(original + append.encode('utf-8'))
        shutil.copymode(draft, candidate)
        with tempfile.TemporaryDirectory() as tmpdir:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(tmpdir) / 'draft-check.pdf')], cwd=ROOT, check=True)
        require(draft.read_bytes() == original, 'archival draft changed during verification')
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    digest = archive_identity()
    formal = formal_checks()
    vectors = exercise(coefficient_rows())
    capacities = replay_w5()
    draft_state = update_draft(vectors)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'formal': formal,
                      'vectors': vectors, 'digit_probes': 369, 'deficit_probes': 271,
                      'W5_replayed_payments': capacities, 'v1.3_sha256': digest,
                      'draft': draft_state}, sort_keys=True))


if __name__ == '__main__':
    main()
