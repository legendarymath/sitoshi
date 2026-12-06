"""Exact worst-case parallel link rounds for fixed-chain, forward-only OTS codes.

Each signature supplies one value per chain. A codeword is its vector of
remaining verification distances. Distinct digest ranks must be incomparable
coordinatewise. The setup budget is the sum of public chain lengths. In a
round, each lane advances one chain by one link. Chain state may move between
lanes at round boundaries. Hash latency, rank decoding, and lane movement are
outside this model. Run with --archive to update the private Typst draft.
"""
import argparse
import hashlib
import itertools
import json
import os
import stat
import subprocess
import tempfile
from math import comb
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
BEGIN = '// BEGIN release-ots-parallel-round-capacity'
END = '// END release-ots-parallel-round-capacity'


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def formal_checks():
    results = {}

    def check(name, expected, *conditions):
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(*conditions)
        actual = solver.check()
        require(actual == expected, (name, str(actual), solver.reason_unknown()))
        results[name] = str(actual)

    def lo(x, y):
        return z3.If(x <= y, x, y)

    def hi(x, y):
        return z3.If(x >= y, x, y)

    # A symmetric chain of length a times [0,b] splits into chains j.
    # Chain j runs right from (0,j) and then up to (a-j,b). Its start
    # and end ranks sum to a+b. Induct over coordinates, translating ranks
    # by the old chain's starting rank at each product. Every chain that
    # reaches an allowed rank <= V crosses min(V, floor(total_cap/2)).
    # It contains at most one point of any antichain. The crossing layer
    # itself is an antichain, so its coefficient is the exact capacity.
    a, b, x, y, j, s, k = z3.Ints('a b x y j s k')
    box = z3.And(a >= 0, b >= 0, x >= 0, x <= a, y >= 0, y <= b)
    index = lo(y, a - x)
    rank = x + y
    check('rectangle_point_has_symmetric_chain', z3.unsat, box,
          z3.Or(index < 0, index > lo(a, b), rank < index,
                rank > a + b - index, lo(rank - index, a - index) != x))
    path = z3.And(a >= 0, b >= 0, j >= 0, j <= lo(a, b),
                  s >= j, s <= a + b - j)
    px = lo(s - j, a - j)
    py = s - px
    check('every_intermediate_rank_has_a_point', z3.unsat, path,
          z3.Or(px < 0, px > a, py < 0, py > b, lo(py, a - px) != j))
    nx = lo(s + 1 - j, a - j)
    check('successor_advances_one_coordinate', z3.unsat, path, s < a + b - j,
          z3.Or(nx < px, s + 1 - nx < py))
    v = z3.Int('rank_budget')
    middle = lo(v, (a + b) / 2)
    check('occupied_chain_crosses_counted_layer', z3.unsat, path, s <= v,
          z3.Or(middle < j, middle > a + b - j))

    # Moving one unit from the longer cap to the shorter one increases the
    # pair coefficient exactly on [b+1,a-1]. Convolution with the other
    # nonnegative factors preserves the inequality at each rank.
    def pair_count(left, right):
        return hi(0, lo(left, k) - hi(0, k - right) + 1)

    delta = z3.If(z3.And(k >= b + 1, k <= a - 1), 1, 0)
    check('balancing_dominates_at_every_rank', z3.unsat, b >= 0, a >= b + 2,
          pair_count(a - 1, b + 1) - pair_count(a, b) != delta)

    # Sufficiency of the lane bounds: lay jobs end-to-end in lane-major
    # order in a lanes-by-T rectangle. A job of length <= T crossing a lane
    # boundary occupies two disjoint time intervals. Execute its steps in
    # chronological order. This uses migration, never parallelism inside a job.
    t, offset, length = z3.Ints('t offset length')
    check('wrapped_job_has_disjoint_rounds', z3.unsat, t > 0, offset >= 0,
          offset < t, length >= 0, length <= t, offset + length > t,
          offset + length - t > offset)

    # External control: the WOTS+ base-16 message/checksum encoding used
    # inside SLH-DSA-SHA2-128s. Each checksum is represented by three digits.
    left = z3.IntVector('msg_a', 32)
    right = z3.IntVector('msg_b', 32)
    ca = z3.IntVector('check_a', 3)
    cb = z3.IntVector('check_b', 3)
    ranges = [z3.And(q >= 0, q <= 15) for vec in (left, right, ca, cb) for q in vec]
    def checksum(digits):
        return 256 * digits[0] + 16 * digits[1] + digits[2]
    constraints = ranges + [checksum(ca) == 480 - z3.Sum(left),
                            checksum(cb) == 480 - z3.Sum(right),
                            z3.Sum(right) > z3.Sum(left)]
    constraints.extend(left[i] <= right[i] for i in range(32))
    check('wots_message_order_control', z3.sat, *constraints)
    check('wots_checksum_rules_out_strict_forward_order', z3.unsat, *constraints,
          *[ca[i] <= cb[i] for i in range(3)])
    return results


def balanced_caps(n, setup, rounds):
    # Verification distances are also capped by rounds. Unused setup can
    # extend the public chains without invalidating the selected distances.
    q, r = divmod(min(setup, n * rounds), n)
    return (q,) * (n - r) + (q + 1,) * r


def capacity(n, setup, lanes, rounds):
    caps = balanced_caps(n, setup, rounds)
    level = min(lanes * rounds, sum(caps) // 2)
    # Coefficient of x^level in the product of the balanced chain factors.
    # Increasing a cap embeds the old feasible poset. At fixed cap sum,
    # balancing maximizes each coefficient by the pair identity above.
    q = caps[0]
    small = caps.count(q)
    large = n - small
    count = 0
    for i in range(small + 1):
        for j in range(large + 1):
            remainder = level - i * (q + 1) - j * (q + 2)
            if remainder < 0:
                break
            ways = comb(small, i) * comb(large, j) * comb(remainder + n - 1, n - 1)
            count += (-1) ** (i + j) * ways
    return count, level, caps


def suffix_counts(caps, level):
    # Independent coefficient calculation and exact lexicographic unranking.
    rows = [[1] + [0] * level]
    for cap in reversed(caps):
        after = rows[-1]
        row = []
        window = 0
        for s in range(level + 1):
            window += after[s]
            if s > cap:
                window -= after[s - cap - 1]
            row.append(window)
        rows.append(row)
    return list(reversed(rows))


def decode(rows, caps, level, rank):
    result = []
    for i, cap in enumerate(caps):
        for distance in range(min(level, cap) + 1):
            count = rows[i + 1][level - distance]
            if rank < count:
                result.append(distance)
                level -= distance
                break
            rank -= count
        else:
            raise ValueError('rank exceeds layer')
    require(level == rank == 0, 'incomplete unranking')
    return result


def schedule(distances, lanes, rounds):
    used = [0] * rounds
    cursor = 0
    for distance in distances:
        require(distance <= rounds, 'chain too deep')
        # Each chain occupies consecutive slots modulo rounds. The per-chain
        # offsets are distinct, and the chronological execution preserves order.
        for slot in range(cursor, cursor + distance):
            used[slot % rounds] += 1
        cursor += distance
    require(max(used) <= lanes and sum(used) == sum(distances), 'invalid schedule')
    return {'links': cursor, 'peak_lanes': max(used), 'deepest_chain': max(distances)}


def panel(label, bits, setup, lanes):
    n = 23
    target = 1 << bits
    low, high = 0, setup
    require(capacity(n, setup, lanes, high)[0] >= target, 'insufficient setup')
    while high - low > 1:
        mid = (low + high) // 2
        if capacity(n, setup, lanes, mid)[0] >= target:
            high = mid
        else:
            low = mid
    below = capacity(n, setup, lanes, low)[0]
    count, level, caps = capacity(n, setup, lanes, high)
    require(below < target <= count, 'threshold bracket')
    rows = suffix_counts(caps, level)
    require(rows[0][level] == count, 'DP and inclusion-exclusion disagree')
    ranks = (0, target // 2, target - 1)
    vectors = [decode(rows, caps, level, r) for r in ranks]
    require(len(set(map(tuple, vectors))) == len(ranks), 'distinct rank check')
    schedules = [schedule(vector, lanes, high) for vector in vectors]
    return {'profile': label, 'digest_rank_bits': bits, 'setup_budget_links': setup,
            'lanes': lanes, 'min_worst_case_rounds': high, 'layer_links': level,
            'capacity_one_round_below': str(below), 'capacity_at_threshold': str(count),
            'effective_caps': caps, 'schedule_controls': schedules}


def small_oracle():
    # Exhaustively compute width by bipartite matching on the strict order.
    # This check uses neither a middle-layer theorem nor balanced input caps.
    def width(points):
        edges = [[j for j, b in enumerate(points) if a != b and
                  all(x <= y for x, y in zip(a, b))] for a in points]
        match = {}
        def augment(i, seen):
            for j in edges[i]:
                if j in seen:
                    continue
                seen.add(j)
                if j not in match or augment(match[j], seen):
                    match[j] = i
                    return True
            return False
        return len(points) - sum(augment(i, set()) for i in range(len(points)))

    cases = 0
    for setup, lanes, rounds in itertools.product(range(7), (1, 2, 3), range(4)):
        best = 0
        for a in range(setup + 1):
            for b in range(setup - a + 1):
                caps = (a, b, setup - a - b)
                vectors = itertools.product(*(range(min(c, rounds) + 1) for c in caps))
                best = max(best, width([v for v in vectors if sum(v) <= lanes * rounds]))
        require(best == capacity(3, setup, lanes, rounds)[0], (setup, lanes, rounds))
        cases += 1
    return cases


def archive(panels):
    section = [BEGIN, '= Parallel SHA-256 verification of fixed-chain signatures', '',
               'Turn 1407 used 23 chain values in a 660-byte payload. The one-item witness occupies 664 bytes. With a setup budget of 154,974 links, its verifier advanced 28,903 links. Turn 1409 used a 16-bit salt filter and reported 23,402 verification links and a median verification time of 2,813.225 microseconds. Its median completed signing time was 30.497536 milliseconds. Turn 1410 stopped during native compilation.', '',
               'The following bounds apply to a verifier that can move a chain between lanes at each round boundary. Every chain advances by at most one link per round. The model permits any pairwise incomparable encoding of the indicated digest ranks and any distribution of the setup budget across 23 chains. The filtered row counts ranks conditional on finding a qualifying salt.', '']
    for row in panels:
        section.append(f"- {row['profile']}, {row['lanes']} lane(s). The minimum worst-case schedule is {row['min_worst_case_rounds']:,} rounds with a setup budget of {row['setup_budget_links']:,} links. The constructed layer contains exactly {row['layer_links']:,} verification links per signature.")
    section += ['', 'A symmetric-chain decomposition gives the largest feasible set of incomparable vectors. Independent coefficient calculations bracket the minimum at consecutive round counts. These schedules measure serial dependencies and lane occupancy. Native end-to-end timing, multi-target security of the 28-byte links, and safe restoration of a one-time key remain open. The council records no change to consensus pricing or the restored-signer veto.', END]
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in source else '\n'
    body = newline.join(section)
    if BEGIN in source or END in source:
        require(source.count(BEGIN) == source.count(END) == 1, 'ambiguous archive markers')
        start, finish = source.index(BEGIN), source.index(END)
        require(start < finish, 'invalid archive marker order')
        updated = source[:start] + body + source[finish + len(END):]
    else:
        updated = source + newline * 2 + body + newline
    temp = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            temp = Path(f.name)
            f.write(updated.encode('utf-8'))
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(pdf)], check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private compile produced no PDF')
        require(DRAFT.read_bytes() == original, 'archival draft changed during private build')
        if updated != source:
            os.chmod(temp, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(temp, DRAFT)
            return 'updated after private build'
        return 'already current, private build passed'
    finally:
        if temp is not None and temp.exists():
            temp.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'v0.7 checksum')
    checks = formal_checks()
    cases = small_oracle()
    # Reproduce feasibility of the two published scalar work budgets.
    profiles = [('Turn 1407 full digest', 256, 154974, 28903),
                ('Turn 1409 filtered digest', 240, 23 * 2035, 23402)]
    panels = []
    for label, bits, setup, scalar_links in profiles:
        count, _, _ = capacity(23, setup, 1, scalar_links)
        require(count >= 1 << bits, (label, 'published scalar budget'))
        for lanes in (1, 8):
            panels.append(panel(label, bits, setup, lanes))
    archive_result = archive(panels) if args.archive else 'check only'
    print(json.dumps({'status': 'PASS', 'z3': checks, 'z3_version': z3.get_version_string(),
                      'exhaustive_small_budget_cases': cases, 'panels': panels,
                      'public_v07_sha256': PUBLIC_SHA, 'archive': archive_result,
                      'scope': 'Ideal preemptible link rounds per signature. The 240-bit row assumes a qualifying salt. Security, native verify time and wallet recovery remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
