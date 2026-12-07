'''Reproduce the complete-panel agreement calculation using stock PQ signatures on one host.'''
import hashlib
import itertools
import json
import os
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from statistics import median

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
LIMIT = Fraction(21, 20)
SUITES = ('ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s')
START = '// BEGIN release-pq-complete-peer-panel-v1'
END = '// END release-pq-complete-peer-panel-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def solve(name, expected, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    result = solver.check()
    require(result == expected, f'{name}: expected {expected}, got {result}')
    return str(result)


def formal_checks():
    # Each symbolic cell says that one peer met the tolerance for one suite.
    cells = [[z3.Bool(f'p{p}_s{s}') for s in range(3)] for p in range(5)]
    complete = [z3.And(*row) for row in cells]
    quorum = z3.PbGe([(value, 1) for value in complete], 3)
    groups = itertools.combinations(range(5), 3)
    explicit = z3.Or(*[z3.And(*[cells[p][s] for p in group for s in range(3)]) for group in groups])
    per_suite = z3.And(*[z3.PbGe([(row[s], 1) for row in cells], 3) for s in range(3)])
    x, y = z3.Reals('suite_time_factor denominator_time_factor')
    band = [20 * x <= 21, 21 * x >= 20, 20 * y <= 21, 21 * y >= 20]
    # x/y is the peer's normalized measurement divided by the reference's.
    # The historical Falcon calibration had H=2306 checks. Use whole checks and WU.
    n = z3.Int('whole_checks')
    return {
        'complete_quorum_equivalence': solve('panel quorum', z3.unsat, quorum != explicit),
        'complete_implies_per_suite': solve('component coverage', z3.unsat, quorum, z3.Not(per_suite)),
        'per_suite_can_use_different_peers': solve('distinct component majorities', z3.sat, per_suite, z3.Not(quorum)),
        'normalized_two_sided_bound': solve('ratio bound', z3.unsat, *band, z3.Or(400*x > 441*y, 400*y > 441*x)),
        'normalized_upper_endpoint_reachable': solve('ratio endpoint', z3.sat, *band, 400*x == 441*y),
        'historical_1446_cap': solve('Falcon safe debit', z3.unsat, n >= 0, 1446*n <= 4000000, 5*n > 6*2306),
        'historical_1445_boundary': solve('Falcon adjacent debit', z3.sat, n == 2768, 1445*n <= 4000000, 5*n > 6*2306),
    }


def physical_cores(allowed):
    selected = {}
    for cpu in sorted(allowed):
        topology = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology')
        package = int((topology / 'physical_package_id').read_text())
        core = int((topology / 'core_id').read_text())
        require(min(package, core) >= 0, 'Linux did not identify physical core topology')
        selected.setdefault((package, core), cpu)
    # Keep the six measurements within one package to control for socket differences.
    for package in sorted({key[0] for key in selected}):
        rows = [(cpu, pkg, core) for (pkg, core), cpu in selected.items() if pkg == package]
        if len(rows) >= 6:
            return rows[:6]
    raise RuntimeError('Six allowed Linux-reported physical cores on one package are required for this panel')


def make_fixtures():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    choices = ((SUITES[0],), (SUITES[1],), ('SLH_DSA_PURE_SHA2_128S', SUITES[2]))
    fixtures, batches, names = {}, {}, {}
    for suite, options, repeats in zip(SUITES, choices, (32, 32, 4)):
        name = next((item for item in options if item in enabled), None)
        require(name is not None, f'Missing installed pure signature implementation for {suite}')
        names[suite], batches[suite], fixtures[suite] = name, repeats, []
        for k in range(3):
            digest = hashlib.sha256(f'Sitoshi peer panel v1/{suite}/{k}'.encode()).digest()
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(digest)
                require(signer.verify(digest, sig, pk), f'enrollment verification failed for {suite}')
                require(not signer.verify(digest[::-1], sig, pk), f'changed digest accepted for {suite}')
            fixtures[suite].append((digest, sig, pk))
    return names, fixtures, batches


def measure(cores, names, fixtures, batches):
    rows = []
    orders = list(itertools.permutations(SUITES))
    # A balanced six-period order puts every core in every visit position once.
    base = (0, 1, 5, 2, 4, 3)
    for round_id in range(6):
        for position, offset in enumerate(base):
            index = (offset + round_id) % 6
            cpu = cores[index][0]
            os.sched_setaffinity(0, {cpu})
            require(os.sched_getaffinity(0) == {cpu}, 'affinity mismatch')
            for suite in orders[(round_id + index) % 6]:
                args = fixtures[suite][round_id % 3]
                count = batches[suite]
                with oqs.Signature(names[suite]) as verifier:
                    require(verifier.verify(*args), 'warm-up verification failed')
                    start = time.thread_time_ns()
                    for _ in range(count):
                        if not verifier.verify(*args):
                            raise RuntimeError(f'timed stock verification failed for {suite}')
                    duration = time.thread_time_ns() - start
                require(duration > 0, 'zero thread CPU time')
                rows.append({'round': round_id, 'position': position, 'cpu': cpu, 'suite': suite, 'checks': count, 'thread_ns': duration})
    return rows


def spread(a, b):
    return max(a, b) / min(a, b)


def summarize(rows, cores, normalized):
    cpus = [core[0] for core in cores]
    samples = {(r['cpu'], r['round'], r['suite']): Fraction(r['thread_ns'], r['checks']) for r in rows}
    require(len(samples) == len(rows) == 6*6*3, 'incomplete or duplicate measurement panel')
    values = {}
    for cpu in cpus:
        values[cpu] = {}
        for suite in SUITES:
            grid = [samples[cpu, r, suite] for r in range(6)]
            if normalized:
                grid = [value / samples[cpu, r, SUITES[0]] for r, value in enumerate(grid)]
            values[cpu][suite] = median(grid)
    # ML-DSA divided by itself is identically one. Exclude that coordinate explicitly.
    axes = SUITES[1:] if normalized else SUITES
    reference = cpus[0]
    scores = {cpu: {s: spread(values[cpu][s], values[reference][s]) for s in axes} for cpu in cpus[1:]}
    ranked = sorted(max(panel.values()) for panel in scores.values())
    triples = {group: max(scores[c][s] for c in group for s in axes) for group in itertools.combinations(cpus[1:], 3)}
    minimum = min(triples.values())
    require(len(triples) == 10 and minimum == ranked[2], 'enumeration and order statistic disagree')
    passing = [list(group) for group, value in triples.items() if value <= LIMIT]
    eligible = [cpu for cpu, panel in scores.items() if max(panel.values()) <= LIMIT]
    require(bool(passing) == (len(eligible) >= 3), 'threshold replay disagrees')
    return {'axes': list(axes), 'reference_cpu': reference, 'median_values': {c: {s: str(values[c][s]) for s in axes} for c in cpus}, 'per_suite_passing_cpus': {s: [c for c in scores if scores[c][s] <= LIMIT] for s in axes}, 'complete_passing_cpus': eligible, 'passing_triples': passing, 'best_triples': [list(group) for group, v in triples.items() if v == minimum], 'minimum_three_peer_spread': str(minimum)}


def check_archive():
    names = set()
    expected = {f'Sitoshi-PQ-BTC-v0.{i}.pdf' for i in range(1, 10)} | {f'Sitoshi-PQ-BTC-v1.{i}.pdf' for i in range(4)}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, entry = line.split(None, 1)
        name = Path(entry.strip().lstrip('*')).name
        require(name in expected and name not in names, f'unexpected archive entry {name}')
        actual = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
        require(actual == digest.lower(), f'archive mismatch for {name}')
        if name.endswith('v1.3.pdf'):
            require(actual == V13, 'v1.3 pin mismatch')
        names.add(name)
    require(names == expected, 'release manifest incomplete or release generation changed')
    return len(names)


def update_archive(raw, relative):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    require(source.count(START) == source.count(END) and source.count(START) <= 1, 'ambiguous panel section')
    if START in source:
        before, middle = source.split(START, 1)
        _, after = middle.split(END, 1)
    else:
        before, after = source.rstrip() + '\n\n', '\n'
    def result(panel):
        count = len(panel['passing_triples'])
        value = float(Fraction(panel['minimum_three_peer_spread']))
        return f'{count} of 10 triples met the 5% threshold. The smallest spread across a complete triple was {value:.6f}×.'
    section = '\n'.join([START, '== Reproducing a complete post-quantum timing panel', '', 'Six Linux-reported physical cores on one RunPod CPU package verified identical signed fixtures. One core supplied the reference. A triple qualified when each of its three cores agreed with the reference on every measured coordinate. Each comparison used six rounds of thread CPU time through the Python liboqs binding.', '', 'For absolute ML-DSA-44, Falcon-padded-512 and SLH-DSA-128s verification times, ' + result(raw), '', 'For Falcon and SLH verification time divided by ML-DSA time on the same core in each round, ' + result(relative), '', 'Z3 checked that suite-by-suite majorities can involve different peers. It also checked the tight normalization bound. Two absolute times can each agree within a factor of 21/20 while their ratio differs by a factor of 441/400. The sample covers variation within one host. R6.5 still requires physical cross-platform measurements and authenticated V2 peer draws.', '', 'The historical SIT-BIP-0303 Falcon calibration used 2,306 honest checks. Z3 independently reproduced its integer boundary. At 1,445 WU, 2,768 checks fit the block and exceed the 1.2× allowance. At 1,446 WU, every block-sized count satisfies the allowance. These figures describe that historical calibration.', END])
    candidate = before + section + after
    if candidate == source:
        return 'already current'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        path = Path(handle.name)
        handle.write(candidate.encode('utf-8'))
    try:
        os.chmod(path, DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as temp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(temp) / 'check.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == original, 'draft changed during compilation')
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return 'updated'


def main():
    proofs = formal_checks()
    archive_count = check_archive()
    allowed = os.sched_getaffinity(0)
    cores = physical_cores(allowed)
    names, fixtures, batches = make_fixtures()
    try:
        rows = measure(cores, names, fixtures, batches)
    finally:
        os.sched_setaffinity(0, allowed)
    absolute = summarize(rows, cores, False)
    relative = summarize(rows, cores, True)
    draft = update_archive(absolute, relative)
    print(json.dumps({'status': 'PASS', 'draft': draft, 'proof_queries': proofs, 'archive_hashes_verified': archive_count, 'v13_sha256': V13, 'physical_topology_cpu_package_core': cores, 'stock_implementations': names, 'threshold': str(LIMIT), 'absolute_ns_per_check': absolute, 'relative_to_ml_dsa': relative, 'raw_measurements': rows, 'scope': 'Within-host diagnostic on shared signed fixtures. Either timing outcome is reportable. Independent-host attestation, signature verification inside Bitcoin Core and a new consensus price are outside this experiment.'}, sort_keys=True))


if __name__ == '__main__':
    main()
