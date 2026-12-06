"""Verify the Falcon reader model and replay archived deterministic benchmarks.

Run without arguments for verification. --update-archive also stages and
compiles the archival Typst draft before installing the verified source.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
Q = 12289
N = 512
WORDS = 68
PREFIX = 10 * WORDS
MARK = '// release-editor: falcon-prefix-continuation-v1'
SECTION = '''
== Falcon challenge extraction in FE-1

Turn 2046 tested a local verifier that reads ten SHAKE256 blocks up front and continues the same stream if it still needs coefficients. All 128 stock Falcon-padded-512 signatures from four keys passed its interoperability panel. The adaptive and ten-block hash-to-point components had median times of 7,031 ns and 8,274 ns. The median paired time ratio was 1.1768. The panel timed challenge extraction only.

A SHAKE256 block supplies 68 big-endian candidate words. Falcon keeps a word below 61,445 and reduces it modulo 12,289. The release check proves that after each word the two reader models have filled the same positions with the same coefficients. Once they have filled 512 positions, further reads preserve the challenge. The cursor proof covers the transition from word 680 to word 681 and every subsequent block boundary. Completion assumes the stream eventually supplies 512 acceptable words. The proof concerns the reader model and supplies no bound on whole-verifier latency.

R6.5.F3 withdrew the eight-block acceptance cutoff. R6.7.1 proposes 1,636 WU for FE-1 while retaining stock Falcon at 1,468 WU. At Turn 2046 the Red-Team release gate was still open. The ten-block reader is an implementation option and adds no signature acceptance rule.
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def prove_reader():
    results = {}

    def query(label, expected, *constraints):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*constraints)
        answer = solver.check()
        require(answer == expected, f'{label}: expected {expected}, got {answer}')
        results[label] = str(answer)

    # Logical state counts only committed coefficients. Unfilled slots may
    # differ. The reference uses a remainder and the other reader subtracts q.
    w, a, b, i = z3.Ints('word reference_count prefix_count slot')
    left = z3.Array('reference', z3.IntSort(), z3.IntSort())
    right = z3.Array('prefix', z3.IntSort(), z3.IntSort())
    reduced = w
    for _ in range(4):
        reduced = z3.If(reduced >= Q, reduced - Q, reduced)
    take_a = z3.And(a < N, w < 5 * Q)
    take_b = z3.And(b < N, reduced < Q)
    next_a = a + z3.If(take_a, 1, 0)
    next_b = b + z3.If(take_b, 1, 0)
    out_a = z3.If(take_a, z3.Store(left, a, w % Q), left)
    out_b = z3.If(take_b, z3.Store(right, b, reduced), right)
    domain = [0 <= w, w < 65536, 0 <= a, a <= N, a == b]
    query('empty_prefix_has_no_committed_slot', z3.unsat, i >= 0, i < 0)
    query('acceptance_and_residue_agree', z3.unsat, *domain,
          z3.Or(take_a != take_b, z3.And(take_a, w % Q != reduced)))
    query('counts_stay_equal_and_bounded', z3.unsat, *domain,
          z3.Or(next_a != next_b, next_a < 0, next_a > N))
    query('committed_prefix_inductive_step', z3.unsat, *domain,
          i >= 0, i < next_a, z3.Implies(i < a, left[i] == right[i]),
          out_a[i] != out_b[i])
    query('completed_challenge_stable', z3.unsat, *domain, a == N,
          z3.Or(next_b != N, out_b != right))
    query('last_accepted_word_can_fill_slot_511', z3.sat, *domain,
          a == N - 1, w == 5 * Q - 1, next_b == N, out_b[N - 1] == Q - 1)
    query('first_rejected_word_leaves_slot_open', z3.sat, *domain,
          a == N - 1, w == 5 * Q, next_b == N - 1)

    block, lane = z3.Ints('block lane')
    pos = WORDS * block + lane
    advance = z3.If(lane == WORDS - 1, WORDS * (block + 1), WORDS * block + lane + 1)
    query('contiguous_cursor_on_every_block', z3.unsat, block >= 0,
          lane >= 0, lane < WORDS, advance != pos + 1)
    query('eleventh_block_reachable', z3.sat, block == 9, lane == 67, advance == PREFIX)
    return results


def oracle(raw):
    values = (int.from_bytes(raw[k:k + 2], 'big') for k in range(0, len(raw), 2))
    result = []
    for word in values:
        if word < 5 * Q:
            result.append(word % Q)
            if len(result) == N:
                return result
    raise ValueError('incomplete fixture')


def prefix_reader(raw):
    require(len(raw) % (2 * WORDS) == 0, 'fixture ends partway through a block')
    offset, end = 0, 2 * PREFIX
    result = []
    while len(result) < N:
        require(end <= len(raw), 'reader exhausted fixture')
        for k in range(offset, end, 2):
            reduced = 256 * raw[k] + raw[k + 1]
            for _ in range(4):
                if reduced >= Q:
                    reduced -= Q
            if reduced < Q:
                result.append(reduced)
                if len(result) == N:
                    break
        offset, end = end, end + 2 * WORDS
    return result, offset // (2 * WORDS)


def check_boundaries():
    controls = {}
    for last in (512, 679, 680, 681, 748, 749):
        # One-based location of the final accepted word. Distinct accepted
        # residues make an accidental stream restart visible in the output.
        words = list(range(N - 1)) + [5 * Q] * (last - N) + [5 * Q - 1]
        size = max(PREFIX, ((last + WORDS - 1) // WORDS) * WORDS)
        words.extend([65535] * (size - len(words)))
        raw = b''.join(w.to_bytes(2, 'big') for w in words)
        actual, blocks = prefix_reader(raw)
        require(actual == oracle(raw) == list(range(N - 1)) + [Q - 1], f'word {last}')
        require(blocks == size // WORDS, f'block count for word {last}')
        controls[last] = blocks
    for k in range(32):
        raw = hashlib.shake_256(b'Sitoshi release reader' + bytes([k])).digest(12 * 136)
        require(prefix_reader(raw)[0] == oracle(raw), f'SHAKE vector {k}')
    return controls


def replay_benchmarks():
    script = Path(__file__).with_name('release_fe1_r654_band_top_allowance_z3.py')
    result = subprocess.run([sys.executable, str(script)], cwd=ROOT, text=True,
                            capture_output=True, timeout=180)
    require(result.returncode == 0, (result.stderr + result.stdout)[-2000:])
    record = json.loads(result.stdout.strip().splitlines()[-1])
    require(record['status'] == 'PASS', 'formal replay did not pass')
    panels = record['formal_replays']
    ml = panels['mldsa44']
    expected = {'payments': 69, 'transactions': 39, 'wire_B': 49995,
                'raw_WU': 68553, 'scenario_WU': 3947753, '70_or_more_payments': 'unsat'}
    require(all(ml.get(k) == v for k, v in expected.items()), 'ML-DSA payment replay drift')
    sr = panels['sit_bip_0501']
    require(sr['status'] == 'PASS' and sr['extra_r1cs_rows'] == 36 and
            sr['support_disagreement'] == 'unsat', 'SIT-BIP-0501 replay drift')
    return panels


def check_price():
    alpha = Fraction(3459, 5000000)
    trigger = 1468 * alpha - 1
    increment = Fraction(3, 2) * trigger / alpha
    candidate = 1602 - (-increment.numerator // increment.denominator)
    require(candidate == 1636, 'R6.7.1 price reconstruction')
    return candidate


def update_archive():
    before = DRAFT.read_bytes()
    entry = (MARK + '\n' + SECTION.strip('\n') + '\n').encode('utf-8')
    if b'\r\n' in before:
        entry = entry.replace(b'\n', b'\r\n')
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and entry in before, 'archive entry differs')
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.reader-', suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(before + (b'\r\n' if b'\r\n' in before else b'\n') + entry)
        shutil.copymode(DRAFT, staged)
        with tempfile.TemporaryDirectory() as work:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged),
                            str(Path(work) / 'draft-check.pdf')], cwd=ROOT, check=True, timeout=180)
        require(DRAFT.read_bytes() == before, 'archival draft changed during compilation')
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return 'added to archival draft'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    report = {'z3_version': z3.get_version_string(), 'reader_proof': prove_reader(),
              'boundary_blocks': check_boundaries(), 'shake_vectors': 32,
              'formal_replays': replay_benchmarks(), 'candidate_fe1_wu': check_price()}
    report['archive'] = update_archive() if args.update_archive else 'verification only'
    report['status'] = 'PASS'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
