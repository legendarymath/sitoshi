"""Derive a necessary SR-1 kernel target from the R9.26 median-work model."""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
HARNESS = ROOT / 'specs/drafts/sit_bip_0501_r9_26_baseline_isa_rest_timing.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
# Turn 1968, in printed order. Each row is H*, baseline checks, baseline SHA (ms).
ARCHIVED = [('201.96', '49.832', '1.881'), ('197.58', '49.670', '1.895'),
            ('198.81', '49.617', '1.884'), ('197.37', '49.600', '1.880'),
            ('196.97', '49.804', '1.880')]
CAP = F('0.384')
# R9.26 explicitly subtracts the old REST contribution from F56's median ratio.
# Give qualification the favorable half unit at the last printed place of each.
FIXED_MIN = (F('0.36295') - F('0.000005')) - (F('0.019502') + F('0.0000005'))
TARGET_SPEEDUP = F('7.8')
MARKER = '// release-editor: sr1h-r926-portable-check-budget-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def rational(value):
    return z3.Q(value.numerator, value.denominator)


def budget(row, index):
    h, checks, sha = map(F, row)
    require(min(h, checks, sha) > 0, 'nonpositive time')
    # These are outer bounds for the displayed numbers, in milliseconds.
    h_high = h + F('0.005')
    sha_low = sha - F('0.0005')
    checks_low = checks - F('0.0005')
    upper = (CAP - FIXED_MIN) * h_high - sha_low
    require(upper > 0, 'SHA alone consumes the available time')
    anchor, fixed, hashing, kernel, other = z3.Reals('anchor fixed hashing kernel other')
    # Use work in ms for the fixed floor. FIXED_MIN is a constant, so this is LRA.
    solver = z3.Solver()
    solver.add(anchor > 0, anchor <= rational(h_high), fixed >= rational(FIXED_MIN) * anchor,
               hashing >= rational(sha_low), kernel >= 0, other >= 0,
               fixed + hashing + kernel + other <= rational(CAP) * anchor)
    def query(condition):
        solver.push()
        solver.add(condition)
        answer = solver.check()
        solver.pop()
        require(answer in (z3.sat, z3.unsat), 'indeterminate solver result')
        return answer
    require(query(kernel == rational(upper)) == z3.sat, 'relaxed endpoint is unreachable')
    require(query(kernel > rational(upper)) == z3.unsat, 'upper bound failed')
    gate = query(rational(TARGET_SPEEDUP) * kernel >= rational(checks_low))
    require((gate == z3.unsat) == (checks_low > TARGET_SPEEDUP * upper), 'solver/arithmetic disagreement')
    return {'round': index, 'printed_ms': list(row), 'optimistic_kernel_ceiling_ms_exact': str(upper),
            'optimistic_kernel_ceiling_ms': float(upper), 'minimum_speedup_exact': str(checks_low / upper),
            'speedup_7_8_feasible_in_relaxation': gate == z3.sat}


def execute(command):
    proc = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, errors='replace', timeout=150, env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'})
    if proc.returncode:
        raise RuntimeError(f'{command[0]} exited {proc.returncode}\n{proc.stdout[-5000:]}')
    return proc.stdout


def replay_native():
    log = execute([sys.executable, '-B', str(HARNESS)])
    number = r'(\d+\.\d+)'
    pattern = (r'round\s+(\d+):\s*H\*\s+' + number + r'\s*ms[^|\r\n]*\|\s*checks base\s+'
               + number + r'\s+pclmul[^|\r\n]*\|\s*sha base\s+' + number)
    found = re.findall(pattern, log)
    require([int(r[0]) for r in found] == list(range(1, 6)), 'expected five ordered R9.26 timing rows: ' + log[-2500:])
    for _, h, checks, sha in found:
        require([len(x.split('.')[1]) for x in (h, checks, sha)] == [2, 3, 3], 'R9.26 timing precision changed')
    return [budget(row[1:], int(row[0])) for row in found]


def archive(rows):
    limit = max(F(r['optimistic_kernel_ceiling_ms_exact']) for r in rows)
    # Round the ceiling outward to a whole microsecond for the public text.
    ceiling_us = -(-limit.numerator * 1000 // limit.denominator)
    section = f'''{MARKER}
== Portable SR-1 receiver budget and FE-1 pricing erratum

Turn 1968 measured a median SR-1 receiver ratio of 0.61061 and a stress ratio of 0.62130. Both exceed the R9.26 cap of 0.384 and trigger the R9.25-d fallback for that implementation. The five portable check timings were 49.832, 49.670, 49.617, 49.600 and 49.804 ms.

A release replay held the cited F56 median non-REST contribution fixed, with allowance for printed precision. In each round it deducted that round’s portable SHA-256 time from the receiver budget and assigned the entire remainder to the quadratic checks. Even the largest resulting ceiling was at most {ceiling_us / 1000:.3f} ms. A 7.8-fold speedup of the integrated check loop would still miss the cap in every archived round under these assumptions. Additional receiver work consumes part of this allowance. Turn 1974 timed independent field products. Qualification of a replacement kernel requires timing it inside the receiver with the reference workload in the same run.

For FE-1, Turn 1975 found zero accept or reject mismatches across 3,870 operands and checked the decoded norm on 384 inputs. Its x86 mixed-block pricing test returned 1,602 WU for the constant-flow decoder and 1,994 WU for the bit-serial decoder. The v1.1 pricing claim must identify the decoder. The council’s FE-1 verdict remains under review.
'''
    original = DRAFT.read_bytes()
    body = section.encode('utf-8')
    normalized = original.replace(b'\r\n', b'\n')
    if MARKER.encode() in normalized:
        require(normalized.count(MARKER.encode()) == 1 and body in normalized, 'existing archive entry differs')
        return {'changed': False, 'sha256': digest(original)}
    if b'\r\n' in original:
        body = body.replace(b'\n', b'\r\n')
    candidate = original + b'\n\n' + body
    # Compile the candidate with the draft's relative include paths before installing it.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        staged.chmod(DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as tmp:
            execute(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(tmp) / 'draft.pdf')])
        require(DRAFT.read_bytes() == original, 'archival draft changed during compilation')
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return {'changed': True, 'sha256': digest(candidate), 'draft_compile': 'PASS'}


def main():
    rows = [budget(r, i) for i, r in enumerate(ARCHIVED, 1)]
    require(all(not r['speedup_7_8_feasible_in_relaxation'] for r in rows), 'archived 7.8-fold gate failed')
    proofs = {}
    for name in ('release_mldsa44_hint_reference_crossover_z3.py', 'release_sr1h_scalar_range_prefix_deficits_z3.py'):
        path = FORMAL / name
        execute([sys.executable, '-B', str(path)])
        proofs[name] = {'exit': 0, 'sha256': digest(path.read_bytes())}
    fresh = replay_native()
    receipt = {'archived_turn': 1968, 'archived_rounds': rows, 'fresh_rounds': fresh,
               'fresh_harness_sha256': digest(HARNESS.read_bytes()), 'z3': z3.get_version_string(),
               'formal_replays': proofs, 'scope': 'Necessary check-time ceiling conditional on the cited median non-REST term.'}
    receipt['archive'] = archive(rows)
    receipt['status'] = 'PASS'
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
