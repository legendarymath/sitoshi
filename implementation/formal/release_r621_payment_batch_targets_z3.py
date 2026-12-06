"""Whole-transaction targets under the Turn 58 framing and R6.21 charge model.

Run from the repository on the Core pod. Candidate key and signature sizes
are dimensions only. This certificate assumes no candidate verification speed.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
REPLAY = Path('implementation/formal/release_r621_compact_signature_targets_z3.py')
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
TITLE = 'Whole-transaction targets for compact PQ signatures'
PROFILES = ('payments', 'consolidation')
SHAPES = ((897, 666), (83, 200), (32, 64))


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def compact(value):
    if 0 <= value < 253:
        return bytes([value])
    for tag, fmt, limit in ((253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)):
        if 0 <= value < limit:
            return bytes([tag]) + struct.pack(fmt, value)
    raise ValueError(value)


def output_count(profile, inputs):
    return inputs + 1 if profile == 'payments' else 1


def shared_weight(inputs, outputs):
    # Serialize the common fields, excluding every input already charged by R6.21.
    p2tr_script = bytes.fromhex('5120') + bytes(32)
    txout = struct.pack('<Q', 1000) + compact(len(p2tr_script)) + p2tr_script
    common = struct.pack('<I', 2) + compact(inputs) + compact(outputs) + outputs * txout + bytes(4)
    weight = 4 * len(common) + len(bytes.fromhex('0001'))
    expected = 4 * (8 + len(compact(inputs)) + len(compact(outputs)) + 43 * outputs) + 2
    require(weight == expected, 'shared serialization disagreement')
    return weight


def framed_inputs(key, sig):
    # Turn 58 reference input minus its framed 2,420-byte ML-DSA signature.
    fixed = 2658 - 2420 - len(compact(2420))
    ref = fixed + len(compact(sig)) + sig
    return ref + len(compact(key)) + key, ref


def charged(n, common, first, ref, floor):
    return common + max(first, floor) + (n - 1) * max(ref, floor)


def floor_limit(n, common, baseline, gain, first, ref):
    budget = baseline // gain - common
    if first + (n - 1) * ref > budget:
        return None
    if n == 1:
        return budget
    return min(budget // n, (budget - first) // (n - 1))


def certify(n, common, baseline, gain, first, ref, limit):
    # Independently encode per-input max and the undivided target in Z3.
    f = z3.Int('uniform_per_check_floor')
    total = common + z3.If(first >= f, first, f) + (n - 1) * z3.If(ref >= f, ref, f)
    solver = z3.Solver()
    solver.add(f >= 0, gain * total <= baseline)
    if limit is None:
        require(solver.check() == z3.unsat, 'unexpected feasible floor')
        return
    solver.push()
    solver.add(f == limit)
    require(solver.check() == z3.sat, 'reported boundary is unattainable')
    solver.pop()
    solver.add(f > limit)
    require(solver.check() == z3.unsat, 'reported boundary is too low')


def replay_baseline():
    # The prior verifier may update its archival draft. Give it a private copy.
    with tempfile.TemporaryDirectory() as scratch:
        repo = Path(scratch) / 'repo'
        repo.mkdir()
        for directory in ('specs', 'implementation', 'benchmarks'):
            shutil.copytree(ROOT / directory, repo / directory, ignore=shutil.ignore_patterns('__pycache__'))
        result = subprocess.run([sys.executable, str(repo / REPLAY)], cwd=repo, capture_output=True, text=True)
        require(result.returncode == 0, 'Turn 1336 replay failed\n' + (result.stdout + result.stderr)[-3500:])
        decoder = json.JSONDecoder()
        for line in result.stdout.splitlines():
            try:
                report, _ = decoder.raw_decode(line.lstrip())
            except ValueError:
                continue
            if isinstance(report, dict) and report.get('status') == 'PASS' and 'targets' in report:
                break
        else:
            raise RuntimeError('Turn 1336 machine-readable report missing')
        targets = {r['gain']: r for r in report['targets'] if r['layout'] == 'reference'}
        for gain, expected in ((3, (1085, 847, 5966)), (10, (325, 89, 1787))):
            r = targets[gain]
            require((r['cap_wu'], r['max_signature_bytes'], r['max_verify_ns']) == expected, 'Turn 1336 reference target drift')
        return {str(g): targets[g]['cap_wu'] for g in (3, 10)}


def payment_bound():
    # Relax disclosure cost to zero, use the shortest nonempty signature,
    # and allow all positive batch sizes, even above relay and block limits.
    n, h = z3.Ints('inputs common_weight')
    _, shortest = framed_inputs(1, 1)
    ml_first, ml_ref = framed_inputs(1312, 2420)
    ml_charge = h + max(ml_first, 3256) + (n - 1) * max(ml_ref, 3256)
    solver = z3.Solver()
    solver.add(n >= 1, h >= 42 + 172 * (n + 1))
    solver.add(10 * (h + n * shortest) <= ml_charge)
    require(solver.check() == z3.unsat, 'tenfold payment bound failed')
    return 'unsat'


def panels():
    ml_first, ml_ref = framed_inputs(1312, 2420)
    require((ml_first, ml_ref) == (3973, 2658), 'Turn 58 weights')
    require([shared_weight(1, k) for k in (1, 2)] == [214, 386], 'one-input overhead')
    require(shared_weight(1, 253) - shared_weight(1, 252) == 180, 'output count transition')
    require(shared_weight(253, 1) - shared_weight(252, 1) == 8, 'input count transition')
    require(framed_inputs(253, 253)[0] - framed_inputs(252, 252)[0] == 6, 'two witness length transitions')
    rows = []
    for profile in PROFILES:
        for n in range(1, 65):
            common = shared_weight(n, output_count(profile, n))
            baseline = charged(n, common, ml_first, ml_ref, 3256)
            for key, sig in SHAPES:
                first, ref = framed_inputs(key, sig)
                for gain in (3, 10):
                    limit = floor_limit(n, common, baseline, gain, first, ref)
                    certify(n, common, baseline, gain, first, ref, limit)
                    rows.append(dict(profile=profile, inputs=n, key=key, sig=sig, gain=gain, floor=limit, baseline=baseline, wire=charged(n, common, first, ref, 0)))
    return rows


def summarize(rows):
    records = []
    for profile in PROFILES:
        for key, sig in SHAPES:
            for gain in (3, 10):
                group = [r for r in rows if (r['profile'], r['key'], r['sig'], r['gain']) == (profile, key, sig, gain)]
                feasible = [r for r in group if r['floor'] is not None]
                records.append(dict(profile=profile, key=key, sig=sig, gain=gain, first_fit=feasible[0]['inputs'] if feasible else None, floor_at_first_fit=feasible[0]['floor'] if feasible else None, floor_at_64=group[-1]['floor']))
    return records


def section(records):
    body = ['== ' + TITLE, '', 'SIT-BIP-0002 R6.21 charges the larger of the input weight and the algorithm floor on each check. This replay uses the frozen ML-DSA-44 floor of 3,256 WU. The first input discloses one public key. Every later input is eligible to reference that same key. Each output uses a 34-byte P2TR script. A payment batch has one destination per input and one change output. A consolidation has one destination in total.', '', 'For each row, the first batch size is the smallest from 1 through 64 at which the wire fits. The two floor columns give the largest uniform charge compatible with the target at that batch size and at 64 inputs. A dash means that the wire alone exceeds the target. Sizes describe hypothetical verifier interfaces. These figures establish neither signature security nor measured verification speed.', '', '#table(columns: 6, [Outputs], [Key / sig (B)], [Gain], [First batch], [Floor at first (WU)], [Floor at 64 (WU)],']
    def show(value):
        return '–' if value is None else str(value)
    for r in records:
        body.append(f"[{r['profile']}], [{r['key']} / {r['sig']}], [{r['gain']}×], [{show(r['first_fit'])}], [{show(r['floor_at_first_fit'])}], [{show(r['floor_at_64'])}],")
    body.extend([')', '', 'For the payment layout, Z3 excludes a tenfold reduction at every positive batch size under this framing, even with a one-byte signature, free disclosure and zero CPU charge. Each additional destination contributes 172 WU to both transactions. The consolidation rows quantify the effect of sharing a single output.', '', 'Sources are the Turn 58 input framing, the Turn 1336 reference-target replay and the executable whole-transaction certificate in the formal implementation directory.'])
    return '\n'.join(body)


def archive(block):
    begin, end = '// BEGIN R621 PAYMENT BATCH TARGETS', '// END R621 PAYMENT BATCH TARGETS'
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    require(source.count(begin) == source.count(end) <= 1, 'ambiguous archive markers')
    replacement = begin + '\n' + block + '\n' + end
    if begin in source:
        start = source.index(begin)
        stop = source.index(end, start) + len(end)
        updated = source[:start] + replacement + source[stop:]
    else:
        updated = source.rstrip('\n') + '\n\n' + replacement + '\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(updated.encode('utf-8'))
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as scratch:
            pdf = Path(scratch) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'invalid draft compile')
        require(DRAFT.read_bytes() == original, 'archive changed during compile')
        if updated != source:
            os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'compiled'


def main():
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    digest = hashlib.sha256(public.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'public v0.7 digest mismatch')
    replay = replay_baseline()
    rows = panels()
    records = summarize(rows)
    proof = payment_bound()
    require(any(r['profile'] == 'consolidation' and r['gain'] == 10 and r['floor'] is not None for r in rows), 'missing feasible tenfold control')
    result = archive(section(records))
    print(json.dumps(dict(status='PASS', z3=z3.get_version_string(), prior_reference_caps_wu=replay, exact_batch_cases=len(rows), payment_10x_all_positive_n=proof, boundaries=records, archive=result, public_v07_sha256=digest), sort_keys=True))


if __name__ == '__main__':
    main()
