"""Check what R17's rescaled count can establish about an omission probability."""
import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BINDING = 'implementation/formal/migration_destination_binding_z3.py'
R17 = 'specs/drafts/sit_bip_0401_r17_paid_feerate_evidence.py'
BINDING_SHA = 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e'
BEGIN = '// BEGIN release-hourglass-r17-confidence'
END = '// END release-hourglass-r17-confidence'


def require(value, message):
    if not value:
        raise RuntimeError(message)


def replay_sources():
    receipts = {}
    with tempfile.TemporaryDirectory() as tmp:
        repo = Path(tmp) / 'repo'
        for directory in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / directory, repo / directory)
        for rel in (BINDING, R17):
            digest = hashlib.sha256((repo / rel).read_bytes()).hexdigest()
            if rel == BINDING:
                require(digest == BINDING_SHA, 'Migration replay source differs from Turn 195')
            run = subprocess.run([sys.executable, rel], cwd=repo, capture_output=True,
                                 text=True, timeout=360)
            require(run.returncode == 0, rel + '\n' + (run.stdout + run.stderr)[-3000:])
            if rel == R17:
                for marker in ('PASS SIT-BIP-0401 R17', 'guidance rank 110/144', 'greedy fp paid=0'):
                    require(marker in run.stdout, 'Missing R17 replay result: ' + marker)
            receipts[rel] = {'sha256': digest, 'exit_code': run.returncode}
    return receipts


def prove_count_properties():
    included, evidenced, unresolved = z3.Reals('included evidenced unresolved')
    n = included + evidenced + unresolved
    kept = included + evidenced
    numerator = n * evidenced
    assumptions = [included >= 0, evidenced >= 0, unresolved >= 0, kept > 0]
    # Compare the rational score by cross multiplication. This also covers integer counts.
    properties = {
        'score_at_least_evidenced': numerator >= evidenced * kept,
        'score_at_most_all_omissions': numerator <= (evidenced + unresolved) * kept,
        'zero_score_iff_no_evidenced_omission': (numerator == 0) == (evidenced == 0),
        'complete_record_restores_raw_count': z3.Implies(unresolved == 0, numerator == evidenced * kept),
    }
    for name, claim in properties.items():
        solver = z3.SolverFor('QF_NRA')
        solver.set(timeout=10000)
        solver.add(*assumptions, z3.Not(claim))
        result = solver.check()
        require(result == z3.unsat, name + ' returned ' + str(result))
    return list(properties)


def check_zero_event():
    # Independent blocks. Of 400 equally likely outcomes per block, 398 are
    # inclusions, one is an evidenced omission and one is an unresolved omission.
    # A retained inclusion is required so the R17 denominator is positive.
    weights = (398, 1, 1)
    for size in range(1, 8):
        mass = 0
        for states in itertools.product(range(3), repeat=size):
            if 0 in states and 1 not in states:
                mass += math.prod(weights[s] for s in states)
        require(mass == 399**size - 1, 'Independent small-window enumeration disagrees')

    n = 2016
    denominator = 400**n
    observed_zero = 399**n - 1
    complete_zero = 398**n
    # At k=0 the one-sided binomial upper endpoint U solves (1-U)^n = alpha.
    # First establish U < 1/200. Then show that a defined score of zero alone
    # exceeds the entire failure allowance. Both decisions use exact integers.
    require(1000 * complete_zero < denominator, 'Full-window endpoint does not exclude fixture rate')
    require(1000 * observed_zero > denominator, 'Zero-score event does not exceed alpha')
    return {
        'window_blocks': n,
        'true_omission_probability': '1/200',
        'receipt_probability_given_omission': '1/2',
        'nominal_failure_allowance': '1/1000',
        'zero_count_upper_endpoint': -math.expm1(math.log(0.001) / n),
        'complete_record_zero_probability': complete_zero / denominator,
        'defined_zero_score_failure_lower_bound': observed_zero / denominator,
        'exact_lower_bound': '(399^2016 - 1) / 400^2016',
    }


def archive(receipt):
    p = receipt['observation_model']['defined_zero_score_failure_lower_bound']
    endpoint = receipt['observation_model']['zero_count_upper_endpoint']
    section = '\n'.join((
        BEGIN,
        '== Hourglass fee evidence and confirmation depth',
        'Turn 197 closed the R16 table-range finding. Under the independent-block model, R16 publishes advisory depths from 8 blocks at count 0 to 144 at count 588. Its largest reported composed annual loss on the tested grid was 0.0002128. This calculation used the R16 count distribution.',
        '',
        'Turn 196 keyed R17 evidence to the fee the canary actually paid. The repository replay reproduced zero false positives for that comparison in its greedy-template fixture and advisory fee rank 110 of 144. Turn 194 separately tested incomplete relay records in Bitcoin Core 28.0.0 across 8,024 comparisons. Some records left the fee decision unresolved.',
        '',
        'R17 rescales evidenced omissions over retained blocks. Consider 2,016 independent blocks, each with omission probability 1/200. Every inclusion is recorded. Each omission independently supplies qualifying evidence with probability 1/2. A period with a recorded inclusion and no evidenced omission has rescaled count zero under every integer rounding convention.',
        '',
        f'The full-window one-sided 99.9% binomial upper endpoint at zero is {endpoint:.8f}, below the modeled rate of 0.005. The exact probability of this defined zero score is (399^2016 − 1) / 400^2016, approximately {p:.8f}. This event alone exceeds the 0.001 failure allowance. The calculation tests confidence coverage for the omission rate. Annual loss under R17 requires a separate calculation using its observation process. The probability of obtaining fee evidence on the network remains unmeasured here.',
        '',
        'The R16 table-range finding is closed. R17 evidence selection and its effect on wallet depth remain under review. Public v0.1 remains the council release.',
        END,
    ))
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    require(source.count(BEGIN) == source.count(END) and source.count(BEGIN) <= 1,
            'Ambiguous archival section markers')
    if BEGIN in source:
        first = source.index(BEGIN)
        last = source.index(END, first) + len(END)
        updated = source[:first] + section + source[last:]
    else:
        updated = source.rstrip('\r\n') + '\n\n' + section + '\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='r17-review-', suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
        f.write(updated.encode('utf-8'))
    try:
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'review.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True)
                rendered = pdf.read_bytes()
            else:
                import typst
                rendered = typst.compile(str(candidate), root=str(ROOT))
            require(rendered.startswith(b'%PDF-') and b'%%EOF' in rendered[-1024:], 'Incomplete Typst render')
        require(DRAFT.read_bytes() == original, 'Archival draft changed during render')
        candidate.replace(DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return hashlib.sha256(DRAFT.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    receipt = {'sources_replayed': replay_sources(), 'z3_version': z3.get_version_string(),
               'proved_count_properties': prove_count_properties(), 'observation_model': check_zero_event()}
    if args.update_draft:
        receipt['rendered_draft_sha256'] = archive(receipt)
    print(json.dumps(receipt, indent=2, sort_keys=True))
    print('PASS R17 count identities, exact confidence check and repository replays')


if __name__ == '__main__':
    main()
