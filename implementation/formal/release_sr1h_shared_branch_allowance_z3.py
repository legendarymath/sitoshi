"""Check the R9.20 shared-step allowance and reproduce its benchmark calibration."""
import argparse
import fcntl
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BENCH = ROOT / 'specs/drafts/sit_bip_0501_r9_20_per_claim_derivation_surcharge.py'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
PINS = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
NS_PER_WU = Fraction(6 * 209770000, 5 * 4000000)
RAW = 239


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(path):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, env=env,
                            capture_output=True, timeout=120)
    if result.returncode:
        detail = (result.stdout[-1800:] + result.stderr[-1800:]).decode(errors='replace')
        raise RuntimeError(f'{path.name} exited {result.returncode}\n{detail}')
    return result.stdout


def replay_formal():
    results = {}
    for name, (source_hash, output_hash) in PINS.items():
        path = FORMAL / name
        require(digest(path.read_bytes()) == source_hash, f'{name}: source pin changed')
        actual = digest(run(path))
        require(actual == output_hash, f'{name}: stdout pin changed to {actual}')
        results[name] = {'source_sha256': source_hash, 'stdout_sha256': actual}
    return results


def ceiling(value):
    return -(-value.numerator // value.denominator)


def replay_calibration():
    source_hash = digest(BENCH.read_bytes())
    output = run(BENCH)
    require(digest(BENCH.read_bytes()) == source_hash, 'R9.20 source changed during replay')
    lines = [line for line in output.decode().splitlines() if line.startswith('PASS: R9.20 ')]
    require(len(lines) == 1, 'expected one successful R9.20 calibration')
    match = re.search(r'U=(\d+) WU from (.+?) \(c=(\d+(?:\.\d+)?) us\)', lines[0])
    require(match is not None, 'R9.20 timing or backend missing from output')
    surcharge, backend, displayed = match.groups()
    surcharge = int(surcharge)
    decimals = len(displayed.partition('.')[2])
    half_unit = Fraction(1, 2 * 10**decimals)
    center = Fraction(displayed)
    # The benchmark prints rounded microseconds. Check compatibility with the
    # printed precision rather than treating the displayed median as exact.
    def price(us):
        return max(0, ceiling(us * 1000 / NS_PER_WU) - RAW)
    require(price(center - half_unit) <= surcharge <= price(center + half_unit),
            'reported U is inconsistent with the displayed timing and reference density')
    return {'source_sha256': source_hash, 'stdout_sha256': digest(output),
            'backend': backend, 'displayed_claim_us': displayed, 'reported_U_wu': surcharge,
            'allowed_U_from_display_precision': [price(center-half_unit), price(center+half_unit)]}


def certificates():
    # All cost variables are upper budgets expressed in integer WU at the
    # R9.20 reference density. Exclude stripped framing credit conservatively.
    debit, proof, shared, claim, surcharge, n = z3.Ints('D B S C U n')
    receipt = debit + surcharge + n * (RAW + surcharge)
    work = proof + shared + n * claim
    results = {}

    def prove(name, assumptions, conclusion):
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(*assumptions, z3.Not(conclusion))
        verdict = solver.check()
        require(verdict == z3.unsat, f'{name}: {verdict}')
        results[name] = str(verdict)

    # Show the algebraic identity symbolically, then prove sufficiency for
    # every allowed count using linear integer arithmetic with fixed n.
    base_slack = debit + surcharge - proof - shared
    claim_slack = RAW + surcharge - claim
    prove('receipt_decomposition', [], receipt - work == base_slack + n * claim_slack)
    for count in range(1, 256):
        difference = z3.substitute(receipt - work, (n, z3.IntVal(count)))
        prove(f'claims_{count}', [base_slack >= 0, claim_slack >= 0], difference >= 0)

    needed = z3.If(shared > surcharge, shared - surcharge, 0)
    reserve = z3.Int('reserved_envelope_WU')
    prove('minimum_shared_reserve', [shared >= 0, surcharge >= 0, reserve >= 0],
          (reserve + surcharge >= shared) == (reserve >= needed))
    rule = z3.If(claim > RAW, claim - RAW, 0)
    prove('equal_step_special_case', [claim >= 0, shared == claim, surcharge == rule],
          needed == z3.If(claim < RAW, claim, RAW))

    # For p envelopes the fixed slack occurs p times. N is the total count
    # of claims, including repeated indices whose scripts must still match.
    p, total = z3.Ints('envelopes total_claims')
    block_receipt = p * (debit + surcharge) + total * (RAW + surcharge)
    block_work = p * (proof + shared) + total * claim
    prove('sum_over_envelopes', [],
          block_receipt - block_work == p * base_slack + total * claim_slack)
    return {'checks': len(results), 'claim_counts': 255, 'solver_results': sorted(set(results.values())),
            'shared_reserve_wu': 'max(0, S-U)', 'equal_step_reserve_wu': 'min(C,239)',
            'ns_per_reference_wu': str(NS_PER_WU)}


BEGIN = '// BEGIN release-sr1h-shared-branch-allowance'
END = '// END release-sr1h-shared-branch-allowance'
SECTION = '''== Recovery work paid once per envelope

Turn 1816 ran the R9.20 calibration on the OpenSSL backend. The reported 169.72 µs per claim gave a surcharge of 2,458 WU at the reference block time of 209.77 ms. A fresh replay independently checked the reported surcharge against the timing at its displayed precision. The backend and fresh timing are recorded in the verification output.

Each claim contributes 239 WU of raw transaction weight and one surcharge. Each envelope contributes its debit and one surcharge for its shared BIP-32 step. For an envelope with `n` claims the conservative accounting model therefore credits `D + U + n × (239 + U)` WU. This calculation discards any additional transaction framing credit.

Let `S` be an upper budget for the shared derivation in reference WU. The envelope debit must supply `max(0, S − U)` WU for that step. If the shared step and a claim each cost the same rounded budget `C`, the R9.20 pricing formula makes this reserve `min(C, 239)` WU. Equality of those costs is a hypothesis. The verifier should measure the shared derivation separately or include it exactly once in a complete receiver measurement.

Z3 checked all claim counts from 1 through 255. The certificate requires the proof and shared step together to fit `D + U`, and each claim to fit `239 + U`. Both fixed costs recur for every envelope in a transaction. Consumer-host timing bounds for these components and the independent complete receiver remain open release gates.
'''


def record():
    directory = os.open(DRAFT.parent, os.O_RDONLY)
    try:
        fcntl.flock(directory, fcntl.LOCK_EX)
        before = DRAFT.read_bytes()
        original = before.decode('utf-8')
        newline = '\r\n' if '\r\n' in original else '\n'
        block = (BEGIN + '\n' + SECTION.rstrip() + '\n' + END).replace('\n', newline)
        require(original.count(BEGIN) == original.count(END) <= 1, 'ambiguous archival markers')
        if BEGIN in original:
            start = original.index(BEGIN)
            stop = original.index(END, start) + len(END)
            updated = original[:start] + block + original[stop:]
        else:
            updated = original + newline * 2 + block + newline
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
        try:
            candidate.write_bytes(updated.encode('utf-8'))
            with tempfile.TemporaryDirectory() as out:
                pdf = Path(out) / 'review.pdf'
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                               cwd=ROOT, check=True, timeout=120)
                require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compile produced no PDF')
            require(DRAFT.read_bytes() == before, 'draft changed during compilation')
            require(digest(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public PDF digest changed')
            if candidate.read_bytes() != before:
                candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    finally:
        os.close(directory)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC.read_bytes()) == PUBLIC_HASH, 'v0.9 PDF digest mismatch')
    replays = replay_formal()
    calibration = replay_calibration()
    proof = certificates()
    if args.record:
        record()
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'archive_checked_and_recorded': args.record,
                      'public_v09_sha256': PUBLIC_HASH, 'repository_replays': replays,
                      'r920_replay': calibration, 'certificate': proof, 'z3_version': z3.get_version_string(),
                      'scope': 'Conditional accounting at reference density. Shared-step time and complete consumer-host receiver bounds remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
