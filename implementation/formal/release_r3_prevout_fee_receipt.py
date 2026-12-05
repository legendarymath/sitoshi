"""Replay the R3 software fixture and prove the amount-accounting release condition."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
R3 = 'specs/drafts/sit_bip_0103_r3_lineage_gate.py'
R3_HASH = '708f95042cfece4a640e3f0b5957e6a0acdc4ecb533257a61b1c84e1128b34b3'
MARKER = '// release-editor: r3-prevout-fee-receipt-v1'
MAX_MONEY = 21_000_000 * 100_000_000


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(path, expected_hash=None):
    source = ROOT / path
    digest = sha(source.read_bytes())
    if expected_hash and digest != expected_hash:
        raise ValueError(f'{path} differs from the Turn 445 source: {digest}')
    env = dict(os.environ, PYTHONHASHSEED='31', PYTHONDONTWRITEBYTECODE='1')
    env.pop('PYTHONOPTIMIZE', None)  # Keep assertions in the archived scripts active.
    run = subprocess.run([sys.executable, str(source)], cwd=ROOT, env=env,
                         capture_output=True, timeout=100)
    if run.returncode:
        raise RuntimeError(f'{path} exited {run.returncode}\n' +
                           (run.stdout + run.stderr)[-4000:].decode(errors='replace'))
    if sha(source.read_bytes()) != digest:
        raise RuntimeError(f'{path} changed during replay')
    return run.stdout.decode(), {'path': path, 'source_sha256': digest,
                                 'stdout_sha256': sha(run.stdout), 'exit_code': 0}


def read_r3(stdout):
    decoder = json.JSONDecoder()
    reports = []
    for i, ch in enumerate(stdout):
        if ch != '{' or (i and stdout[i - 1] != '\n'):
            continue
        try:
            row, _ = decoder.raw_decode(stdout[i:])
        except ValueError:
            continue
        if isinstance(row, dict) and row.get('schema') == 'sitoshi/sit-bip-0103-r3-lineage-gate/1':
            reports.append(row)
    if len(reports) != 1:
        raise ValueError('Expected one structured R3 report')
    report = reports[0]
    if report.get('source_sha256') != R3_HASH or report.get('r3_max_exposure_sat') != 10280:
        raise ValueError('R3 source identity or maximum exposure disagrees with Turn 445')
    passes = [line for line in stdout.splitlines() if line.startswith('PASS SIT-BIP-0103 R3:')]
    if len(passes) != 1 or any(token not in passes[0] for token in
                               ('Turn 436 and 440', '10,280 sat in 5 evidence modes', '12 negative controls')):
        raise ValueError('Missing R3 schedule, evidence-mode or negative-control result')
    return {'max_exposure_sat': report['r3_max_exposure_sat'], 'pass_line': passes[0]}


def prove_fee_condition():
    results = {}

    def check(name, expected, *terms):
        solver = z3.Solver()
        solver.set(timeout=5000)
        solver.add(*terms)
        actual = solver.check()
        if actual != expected:
            detail = solver.model() if actual == z3.sat else solver.reason_unknown()
            raise ValueError(f'{name}: expected {expected}, got {actual}: {detail}')
        results[name] = str(actual)

    # At a fixed input position, compare the eight wire bytes to the UTXO amount.
    # Equality of the ordered preimages is a premise supplied by the signing protocol.
    wire = [z3.BitVec(f'byte_{i}', 8) for i in range(8)]
    utxo = z3.BitVec('utxo_amount', 64)
    same_bytes = [b == z3.Extract(8*i + 7, 8*i, utxo) for i, b in enumerate(wire)]
    decoded = z3.Concat(*reversed(wire))
    check('little_endian_amount_disagreement', z3.unsat, *same_bytes, decoded != utxo)

    # Induction on the number of inputs. The empty prefix has sum zero on both
    # sides. The wire lemma supplies equality of the next nonnegative amounts.
    reviewed, resolved, a, b, outputs, cap = z3.Ints('reviewed resolved a b outputs cap')
    valid_step = [reviewed >= 0, resolved >= 0, a >= 0, b >= 0,
                  reviewed + a <= MAX_MONEY, resolved + b <= MAX_MONEY]
    check('prefix_sum_disagreement_after_one_input', z3.unsat, *valid_step,
          reviewed == resolved, a == b, reviewed + a != resolved + b)
    # Both parties use the exact candidate outputs. Values and fees use satoshis.
    domain = [reviewed >= 0, reviewed <= MAX_MONEY, resolved >= 0, resolved <= MAX_MONEY,
              outputs >= 0, outputs <= reviewed, outputs <= resolved, cap >= 0, cap <= MAX_MONEY]
    check('review_approves_above_actual_cap', z3.unsat, *domain, reviewed == resolved,
          reviewed - outputs <= cap, resolved - outputs > cap)
    check('exact_cap_is_reachable', z3.sat, *domain, reviewed == resolved,
          outputs > 0, cap == 10280, reviewed - outputs == cap)
    check('one_over_is_reachable_and_refused', z3.sat, *domain, reviewed == resolved,
          outputs > 0, cap == 10280, resolved - outputs == cap + 1, reviewed - outputs > cap)
    return results


def archive():
    section = '\n'.join([
        MARKER,
        '= Offline sweep fees and the amounts signed',
        'The pinned SIT-BIP-0103 R3 software reviewer reproduced the Turn 436 and Turn 440 schedules. Each spent exactly 10,280 sat across the lineage in each of five evidence modes. Its twelve negative controls passed. The fixture uses synthetic transactions and host ML-DSA-44.',
        '',
        'An offline approval also needs the value of every output being spent. The release proof assumes the verifier resolves each outpoint independently and checks a signature covering the ordered input amounts and the exact candidate outputs. Under those assumptions, decoding each eight-byte amount gives the same input value on both sides. Equality of the running input totals follows by induction. Subtracting the candidate outputs then gives the same fee at review and verification, including at the exact cap.',
        '',
        'This proof covers fee arithmetic for one candidate. The lineage reviewer supplies the remaining allowance. Turn 444 still requires an integrated signing and verification run against Bitcoin Core with the enrollment pin and successor-enrollment check active. SIT-BIP-0102 also needs its opening validator connected to the lineage reviewer. Both sweep proposals remain under review.',
        '',
    ]).encode()
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        if original.count(MARKER.encode()) != 1 or section not in original:
            raise ValueError('Existing archive section differs; preserve intervening edits')
        candidate = original
    else:
        candidate = original + b'\n\n' + section
    # Keep the staged source beside the draft so relative Typst imports still resolve.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.r3-fee-', suffix='.typ', delete=False) as f:
        staged = Path(f.name)
        f.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                           cwd=ROOT, check=True, timeout=60)
            pdf_bytes = pdf.read_bytes()
            if not pdf_bytes.startswith(b'%PDF-'):
                raise ValueError('Private compile produced no PDF header')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Draft changed during compilation; retry on the current draft')
        if candidate != original:
            staged.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(staged, DRAFT)
        return {'draft_sha256': sha(candidate), 'private_pdf_sha256': sha(pdf_bytes),
                'draft_updated': candidate != original}
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    stdout, r3_source = replay(R3, R3_HASH)
    r3 = read_r3(stdout)
    proofs = prove_fee_condition()
    replays = [r3_source]
    for name in ('migration_destination_binding_z3.py', 'release_0103_replacement_fee_z3.py'):
        _, record = replay('implementation/formal/' + name)
        replays.append(record)
    result = {'schema': 'sitoshi/release/r3-prevout-fee/1', 'r3': r3,
              'replays': replays, 'z3_version': z3.get_version_string(), 'proofs': proofs,
              'model_premises': ['independently resolved ordered prevouts',
                                 'authenticated ordered amount bytes and exact outputs',
                                 'same approved cap and money-range checks'],
              'public_release_requested': False}
    if args.archive:
        result['archive'] = archive()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
