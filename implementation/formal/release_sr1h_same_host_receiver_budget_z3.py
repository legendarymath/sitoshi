"""Replay R9.18 and certify its conditional, same-host mixed-block timing budget."""
import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFTS = ROOT / 'specs/drafts'
RELEASES = ROOT / 'specs/releases'
BLOCK = 4_000_000
HISTORICAL_DEBIT = 1_280_000
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAY_SOURCES = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}
ARCHITECT = DRAFTS / 'sit_bip_0501_r9_18_hardware_neutral_leaf_prg.py'
MARKER = '// release-sr1h-same-host-receiver-budget-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_publication():
    pdf = RELEASES / 'Sitoshi-PQ-BTC-v0.9.pdf'
    require(digest(pdf.read_bytes()) == PUBLIC_HASH, 'Public v0.9 PDF checksum mismatch')
    lines = (RELEASES / 'SHA256SUMS.txt').read_text().splitlines()
    require(any(pdf.name in line and PUBLIC_HASH in line.lower() for line in lines), 'Public v0.9 manifest mismatch')


def run_python(path):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    job = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
    if job.returncode:
        tail = (job.stdout[-1500:] + b'\n' + job.stderr[-1500:]).decode(errors='replace')
        raise RuntimeError(f'{path.name} exited {job.returncode}\n{tail}')
    return job.stdout


def replay_formal():
    receipts = {}
    for name, expected in REPLAY_SOURCES.items():
        path = FORMAL / name
        require(digest(path.read_bytes()) == expected, f'Source differs from Turn 1802: {name}')
        receipts[name] = {'source_sha256': expected, 'stdout_sha256': digest(run_python(path)), 'exit': 0}
    return receipts


def replay_prg():
    source_hash = digest(ARCHITECT.read_bytes())
    output = run_python(ARCHITECT)
    lines = [line.strip() for line in output.decode().splitlines() if line.startswith('PASS: R9.18 ')]
    require(len(lines) == 1, 'Expected one R9.18 benchmark result')
    line = lines[0]
    choice = re.search(r'\bchosen\s+(\S+)\s+D=(\d+)\s+WU\s+\((\d+) proofs?/block\)', line)
    kats = re.search(r'\bkat ossl\s+(\d+)\s+pyref\s+(\d+)\b', line)
    require(choice and kats and 'z3 unsat' in line, f'Incomplete R9.18 result: {line}')
    name, debit, capacity = choice[1], int(choice[2]), int(choice[3])
    openssl, python_ref = int(kats[1]), int(kats[2])
    require(0 < debit <= BLOCK and BLOCK // debit == capacity, 'Inconsistent reported block capacity')
    require((openssl, python_ref) == (66, 162), 'R9.18 known-answer test coverage changed')
    return {'source_sha256': source_hash, 'stdout_sha256': digest(output), 'summary': line,
            'prg': name, 'debit_wu': debit, 'proof_capacity': capacity,
            'openssl_cases': openssl, 'python_reference_cases': python_ref,
            'matches_previous_choice': name.lower() == 'chacha12',
            'matches_previous_debit': debit == HISTORICAL_DEBIT}


def prove_budget(debit):
    # Time is expressed in units of this host's honest reference block time.
    # Each envelope pays at least debit. All other work must fit the ordinary allowance.
    capacity = BLOCK // debit
    require(1 <= capacity <= 100, 'Debit outside the scope of this recovery certificate')
    bound = Fraction(debit, BLOCK) + Fraction(1, 5 * capacity)
    limit = z3.RealVal(f'{bound.numerator}/{bound.denominator}')
    target = z3.RealVal('6/5')
    count = z3.Int('envelopes')
    count_check = z3.Solver()
    count_check.add(count * debit <= BLOCK, count > capacity)
    require(count_check.check() == z3.unsat, 'Envelope capacity check failed')
    results = []
    for n in range(capacity + 1):
        ordinary = z3.Int('ordinary_wu')
        proof_time = z3.Real('proof_time_over_same_host_block_time')
        total = z3.ToReal(ordinary) / BLOCK + n * proof_time
        solver = z3.Solver()
        solver.add(ordinary >= 0, ordinary + n * debit <= BLOCK,
                   proof_time >= 0, proof_time <= limit, total > target)
        outcome = solver.check()
        require(outcome == z3.unsat, f'Mixed-block proof failed at count {n}: {outcome}')
        results.append(str(outcome))
    ordinary_at_capacity = BLOCK - capacity * debit
    equality = Fraction(ordinary_at_capacity, BLOCK) + capacity * bound
    require(equality == Fraction(6, 5), 'Boundary does not reach the target in the accounting model')
    return {'debit_wu': debit, 'capacity': capacity, 'ordinary_wu_at_capacity': ordinary_at_capacity,
            'full_receiver_over_reference_limit': str(bound), 'excess_count': 'unsat',
            'above_target_by_count_starting_at_zero': results, 'boundary_total': str(equality)}


def record_archive(report):
    path = DRAFTS / 'SIT-BIP-0001.typ'
    original = path.read_bytes()
    if MARKER.encode() in original:
        return 'existing entry retained'
    replay = report['prg_replay']
    require(re.fullmatch(r'[A-Za-z0-9-]+', replay['prg']), 'Unexpected PRG name')
    note = f'''\n\n{MARKER}
== SR-1H consumer-node timing qualification

Turn 1801 measured leaf keystream generation on one x86 core. It selected ChaCha12 and provisionally priced an envelope at 1,280,000 WU. The release replay selected {replay['prg']} at {replay['debit_wu']:,} WU on its run. Both runs passed 66 OpenSSL comparisons and 162 Python reference comparisons. Timing-dependent price agreement and cryptographic output agreement are separate results.

At the Turn 1801 price, three envelopes leave at most 160,000 WU for ordinary work in a 4,000,000 WU block. If ordinary validation time is bounded by its fraction of the reference block weight, each complete receiver may take at most 29/75 of that host's reference block time. At that boundary, three receivers and the ordinary allowance total exactly 1.2 reference blocks. Z3 checked each envelope count from zero through three. This certificate applies to the stated accounting model. Qualification still needs full-receiver and reference timings on the same consumer host, including a qualifying ARM host. SR1-F50 remains open.

For ML-DSA-44, Turn 1802 measured 4,649,400 bytes of Pascal-table payload for the dense decoder and 1,165,752 bytes for the decoder storing every fourth row. Both restored the stock hint tails on the same 64 verified signatures. The measurement covers hint decoding with a known count and normalized rank. The stock signature occupies 2,420 bytes.
'''
    # Compile relative includes against the same directory and publish only the draft source.
    with tempfile.TemporaryDirectory() as work:
        with tempfile.NamedTemporaryFile(dir=DRAFTS, prefix='same_host_', suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(original + note.encode('utf-8'))
            shutil.copymode(path, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(work) / 'draft.pdf')],
                           cwd=ROOT, check=True, timeout=120)
            check_publication()
            require(path.read_bytes() == original, 'Archival draft changed during private compilation')
            os.replace(candidate, path)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded after private compilation'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    check_publication()
    historical = prove_budget(HISTORICAL_DEBIT)
    require(historical['full_receiver_over_reference_limit'] == '29/75', 'Historical threshold mismatch')
    receipts = replay_formal()
    replay = replay_prg()
    current = historical if replay['debit_wu'] == HISTORICAL_DEBIT else prove_budget(replay['debit_wu'])
    report = {'status': 'PASS', 'vote': 'WORKING', 'public_v09_sha256': PUBLIC_HASH,
              'turn_1801_budget': historical, 'replay_budget': current, 'prg_replay': replay,
              'repository_replays': receipts, 'z3_version': z3.get_version_string(),
              'scope': 'Conditional mixed-block arithmetic and repeat of the x86 PRG benchmark. Full receiver, same-host reference timing and ARM qualification remain open.'}
    report['archive'] = record_archive(report) if args.record else 'verification only'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
