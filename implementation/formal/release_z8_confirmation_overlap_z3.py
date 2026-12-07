"""Independently count the Z8 confirmation tail and stage its archival correction."""
import argparse
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
Z8 = 'specs/drafts/sit_bip_0002_r6_5_z8_p4_panel_step_cap.py'
R73 = 'specs/drafts/sit_bip_0002_r7_3_hint_codec_freeze.py'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
BEGIN = '// BEGIN release_z8_confirmation_overlap_z3'
END = '// END release_z8_confirmation_overlap_z3'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(path, token, check_count):
    run = subprocess.run([sys.executable, path], cwd=ROOT, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, timeout=180)
    lines = [line for line in run.stdout.splitlines() if line.startswith('PASS:') and token in line]
    require(run.returncode == 0 and len(lines) == 1 and check_count in lines[0],
            f'{path} replay failed\n{run.stdout[-4000:]}')
    return lines[0]


def probability_per_epoch():
    # Each reporter draws without replacement inside its panel. The ten reporters
    # in this conditional model draw independently from the same pool composition.
    panel = Fraction(sum(math.comb(4, k) * math.comb(16, 5-k) for k in (3, 4)),
                     math.comb(20, 5))
    require(panel == Fraction(31, 969), 'five-peer panel arithmetic')
    epoch = sum(math.comb(10, k) * panel**k * (1-panel)**(10-k) for k in range(3, 11))
    return panel, epoch


def pair_tail(n, target, q, reuse_epoch):
    # State is (completed confirmations, available preceding success). A failed
    # epoch clears availability. Absorbed mass is counted at the same denominator.
    good, den = q.numerator, q.denominator
    bad = den - good
    states = {(0, False): 1}
    absorbed = 0
    for _ in range(n):
        following = {}
        absorbed *= den
        for (count, available), mass in states.items():
            fail = (count, False)
            following[fail] = following.get(fail, 0) + mass * bad
            new_count = count + int(available)
            if new_count == target:
                absorbed += mass * good
            else:
                success = (new_count, reuse_epoch or not available)
                following[success] = following.get(success, 0) + mass * good
        states = following
    require(sum(states.values()) + absorbed == den**n, 'lost probability mass')
    return Fraction(absorbed, den**n)


def choose(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0


def run_count_tail(n, target, q):
    # s successes in r maximal runs have s-r overlapping adjacent pairs.
    # Choose positive run lengths, then choose r of the n-s+1 gaps among zeros.
    good, den = q.numerator, q.denominator
    total = 0
    for s in range(1, n+1):
        below = 0
        for pairs in range(target):
            runs = s - pairs
            below += choose(s-1, runs-1) * choose(n-s+1, runs)
        qualifying = math.comb(n, s) - below
        require(qualifying >= 0, 'invalid run count')
        total += qualifying * good**s * (den-good)**(n-s)
    return Fraction(total, den**n)


def exhaustive_control():
    # Count both events directly, including all possible placements of disjoint pairs.
    n = 9
    totals = {True: [0, 0, 0], False: [0, 0, 0]}
    for word in range(1 << n):
        runs = [len(run) for run in format(word, f'0{n}b').split('0') if run]
        for reuse, count in ((True, sum(r-1 for r in runs)),
                             (False, sum(r//2 for r in runs))):
            for target in (1, 2, 3):
                totals[reuse][target-1] += int(count >= target)
    for reuse, cells in totals.items():
        for target, hits in enumerate(cells, 1):
            expected = Fraction(hits, 1 << n)
            require(pair_tail(n, target, Fraction(1, 2), reuse) == expected, 'short-word recurrence')
            if reuse:
                require(run_count_tail(n, target, Fraction(1, 2)) == expected, 'short-word run count')


def price_proofs():
    # These are ceilings on an intake price. A confirmation can apply a smaller raise.
    start = z3.Int('starting_integer_price')
    ceiling = start
    for steps in range(1, 5):
        ceiling = (21 * ceiling) / 20
        if steps in (3, 4):
            solver = z3.Solver()
            solver.add(start >= 1000)
            solver.add(5 * ceiling >= 6 * start if steps == 3 else 5 * ceiling < 6 * start)
            require(solver.check() == z3.unsat, f'integer price ceiling after {steps} raises')


def stock_and_relay():
    message = hashlib.sha256(b'Sitoshi release replay: enrolled payment').digest()
    altered = bytes([message[0] ^ 1]) + message[1:]
    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
        pk = signer.generate_keypair()
        signature = signer.sign(message)
        require((len(pk), len(signature)) == (1312, 2420), 'stock ML-DSA-44 layout')
        require(verifier.verify(message, signature, pk), 'stock signed payment')
        require(not verifier.verify(altered, signature, pk), 'changed payment accepted')
    layouts = sum(math.comb(1024, h) for h in range(81))
    bits = (layouts - 1).bit_length()
    require((bits + 7)//8 == 51 and 32 + 4*256*18//8 + 51 == 2387, 'hint capacity')
    result = replay(R73, 'R73_HINT_CODEC_FROZEN_AT_R72', '13/13')
    require('floor=2387 B' in result and 'frozen=2393 B' in result and 'charged_delta=0 WU' in result,
            'R7.3 disposition differs')
    return result


def verify_archive():
    expected = {f'Sitoshi-PQ-BTC-v0.{i}.pdf' for i in range(1, 10)}
    expected.update(f'Sitoshi-PQ-BTC-v1.{i}.pdf' for i in range(4))
    entries = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r'([A-Fa-f0-9]{64})\s+\*?(.+?\.pdf)\s*', line.strip())
        require(match is not None, 'unrecognized checksum entry')
        name = Path(match[2]).name
        require(name not in entries, f'duplicate checksum for {name}')
        entries[name] = match[1].lower()
    require(set(entries) == expected == {p.name for p in RELEASES.glob('*.pdf')}, 'archive inventory changed')
    for name, digest in entries.items():
        require(hashlib.sha256((RELEASES/name).read_bytes()).hexdigest() == digest, name)
    require(entries['Sitoshi-PQ-BTC-v1.3.pdf'] == V13, 'public v1.3 pin')
    return len(entries)


def stage_draft(section):
    before = DRAFT.read_bytes()
    original = before.decode('utf-8')
    require(original.count(BEGIN) == original.count(END) and original.count(BEGIN) <= 1,
            'ambiguous draft section')
    block = BEGIN + '\n' + section + '\n' + END
    if BEGIN in original:
        start = original.index(BEGIN)
        finish = original.index(END, start) + len(END)
        updated = original[:start] + block + original[finish:]
    else:
        updated = original.rstrip('\r\n') + '\n\n' + block + '\n'
    if updated == original:
        return 'already current'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        candidate = Path(tmp)/DRAFT.name
        candidate.write_bytes(updated.encode('utf-8'))
        # Relative includes and images must resolve from the archival source directory.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            sibling = Path(handle.name)
        try:
            shutil.copyfile(candidate, sibling)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(sibling), str(Path(tmp)/'preview.pdf')],
                           cwd=ROOT, check=True, timeout=120)
            require(DRAFT.read_bytes() == before, 'draft changed during verification')
            shutil.copymode(DRAFT, sibling)
            os.replace(sibling, DRAFT)
        finally:
            sibling.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    exhaustive_control()
    price_proofs()
    panel, q = probability_per_epoch()
    shared = pair_tail(520, 4, q, True)
    separate = pair_tail(520, 4, q, False)
    uncapped = pair_tail(520, 1, q, True)
    require(shared == run_count_tail(520, 4, q), 'independent 520-epoch counts disagree')
    require(0 < separate < shared < uncapped < 1, 'event inclusion')
    line = replay(Z8, 'Z8_P4_PANEL_STEP_CAPPED_INTAKE', '31/31')
    values = {}
    for key in ('capped_1.2x_520', 'uncapped_1.5x_520'):
        field = re.search(r'(?:^|\s)' + re.escape(key) + r'=([0-9.eE+-]+)', line)
        require(field is not None, f'missing Z8 output {key}')
        values[key] = float(field[1])
        require(0 < values[key] < 1, 'invalid Z8 probability')
    agrees = all(math.isclose(actual, float(exact), rel_tol=2e-5, abs_tol=0) for actual, exact in
                 ((values['capped_1.2x_520'], shared), (values['uncapped_1.5x_520'], uncapped)))
    relay = stock_and_relay()
    archive_count = verify_archive()
    comparison = ('Both Z8 tail values agree with the independent count to within 0.002%.' if agrees else
                  'At least one Z8 tail value differs from the independent count by more than 0.002%. The model reconciliation remains open.')
    section = f'''== How Z8 counts consecutive price confirmations

Turn 2491 passed 31 of 31 intake checks. Its executable reported {values['capped_1.2x_520']:.12g} for the capped 520-epoch event. The earlier proposal summary estimated about 5 × 10⁻¹¹.

Consider ten independent reporters per epoch. Each draws five distinct peers from a pool of twenty containing four Sybil peers. A panel has a Sybil majority with probability 31/969. Counting an epoch as successful when at least three reporters draw such a majority gives probability {float(q):.12g} per epoch. This model assumes fresh independent draws across reporters and epochs.

Over 520 epochs the probability of four confirmed pairs is {float(shared):.12g} when successive pairs may share an epoch. It is {float(separate):.12g} when each success can count in only one pair. Three consecutive successful epochs illustrate the distinction: they contain two adjacent pairs and one disjoint pair. A separate count by lengths of consecutive runs reproduces the first result exactly. The probability of at least one pair is {float(uncapped):.12g}. {comparison}

For integer starting prices of at least 1,000 units, Z3 verified that three maximum 5% steps fall short of a 20% increase and four maximum steps reach it. A smaller applied step can require more confirmations. These probabilities describe qualifying draws under the stated pool assumptions. Physical ARM64, Apple Silicon and RISC-V measurements and verifiable V2 peer records remain outstanding.

The companion replay verified a fresh stock ML-DSA-44 signature of 2,420 bytes and rejected a changed payment. SIT-BIP-0002 R7.3 reproduced its 2,387-byte hint-codec record floor, 2,393-byte frozen relay ceiling and zero change in charged weight.'''
    draft = stage_draft(section) if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'panel_probability': str(panel), 'epoch_probability': str(q),
                      'overlapping_pairs_520': float(shared), 'disjoint_pairs_520': float(separate),
                      'one_pair_520': float(uncapped), 'independent_counts_exactly_equal': True,
                      'z8_replay': line, 'z8_agrees_at_relative_tolerance_0_00002': agrees,
                      'relay_replay': relay, 'archive_hashes_verified': archive_count,
                      'v13_sha256': V13, 'draft': draft}, sort_keys=True))


if __name__ == '__main__':
    main()
