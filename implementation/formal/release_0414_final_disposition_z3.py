"""Check the WRF5 counting certificate and replay the public T2234 fixture."""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
ARCHIVE = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
ARCHIVE_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
BENCH = ROOT / 'implementation/consensus/winternitz_0414_native_unrank_cost.py'
DATA = ROOT / 'benchmarks/winternitz_0414_native_unrank_cost.json'
FIXTURE_SHA = 'c623294cc2ffd676dead17d0f98c21143eb2b8aed4942c63cdcaeec1b5327adf'
DATA_SHA = 'e849d0c5d39b2548192788df48a076290f52e6905a953bdf3fc61b1fa96b666f'
ML_CHARGE = 3907
# Replay the printed T2239 calibration exactly as a rational number.
PRICE_MILLI = 25168
SEARCH_WU = 5000
MARK = '// release-editor: RT-WRF5 final disposition'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def capacity_rows():
    # A[L,D] counts nonnegative L-vectors with sum <= D. Split on whether
    # the last coordinate is zero. Omitting all digit caps relaxes the count.
    max_d = SEARCH_WU * 1000 // PRICE_MILLI
    prev = [1] * (max_d + 1)
    for length in range(1, SEARCH_WU // 32 + 1):
        row = [1]
        for d in range(1, max_d + 1):
            row.append(prev[d] + row[-1])
        require(all(n == math.comb(length + d, length) for d, n in enumerate(row)), 'capacity recurrence')
        yield length, row
        prev = row


def family_floor(rows, bits, expected):
    # Any charge <= SEARCH_WU is inside the enumerated rectangle because
    # the wire term alone costs 32L and the chain work alone costs PC*D.
    length, deficit = z3.Ints('length deficit')
    solver = z3.Solver()
    choices = []
    for n, row in rows:
        d_min = next((d for d, count in enumerate(row) if count >= 1 << bits), None)
        if d_min is not None:
            choices.append(z3.And(length == n, deficit >= d_min))
    solver.add(z3.Or(*choices), deficit >= 0)
    # Integer comparison retains the final ceiling on the work charge.
    def test(budget):
        solver.push()
        solver.add(32 * length <= budget,
                   PRICE_MILLI * (deficit + (length + 1) / 2) <= 1000 * budget)
        result = solver.check()
        pair = None
        if result == z3.sat:
            model = solver.model()
            pair = [model.eval(v).as_long() for v in (length, deficit)]
        solver.pop()
        return str(result), pair
    below, _ = test(expected - 1)
    at, pair = test(expected)
    require(below == 'unsat' and at == 'sat', f'{bits}-bit floor: {below}, {at}')
    n, d = pair
    require(math.comb(n + d, n) >= 1 << bits, 'capacity control')
    cost = max(32 * n, (PRICE_MILLI * (d + (n + 1) // 2) + 999) // 1000)
    require(cost == expected, 'boundary arithmetic')
    return {'bits': bits, 'floor_WU': cost, 'below': below, 'at': at,
            'relaxed_boundary_L_D': pair}


def check_ml_baseline():
    message = b'Sitoshi release editor / RT-WRF5 / ML-DSA-44 comparison'
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(message)
    with oqs.Signature('ML-DSA-44') as verifier:
        require(verifier.verify(message, sig, pk), 'fresh ML-DSA control')
        require(not verifier.verify(message + b'.', sig, pk), 'wrong payment accepted')
    require((len(pk), len(sig)) == (1312, 2420), 'ML-DSA-44 lengths')
    vector = bytearray([2])
    for item in (pk, sig):
        vector.extend(b'\xfd' + len(item).to_bytes(2, 'little') + item)
    require(len(vector) == 3739, 'two-item vector length')
    return {'raw_key_plus_signature_B': len(pk) + len(sig), 'two_item_vector_B': len(vector),
            'frozen_charge_WU': ML_CHARGE}


def replay_decoder():
    require(DATA.is_file(), f'missing T2234 archived dataset: {DATA}')
    command = [sys.executable, str(BENCH)]
    usage = subprocess.check_output(command + ['--help'], cwd=ROOT, text=True)
    option = re.search(r'\[(--replay(?:-[a-z-]+)?)(?:[ =]([A-Z_][A-Z_0-9]*))?\]', usage)
    require(option is not None, 'T2234 benchmark did not advertise a replay option')
    args = [option.group(1)]
    if option.group(2):
        args.append(str(DATA))
    run = subprocess.run(command + args, cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    receipts = []
    for line in run.stdout.splitlines():
        try:
            record = json.loads(line)
        except ValueError:
            continue
        if isinstance(record, dict) and record.get('replay') is True:
            receipts.append(record)
    require(len(receipts) == 1, 'expected one T2234 replay receipt')
    receipt = receipts[0]
    expected = {'status': 'PASS', 'public_fixture_sha256': FIXTURE_SHA,
                'dataset_sha256': DATA_SHA, 'positive_controls': 256,
                'changed_digest_rejections': 256, 'boundary_ranks': 204}
    for key, value in expected.items():
        require(receipt.get(key) == value, f'T2234 receipt mismatch: {key}')
    return {**expected, 'summary_this_run': receipt['summary_this_run']}


SECTION = '''

// release-editor: RT-WRF5 final disposition
== Decision on fixed-sum Winternitz payment signatures

The council rejects SIT-BIP-0414 as a payment leaf. With 32-byte chain values, a verifier that finishes at most $D$ chain steps across $L$ openings can distinguish at most $binom(D+L,L)$ deficit vectors. Dropping all radix caps gives this upper bound. The openings occupy at least $32 L$ bytes. The chain steps and endpoint commitment together cost at least $D + ceil(L/2)$ SHA-256 compressions in the tested design.

Turn 2239 priced a compression at 25.168 WU on its masked host run. At that printed price, enumerating all lengths capable of fitting below 5,000 WU gives a 4,480 WU lower bound for a 240-bit code space and 4,782 WU for 256 bits. A pair of parameters at the counting boundary satisfies necessary conditions only. ML-DSA-44 carries a 1,312-byte key and a 2,420-byte signature. Its frozen charge is 3,907 WU. Some Winternitz profiles have smaller openings; the family rejection concerns charged work and safe wallet use. The 4,480 WU comparison alone does not establish a breach of the 1.2-times block CPU target.

Turn 2238 timed complete committed-payment checks on the same 64 digests. Radix 4 took 20.606 microseconds versus 16.636 for ML-DSA-44 on the native path. With OpenSSL SHA-NI masking requested, the corresponding times were 50.253 and 18.424 microseconds. These are single-host verifier measurements. Turn 2240 preserved every opening while reducing the radix-4 scan from 369 to 271 digit probes. The scan result supplies neither a new full-verifier timing nor a way to recover one-time signing history from a stale backup. R3 remains available as a research reference.
'''


def update_draft():
    before = DRAFT.read_bytes()
    addition = SECTION.encode('utf-8')
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and addition in before, 'existing disposition differs')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as work:
        # Put the trial source beside the real source so relative imports resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            trial = Path(out.name)
        try:
            trial.write_bytes(before + addition)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(trial),
                            str(Path(work) / 'draft-check.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == before, 'draft changed during verification')
            os.chmod(trial, DRAFT.stat().st_mode)
            os.replace(trial, DRAFT)
        finally:
            trial.unlink(missing_ok=True)
    return 'updated'


def main():
    require(hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() == ARCHIVE_SHA, 'v1.3 archive digest')
    rows = list(capacity_rows())
    floors = [family_floor(rows, bits, expected) for bits, expected in ((240, 4480), (256, 4782))]
    ml = check_ml_baseline()
    replay = replay_decoder()
    draft = update_draft()
    print(json.dumps({'status': 'PASS', 'draft': draft, 'v1.3_sha256': ARCHIVE_SHA,
                      'z3': z3.get_version_string(), 'price_milliWU_per_compression': PRICE_MILLI,
                      'counting_bounds': floors, 'ML_DSA_44': ml, 'T2234_replay': replay}, sort_keys=True))


if __name__ == '__main__':
    main()
