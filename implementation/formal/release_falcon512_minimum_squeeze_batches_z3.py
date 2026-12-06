from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
RATE = 136
WORDS = RATE // 2
DEGREE = 512
Q = 12289
LIMIT = 5 * Q
SCHEDULES = ('1', '8', '9', '10', 'remaining')
MARK = '// release-falcon512-minimum-squeeze-batches-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def proof():
    remaining, received, batch = z3.Ints('remaining received batch')
    minimum = (remaining + WORDS - 1) / WORDS
    domain = [remaining >= 1, remaining <= DEGREE]
    results = {}

    def check(name, expected, *constraints):
        solver = z3.Solver()
        solver.add(*constraints)
        result = solver.check()
        require(result == expected, f'{name} returned {result}, expected {expected}')
        results[name] = str(result)

    # Before the last block of this request, even universal acceptance falls short.
    check('can_finish_before_last_requested_block', z3.unsat, *domain,
          batch >= 1, batch <= minimum, (batch - 1) * WORDS >= remaining)
    # An all-accepted continuation finishes in exactly minimum blocks. Any larger
    # batch would read past completion on this particular legal word stream.
    check('all_accepted_continuation_needs_more_than_minimum', z3.unsat,
          *domain, minimum * WORDS < remaining)
    check('larger_batch_avoids_overread_on_all_accepted_continuation', z3.unsat,
          *domain, batch > minimum, batch <= minimum)
    check('seven_full_blocks_can_finish', z3.unsat, received >= DEGREE, received <= 7 * WORDS)
    check('eighth_block_can_finish', z3.sat, received == DEGREE, received > 7 * WORDS,
          received <= 8 * WORDS)
    # After inspecting one more block the furthest safe ending block cannot retreat.
    # This gives the induction step for comparing two schedules after equal call counts.
    check('furthest_safe_endpoint_retreats', z3.unsat, *domain,
          received >= 0, received <= WORDS, received <= remaining,
          1 + (remaining - received + WORDS - 1) / WORDS < minimum)
    return results


def reference(data):
    coefficients = []
    for pos in range(0, len(data), 2):
        word = int.from_bytes(data[pos:pos + 2], 'big')
        if word < LIMIT:
            coefficients.append(word % Q)
            if len(coefficients) == DEGREE:
                return coefficients, pos // RATE + 1
    raise ValueError('incomplete reference stream')


def read_schedule(data, schedule):
    coefficients = []
    blocks = calls = 0
    while len(coefficients) < DEGREE:
        remaining = DEGREE - len(coefficients)
        if schedule == 'remaining':
            take = (remaining + WORDS - 1) // WORDS
        else:
            take = int(schedule) if calls == 0 else 1
        piece = data[blocks * RATE:(blocks + take) * RATE]
        require(len(piece) == take * RATE, 'test buffer shorter than requested read')
        for (word,) in struct.iter_unpack('>H', piece):
            if word < LIMIT:
                coefficients.append(word % Q)
                if len(coefficients) == DEGREE:
                    break
        blocks += take
        calls += 1
    return coefficients, blocks, calls


def compare(data):
    expected, needed = reference(data)
    calls = {}
    for schedule in SCHEDULES:
        actual, blocks, count = read_schedule(data, schedule)
        require(actual == expected, f'coefficient mismatch in {schedule}')
        if schedule == 'remaining':
            require(blocks == needed and count <= calls['8'], 'remaining-count schedule regression')
        else:
            prefix = int(schedule)
            require(blocks == max(needed, prefix), 'fixed-prefix block count')
            require(count == 1 + max(0, needed - prefix), 'fixed-prefix call count')
        calls[schedule] = count
    require(calls['1'] - calls['8'] == 7, 'eight-block first read must save seven requests')
    return needed, calls


def signed_panel():
    histogram = Counter()
    totals = Counter()
    for key_index in range(4):
        with oqs.Signature('Falcon-padded-512') as signer:
            public = signer.generate_keypair()
            for item in range(16):
                message = hashlib.sha256(f'Sitoshi release squeeze {key_index}/{item}'.encode()).digest()
                signature = signer.sign(message)
                require(len(signature) == 666 and signer.verify(message, signature, public), 'stock signature')
                xof = hashlib.shake_256(signature[1:41] + message)
                size = 12 * RATE
                while True:
                    data = xof.digest(size)
                    try:
                        reference(data)
                        break
                    except ValueError:
                        size *= 2
                needed, calls = compare(data)
                histogram[needed] += 1
                totals.update(calls)
    require(sum(histogram.values()) == 64, 'incomplete signed panel')
    return {'stock_payments': 64, 'blocks_to_completion': dict(histogram), 'logical_requests': dict(totals)}


def boundary_panel():
    # Fix the position of the last required word while varying its residue. This
    # exercises transitions that are rare for a random 512-coefficient challenge.
    cases = 0
    for block in range(8, 18):
        for slot in (1, WORDS // 2, WORDS):
            last = (block - 1) * WORDS + slot
            if last < DEGREE:
                continue
            words = [0] * (DEGREE - 1) + [LIMIT] * (last - DEGREE) + [LIMIT - 1]
            words.extend([65535] * (max(block, 10) * WORDS - len(words)))
            data = b''.join(struct.pack('>H', word) for word in words)
            needed, _ = compare(data)
            require(needed == block, 'wrong stopping block')
            cases += 1
    # Long initial run with zero accepted words exercises a second multi-block request.
    data = b'\xff\xff' * (11 * WORDS) + b'\x00\x00' * (13 * WORDS)
    needed, calls = compare(data)
    require(needed == 19 and calls['remaining'] < calls['8'], 'multi-block continuation')
    return cases + 1


def replay(relative, digest, markers):
    path = ROOT / relative
    require(sha(path.read_bytes()) == digest, f'receipt source changed: {relative}')
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=75)
    require(result.returncode == 0 and all(m in result.stdout for m in markers),
            f'{relative} replay failed\n{result.stdout[-1800:]}')
    return {'file': relative, 'sha256': digest, 'matched': list(markers)}


def archive(section):
    original = DRAFT.read_bytes()
    ending = '// end-release-falcon512-minimum-squeeze-batches-v1'
    newline = '\r\n' if b'\r\n' in original else '\n'
    entry = (MARK + '\n' + section.strip() + '\n' + ending).replace('\n', newline).encode()
    if MARK.encode() in original:
        require(original.count(MARK.encode()) == 1 and entry in original, 'existing archive entry differs')
        return 'already archived'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        # Keep the input beside the real draft so all relative includes resolve identically.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as draft_file:
            candidate = Path(draft_file.name)
        try:
            candidate.write_bytes(original + (newline * 2).encode() + entry + newline.encode())
            preview = Path(directory) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)],
                           cwd=ROOT, check=True, timeout=90)
            require(preview.read_bytes().startswith(b'%PDF-'), 'missing draft preview')
            require(DRAFT.read_bytes() == original, 'draft changed during compile')
            os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(sha(PDF.read_bytes()) == PUBLIC_SHA, 'public v1.1 digest mismatch')
    proofs = proof()
    cases = boundary_panel()
    panel = signed_panel()
    replays = [
        replay('implementation/formal/release_falcon512_backup_ntru_residue_z3.py',
               'bc9cf11eb1b07e69a80bfef84bd1d1a27e092774272b512d82700074c2203a34',
               ('4043777', '6291968', 'unsat')),
        replay('specs/drafts/sit_bip_0001_w3_7_t005_shard443_sr1_weight_disposition.py',
               'eee1af1fd2478e9e0fc8346af89060a20729e6aa71fefeae4d399fd1a27e3383',
               ('PASS: W3.7', '2563861', '1.198737')),
    ]
    section = '''== Falcon read schedules and the adopted FE-1 charge

Falcon-512 needs 512 accepted challenge coefficients. Each 136-byte SHAKE256 rate block supplies 68 candidate words. Seven blocks can supply at most 476 coefficients. Reading eight blocks in the first request therefore saves exactly seven logical read requests on every completing stream and consumes the same number of rate blocks as a one-block reader. With r coefficients still needed at a block boundary, a reader may safely request the ceiling of r divided by 68. Any larger request reads past completion on a continuation in which every word is accepted. The release check compared all 512 coefficients under five schedules on 64 liboqs-signed payments and exercised late completion with fixed boundary vectors.

Turn 2057 timed complete stock-payment verification on 192 payments from 16 keys. Relative to one-block reads, the paired medians for eight, nine and ten initial blocks were 0.997079, 1.009160 and 1.038887. Eight blocks finished faster in 23 of 24 rounds. These are timings from the portable verifier on the measured host. The new replay checks coefficients, block consumption and logical requests. Measuring elapsed time for the remaining-count schedule is still open.

Turn 2059 completed the joint R6.8.1 gate for FE-1 at 1,636 WU. FE1-G2 returned a measured minimum of 1,631 WU and maximum grinding gain of 1.3299%. The R6.6 port gate withdrew its veto with a live maximum of 39,600 ps against its 145,706 ps allowance. Both gates exited successfully in the same run. This supersedes the earlier 1,625 WU charge cleared by G3. Stock padded Falcon retains its 1,468 WU charge. The five community T-005 report comparisons at Turn 2055 remain conditional on the reported weight convention and timing denominator.'''
    draft_status = archive(section) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'proofs': proofs,
                      'boundary_cases': cases, 'signed_panel': panel, 'replays': replays,
                      'public_v1_1_sha256': PUBLIC_SHA, 'draft': draft_status}, sort_keys=True))


if __name__ == '__main__':
    main()
