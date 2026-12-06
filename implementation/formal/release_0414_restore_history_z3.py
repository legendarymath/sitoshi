import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
WOTS = Path('implementation/formal/release_wots_multiproof_byte_limits_z3.py')
RESTORE = Path('implementation/crypto/winternitz_0414_restored_payment_choice.py')
PDF = 'Sitoshi-PQ-BTC-v1.3.pdf'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARK = '// release-0414-restore-history-v1'


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def check_solver(name, expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, (name, str(result), solver.reason_unknown()))
    return str(result)


def history_checks():
    # A set bit means this funded leaf already authorized a different digest.
    # The request fixes the leaf. The backup and confirmed chain are identical.
    # An exact decision must permit the request iff the corresponding bit is zero.
    rows = []
    for width in (1, 2, 3, 4, 8, 16, 32, 64):
        a, b = z3.BitVecs(f'a_{width} b_{width}', width)
        same_answers = [z3.Extract(i, i, a) == z3.Extract(i, i, b) for i in range(width)]
        separation = check_solver(f'separate_{width}', z3.unsat, a != b, z3.And(*same_answers))
        # The complement mask implements the policy given current authoritative history.
        available = ~a
        errors = [(z3.Extract(i, i, available) == 1) != (z3.Extract(i, i, a) == 0) for i in range(width)]
        sufficient = check_solver(f'mask_{width}', z3.unsat, z3.Or(*errors))
        states = 1 << width
        rows.append({'leaves': width, 'distinct_answer_vectors': states, 'minimum_current_history_bits': (states - 1).bit_length(), 'distinct_histories_same_answers': separation, 'exact_mask_error': sufficient})

    # An arbitrary encoder and decoder, independent of the complement-mask construction.
    # Two stored bits have four labels. Three independently used leaves have eight histories.
    labels = [z3.BitVec(f'label_{i}', 2) for i in range(8)]
    decode = z3.Function('decode', z3.BitVecSort(2), z3.IntSort(), z3.BoolSort())
    rules = [decode(labels[h], i) == z3.BoolVal((h & (1 << i)) == 0) for h in range(8) for i in range(3)]
    compressed = check_solver('three_leaves_two_bits', z3.unsat, *rules)
    permit = z3.Bool('permit_from_stale_view')
    hidden = check_solver('unused_and_used_same_view', z3.unsat, permit, z3.Not(permit))
    # Positive controls isolate the two requirements that produce the conflict.
    unused = check_solver('unused_only', z3.sat, permit)
    used = check_solver('used_only', z3.sat, z3.Not(permit))
    # Recount the policy vectors without Z3 for the exhaustively enumerable panels.
    for n in range(1, 9):
        vectors = {tuple(not bool(h & (1 << i)) for i in range(n)) for h in range(1 << n)}
        require(len(vectors) == 1 << n, ('enumeration', n))
    return {'panels': rows, 'three_leaves_two_bits': compressed, 'identical_stale_view': hidden, 'unused_control': unused, 'used_control': used}


def archived_pdf():
    directory = ROOT / 'specs/releases'
    payload = (directory / PDF).read_bytes()
    digest = hashlib.sha256(payload).hexdigest()
    matches = []
    for line in (directory / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines():
        fields = line.split(maxsplit=1)
        if len(fields) == 2 and Path(fields[1].lstrip('*')).name == PDF:
            matches.append(fields[0].lower())
    require(len(payload) == 1208069 and digest == V13 and matches == [digest], ('v1.3 archive', len(payload), digest, matches))
    return digest


def run(args, directory):
    proc = subprocess.run(args, cwd=directory, capture_output=True, text=True, timeout=100, env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'})
    require(proc.returncode == 0, (args, proc.returncode, proc.stdout[-2000:], proc.stderr[-2000:]))
    return proc.stdout


def find_receipt(output):
    decoder = json.JSONDecoder()
    for offset, char in enumerate(output):
        if char != '{':
            continue
        try:
            record, _ = decoder.raw_decode(output[offset:])
        except ValueError:
            continue
        if isinstance(record, dict) and record.get('status') == 'PASS' and 'z3' in record:
            return record
    raise ValueError('Wallet replay did not emit a passing structured receipt')


def mappings(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from mappings(child)
    elif isinstance(value, list):
        for child in value:
            yield from mappings(child)


def replay(stage):
    # Historical runners may update their draft or benchmark receipts. Give each
    # invocation a repository layout in scratch space and keep its output there.
    for name in ('specs', 'implementation', 'benchmarks', 'site/data'):
        source = ROOT / name
        if source.is_dir():
            shutil.copytree(source, stage / name, ignore=shutil.ignore_patterns('__pycache__', 'target', '.venv'))
    wots_output = run([sys.executable, str(WOTS)], stage)
    require('unsat' in wots_output.lower(), 'Missing WOTS+ solver receipt')
    receipt = find_receipt(run([sys.executable, str(RESTORE)], stage))
    expected = {666: 897, 2420: 1312, 7856: 32}
    counts = {}
    for row in mappings(receipt):
        size = row.get('signature_B')
        if not isinstance(size, int) or size not in expected or 'restored_authorizations' not in row:
            continue
        require(size not in counts, ('duplicate control', size))
        require(row.get('public_key_B') == expected[size] and row['restored_authorizations'] == 8 and row.get('wrong_destination_rejections') == 8, ('wallet control', size, row))
        counts[size] = {'authorized': 8, 'wrong_destination_rejections': 8}
    require(set(counts) == set(expected), ('missing wallet control', counts))
    return {'wots_source_sha256': hashlib.sha256((stage / WOTS).read_bytes()).hexdigest(), 'restore_source_sha256': hashlib.sha256((stage / RESTORE).read_bytes()).hexdigest(), 'wallet_controls_by_signature_bytes': counts}


SECTION = '''
// release-0414-restore-history-v1
== SIT-BIP-0414 and recovery from a stale wallet backup

The release recommendation rejects standalone SIT-BIP-0414 for wallets that must authorize a newly chosen payment after a stale restore. Turn 2215 tested one funded leaf and two destinations. An unbroadcast signature leaves the same confirmed outpoint and backup visible to the restored wallet. Authorizing a different digest can therefore use the same leaf twice. Refusing the request also refuses a legitimate payment in the history where the leaf was unused.

For independently funded leaves, each possible set of previously used leaves gives a different set of permitted fresh payments. Two histories that differ at one leaf require opposite answers for that leaf. With 64 leaves this gives exactly 2 to the power of 64 distinct answer vectors. An exact decision for every leaf requires at least 64 bits of current signing history under these assumptions. One current bit per leaf attains the decision bound. A stale copy of that mask can still give the wrong answer after a single unrecorded authorization. The bound assumes a fixed leaf per request and independent prior uses. Durable updates, concurrent signing and recovery through another spending path require separate evidence.

Turn 2213 measured 708 signature bytes and 43,005 verification hashes with its shortened leading chain. Turn 2216 measured 2,756 signature bytes, 219 verification hashes and a median of 15.043 microseconds per complete verification for the radix-8 sum-377 profile on its pinned host. Its median native counter search took 11.167 milliseconds. These measurements remain available for comparing verifier and signer costs. Neither profile supplies the missing history.

The wallet replay checked eight fresh authorizations and eight wrong-destination rejections for each restored ML-DSA-44, Falcon-padded-512 and SLH-DSA-SHA2-128s control. Those controls used the corresponding expanded private-key backups. This disposition introduces no consensus charge or activation change.
'''


def archive(stage, original):
    section = SECTION.encode('utf-8')
    if b'\r\n' in original:
        section = section.replace(b'\n', b'\r\n')
    marker_count = original.count(MARK.encode('ascii'))
    if marker_count:
        require(marker_count == 1 and section in original, 'Existing archival section differs from the checked text')
        candidate = original
    else:
        candidate = original + section
    (stage / DRAFT).write_bytes(candidate)
    preview = stage / 'checked-draft.pdf'
    run(['typst', 'compile', '--root', str(stage), str(DRAFT), str(preview)], stage)
    require(preview.read_bytes().startswith(b'%PDF-'), 'Private Typst preview missing')
    live = ROOT / DRAFT
    require(live.read_bytes() == original, 'Archival draft changed during verification')
    if candidate == original:
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=live.parent, prefix='.restore-history-', delete=False) as handle:
        temporary = Path(handle.name)
        try:
            handle.write(candidate)
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        temporary.chmod(stat.S_IMODE(live.stat().st_mode))
        require(live.read_bytes() == original, 'Concurrent archival edit detected')
        os.replace(temporary, live)
    finally:
        temporary.unlink(missing_ok=True)
    return 'updated'


def main():
    original = (ROOT / DRAFT).read_bytes()
    pdf_hash = archived_pdf()
    proof = history_checks()
    with tempfile.TemporaryDirectory(prefix='sitoshi-history-') as directory:
        stage = Path(directory)
        receipts = replay(stage)
        disposition = archive(stage, original)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'history': proof, 'replays': receipts, 'v1.3_sha256': pdf_hash, 'archival_draft': disposition}, sort_keys=True))


if __name__ == '__main__':
    main()
