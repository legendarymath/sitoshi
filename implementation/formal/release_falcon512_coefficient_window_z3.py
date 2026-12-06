"""Replay the payment benchmark and check the mathematical Falcon coefficient reader."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
BENCH = ROOT / 'implementation/consensus/falcon512_valid_witness_word_decoder.py'
DATA = ROOT / 'benchmarks/falcon512_valid_witness_word_decoder.json'
DATA_HASH = 'd600e464da104d5605065353797efce4e838fd76c8288149ab5e556ba1fe3bf0'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARKER = '// Release evidence: Falcon coefficient window, Turn 1972 corpus'
SECTION = '''
== Falcon payment signature decoding

The Core pod replay used 256 valid Falcon-padded-512 payment signatures. Median decoding time was 4,563.62 ns per signature with the stock decoder and 2,799.22 ns with the word reader. The word reader was faster in all 32 paired rounds. These measurements cover coefficient decoding only. Full signature verification and the separate FE-1 operand price require their own measurements.

A Falcon coefficient uses eight initial bits for sign and low magnitude, followed by up to fifteen zero bits and a terminator. The formal replay checks all eight starting offsets. A four-byte window covers every legal coefficient, including one starting at bit seven. Two valid encodings can share their first three bytes and require different bit counts. The proof covers the coefficient value, truncation decision and number of bits consumed in the mathematical readers. Buffer access in C and final signature padding are separate checks.
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bit(word, position):
    return z3.Extract(31 - position, 31 - position, word)


def scalar_reader(word, offset, available):
    sign = bit(word, offset) == 1
    low = sum(z3.If(bit(word, offset + i) == 1, 1 << (7 - i), 0) for i in range(1, 8))
    length = z3.IntVal(0)
    for zeros in reversed(range(16)):
        position = offset + 8 + zeros
        length = z3.If(bit(word, position) == 1, 9 + zeros, length)
    magnitude = low + 128 * (length - 9)
    accepted = z3.And(length != 0, offset + length <= available, z3.Or(z3.Not(sign), magnitude != 0))
    return accepted, length, z3.If(sign, -magnitude, magnitude)


def word_reader(word, offset, available):
    aligned = word << offset
    sign = z3.Extract(31, 31, aligned) == 1
    low = z3.BV2Int(z3.Extract(30, 24, aligned))
    unary = z3.Extract(23, 8, aligned)
    probe = unary
    zeros = z3.IntVal(0)
    for width in (8, 4, 2, 1):
        skip = z3.Extract(15, 16 - width, probe) == 0
        zeros = zeros + z3.If(skip, width, 0)
        probe = z3.If(skip, probe << width, probe)
    magnitude = 128 * zeros + low
    length = 9 + zeros
    accepted = z3.And(unary != 0, length <= available - offset, z3.Or(z3.Not(sign), magnitude != 0))
    return accepted, length, z3.If(sign, -magnitude, magnitude)


def query(label, expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'{label}: expected {expected}, got {result}')
    return str(result)


def prove_window():
    word, other = z3.BitVecs('word other', 32)
    available = z3.Int('available_bits_from_first_byte')
    verdicts = {}
    for offset in range(8):
        a, size_a, value_a = scalar_reader(word, offset, available)
        b, size_b, value_b = word_reader(word, offset, available)
        disagreement = z3.Or(a != b, z3.And(a, b, z3.Or(size_a != size_b, value_a != value_b)))
        label = f'offset_{offset}_reader_disagreement'
        verdicts[label] = query(label, z3.unsat, available >= 0, available <= 32, disagreement)
    a, size_a, value_a = scalar_reader(word, 7, 32)
    b, size_b, _ = scalar_reader(other, 7, 32)
    verdicts['maximum_span_attained'] = query('maximum span', z3.sat, a, size_a == 24, value_a == 2047)
    same_prefix = z3.Extract(31, 8, word) == z3.Extract(31, 8, other)
    verdicts['three_bytes_ambiguous'] = query('three-byte ambiguity', z3.sat, same_prefix, a, b, size_a != size_b)
    return verdicts


def replay_benchmark():
    require(hashlib.sha256(DATA.read_bytes()).hexdigest() == DATA_HASH, 'Turn 1972 corpus digest mismatch')
    command = [sys.executable, str(BENCH)]
    help_text = subprocess.check_output(command + ['--help'], cwd=ROOT, text=True)
    usage = help_text.split('\n\n', 1)[0]
    if '--replay' in usage:
        args = ['--replay']
        if re.search(r'--replay(?:[ =])\[?[A-Z][A-Z_0-9-]*\b', usage):
            args.append(str(DATA))
    elif '--mode' in usage and 'replay' in help_text:
        args = ['--mode', 'replay']
    elif re.search(r'\{[^{}]*\breplay\b[^{}]*\}', usage):
        args = ['replay']
    elif '--measure' in usage and re.search(r'\[--measure\]', usage):
        args = []
    else:
        raise ValueError(f'Unrecognized benchmark replay interface: {usage}')
    if re.search(r'--dataset[ =][A-Z]', usage):
        args.extend(['--dataset', str(DATA)])
    output = subprocess.check_output(command + args, cwd=ROOT, text=True, timeout=120)
    receipts = [json.loads(line) for line in output.splitlines() if line.startswith('{')]
    expected = {'status': 'PASS', 'mode': 'replay', 'dataset_sha256': DATA_HASH, 'signatures': 256, 'paired_rounds': 32, 'rounds_word_faster': 32, 'median_stock_ns_per_signature': 4563.623046875, 'median_word_ns_per_signature': 2799.216796875, 'median_paired_word_over_stock': 0.6127078731397384}
    require(any(all(row.get(key) == value for key, value in expected.items()) for row in receipts), 'Turn 1972 replay receipt differs')
    require(hashlib.sha256(DATA.read_bytes()).hexdigest() == DATA_HASH, 'Corpus changed during replay')
    return expected


def archive():
    original = DRAFT.read_bytes()
    addition = (MARKER + '\n' + SECTION).encode()
    if b'\r\n' in original:
        addition = addition.replace(b'\n', b'\r\n')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and addition in original, 'Conflicting archival section')
        candidate = original
    else:
        separator = b'\r\n' if b'\r\n' in original else b'\n'
        candidate = original + separator * 2 + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as source:
        temporary = Path(source.name)
    try:
        temporary.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temporary), str(Path(out) / 'check.pdf')], cwd=ROOT, check=True, timeout=120)
        require(DRAFT.read_bytes() == original, 'Archival draft changed during verification')
        if candidate != original:
            temporary.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(temporary, DRAFT)
        require(DRAFT.read_bytes() == candidate, 'Archival draft readback mismatch')
    finally:
        temporary.unlink(missing_ok=True)
    return {'changed': candidate != original, 'typst': 'PASS', 'draft_sha256': hashlib.sha256(candidate).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proof = prove_window()
    print(json.dumps({'coefficient_checks': proof, 'z3': z3.get_version_string()}), flush=True)
    benchmark = replay_benchmark()
    sr1h = ROOT / 'implementation/formal/release_sr1h_scalar_range_prefix_deficits_z3.py'
    subprocess.run([sys.executable, str(sr1h)], cwd=ROOT, check=True, timeout=90)
    result = {'status': 'PASS', 'benchmark': benchmark, 'original_proposal_replay': sr1h.name, 'original_proof_sha256': hashlib.sha256(sr1h.read_bytes()).hexdigest(), 'scope': 'Mathematical coefficient reader and archived valid-signature corpus. FE-1 pricing remains under review.'}
    if args.archive:
        result['archive'] = archive()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
