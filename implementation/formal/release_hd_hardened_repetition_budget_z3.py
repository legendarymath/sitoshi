"""Replay Turn 826 and calculate a necessary block-space bound for fixed-width views."""
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

from z3 import Int, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
BENCH = ROOT / 'implementation/crypto/hd_recovery_first_hardened_hmac.py'
RETENTION = ROOT / 'implementation/formal/release_confirmation_depth_retention_z3.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LIMIT = 4_000_000
TARGET_BITS = 128
WORD_BYTES = 8
VERIFY = 'python3 implementation/formal/release_hd_hardened_repetition_budget_z3.py'


def replay(script, schema=None):
    proc = subprocess.run([sys.executable, str(script)], cwd=ROOT, text=True,
                          capture_output=True, timeout=210)
    if proc.returncode:
        raise RuntimeError(f'{script.name} exited {proc.returncode}\n{proc.stdout[-2000:]}\n{proc.stderr[-2000:]}')
    decoder = json.JSONDecoder()
    for start in re.finditer(r'(?m)^[ \t]*\{', proc.stdout):
        try:
            record, _ = decoder.raw_decode(proc.stdout[start.end() - 1:])
        except ValueError:
            continue
        if record.get('result') == 'PASS' and (schema is None or record.get('schema') == schema):
            return record
    raise ValueError(f'Missing PASS receipt from {script.name}')


def check(expected, *constraints):
    solver = Solver()
    solver.add(*constraints)
    result = solver.check()
    if result != expected:
        raise AssertionError(f'Expected {expected}, got {result} for {constraints}')
    return str(result)


def reference_target_met(repetitions, bits):
    # Compare (2/3)^repetitions <= 2^-bits without floating-point rounding.
    return (2 ** repetitions << bits) <= 3 ** repetitions


def stage(section):
    original = DRAFT.read_bytes()
    marker = '// release-hd-first-hardened-repetition-budget-v1'
    addition = (marker + '\n' + section.strip() + '\n').encode('utf-8')
    if marker.encode() in original:
        if original.count(marker.encode()) != 1 or addition not in original:
            raise ValueError('Existing repetition-budget section differs from the replay')
        return 'already staged'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as scratch:
        # Keep the source next to the archival draft so its relative includes resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(original.rstrip(b'\r\n') + b'\n\n' + addition)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(scratch) / 'preview.pdf')], cwd=ROOT, check=True, timeout=90)
            if DRAFT.read_bytes() != original:
                raise RuntimeError('Archival draft changed during verification')
            os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'staged'


def main():
    record = replay(BENCH, 'sitoshi/hd-recovery-first-hardened-hmac/1')
    size = record['serialized_proof_bytes']
    repetitions = record['repetitions']
    words = record['recorded_words_per_view']
    if (size, repetitions, words) != (9_755_143, 219, 5_520):
        raise ValueError(f'Turn 826 measurement changed: {(size, repetitions, words)}')
    controls = record['rejection_controls']
    required = {'changed_adjacent_gate_word', 'changed_first_opened_input_share',
                'different_child_chain_code', 'different_session', 'trailing', 'truncated'}
    if not required.issubset(controls):
        raise ValueError('Turn 826 rejection controls missing from replay')
    replay(RETENTION)

    payload = words * WORD_BYTES
    max_rounds = LIMIT // payload
    min_rounds = 0
    while not reference_target_met(min_rounds, TARGET_BITS):
        min_rounds += 1
    max_bits = ((3 ** max_rounds) // (2 ** max_rounds)).bit_length() - 1
    max_words = LIMIT // (min_rounds * WORD_BYTES)
    rounds, width, total, stripped = [Int(s) for s in ('rounds', 'width', 'total', 'stripped')]
    # BIP141 weight is total serialized bytes plus three times stripped bytes.
    tests = {
        'measured_proof_fits_even_with_free_framing': check(unsat, total >= size, stripped >= 0, total + 3 * stripped <= LIMIT),
        'last_word_only_round_count_fits': check(sat, rounds == max_rounds, rounds * payload <= LIMIT),
        'larger_word_only_round_count_fits': check(unsat, rounds > max_rounds, rounds * payload <= LIMIT),
        'reference_target_and_full_views_fit': check(unsat, rounds >= min_rounds, rounds * payload <= LIMIT),
        'last_equal_word_count_fits_before_framing': check(sat, width == max_words, min_rounds * width * WORD_BYTES <= LIMIT),
        'larger_equal_word_count_fits': check(unsat, width > max_words, min_rounds * width * WORD_BYTES <= LIMIT),
    }
    if not reference_target_met(max_rounds, max_bits) or reference_target_met(max_rounds, max_bits + 1):
        raise AssertionError('Reference error boundary failed exact integer comparison')
    section = f'''== Block space for the first hardened BIP86 recovery step

Turn 826 reproduced a {size:,}-byte transcript from a private 64-byte seed to the chain code at `m/86'`. Its proof bytes alone exceed the block ceiling by {size - LIMIT:,} WU, even at one WU per byte. Account derivation and the link to a funded output still require evidence.

For an encoding that sends one full array of {words:,} 64-bit words per repetition, the arrays alone consume {payload:,} bytes per repetition. At most {max_rounds} such arrays fit in an otherwise empty {LIMIT:,}-byte budget. This gives the proof the entire block and omits commitments, transaction framing and the coinbase.

Under the reference calculation of independent challenges with a two-thirds per-round error bound, {min_rounds} repetitions are required to bring that bound down to 2 to the power of minus {TARGET_BITS}. At {max_rounds} repetitions the same calculation yields {max_bits} whole bits. At {min_rounds} repetitions the budget permits at most {max_words:,} equal-width 64-bit words per repetition before overhead. A smaller transcript therefore needs a different encoding or proof construction to meet both targets. The calculation gives a sizing criterion. The experimental protocol’s quantum soundness remains open.'''
    draft_status = stage(section)
    print(json.dumps({'result': 'PASS', 'turn826_proof_bytes': size,
                      'word_bytes_per_full_view': payload, 'full_views_before_overhead': max_rounds,
                      'minimum_repetitions_for_reference_bound': min_rounds,
                      'whole_reference_bits_at_word_only_limit': max_bits,
                      'max_equal_words_per_repetition_at_target_before_overhead': max_words,
                      'z3': tests, 'wallet_retention_replay': 'PASS', 'draft': draft_status,
                      'turn826_source_sha256': hashlib.sha256(BENCH.read_bytes()).hexdigest(),
                      'scope': 'Fixed-width view budget and conditional independent-challenge arithmetic. End-to-end ownership and quantum soundness remain open.',
                      'verify_cmd': VERIFY}, sort_keys=True))


if __name__ == '__main__':
    main()
