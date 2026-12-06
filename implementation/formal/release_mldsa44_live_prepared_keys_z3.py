"""Check prepared-key lifetimes for ordered SIT-BIP-0002 ML-DSA sweeps."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from z3 import Ints, Or, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
BENCH = ROOT / 'benchmarks/mldsa44_transaction_prepared_keys.json'
BENCH_SHA = '9b7e27b07fb99a14cb7f20757aedb1c3c898068850c24f07c3d13ae4a3f7ac88'
SLOT_BYTES = 20548  # Turn 2153 native prepared-slot storage, one distinct key
HEADING = '== ML-DSA prepared-key storage during a sweep'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def prove_bounds(pivot):
    # Split the input order at a cut (pivot=0) or at the current input (pivot=1).
    # For a current input, exclude its identity from all three identity classes.
    # Each shared identity contributes one mandatory occurrence on each side.
    # Surplus occurrences include any other occurrences of the current key.
    left, right, shared, extra_left, extra_right = Ints('left right shared extra_left extra_right')
    solver = Solver()
    solver.add(*(v >= 0 for v in (left, right, shared, extra_left, extra_right)))
    keys = left + right + shared + pivot
    inputs = left + right + 2 * shared + extra_left + extra_right + pivot
    records = shared + pivot
    solver.add(keys >= 1)
    solver.push()
    solver.add(Or(records > keys, records > inputs - keys + pivot,
                  2 * records > inputs + pivot))
    check(solver.check() == unsat, 'general lifetime bound failed')
    solver.pop()
    solver.add(inputs == 32, records > 15)
    check(solver.check() == sat, '15-record negative control failed')


def trace(order):
    # Keys denote exact, resolved public-key identities. Only preparation is shared.
    last = {key: i for i, key in enumerate(order)}
    retained = set()
    preparations = 0
    peak_during = peak_between = 0
    for i, key in enumerate(order):
        if key not in retained:
            preparations += 1
            retained.add(key)
        peak_during = max(peak_during, len(retained))
        if last[key] == i:
            retained.remove(key)
        # Independent definition of the identities needed across this boundary.
        spanning = set(order[:i + 1]).intersection(order[i + 1:])
        check(retained == spanning, 'retained identities disagree with input order')
        peak_between = max(peak_between, len(retained))
    check(preparations == len(last) and not retained, 'preparation or retirement mismatch')
    return peak_between, peak_during


def bounds(n, k):
    return min(k, n - k), min(k, n - k + 1, (n + 1) // 2)


def key_orders(n, prefix=(0,)):
    # Enumerate equality patterns once, independently of the public-key labels.
    if len(prefix) == n:
        yield prefix
        return
    for key in range(max(prefix) + 2):
        yield from key_orders(n, prefix + (key,))


def exhaustive_check():
    tested = 0
    for n in range(1, 9):
        maxima = {}
        for order in key_orders(n):
            k = len(set(order))
            actual = trace(order)
            old = maxima.get(k, (0, 0))
            maxima[k] = tuple(max(a, b) for a, b in zip(old, actual))
            tested += 1
        check(all(maxima[k] == bounds(n, k) for k in range(1, n + 1)),
              f'exhaustive maxima disagree at length {n}')
    return tested


def sharpness(n, k):
    between, during = bounds(n, k)
    # Open all distinct keys, then revisit as many as the remaining inputs allow.
    cut_order = list(range(k)) + list(range(between))
    cut_order.extend([0] * (n - len(cut_order)))
    # Other live keys straddle the current input. Give every other identity one use.
    crossing = during - 1
    at_order = list(range(crossing)) + [crossing] + list(range(crossing))
    at_order.extend(range(crossing + 1, k))
    at_order.extend([crossing] * (n - len(at_order)))
    for order in (cut_order, at_order):
        check(len(order) == n and len(set(order)) == k, 'bad witness shape')
    check(trace(cut_order)[0] == between, 'cut witness missed the bound')
    check(trace(at_order)[1] == during, 'current-input witness missed the bound')
    return during


def archive_section(peak):
    return '\n'.join((HEADING, '',
        'Turn 2153 verified 32 ML-DSA-44 signatures per panel. With one, four and 32 distinct keys, the native benchmark allocated 20,548, 82,192 and 657,536 bytes of prepared-key records. The median ratios of prepared verification CPU time to per-input preparation were 0.498702, 0.547163 and 1.008127, respectively. Cache construction was inside each timed pass.', '',
        'A verifier that knows each resolved public key’s final input position can prepare that key on first use and release its record immediately after its final check. Every input still requires its own signature verification. Between inputs, a retained key must occur on both sides of the boundary. During a check, each other live key must occur both before and after the current input.', '',
        f'For 32 inputs, Z3 bounds simultaneous prepared records at {peak}, including the current record. Using the native record size, this gives {peak * SLOT_BYTES:,} bytes of live record payload. Sixteen keys used once each and then used again in the same order attain the bound. With 32 distinct keys, one current record suffices and none survives an input boundary.', '',
        'This bound assumes validated transaction-scoped key references, exact public-key identity, and storage reuse after retirement. It covers prepared records. The last-use index, allocator overhead and verifier scratch space require separate accounting. Turn 2153 timed its original allocation strategy. Native timing and peak process memory for early retirement remain unmeasured. The adopted ML-DSA-44 charge remains 3,907 WU.', ''))


def update_archive(section):
    original = ARCHIVE.read_bytes()
    current = original.decode('utf-8')
    if HEADING in current:
        check(current.count(HEADING) == 1 and section.strip() in current,
              'existing archive section differs; review before replacing')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=ARCHIVE.parent) as folder:
        preview = Path(folder) / 'preview.pdf'
        # Keep the candidate beside the archive so relative Typst imports still resolve.
        with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
        try:
            candidate.write_bytes(original + b'\n\n' + section.encode('utf-8'))
            shutil.copymode(ARCHIVE, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)],
                           check=True, cwd=ROOT)
            check(preview.stat().st_size > 0, 'empty Typst preview')
            check(ARCHIVE.read_bytes() == original, 'archive changed during preview')
            os.replace(candidate, ARCHIVE)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    check(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v1.1 digest mismatch')
    for pivot in (0, 1):
        prove_bounds(pivot)
    tested = exhaustive_check()
    rows = {k: sharpness(32, k) for k in range(1, 33)}
    peak = max(rows.values())
    check((peak, rows[1], rows[4], rows[32]) == (16, 1, 4, 1), 'panel bound mismatch')
    check([k * SLOT_BYTES for k in (1, 4, 32)] == [20548, 82192, 657536], 'receipt arithmetic mismatch')
    bench_state = 'Turn 2153 receipt supplied; raw dataset absent'
    if BENCH.is_file():
        digest = hashlib.sha256(BENCH.read_bytes()).hexdigest()
        bench_state = ('Turn 2153 raw dataset SHA-256 matched' if digest == BENCH_SHA
                       else f'local dataset differs from Turn 2153; local SHA-256 {digest}')
    section = archive_section(peak)
    archive = update_archive(section) if args.update_archive else 'check only'
    print(json.dumps({'status': 'PASS', 'archive': archive, 'public_v1_1_sha256': PUBLIC_SHA,
                      'benchmark_provenance': bench_state, 'new_native_timing': False,
                      'general_bounds': 'unsat', '15_record_controls_at_32_inputs': 'sat',
                      'exhaustive_small_key_orders': tested, 'distinct_counts_with_witnesses': len(rows),
                      'peak_live_records_at_32_inputs': peak, 'peak_record_payload_B': peak * SLOT_BYTES,
                      'all_distinct_current_record_B': rows[32] * SLOT_BYTES}, sort_keys=True))


if __name__ == '__main__':
    main()
