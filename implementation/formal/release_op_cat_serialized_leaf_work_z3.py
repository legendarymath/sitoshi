"""Replay the payment leaves, audit their bytecode, and check a named checksum model."""
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
from collections import Counter

import z3

ROOT = Path(__file__).resolve().parents[2]
PAYMENTS = ROOT / 'implementation/crypto/op_cat_winternitz_payment_radices.py'
FREEZE = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f_v12_charge_freeze.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
PRICES = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
RADICES = (4, 16, 256)
MARKER = '// release-op-cat-serialized-leaf-work-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def public_check():
    require(sha(PUBLIC) == PUBLIC_SHA, 'Public v1.1 PDF digest differs')
    manifest = (PUBLIC.parent / 'SHA256SUMS.txt').read_text().splitlines()
    require(any(PUBLIC_SHA in line.split() and PUBLIC.name in line for line in manifest), 'Missing v1.1 manifest entry')


def replay_freeze():
    run = subprocess.run([sys.executable, str(FREEZE)], cwd=ROOT, text=True, capture_output=True, timeout=90)
    require(run.returncode == 0, 'Freeze replay failed\n' + (run.stdout + run.stderr)[-2500:])
    prefix = 'PASS: R6.5.F | R65F_FROZEN_V12_FA1471_FE1641_ML3907_SLH28105 | '
    lines = [line for line in run.stdout.splitlines() if line.startswith(prefix)]
    require(len(lines) == 1, 'Expected one R6.5.F PASS receipt')
    payload = lines[0][len(prefix):]
    receipt, end = json.JSONDecoder().raw_decode(payload)
    require(receipt['frozen_v12'] == PRICES and payload[end:].strip() == '| failed []', 'Freeze receipt differs')
    return receipt


def json_records(output):
    decoder = json.JSONDecoder()
    pos = 0
    while (start := output.find('{', pos)) >= 0:
        try:
            record, pos = decoder.raw_decode(output, start)
        except ValueError:
            pos = start + 1
            continue
        yield record


def nested_dicts(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from nested_dicts(child)
    elif isinstance(value, list):
        for child in value:
            yield from nested_dicts(child)


def replay_payments():
    # Observe serialized script bytes from the unmodified fixture. Its stdout only
    # reports lengths. The observer supplies no inputs and collects no timings.
    candidates = set()
    filename = str(PAYMENTS)

    def collect(value):
        if isinstance(value, (bytes, bytearray)) and len(value) >= 256 and value.count(b'\xa8') >= 32:
            candidates.add(bytes(value))

    def observe(frame, event, result):
        if event != 'return' or frame.f_code.co_filename != filename:
            return
        collect(result)
        if isinstance(result, (list, tuple)) and len(result) <= 16:
            for item in result:
                collect(item)
        for name, value in frame.f_locals.items():
            if 'script' in name.lower() or 'leaf' in name.lower():
                collect(value)
                if isinstance(value, (tuple, list)):
                    for item in value:
                        collect(item)

    output = io.StringIO()
    prior_profile, prior_path, prior_argv = sys.getprofile(), sys.path[:], sys.argv
    try:
        sys.path.insert(0, str(PAYMENTS.parent))
        sys.argv = [filename]
        with contextlib.redirect_stdout(output):
            sys.setprofile(observe)
            try:
                runpy.run_path(filename, run_name='__main__')
            except SystemExit as stop:
                if stop.code not in (None, 0):
                    raise
    finally:
        sys.setprofile(prior_profile)
        sys.path[:] = prior_path
        sys.argv = prior_argv
    records = [r for r in json_records(output.getvalue()) if r.get('status') == 'PASS']
    require(len(records) == 1, 'Expected one passing payment receipt')
    rows = [r for r in nested_dicts(records[0]) if 'script_SHA256_executed' in r and 'radix' in r]
    require(sorted(r['radix'] for r in rows) == list(RADICES), 'Missing or duplicate radix row')
    return {r['radix']: r for r in rows}, candidates


def script_budget(script):
    # Each frame tracks the enclosing prefix and the two branch totals. Multiple
    # ELSEs toggle the selected arm. Stack constraints can only narrow this bound.
    pos = literal = current = 0
    frames = []
    while pos < len(script):
        op = script[pos]
        pos += 1
        if 1 <= op <= 75:
            pos += op
        elif 76 <= op <= 78:
            width = 1 << (op - 76)
            require(pos + width <= len(script), 'Truncated PUSHDATA length')
            size = int.from_bytes(script[pos:pos + width], 'little')
            pos += width + size
        elif op in (0x63, 0x64):
            frames.append([current, 0, 0, 0])
            current = 0
        elif op == 0x67:
            require(frames, 'ELSE without IF')
            frame = frames[-1]
            frame[1 + frame[3]] += current
            frame[3] ^= 1
            current = 0
        elif op == 0x68:
            require(frames, 'ENDIF without IF')
            frame = frames.pop()
            frame[1 + frame[3]] += current
            current = frame[0] + max(frame[1], frame[2])
        elif op == 0xa8:
            literal += 1
            current += 1
        require(pos <= len(script), 'Truncated script push')
    require(not frames, 'Unclosed conditional')
    return literal, current


def checksum_model(radix):
    # Sign after d hashes and verify with radix-1-d. Append the ordinary
    # fixed-width base-radix representation of the sum of message complements.
    n = 256 // (radix.bit_length() - 1)
    limit = n * (radix - 1)
    m = 1
    while radix ** m <= limit:
        m += 1
    weights = [1]
    for _ in range(n):
        extended = []
        window = 0
        for i in range(len(weights) + radix - 1):
            if i < len(weights):
                window += weights[i]
            if i >= radix:
                window -= weights[i - radix]
            extended.append(window)
        weights = extended
    require(len(weights) == limit + 1 and sum(weights) == 1 << 256, 'Digest count differs')
    histogram = Counter()
    for checksum, multiplicity in enumerate(weights):
        value = checksum
        digit_sum = 0
        for _ in range(m):
            value, digit = divmod(value, radix)
            digit_sum += digit
        require(value == 0, 'Checksum truncated')
        histogram[checksum + m * (radix - 1) - digit_sum] += multiplicity
    low, high = min(histogram), max(histogram)
    # Independent integer encoding. Every checksum in this interval is a sum
    # of n message complements. Its exact multiplicity is counted above.
    digits = [z3.Int(f'checksum_{radix}_{i}') for i in range(m)]
    c = sum(radix ** i * d for i, d in enumerate(digits))
    calls = c + sum(radix - 1 - d for d in digits)
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(c >= 0, c <= limit, *[z3.And(d >= 0, d < radix) for d in digits])
    for test, expected in [(z3.Or(calls < low, calls > high), z3.unsat), (calls == low, z3.sat), (calls == high, z3.sat)]:
        solver.push()
        solver.add(test)
        verdict = solver.check()
        solver.pop()
        require(verdict == expected, f'Radix {radix} endpoint check returned {verdict}')
    return {'openings': n + m, 'full_chain_budget': (n + m) * (radix - 1), 'min': low, 'max': high, 'digest_count_by_calls': dict(sorted(histogram.items()))}


def check_row(radix, row, candidates):
    scripts = [s for s in candidates if len(s) == row['script_B']]
    require(len(scripts) == 1, f'Radix {radix}: expected one distinct matching serialized leaf, found {len(scripts)}')
    literal, branch_cap = script_budget(scripts[0])
    executed = row['script_SHA256_executed']
    require(0 <= executed <= branch_cap <= literal, f'Radix {radix}: replay exceeds parsed branch budget')
    base = row['stripped_tx_B']
    require(row['full_tx_B'] == base + 2 + row['serialized_witness_B'], 'Full size differs')
    require(3 * base + row['full_tx_B'] == row['weight_WU'], 'BIP141 weight differs')
    if radix == 256:
        observed = [row[k] for k in ('openings', 'script_B', 'serialized_witness_B', 'weight_WU', 'script_SHA256_executed', 'script_SHA256_static_upper_bound')]
        require(observed == [34, 14460, 15688, 16018, 3825, 8670], f'Turn 2124 radix-256 replay differs: {observed}')
    model = checksum_model(radix)
    return {'script_sha256': hashlib.sha256(scripts[0]).hexdigest(), 'script_B': len(scripts[0]), 'witness_B': row['serialized_witness_B'], 'weight_WU': row['weight_WU'], 'fixture_openings': row['openings'], 'fixture_executed': executed, 'fixture_reported_static': row['script_SHA256_static_upper_bound'], 'parsed_literal_ops': literal, 'parsed_branch_upper': branch_cap, 'model_opening_count_matches': model['openings'] == row['openings'], 'model_full_chain_budget_matches_reported': model['full_chain_budget'] == row['script_SHA256_static_upper_bound'], 'fixture_cost_occurs_in_model': executed in model['digest_count_by_calls'], 'fixed_width_checksum_model': model}


def archive(rows):
    lines = [MARKER, '== OP_CAT Winternitz payment verification work', 'The payment replay counts explicit SHA-256 opcodes in three serialized leaves under the proposed OP_CAT semantics. The branch bound takes the more expensive arm of each conditional and permits independent branch choices. Stack and checksum constraints can lower the reachable maximum.', '']
    for radix, row in rows.items():
        model = row['fixed_width_checksum_model']
        lines.append(f"Radix {radix} executes {row['fixture_executed']} SHA-256 calls in the payment fixture. The leaf contains {row['parsed_literal_ops']} SHA-256 opcodes and its branch bound is {row['parsed_branch_upper']}. The fixture reports {row['fixture_openings']} openings and a static budget of {row['fixture_reported_static']}. A separate fixed-width checksum model uses {model['openings']} openings and gives {model['min']} through {model['max']} calls at its endpoints.")
        lines.append('')
    lines.extend(['The checksum model signs at the message digit and verifies the remaining chain links. It appends the base-radix digits of the sum of message complements. Applying its endpoints to a payment leaf requires a proof that the leaf enforces this encoding for every accepted input.', '', 'The R6.5.F replay retained Falcon at 1,471 WU, FE-1 at 1,641 WU, ML-DSA-44 at 3,907 WU and SLH-DSA-128s at 28,105 WU. Turn 2129 reported 24 core-median block-cap exceedances using 2,306 no-helper Falcon checks as the denominator. The measured peak was 1.90903175. The release review of that timing evidence remains open.'])
    section = ('\n\n' + '\n'.join(lines) + '\n').encode()
    before = DRAFT.read_bytes()
    if MARKER.encode() in before:
        require(section in before, 'Existing archive section differs')
        return 'already recorded'
    with tempfile.TemporaryDirectory() as temp, tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release_leaf_', suffix='.typ', delete=False) as staged:
        source = Path(staged.name)
        try:
            staged.write(before + section)
            staged.close()
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(temp) / 'private.pdf')], cwd=ROOT, check=True, timeout=90)
            public_check()
            require(DRAFT.read_bytes() == before, 'Archive changed during private compile')
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return 'appended after private compile'


def main():
    os.chdir(ROOT)
    # Branch arms contain one and two hashes. Pushed 0xa8 bytes contribute zero.
    require(script_budget(bytes.fromhex('01a863a867a8a868')) == (3, 2), 'Script parser self-check failed')
    public_check()
    freeze = replay_freeze()
    fixtures, candidates = replay_payments()
    rows = {r: check_row(r, fixtures[r], candidates) for r in RADICES}
    require(min(rows, key=lambda r: rows[r]['witness_B']) == 16, 'Smallest measured witness changed')
    disposition = archive(rows)
    print(json.dumps({'status': 'PASS', 'payment_source_sha256': sha(PAYMENTS), 'freeze_source_sha256': sha(FREEZE), 'public_v1_1_sha256': PUBLIC_SHA, 'frozen_wu': freeze['frozen_v12'], 'archive': disposition, 'rows': rows, 'scope': 'Actual fixture counts and branch upper bounds. Exact digest multiplicities and reachable endpoints apply to the named checksum model. Script equivalence and the absolute CPU cap remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
