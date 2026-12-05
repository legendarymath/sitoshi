"""Exact challenge and wire budgets for the SR-1 recovery experiment."""
import argparse
import base64
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
PROOF_SHA = 'a033bca4ea57e1c3937c6c0bdabb1b2fdd73bb0eceb563a1de1cca3a7e00d77b'
PROOF_BYTES = 3272776
ROUNDS = 219
MAX_BYTES = 29999
RECEIPT = 'bip86_spend_bound_seed_proof.json'
BASELINES = {
    'release_pq_frame_overhead_z3.py': '659a3d8f684d486920280bc16adb2e7f510f1d032ba6af140955db4fbd1e9609',
    'release_ots_key_reference_scope_z3.py': '4a9ba71a4a8146e6f44bab18ebb4574f56d7a5ecc647607b735f1072164bb247',
}
MARKER = '// release-0501-challenge-budget-v1'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay_formal_sources():
    results = {}
    for name, expected in BASELINES.items():
        source = Path(__file__).with_name(name)
        require(digest(source.read_bytes()) == expected, f'Baseline source changed: {name}')
        subprocess.run([sys.executable, str(source)], cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL, timeout=45)
        results[name] = expected
    return results


def strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for child in value.values():
            yield from strings(child)
    elif isinstance(value, list):
        for child in value:
            yield from strings(child)


def proof_receipts():
    pod = Path('/workspace/sitoshi')
    roots = [pod] if ROOT.is_relative_to(pod) else [ROOT, pod]
    for root in roots:
        if not root.is_dir():
            continue
        for directory, dirs, files in os.walk(root):
            dirs[:] = [d for d in dirs if d not in {'.git', 'target', 'venv', '.venv', 'node_modules', '__pycache__'}]
            if RECEIPT in files:
                yield Path(directory) / RECEIPT


def check_file(path):
    return path.is_file() and path.stat().st_size == PROOF_BYTES and digest(path.read_bytes()) == PROOF_SHA


def replay_proof():
    for receipt in proof_receipts():
        data = json.loads(receipt.read_bytes())
        for value in strings(data):
            if len(value) == 2 * PROOF_BYTES:
                try:
                    raw = bytes.fromhex(value)
                except ValueError:
                    continue
            elif len(value) == 4 * ((PROOF_BYTES + 2) // 3):
                try:
                    raw = base64.b64decode(value, validate=True)
                except ValueError:
                    continue
            else:
                continue
            if len(raw) == PROOF_BYTES and digest(raw) == PROOF_SHA:
                return {'receipt': receipt.name, 'storage': 'embedded', 'sha256': PROOF_SHA, 'bytes': len(raw)}
        candidates = list(receipt.parent.iterdir())
        for value in strings(data):
            if 0 < len(value) < 240 and '\x00' not in value and ('/' in value or value.endswith('.bin')):
                candidates.extend((receipt.parent / value, ROOT / value))
        for path in candidates:
            if check_file(path):
                return {'receipt': receipt.name, 'storage': path.name, 'sha256': PROOF_SHA, 'bytes': PROOF_BYTES}
    raise ValueError('Could not reproduce the Turn 1074 proof length and SHA-256 from its RunPod receipt')


def exact_bad_mass(weights):
    # A false commitment may admit any subset of at most two challenges.
    bad = [z3.Bool(f'bad_{i}') for i in range(3)]
    count = z3.Sum([z3.If(bit, 1, 0) for bit in bad])
    mass = z3.Sum([z3.If(bit, w, 0) for bit, w in zip(bad, weights)])
    largest = sum(sorted(weights)[-2:])
    solver = z3.Solver()
    solver.add(count <= 2)
    require(solver.check(mass > largest) == z3.unsat, 'One-round upper bound failed')
    require(solver.check(mass == largest) == z3.sat, 'One-round bound lacks a witness')
    require(solver.check(mass == sum(weights)) == z3.unsat, 'Full acceptance escaped the premise')
    unrestricted = z3.Solver()
    require(unrestricted.check(mass == sum(weights)) == z3.sat, 'Three-answer positive control failed')
    return largest, sum(weights)


def min_rounds(numerator, denominator, bits):
    # With the conditional one-round cap after every history, repeated
    # conditioning bounds a full accepting transcript by (n/d)^r.
    def passes(r):
        return (1 << bits) * numerator ** r <= denominator ** r
    low, high = 0, 1
    while not passes(high):
        high *= 2
    while high - low > 1:
        middle = (low + high) // 2
        if passes(middle):
            high = middle
        else:
            low = middle
    require(passes(high) and not passes(high - 1), 'Round boundary is not minimal')
    return high


def wire_cap(rounds):
    # A common fixed record width. Nonnegative common framing may use the rest.
    width, overhead = z3.Ints('record_bytes common_bytes')
    solver = z3.Solver()
    solver.add(width >= 0, overhead >= 0, rounds * width + overhead <= MAX_BYTES)
    cap = MAX_BYTES // rounds
    require(solver.check(width > cap) == z3.unsat, 'Wire cap failed')
    require(solver.check(width == cap) == z3.sat, 'Wire boundary lacks a witness')
    return cap


def analyze(weights):
    n, d = exact_bad_mass(weights)
    # Greatest integer b for which (n/d)^219 <= 2^-b.
    top, bottom = d ** ROUNDS, n ** ROUNDS
    bits = (top // bottom).bit_length() - 1
    require((bottom << bits) <= top < (bottom << (bits + 1)), 'Bit boundary failed')
    budgets = {}
    for target in (128, 224):
        r = min_rounds(n, d, target)
        budgets[str(target)] = {'minimum_rounds_for_product_bound': r, 'common_record_max_bytes': wire_cap(r)}
    return {'accepted_mass': n, 'total_mass': d, 'whole_bits_at_219': bits, 'budgets': budgets}


def archive_text(rows):
    uniform = rows['uniform_trit']
    modulo = rows['uniform_byte_modulo_three']
    u128, u224 = (uniform['budgets'][k] for k in ('128', '224'))
    b128, b224 = (modulo['budgets'][k] for k in ('128', '224'))
    return '\n'.join([
        MARKER,
        '== Challenge budget for the BIP-86 recovery proof',
        '',
        f'Turn 1074 serialized {PROOF_BYTES:,} bytes in its {ROUNDS}-round spend-bound proof. The editor replayed the proof bytes against the published SHA-256 digest. The historical median verification time was 68.414322 ms over five fresh processes.',
        '',
        f'Suppose a false statement can answer at most two of three challenges after a commitment, and the same conditional bound applies after every earlier round. With fresh uniform trits, the one-attempt acceptance bound is $(2/3)^r$. It gives {uniform["whole_bits_at_219"]} whole bits at 219 rounds. Bounds of $2^(-128)$ and $2^(-224)$ first follow from this calculation at {u128["minimum_rounds_for_product_bound"]} and {u224["minimum_rounds_for_product_bound"]} rounds. Under a strict 30,000-byte limit, equal-width records at the latter round count can occupy at most {u224["common_record_max_bytes"]} bytes each before common framing.',
        '',
        f'Reducing one fresh uniform byte modulo three gives challenge weights 86, 85 and 85. Two answers can then cover 171 of the 256 byte values. The corresponding round counts are {b128["minimum_rounds_for_product_bound"]} and {b224["minimum_rounds_for_product_bound"]}. At 219 rounds the product bound gives {modulo["whole_bits_at_219"]} whole bits.',
        '',
        'The 224-bit density target is a sensitivity calculation. Assigning a security level to SR-1 requires a proof for its spending relation, its actual challenge expansion and its Fiat–Shamir transform in the intended oracle model. The nine mutation checks from Turn 1074 exercise individual verifier conditions.',
        '// end release-0501-challenge-budget-v1',
    ])


def check_archive(section, install):
    original = DRAFT.read_bytes()
    old = original.decode('utf-8')
    if MARKER in old:
        require(old.count(MARKER) == 1 and section in old, 'Existing archival section differs')
        candidate = original
    else:
        candidate = original + ('\n\n' + section + '\n').encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        source = Path(out.name)
        out.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True, timeout=60)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Private draft compile produced no PDF')
        require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'Public v0.7 digest mismatch')
        require(DRAFT.read_bytes() == original, 'Draft changed during compilation')
        if install and candidate != original:
            os.chmod(source, DRAFT.stat().st_mode & 0o777)
            os.replace(source, DRAFT)
        return digest(candidate)
    finally:
        source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    proof = replay_proof()
    baselines = replay_formal_sources()
    counts = Counter(i % 3 for i in range(256))
    weights = tuple(counts[i] for i in range(3))
    require(weights == (86, 85, 85), 'Byte sampler enumeration changed')
    rows = {'uniform_trit': analyze((1, 1, 1)), 'uniform_byte_modulo_three': analyze(weights)}
    archive_sha = check_archive(archive_text(rows), args.update_draft)
    print(json.dumps({'status': 'PASS', 'proof': proof, 'formal_replays': baselines,
                      'models': rows, 'compile_checked_draft_sha256': archive_sha,
                      'public_v07_sha256': PUBLIC_SHA, 'z3_version': z3.get_version_string(),
                      'scope': 'Exact conditional product and fixed-record wire bounds. Native challenge mapping, Fiat-Shamir security and quantum soundness remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
