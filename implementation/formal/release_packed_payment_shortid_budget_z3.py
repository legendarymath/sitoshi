"""Check a packed identifier field against the three published Turn 2320 wire totals."""
import hashlib
import json
import os
import stat
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
COUNT = 256
LIMIT = 50_000
SOURCE_TOTALS = {4: 49_865, 5: 50_121, 6: 50_377}
SOURCE_REQUEST = 57
SOURCE_REPAIR = 48_519
SOURCE_COMPACT = {4: 1_289, 5: 1_545, 6: 1_801}
# Private fixture selector inside the proposed ID field. No P2P code point assigned.
SELECTOR = b'\x01'
V13_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
BEGIN = '// BEGIN release_packed_payment_shortid_budget_z3'
END = '// END release_packed_payment_shortid_budget_z3'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def archived_envelope():
    bases = set()
    for width, total in SOURCE_TOTALS.items():
        require(SOURCE_REQUEST + SOURCE_COMPACT[width] + SOURCE_REPAIR == total,
                f'Published frame lengths disagree for width {width}')
        bases.add(total - COUNT * width)
    require(len(bases) == 1, 'Published panels have different non-ID costs')
    source = 'Turn 2320 published RunPod receipt'
    path = ROOT / 'benchmarks/pq_full_transaction_erasure_shortids.json'
    if path.is_file():
        seen = {}
        def visit(node):
            if isinstance(node, dict):
                if 'short_id_B' in node and 'total_B' in node:
                    width = int(node['short_id_B'])
                    if width in SOURCE_TOTALS:
                        require(int(node['total_B']) == SOURCE_TOTALS[width],
                                f'Saved benchmark disagrees at width {width}')
                        seen[width] = int(node['total_B'])
                for child in node.values():
                    visit(child)
            elif isinstance(node, list):
                for child in node:
                    visit(child)
        visit(json.loads(path.read_text(encoding='utf-8')))
        require(seen == SOURCE_TOTALS, 'Saved benchmark lacks the three wire totals')
        source += ' and saved benchmark JSON'
    return bases.pop(), source


def allocation(base):
    available = (LIMIT - base - len(SELECTOR)) * 8
    width, extra = divmod(available, COUNT)
    require((width, extra) == (36, 48), 'Unexpected allocation from archived envelope')
    return (width + 1,) * extra + (width,) * (COUNT - extra)


def encode(ids, widths):
    if len(ids) != len(widths):
        raise ValueError('Incorrect identifier count')
    packed = 0
    offset = 0
    for value, width in zip(ids, widths):
        if not 0 <= value < 1 << 48:
            raise ValueError('Expected a 48-bit source identifier')
        packed |= (value & ((1 << width) - 1)) << offset
        offset += width
    return SELECTOR + packed.to_bytes((offset + 7) // 8, 'little')


def decode(field, widths):
    bits = sum(widths)
    if field[:1] != SELECTOR or len(field) != len(SELECTOR) + (bits + 7) // 8:
        raise ValueError('Incorrect selector or field length')
    # Deliberately use byte and bit indexing independently of the encoder.
    body = memoryview(field)[len(SELECTOR):]
    if bits % 8 and body[-1] >> (bits % 8):
        raise ValueError('Nonzero unused bits')
    offset = 0
    result = []
    for width in widths:
        value = 0
        for bit in range(width):
            index = offset + bit
            value |= ((body[index // 8] >> (index % 8)) & 1) << bit
        result.append(value)
        offset += width
    return result


def codec_checks(widths):
    # These are fixtures for the identifier field, independent of Bitcoin Core.
    cases = [[0] * COUNT, [(1 << 48) - 1] * COUNT]
    for panel in range(8):
        cases.append([int.from_bytes(hashlib.sha256(f'{panel}/{i}'.encode()).digest()[:6], 'little')
                      for i in range(COUNT)])
    for ids in cases:
        field = encode(ids, widths)
        require(decode(field, widths) == [x % (1 << w) for x, w in zip(ids, widths)],
                'Ordered identifier field failed to round-trip')
    # A hand-derived vector checks bit direction and a field boundary.
    require(encode([5, 3], (3, 3)) == SELECTOR + b'\x1d', 'Bit order changed')
    require(decode(SELECTOR + b'\x1d', (3, 3)) == [5, 3], 'Golden decode failed')
    bad = [(field[:-1], widths), (field + b'\x00', widths),
           (b'\x00' + field[1:], widths), (SELECTOR + b'\x9d', (3, 3))]
    for data, layout in bad:
        try:
            decode(data, layout)
        except ValueError:
            continue
        raise ValueError('Decoder accepted an invalid field')
    return len(field), len(cases)


def prove(base, widths):
    # Every slot receives a predetermined number of low bits from 0 through 48.
    # Counts cover all such assignments since the costs are invariant under permutation.
    counts = [z3.Int(f'count_{w}') for w in range(49)]
    bits = z3.Sum([w * n for w, n in enumerate(counts)])
    score = z3.Sum([(1 << (48 - w)) * n for w, n in enumerate(counts)])
    want_score = sum(1 << (48 - w) for w in widths)
    solver = z3.SolverFor('QF_LIA')
    solver.set(timeout=30_000)
    solver.add(*[n >= 0 for n in counts], z3.Sum(counts) == COUNT,
               bits <= 8 * (LIMIT - base - len(SELECTOR)))
    results = {}
    def check(name, condition, expected):
        solver.push()
        solver.add(condition)
        actual = solver.check()
        require(actual == expected, f'{name} returned {actual}, expected {expected}')
        results[name] = str(actual)
        solver.pop()
    check('encoded_allocation', z3.And(*[n == widths.count(w) for w, n in enumerate(counts)]), z3.sat)
    check('all_37_bits', z3.Sum(counts[:37]) == 0, z3.unsat)
    check('49_extra_slots_with_36_bit_minimum',
          z3.And(z3.Sum(counts[:36]) == 0, z3.Sum(counts[37:]) >= 49), z3.unsat)
    # Certify the supporting line through the 36- and 37-bit costs. Giving
    # its exact nonnegative slack to the solver also keeps the proof small.
    slope = 1 << 11
    intercept = (1 << 12) + slope * 36
    slack = [(1 << (48 - w)) + slope * w - intercept for w in range(49)]
    require(min(slack) == 0 and slack[36:38] == [0, 0], 'Invalid cost certificate')
    solver.add(score + slope * bits - intercept * COUNT == z3.Sum([a*n for a, n in zip(slack, counts)]))
    check('smaller_expected_false_match_count', score < want_score, z3.unsat)
    relative = Fraction(want_score, COUNT * (1 << (48 - 32)))
    return results, relative


def replay_f3():
    script = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f3_literal_charge_table.py'
    result = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True,
                            text=True, timeout=180)
    token = 'F3_LITERAL_TABLE_CONSENSUS_READY'
    lines = [line for line in result.stdout.splitlines() if line.startswith('PASS:')]
    if result.returncode or not any(token in line and '26/26' in line for line in lines):
        raise RuntimeError('F3 replay failed\n' + (result.stdout + result.stderr)[-2000:])
    return lines[-1]


def update_draft(section):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    source = original.decode('utf-8')
    if '\r\n' in source:
        section = section.replace('\n', '\r\n')
    if BEGIN in source or END in source:
        require(source.count(BEGIN) == source.count(END) == 1, 'Ambiguous draft markers')
        start = source.index(BEGIN)
        stop = source.index(END, start) + len(END)
        candidate = source[:start] + section + source[stop:]
    else:
        newline = '\r\n' if '\r\n' in source else '\n'
        candidate = source + newline * 2 + section + newline
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as temp:
            staged = Path(temp.name)
        try:
            staged.write_bytes(candidate.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged),
                            str(Path(out) / 'draft-check.pdf')], cwd=ROOT, check=True)
            require(draft.read_bytes() == original, 'Draft changed during compilation')
            if candidate == source:
                return 'already current'
            os.chmod(staged, stat.S_IMODE(draft.stat().st_mode))
            os.replace(staged, draft)
            return 'updated'
        finally:
            staged.unlink(missing_ok=True)


def main():
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
    digest = hashlib.sha256(public.read_bytes()).hexdigest()
    require(digest == V13_SHA, 'Public v1.3 digest mismatch')
    manifest = (public.parent / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    require(any(digest in line and public.name in line for line in manifest.splitlines()),
            'Manifest does not bind the v1.3 digest to its filename')
    base, provenance = archived_envelope()
    widths = allocation(base)
    field_bytes, panels = codec_checks(widths)
    proofs, relative = prove(base, widths)
    total = base + field_bytes
    require(total == LIMIT and relative == Fraction(29, 512), 'Frontier check failed')
    f3 = replay_f3()
    section = '\n'.join([BEGIN, '== Packing the payment identifiers in the Turn 2320 relay fixture', '',
        f'Turn 2320 measured 49,865, 50,121 and 50,377 bytes for four-, five- and six-byte identifiers across the same 256 payments. Subtracting each identifier field gives {base:,} bytes in every panel. This includes the request, the repair frame and the rest of the compact frame.', '',
        f'A separate codec test assigns 37 low bits to the first 48 positions and 36 to the remaining 208. Position determines width. The field takes {field_bytes:,} bytes including its one-byte experimental selector. Holding the measured remainder fixed gives {total:,} bytes. Z3 excludes assigning a 37th bit to a 49th position while retaining at least 36 bits everywhere.', '',
        f'For a uniformly random unrelated identifier, the expected number of matching positions is {relative.numerator}/{relative.denominator} of the four-byte layout. The proof minimizes that expectation over predetermined widths from zero to 48 bits at this byte budget. The codec round-tripped {panels} synthetic vectors. The expected match count is a model result. A live reconstruction with the packed field and an ambiguous-mempool fallback still needs a Bitcoin Core receipt.', '',
        'The original block fixture included QRUOV-q31-AES. The SIT-BIP-0002 F3 replay covered 26 deterministic price-table checks. Its QRUOV price applies to q127-AES. Turn 2327 kept the CPU-price veto open after both memory-pressure runs failed the previous table. Its proposed OV-Ip reference price was 1,123 WU, up from 782 WU. The packed relay field changes no consensus charge.', END])
    draft_result = update_draft(section)
    print(json.dumps({'status': 'PASS', 'archive_source': provenance, 'archive_totals_B': SOURCE_TOTALS,
                      'fixed_remainder_B': base, 'selector_included_field_B': field_bytes,
                      'combined_B': total, 'ordered_width_counts': [[37, 48], [36, 208]],
                      'expected_match_ratio_to_four_bytes': str(relative), 'field_roundtrips': panels,
                      'z3': z3.get_version_string(), 'proofs': proofs, 'f3_replay': f3,
                      'public_v13_sha256': digest, 'draft': draft_result,
                      'scope': 'New execution covers the field codec and allocation proofs. The full-block wire baseline comes from Turn 2320.'}, sort_keys=True))


if __name__ == '__main__':
    main()
