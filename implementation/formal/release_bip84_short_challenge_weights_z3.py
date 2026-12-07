"""Check shortened public weights for the private BIP84 scalar sum. Python 3 + Z3."""
import argparse
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
FIELD = (1 << 64) - (1 << 32) + 1
BASE = 1 << 16
PANELS = (1, 16, 64, 256)
WIDTHS = (224, 240)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def exclude(label, *conditions):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*conditions)
    result = solver.check()
    require(result == z3.unsat, f'{label}: {result}')
    return label


def limbs(value, count):
    require(0 <= value < BASE ** count, 'integer outside limb capacity')
    return [(value >> (16 * i)) & (BASE - 1) for i in range(count)]


def weight_digits(sample, bits):
    # The low PUBLIC coefficient may equal 65536. Never truncate it to uint16.
    digits = limbs(sample, bits // 16)
    digits[0] += 1
    return digits


def width_lemmas(bits):
    x, y, multiple = z3.Ints('x y multiple')
    low, high = z3.Ints('low high')
    stop = 1 << bits
    # For a fixed nonzero discrepancy in the prime-order scalar field,
    # multiplying by its inverse reduces two accepting weights to x == y mod n.
    return [
        exclude(f'{bits}: support has distinct nonzero scalar residues',
                x >= 1, x <= stop, y >= 1, y <= stop, x != y,
                x - y == multiple * ORDER),
        exclude(f'{bits}: shifted low digit represents sample plus one',
                low >= 0, low < BASE, high >= 0, high < stop // BASE,
                z3.Or(low + 1 > BASE, low + 1 + BASE * high != 1 + (low + BASE * high),
                      low + 1 + BASE * high > stop, low + 1 + BASE * high < 1))
    ]


def carry_lemmas(terms):
    # At most 16 scalar products per weight/scalar pair in one column.
    # The quotient occupies at most 17 limbs for every panel and both widths.
    # Subtract its product with the order and one 16-bit residue limb.
    raw_limit = (16 * terms + 18) * BASE ** 2
    carry_limit = (raw_limit + BASE - 2) // (BASE - 1)
    raw, before, after, multiple = z3.Ints('raw before after multiple')
    bounds = [raw >= -raw_limit, raw <= raw_limit,
              before >= -carry_limit, before <= carry_limit]
    checks = [exclude(f'{terms}: honest carry remains in range', *bounds,
                      raw + before == BASE * after,
                      z3.Or(after < -carry_limit, after > carry_limit)),
              exclude(f'{terms}: checked field column lifts to integers', *bounds,
                      after >= -carry_limit, after <= carry_limit, multiple != 0,
                      raw + before - BASE * after == FIELD * multiple)]
    return raw_limit, carry_limit, checks


def accumulate(columns, a, b, sign):
    for i, left in enumerate(a):
        for j, right in enumerate(b):
            columns[i + j] += sign * left * right


def check_columns(samples, scalars, bits, raw_limit, carry_limit):
    exact = sum((u + 1) * s for u, s in zip(samples, scalars))
    quotient, residue = divmod(exact, ORDER)
    quotient_max = len(scalars) * (1 << bits) - 1
    count = (quotient_max.bit_length() + 15) // 16
    require(quotient <= quotient_max and count <= 17, 'quotient range')
    columns = [0] * (16 + max(count, bits // 16))
    for u, s in zip(samples, scalars):
        digits = weight_digits(u, bits)
        require(sum(v * BASE ** i for i, v in enumerate(digits)) == u + 1, 'weight encoding')
        accumulate(columns, digits, limbs(s, 16), 1)
    accumulate(columns, limbs(quotient, count), limbs(ORDER, 16), -1)
    for i, digit in enumerate(limbs(residue, 16)):
        columns[i] -= digit
    carry = 0
    for column in columns:
        require(abs(column) <= raw_limit, 'column bound')
        carry, remainder = divmod(column + carry, BASE)
        require(remainder == 0 and abs(carry) <= carry_limit, 'column equality')
    require(carry == 0, 'terminal carry')
    return residue


def samples_for(terms, bits):
    # Deterministic test transcript. Production needs a binding commitment to
    # the ordered discrepancies before sampling, including hidden witness data.
    tag = b'Sitoshi/BIP84/short-weight/fixture/v1\x00'
    prefix = tag + terms.to_bytes(4, 'big') + bits.to_bytes(2, 'big')
    size = bits // 8
    stream = hashlib.shake_256(prefix).digest(terms * size)
    return [int.from_bytes(stream[i:i + size], 'big') for i in range(0, len(stream), size)]


def panel(spending_keys, bits, raw_limit, carry_limit):
    terms = spending_keys + 2
    top = (1 << bits) - 1
    samples = samples_for(terms, bits)
    scalars = [1 + int.from_bytes(hashlib.sha512(b'private test scalar' + i.to_bytes(4, 'big')).digest(), 'big') % (ORDER - 1) for i in range(terms)]
    fixtures = [(samples, scalars), ([0] * terms, [1] * terms),
                ([top] * terms, [ORDER - 1] * terms),
                ([BASE - 1 if i % 2 else top - 1 for i in range(terms)], scalars)]
    for weights, secrets in fixtures:
        check_columns(weights, secrets, bits, raw_limit, carry_limit)
    # Perturb one derived scalar. Every supported weight is nonzero modulo n.
    before = check_columns(samples, scalars, bits, raw_limit, carry_limit)
    changed = list(scalars)
    changed[-1] = (changed[-1] + 1) % ORDER
    after = check_columns(samples, changed, bits, raw_limit, carry_limit)
    require((after - before) % ORDER == samples[-1] + 1, 'single discrepancy control')
    # Count only the dense weighted-scalar expansion. Each fixed coefficient
    # is public. This does not count rank-one multiplication gates or CPU time.
    full = terms * len(limbs(ORDER - 1, 16)) * 16
    short = terms * len(weight_digits(top, bits)) * 16
    return dict(spending_keys=spending_keys, terms=terms, challenge_bits=bits,
                full_width_term_slots=full, short_term_slots=short,
                saved_slots=full - short, fixtures=len(fixtures),
                fixed_vector_acceptance_upper_bound=f'1/{1 << bits}')


def replay(name):
    output = subprocess.check_output([sys.executable, str(FORMAL / name)], cwd=ROOT, text=True, timeout=240)
    decoder = json.JSONDecoder()
    for match in reversed(list(re.finditer(r'(?m)^\s*\{', output))):
        try:
            report, _ = decoder.raw_decode(output[match.start():].lstrip())
        except ValueError:
            continue
        if 'scope' in report:
            return report
    raise ValueError(f'no complete report from {name}')


def controls():
    paired = replay('redteam_bip84_paired_column_carries.py')['panels']
    records = [(p['spending_keys'], p['single_column_record_B'], p['paired_column_record_B']) for p in paired]
    require(sorted(records) == [(1, 157, 93), (16, 157, 93), (64, 157, 93), (256, 158, 94)], 'T2747 replay')
    report = replay('redteam_t017_proof_carriage_weight.py')
    groups = [v for v in report.values() if isinstance(v, list) and len(v) == 9 and all(isinstance(r, dict) and 'shard' in r for r in v)]
    require(len(groups) == 1, 'T2744 shard table')
    rows = {r['shard']: r for r in groups[0]}
    require(set(rows) == set(range(9)), 'T2744 coverage')
    require({i for i, r in rows.items() if r.get('result') == 'below_full_tx_floor'} == {1, 2, 6, 7, 8}, 'T2744 shortfalls')
    require({i for i, r in rows.items() if r.get('result') == 'passes_size_lower_bound_only'} == {0, 4, 5}, 'T2744 size-only passes')
    require(type(rows[3].get('reported_proof_bytes')) is not int, 'T2744 missing length')
    require(rows[8]['minimum_full_tx_wu'] == 3446 and rows[8]['shortfall_wu'] == 246, 'T2744 shard 8')
    return records


def check_public_hashes():
    folder = ROOT / 'specs/releases'
    verified = set()
    for line in (folder / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        name = re.search(r'Sitoshi-PQ-BTC-v\d+\.\d+\.pdf', line)
        digest = re.search(r'\b[0-9a-fA-F]{64}\b', line)
        require(name and digest, 'manifest syntax')
        filename = name.group()
        require(filename not in verified, 'duplicate PDF manifest entry')
        require(hashlib.sha256((folder / filename).read_bytes()).hexdigest() == digest.group().lower(), filename)
        verified.add(filename)
    require(verified == {p.name for p in folder.glob('Sitoshi-PQ-BTC-v*.pdf')} and 'Sitoshi-PQ-BTC-v1.3.pdf' in verified, 'public archive coverage')
    return len(verified)


def archive(panels):
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// release-bip84-short-challenge-weights-v1'
    largest = [r for r in panels if r['spending_keys'] == 256]
    section = '\n\n' + marker + '\n== Challenge width in the BIP84 recovery sum\n\n'
    section += 'For 256 spending keys and two parent keys, the dense 16-bit expansion of full-width public weights has ' + f"{largest[0]['full_width_term_slots']:,}" + ' coefficient-times-secret-limb positions. '
    for r in largest:
        section += f"The {r['challenge_bits']}-bit sampler uses {r['short_term_slots']:,} positions. "
    section += 'Each sampled integer becomes a positive weight by adding one to its low public limb. The maximum low coefficient is 65,536 and requires storage wider than 16 bits. The replay includes the all-maximum input.\n\n'
    section += 'For a fixed nonzero vector of discrepancies in the prime-order group, conditioning on all other independent weights leaves at most one accepting value at a nonzero position. A uniform sample of k bits therefore bounds acceptance by 2 to the power minus k. This argument assumes the discrepancies were bound before sampling. Adaptive quantum soundness, transcript binding, proof bytes and verifier time remain open. The measured positions count terms in public linear combinations.\n\n'
    section += 'Independent replays reproduced the 93, 93, 93 and 94 private record bytes from Turn 2747. Turn 2744 also reproduced five transaction weights below the explicit proof-carriage floor. Shard 8 requires at least 3,446 WU for its reported 3,200 proof bytes. Neither result clears the R6.5 veto.\n'
    original = target.read_bytes()
    if marker.encode() in original:
        require(section.encode() in original, 'archival entry differs from replay')
        return 'entry already present'
    candidate = original + section.encode()
    with tempfile.TemporaryDirectory(prefix='.short-weights-', dir=target.parent) as temp:
        # Compile beside the original so relative imports and images resolve identically.
        with tempfile.NamedTemporaryFile(dir=target.parent, prefix='.short-weights-', suffix='.typ', delete=False) as handle:
            source = Path(handle.name)
        try:
            source.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(temp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=300)
            require(target.read_bytes() == original, 'draft changed during compilation')
            os.chmod(source, stat.S_IMODE(target.stat().st_mode))
            os.replace(source, target)
        finally:
            if source.exists():
                source.unlink()
    return 'draft compiled and section archived'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    checks = [check for bits in WIDTHS for check in width_lemmas(bits)]
    panels = []
    for spending in PANELS:
        raw_limit, carry_limit, carry_checks = carry_lemmas(spending + 2)
        checks.extend(carry_checks)
        panels.extend(panel(spending, bits, raw_limit, carry_limit) for bits in WIDTHS)
    records = controls()
    hashes = check_public_hashes()
    draft = archive(panels) if args.archive else 'read-only replay'
    print(json.dumps(dict(status='verified', panels=panels, z3_unsat=checks, T2747_records=records, T2744_shards=9, public_pdf_hashes_checked=hashes, draft=draft, scope='Fixed discrepancies with independent uniform challenge chunks. Circuit term positions only. Adaptive security, proof bytes and verification CPU remain open.')))


if __name__ == '__main__':
    main()
