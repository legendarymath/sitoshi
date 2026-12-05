"""Check a radix-5 fixed lookup for SHA-512 Ch in the SR-1 master HMAC.

Inputs must already be constrained bits. Binary and radix-5 packings below
are linear combinations of those same bits. Each lookup has one implicit
row index and one unsigned output byte. This program measures table geometry,
not the cost of proving the packing constraints or a serialized FRI proof.
"""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation' / 'formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
TRIPLES = tuple(itertools.product(range(2), repeat=3))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def choice(e, f, g):
    return (e & f) ^ (~e & g)


def smaller_span(weights):
    # Normalize the smallest digit to zero. Allow arbitrary real table entries
    # and real affine output coefficients, including a constant in the table.
    offset = -sum(min(0, w) for w in weights)
    span = sum(abs(w) for w in weights)
    table = [z3.Real('entry_%d' % i) for i in range(span + 1)]
    a, b, c = z3.Reals('out_e out_f out_g')
    solver = z3.Solver()
    for e, f, g in TRIPLES:
        digit = offset + weights[0]*e + weights[1]*f + weights[2]*g
        solver.add(choice(e, f, g) == table[digit] + a*e + b*f + c*g)
    return solver.check()


def formal():
    # d = 1 + 2e + f - g lies in [0,4]. Ch = g - e + max(0,d-2).
    e, f, g = z3.Ints('bit_e bit_f bit_g')
    solver = z3.Solver()
    for bit in (e, f, g):
        solver.add(bit >= 0, bit <= 1)
    digit = 1 + 2*e + f - g
    correction = z3.If(digit > 2, digit - 2, 0)
    wanted = z3.If(e == 1, f, g)
    solver.push()
    solver.add(z3.Or(digit < 0, digit > 4, wanted != g - e + correction))
    require(solver.check() == z3.unsat, 'digit or output identity failed')
    solver.pop()
    solver.add(wanted != correction)
    require(solver.check() == z3.sat, 'omitted output correction went undetected')
    checked = 0
    for weights in itertools.product(range(-3, 4), repeat=3):
        if sum(abs(w) for w in weights) <= 3:
            require(smaller_span(weights) == z3.unsat, ('smaller affine digit', weights))
            checked += 1
    require(checked == 63, 'incomplete enumeration of signed weights')
    require(smaller_span((2, 1, -1)) == z3.sat, 'radix-5 positive control failed')
    return {'incorrect_bit_or_address': 'unsat', 'omitted_correction_control': 'sat',
            'integer_weight_triples_of_span_at_most_three_excluded': checked,
            'span_four_control': 'sat', 'z3_version': z3.get_version_string()}


class ChoiceTable:
    def __init__(self, width):
        self.width = width
        self.limit = 1 << width
        self.mask = self.limit - 1
        self.packed = [sum(((word >> i) & 1) * 5**i for i in range(width))
                       for word in range(self.limit)]
        # Appending a least-significant radix-5 digit doubles the existing
        # binary-weighted output, then adds the new digit's contribution.
        column = [0]
        for _ in range(width):
            column = [2*prefix + max(0, digit-2) for prefix in column for digit in range(5)]
        self.column = bytes(column)

    def chunk(self, e, f, g):
        index = 2*self.packed[e] + self.packed[f] + self.packed[self.mask ^ g]
        return g - e + self.column[index]

    def word(self, e, f, g):
        result = 0
        for shift in range(0, 64, self.width):
            values = tuple((value >> shift) & self.mask for value in (e, f, g))
            result |= self.chunk(*values) << shift
        return result

    def check(self):
        seen = bytearray(len(self.column))
        for e in range(self.limit):
            for f in range(self.limit):
                prefix = 2*self.packed[e] + self.packed[f]
                for g in range(self.limit):
                    index = prefix + self.packed[self.mask ^ g]
                    seen[index] = 1
                    if g - e + self.column[index] != choice(e, f, g):
                        raise ValueError(('choice mismatch', self.width, e, f, g))
        require(all(seen), 'unreachable table entry')
        mask64 = (1 << 64) - 1
        edges = (0, 1, 1 << 63, mask64, mask64 // 3, 2*(mask64 // 3))
        words = list(itertools.product(edges, repeat=3))
        for i in range(256):
            raw = hashlib.shake_256(b'SR1/choice/radix5/' + i.to_bytes(2, 'big')).digest(24)
            words.append(tuple(int.from_bytes(raw[j:j+8], 'big') for j in (0, 8, 16)))
        for e, f, g in words:
            require(self.word(e, f, g) == choice(e, f, g), '64-bit tail or chunk mismatch')
        rows = len(self.column)
        padded = 1 << (rows-1).bit_length()
        require((rows, padded) == {6: (15625, 16384), 7: (78125, 131072)}[self.width],
                'unexpected fixed-table geometry')
        return {'chunk_bits': self.width, 'input_triples': self.limit**3,
                'reached_rows': sum(seen), 'padded_rows': padded, 'word_cases': len(words),
                'lookups_per_64_bit_word': (64+self.width-1)//self.width,
                'unpadded_u8_column_bytes': rows,
                'column_sha256': hashlib.sha256(self.column).hexdigest()}


def replay(name, expected):
    # Compare previously reported semantic fields. Timing and log bytes may vary.
    proc = subprocess.run([sys.executable, str(FORMAL / name)], cwd=ROOT,
                          stdout=subprocess.PIPE, text=True, check=True)
    decoder = json.JSONDecoder()
    objects = []
    for i, char in enumerate(proc.stdout):
        if char == '{':
            try:
                obj, _ = decoder.raw_decode(proc.stdout, i)
                objects.append(obj)
            except ValueError:
                continue
    require(any(all(row.get(k) == v for k, v in expected.items()) for row in objects),
            'historical metrics differ in ' + name)
    return {'file': name, 'matched_fields': expected}


SECTION = '''// SR1-RADIX5-CHOICE-BEGIN
== A smaller SHA-512 choice table for SIT-BIP-0501

SHA-512 chooses one bit from F or G according to selector E. For each bit,
form `d = 1 + 2e + f - g`. Its five possible values have table outputs
`0, 0, 0, 1, 2`. Packing these digits in radix 5 prevents carries between
positions. The table sums their outputs at binary place values. Adding the
binary chunk G and subtracting E then recovers the entire choice chunk.
Both packings must use the same constrained input bits.

At six bits per lookup, all 262,144 input triples passed and reached all
15,625 entries. Power-of-two padding takes 16,384 rows, one eighth of the
131,072 rows in the Turn 1097 six-bit table. At seven bits, all 2,097,152
triples passed and reached all 78,125 entries. That option uses 131,072
padded rows and ten lookups per 64-bit word. The six-bit option uses eleven.
Z3 excluded all 63 integer weight triples of digit span at most three,
even allowing arbitrary real table entries and an affine output correction.
This minimum applies to a single carry-free affine digit in that model.

These counts describe the fixed choice table. The remaining costs include
constraining both packings, proving lookup membership, and integrating the
SHA-512 rounds. Turn 1093 measured 3,069,318 serialized bytes and 298.068285 ms
median verification for the master-HMAC proof with a public context digest.
Turn 1074 measured 3,272,776 bytes for the funded-spend proof.

=== FE-1 release decision

SIT-BIP-0304 remains under review. Turn 1094 measured 17.818662 microseconds
per reference with cached evaluations after key lookup, against 37.730209
microseconds for stock verification. Turn 1096 modeled a different native
path that reconstructs public-key bytes. At the 1,446 WU reference floor its
modeled block cost reached 1.4031 times honest work with caching and 1.6868
times without caching. The council limit is 1.2. The release still requires
independent clearance of the implemented reference path and its block charge.
// SR1-RADIX5-CHOICE-END
'''


def record_draft():
    original = DRAFT.read_bytes()
    section = SECTION.encode('utf-8')
    if b'// SR1-RADIX5-CHOICE-BEGIN' in original:
        require(original.count(section) == 1 and original.count(b'// SR1-RADIX5-CHOICE-BEGIN') == 1,
                'existing archival entry differs')
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n') + b'\n\n' + section
    with tempfile.TemporaryDirectory() as output:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            staged = Path(handle.name)
        try:
            staged.write_bytes(candidate)
            shutil.copymode(DRAFT, staged)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged),
                            str(Path(output) / 'draft-check.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'archive changed during compile')
            if candidate != original:
                os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record-draft', action='store_true')
    args = parser.parse_args()
    public_sha = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(public_sha == PUBLIC_SHA, 'public v0.7 checksum mismatch')
    result = {'formal': formal(), 'tables': [ChoiceTable(w).check() for w in (6, 7)],
              'public_v07_sha256': public_sha}
    result['historical_replays'] = [
        replay('release_pq_frame_overhead_z3.py', {'verified_frame_bytes': 286,
              'turn_938_count': 28, 'turn_938_unused_bytes': 184}),
        replay('release_ots_key_reference_scope_z3.py', {'inputs': 16,
              'distinct_fixture_digests': 16, 'admitted_key_counts_for_distinct_digests': [16]})]
    if args.record_draft:
        result['compile_checked_archive_sha256'] = record_draft()
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
