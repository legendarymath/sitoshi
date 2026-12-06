from hashlib import sha256
from io import BytesIO
from itertools import product
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
V11_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
SUITES = ('Falcon-padded-512', 'MAYO-1', 'MAYO-2')
# The Turn 2095 receipt reports public key bytes and stock signature bytes.
ARCHIVED = ((897, 666), (1456, 464), (2928, 239))
PROFILES = ((7, 7, 7), (1, 4, 16))


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def compact(value):
    if not 0 <= value <= 0xffffffffffffffff:
        raise ValueError('CompactSize out of range')
    if value < 253:
        return bytes([value])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * width):
            return bytes([marker]) + value.to_bytes(width, 'little')


def take(reader, count):
    data = reader.read(count)
    require(len(data) == count, 'truncated relay frame')
    return data


def number(reader):
    first = take(reader, 1)[0]
    if first < 253:
        return first
    raw = take(reader, {253: 2, 254: 4, 255: 8}[first])
    value = int.from_bytes(raw, 'little')
    require(compact(value) == bytes([first]) + raw, 'noncanonical CompactSize')
    return value


def field(data):
    return compact(len(data)) + data


def input_order(profile):
    return [key for level in range(max(profile)) for key, uses in enumerate(profile) if level < uses]


def digest(profile, slot, key):
    return sha256(b'Sitoshi/relay-key-mix/v1\0' + bytes(profile) + struct.pack('<II', slot, key)).digest()


def make_fixtures(profile, order):
    fixtures = {}
    for key in range(len(profile)):
        for suite, name in enumerate(SUITES):
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                sigs = {i: signer.sign(digest(profile, i, key)) for i, owner in enumerate(order) if owner == key}
            require(all((len(pk), len(sig)) == ARCHIVED[suite] for sig in sigs.values()), name + ' dimension drift')
            fixtures[key, suite] = pk, sigs
    return fixtures


def serialize(assignment, order, fixtures):
    out = bytearray(compact(len(assignment)))
    for key, suite in enumerate(assignment):
        pk, _ = fixtures[key, suite]
        out.extend(bytes([suite]) + field(pk))
    out.extend(compact(len(order)))
    for slot, key in enumerate(order):
        _, sigs = fixtures[key, assignment[key]]
        out.extend(compact(key) + field(sigs[slot]))
    return bytes(out)


def receive(frame, profile, order, verifiers):
    reader = BytesIO(frame)
    require(number(reader) == len(profile), 'key count')
    table = []
    for _ in profile:
        suite = take(reader, 1)[0]
        require(suite < len(SUITES), 'unknown suite')
        pk = take(reader, number(reader))
        require(len(pk) == ARCHIVED[suite][0], 'key length')
        table.append((suite, pk))
    require(number(reader) == len(order), 'input count')
    for slot, expected in enumerate(order):
        key = number(reader)
        require(key == expected, 'input key index')
        suite, pk = table[key]
        sig = take(reader, number(reader))
        require(len(sig) == ARCHIVED[suite][1], 'signature length')
        require(verifiers[suite].verify(digest(profile, slot, key), sig, pk), 'stock verification failed')
    require(not reader.read(1), 'trailing relay bytes')


def cost(suite, uses, disclosures=1):
    pk, sig = ARCHIVED[suite]
    return disclosures * (pk + len(compact(pk))) + uses * (sig + len(compact(sig)))


def exclude(name, violation):
    solver = z3.Solver()
    solver.add(violation)
    require(solver.check() == z3.unsat, 'proof failed: ' + name)
    return name


def prove():
    n = z3.Int('uses')
    ranges = (z3.And(n >= 1, n <= 2), z3.And(n >= 3, n <= 6), n >= 7)
    proofs = []
    for suite, interval in enumerate(ranges):
        competitor_wins_or_ties = z3.Or(*[cost(j, n) <= cost(suite, n) for j in range(3) if j != suite])
        proofs.append(exclude(SUITES[suite] + '_strict_minimum', z3.And(interval, competitor_wins_or_ties)))
    proofs.append(exclude('Turn_2095_transaction_reference_crossover', z3.And(n > 0, z3.Xor(cost(2, n) < cost(1, n), n >= 7))))
    proofs.append(exclude('Turn_2095_repeated_disclosure', z3.And(n > 0, cost(2, n, n) <= cost(1, n, n))))
    return proofs


def panel(profile, verifiers):
    order = input_order(profile)
    fixtures = make_fixtures(profile, order)
    common = len(compact(len(profile))) + len(profile) + len(compact(len(order))) + sum(len(compact(key)) for key in order)
    sizes = {}
    for assignment in product(range(len(SUITES)), repeat=len(profile)):
        frame = serialize(assignment, order, fixtures)
        receive(frame, profile, order, verifiers)
        predicted = common + sum(cost(suite, uses) for suite, uses in zip(assignment, profile))
        require(len(frame) == predicted, 'formal cost differs from serialized bytes')
        sizes[assignment] = len(frame)
    winners = [a for a in sizes if sizes[a] == min(sizes.values())]
    expected = tuple(0 if n <= 2 else 1 if n <= 6 else 2 for n in profile)
    require(winners == [expected], 'measured and proved optima differ')
    uniform = {name: sizes[(i,) * len(profile)] for i, name in enumerate(SUITES)}
    return {'uses': profile, 'assignments_verified': len(sizes), 'signatures_checked': len(order) * len(sizes), 'best_assignment': [SUITES[i] for i in expected], 'minimum_frame_B': sizes[expected], 'single_scheme_frame_B': uniform, 'saved_vs_best_single_scheme_B': min(uniform.values()) - sizes[expected]}


def archive(even, skew):
    digest_v11 = sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest_v11 == V11_SHA, 'public v1.1 SHA-256 mismatch')
    title = '== Transaction-local key reuse across Falcon and MAYO'
    section = '\n\n' + title + '\n\n' + (
        'Two transactions each used three keys for 21 signed inputs. The relay fixture disclosed each key once, identified its suite in one byte, and encoded key lengths, signature lengths and input references with CompactSize. The key table models transaction-scoped disclosure in SIT-BIP-0002 §6. All 27 assignments of padded Falcon-512, MAYO-1 and MAYO-2 passed stock verification for each transaction.\n\n'
        f'With seven inputs per key, MAYO-2 on every key produced the smallest frame at {even["minimum_frame_B"]:,} bytes. With 1, 4 and 16 inputs, the smallest assignment used Falcon, MAYO-1 and MAYO-2 respectively. It took {skew["minimum_frame_B"]:,} bytes and saved {skew["saved_vs_best_single_scheme_B"]:,} bytes against the best single-suite frame on those same inputs.\n\n'
        'For a key disclosed once, Z3 established the unique smallest operand encoding at every positive integer reuse count. Falcon wins at one or two inputs, MAYO-1 at three through six, and MAYO-2 at seven or more. The 239-byte MAYO-2 signature uses a one-byte length prefix. The 464-byte and 666-byte signatures each use three. The comparison concerns relay bytes for keys whose suite was selected before spending. Consensus eligibility, signing security and verifier CPU require separate evidence.\n'
    )
    original = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if title.encode() in original:
        require(original.count(title.encode()) == 1 and addition in original, 'archival section differs from verified result')
        return 'verified existing section'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        # Keep the source beside the archival draft to preserve relative imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            candidate = Path(stream.name)
        try:
            candidate.write_bytes(original + addition)
            shutil.copymode(DRAFT, candidate)
            pdf = Path(tmp) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            require(pdf.stat().st_size > 0 and pdf.read_bytes()[:5] == b'%PDF-', 'private compile produced no PDF')
            require(DRAFT.read_bytes() == original, 'draft changed during compile; retry against current draft')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'appended after private compile'


def main():
    from contextlib import ExitStack
    proofs = prove()
    with ExitStack() as stack:
        verifiers = [stack.enter_context(oqs.Signature(name)) for name in SUITES]
        even, skew = [panel(profile, verifiers) for profile in PROFILES]
    require(even['single_scheme_frame_B'] == skew['single_scheme_frame_B'], 'matched transaction control failed')
    require(even['saved_vs_best_single_scheme_B'] == 0 < skew['saved_vs_best_single_scheme_B'], 'mix comparison failed')
    disposition = archive(even, skew)
    print(json.dumps({'status': 'PASS', 'unsat_violations': proofs, 'measured_frames': [even, skew], 'draft': disposition, 'public_v1_1_sha256': V11_SHA, 'scope': 'Signature and key transport on fresh signed fixtures. CPU and Bitcoin witness weight were not measured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
