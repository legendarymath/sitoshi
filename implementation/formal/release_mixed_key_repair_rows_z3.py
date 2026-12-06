"""Verify two-erasure repair for mixed-width public keys and archive passing results."""
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_HASH = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
SCHEMES = ('Falcon-padded-512', 'MAYO-1', 'MAYO-2', 'ML-DSA-44')
MARK = '// release-mixed-key-repair-rows-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def gf_mul(value, coefficient):
    result = 0
    while coefficient:
        if coefficient & 1:
            result ^= value
        value = ((value << 1) ^ (0x11b if value & 128 else 0)) & 255
        coefficient >>= 1
    return result


TABLE = [bytes(gf_mul(value, coefficient) for value in range(256)) for coefficient in range(256)]
INVERSE = {c: TABLE[c].index(1) for c in range(1, 256)}


def symbolic_mul(value, coefficient):
    result = z3.BitVecVal(0, 8)
    for bit in range(8):
        if coefficient & (1 << bit):
            result = result ^ value
        carry = z3.Extract(7, 7, value) == 1
        value = (value << 1) ^ z3.If(carry, z3.BitVecVal(27, 8), z3.BitVecVal(0, 8))
    return result


def prove_repair():
    # x and y are differences between two possible erased byte pairs.
    x, y = z3.BitVecs('x y', 8)
    solver = z3.Solver()
    solver.add((x ^ y) == 0, z3.Or(x != 0, y != 0))
    require(solver.check() == z3.sat, 'one-row ambiguity control failed')
    count = 0
    for a, b in itertools.combinations(range(1, 17), 2):
        solver.push()
        solver.add((symbolic_mul(x, a) ^ symbolic_mul(y, b)) == 0)
        require(solver.check() == z3.unsat, f'ambiguous two-row byte at {a}, {b}')
        solver.pop()
        count += 1
    # Above the second-longest width there is only one possible unknown byte.
    single = z3.Solver()
    single.add((x ^ 0) == 0, x != 0)
    require(single.check() == z3.unsat, 'ambiguous single-key tail')
    return count


def issue(scheme, slot):
    message = hashlib.sha256(f'Sitoshi mixed-key repair fixture/{scheme}/{slot}'.encode()).digest()
    with oqs.Signature(scheme) as signer:
        key = signer.generate_keypair()
        signature = signer.sign(message)
        require(signer.verify(message, signature, key), f'original signature at slot {slot}')
    return scheme, message, signature, key


def as_int(data):
    return int.from_bytes(data, 'little')


def encode(keys, second_width):
    width = max(map(len, keys))
    first = second = 0
    for slot, key in enumerate(keys, 1):
        first ^= as_int(key)
        second ^= as_int(key[:second_width].translate(TABLE[slot]))
    return first.to_bytes(width, 'little') + second.to_bytes(second_width, 'little')


def recover(frame, lengths, available, second_width):
    width = max(lengths)
    require(len(frame) == width + second_width, 'repair frame length')
    missing = [i for i, key in enumerate(available) if key is None]
    require(len(missing) <= 2, 'repair capacity')
    first, second = as_int(frame[:width]), as_int(frame[width:])
    restored = list(available)
    for i, key in enumerate(available):
        if key is not None:
            require(len(key) == lengths[i], 'cached key width')
            first ^= as_int(key)
            second ^= as_int(key[:second_width].translate(TABLE[i + 1]))
    p = first.to_bytes(width, 'little')
    if len(missing) == 1:
        i = missing[0]
        restored[i] = p[:lengths[i]]
    elif len(missing) == 2:
        i, j = missing
        a, b = i + 1, j + 1
        # Solve P = X + Y and Q = aX + bY in the shared prefix.
        numerator = second ^ as_int(p[:second_width].translate(TABLE[b]))
        left = numerator.to_bytes(second_width, 'little').translate(TABLE[INVERSE[a ^ b]])
        right = (as_int(p[:second_width]) ^ as_int(left)).to_bytes(second_width, 'little')
        for slot, prefix in ((i, left), (j, right)):
            restored[slot] = (prefix + p[second_width:])[:lengths[slot]]
    return restored


def check_panel(payments):
    keys = [payment[3] for payment in payments]
    lengths = list(map(len, keys))
    largest, runner_up = sorted(lengths, reverse=True)[:2]
    full = encode(keys, largest)
    short = encode(keys, runner_up)
    require(short == full[:largest + runner_up], 'rows differ inside the transmitted prefix')
    commitments = [hashlib.sha256(key).digest() for key in keys]
    masks = pairs = signatures = 0
    for n in range(3):
        for absent in itertools.combinations(range(len(keys)), n):
            cached = list(keys)
            for slot in absent:
                cached[slot] = None
            decoded = recover(short, lengths, cached, runner_up)
            control = recover(full, lengths, cached, largest)
            require(decoded == control == keys, f'byte recovery at slots {absent}')
            for slot in absent:
                scheme, message, signature, _ = payments[slot]
                require(hashlib.sha256(decoded[slot]).digest() == commitments[slot], 'key commitment')
                with oqs.Signature(scheme) as verifier:
                    require(verifier.verify(message, signature, decoded[slot]), f'signature at slot {slot}')
                signatures += 1
            masks += 1
            pairs += int(n == 2)
    require((masks, pairs, signatures) == (137, 120, 256), 'incomplete erasure panel')
    return {'key_widths_B': lengths, 'full_rows_B': len(full), 'short_rows_B': len(short),
            'saved_B': len(full) - len(short), 'masks': masks, 'pairs': pairs,
            'recovered_signatures_checked': signatures}


def replay_work_receipt():
    program = ROOT / 'implementation/formal/release_m5_baseline_and_loaded_work_z3.py'
    run = subprocess.run([sys.executable, str(program)], cwd=ROOT, capture_output=True, text=True, timeout=240)
    if run.returncode:
        raise RuntimeError('Turn 2110 replay failed\n' + (run.stdout + run.stderr)[-3000:])
    for line in run.stdout.splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if isinstance(row, dict) and 'integer_peak_exact' in row:
            expected = {'status': 'PASS', 'integer_ml_capacity_before_overhead': 1043,
                        'integer_peak_exact': '4913394647/4096000000',
                        'baseline_ceiling_exact': '2000000/1696063', 'public_v1_1_sha256': PUBLIC_HASH}
            require(all(row.get(k) == v for k, v in expected.items()), 'Turn 2110 receipt changed')
            return {k: row[k] for k in expected}
    raise ValueError('Turn 2110 printed no matching receipt')


def archive(single, tied):
    note = '\n' + MARK + '\n== Recovering mixed-width public keys in relay\n\n'
    note += ('A relay carrying 16 signed payments can protect against any two known key omissions with two repair rows. '
             'The first row is as long as the widest key. The second ends at the second-longest key because every remaining byte position belongs to just one key. '
             'The receiver knows the ordered schemes and which keys it has. It checks each recovered key against an independently supplied SHA-256 digest and verifies the payment signature. These are transport fixtures.\n\n')
    note += (f'With one longest key, two full-width rows used {single["full_rows_B"]:,} bytes. Shortening the second row reduced this to {single["short_rows_B"]:,} bytes, saving {single["saved_B"]:,}. '
             f'With two keys tied for longest, both encodings used {tied["short_rows_B"]:,} bytes. '
             'Each panel recovered the original bytes in all 16 single omissions and 120 pairs. Z3 excluded an ambiguous shared byte for all 120 slot pairs. '
             'The byte totals cover only the repair rows. Payments, signatures, scheme identifiers and key commitments are common to both encodings. The experiment measures neither link latency nor block weight.\n')
    original = DRAFT.read_bytes()
    encoded = note.encode()
    exists = MARK.encode() in original
    if exists:
        require(original.count(MARK.encode()) == 1 and encoded in original, 'archived result differs from replay')
    candidate = original if exists else original + encoded
    with tempfile.TemporaryDirectory() as scratch:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            source = Path(handle.name)
        try:
            source.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(scratch) / 'private.pdf')], cwd=ROOT, check=True, timeout=240)
            require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_HASH, 'public v1.1 digest changed')
            if not exists:
                shutil.copymode(DRAFT, source)
                require(DRAFT.read_bytes() == original, 'draft changed during private compile')
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return 'matched existing section' if exists else 'appended after private compile'


def main():
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_HASH, 'public v1.1 digest mismatch')
    pairs = prove_repair()
    widths = {}
    for scheme in SCHEMES:
        with oqs.Signature(scheme) as verifier:
            widths[scheme] = verifier.details['length_public_key']
    ranked = sorted(SCHEMES, key=widths.get)
    longest = ranked[-1]
    require(widths[longest] > widths[ranked[-2]], 'single-longest fixture needs distinct maximum')
    schemes = list(ranked[:3]) * 5 + [longest]
    payments = [issue(scheme, slot) for slot, scheme in enumerate(schemes)]
    require(all(len(key) == widths[scheme] for scheme, _, _, key in payments), 'unexpected key width')
    single = check_panel(payments)
    payments[0] = issue(longest, 0)
    tied = check_panel(payments)
    require(single['saved_B'] == widths[longest] - widths[ranked[-2]] and tied['saved_B'] == 0, 'savings control')
    replay = replay_work_receipt()
    archived = archive(single, tied)
    print(json.dumps({'status': 'PASS', 'public_v1_1_sha256': PUBLIC_HASH, 'scheme_widths_B': widths,
                      'one_longest': single, 'tied_longest': tied, 'z3_pair_collisions_excluded': pairs,
                      'turn_2110_replay': replay, 'draft': archived, 'consensus_bytes_added': 0}, sort_keys=True))


if __name__ == '__main__':
    main()
