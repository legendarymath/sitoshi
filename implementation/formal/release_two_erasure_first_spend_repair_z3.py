"""Two erased public keys in the fixed T2281 first-spend allocation.

Run without arguments for verification only. --archive also compiles the
candidate Typst draft to a temporary PDF before installing its source.
"""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
QR = 'QRUOV-1q31L3-aes'
MAYO = 'MAYO-2'
SUITES = [QR] * 149 + [MAYO] * 107
WIDTH = {QR: 23641, MAYO: 2928}
SIG = {QR: 157, MAYO: 239}
SIZES = [WIDTH[name] for name in SUITES]
LIMIT = 50000
FRAME = 4 + sum(SIG[name] for name in SUITES)
LONG = max(SIZES)
TAIL = LIMIT - FRAME - 64
SHORT_ROW = LONG - TAIL
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARKER = '= Two-key repair for the Turn 2281 first-spend cohort'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a = (a << 1) ^ (0x11b if a & 128 else 0)
        b >>= 1
    return result


TABLE = [bytes(multiply(a, b) for b in range(256)) for a in range(256)]
INV = [0] + [row.index(1) for row in TABLE[1:]]


def number(data):
    return int.from_bytes(data, 'little')


def scaled(data, coefficient):
    return number(data.translate(TABLE[coefficient]))


def formal_checks():
    # Two long opaque strings can require 2*LONG independent bytes. This
    # counting premise grants no decoding information from their commitments.
    # The side transfer has fixed lengths for each erasure pattern. A positive
    # reply incurs one request. An offline decoder pays no request at all.
    prepaid, reply = z3.Ints('prepaid reply')
    solver = z3.Solver()
    solver.add(prepaid >= 0, reply >= 0, prepaid + reply >= 2 * LONG)
    solver.add(FRAME + z3.If(reply > 0, 64 + reply, 0) <= LIMIT)
    endpoint = LONG + SHORT_ROW
    require(solver.check(prepaid < endpoint) == z3.unsat, 'shorter opaque record')
    require(solver.check(prepaid == endpoint, reply == TAIL) == z3.sat, 'endpoint')
    require(solver.check(reply == 0, prepaid < 2 * LONG) == z3.unsat, 'offline pair')
    one = z3.Solver()
    one.add(prepaid >= 0, reply >= 0, prepaid + reply >= LONG)
    one.add(FRAME + z3.If(reply > 0, 64 + reply, 0) <= LIMIT)
    require(one.check(prepaid < SHORT_ROW) == z3.unsat, 'T2281 lower boundary')
    require(one.check(prepaid == SHORT_ROW, reply == TAIL) == z3.sat, 'T2281 endpoint')
    controls = {}
    for suite in ('Falcon-padded-512', 'ML-DSA-44'):
        with oqs.Signature(suite) as algorithm:
            width = algorithm.details['length_signature']
        frame = 4 + 256 * width
        require(frame > LIMIT, 'fixed-width control unexpectedly fits')
        controls[suite] = frame
    pairs = 0
    for left, right in itertools.combinations(range(256), 2):
        determinant = left ^ right
        require(TABLE[determinant][INV[determinant]] == 1, 'singular column pair')
        pairs += 1
    return {'T2281_one_less': 'unsat', 'T2281_endpoint': 'sat',
            'two_loss_one_less': 'unsat', 'two_loss_endpoint': 'sat',
            'offline_two_long_below_47282': 'unsat', 'invertible_pairs': pairs,
            'adopted_fixed_signature_frame_B': controls}


def message(index):
    return sha(b'Sitoshi two-erasure signature fixture v1' + index.to_bytes(2, 'big'))


def commitment(index, key):
    return sha(b'Sitoshi two-erasure funding fixture v1' + index.to_bytes(2, 'big')
               + SUITES[index].encode('ascii') + b'\x00' + key)


def parity(cache):
    full = partial = 0
    for index, key in enumerate(cache):
        if key is not None:
            full ^= number(key)
            partial ^= scaled(key[:SHORT_ROW], index)
    return full, partial


def make_request(cohort, missing):
    if sum(SIZES[i] > SHORT_ROW for i in missing) < 2:
        return b''
    bitmap = sum(1 << i for i in missing).to_bytes(32, 'little')
    return cohort + bitmap


def serve(request, cohort, keys):
    if not request:
        return b''
    require(len(request) == 64 and request[:32] == cohort, 'request cohort')
    bitmap = number(request[32:])
    slots = [i for i in range(256) if bitmap & (1 << i)]
    require(len(slots) == 2 and all(SIZES[i] == LONG for i in slots), 'request slots')
    return keys[slots[0]][SHORT_ROW:]


def recover(cache, record, cohort, reply):
    require(len(record) == 32 + LONG + SHORT_ROW and record[:32] == cohort, 'repair record')
    holes = [i for i, key in enumerate(cache) if key is None]
    require(len(holes) in (1, 2), 'erasure count')
    want_tail = sum(SIZES[i] > SHORT_ROW for i in holes) == 2
    require(len(reply) == (TAIL if want_tail else 0), 'suffix length')
    full, partial = parity(cache)
    full ^= number(record[32:32 + LONG])
    partial ^= number(record[32 + LONG:])
    if len(holes) == 1:
        i = holes[0]
        return {i: full.to_bytes(SIZES[i], 'little')}
    i, j = holes
    low_xor = full.to_bytes(LONG, 'little')[:SHORT_ROW]
    rhs = (partial ^ scaled(low_xor, j)).to_bytes(SHORT_ROW, 'little')
    left_low = scaled(rhs, INV[i ^ j])
    left_high = number(reply) if want_tail else (full >> (8 * SHORT_ROW) if SIZES[i] > SHORT_ROW else 0)
    left = left_low | (left_high << (8 * SHORT_ROW))
    return {i: left.to_bytes(SIZES[i], 'little'), j: (full ^ left).to_bytes(SIZES[j], 'little')}


def native_replay():
    keys, frame = [], bytearray(b'2ER1')
    for i, name in enumerate(SUITES):
        with oqs.Signature(name) as algorithm:
            key = algorithm.generate_keypair()
            signature = algorithm.sign(message(i))
        require((len(key), len(signature)) == (SIZES[i], SIG[name]), 'native field sizes')
        keys.append(key)
        frame.extend(signature)
    require(len(set(keys)) == 256 and len(frame) == FRAME, 'fresh independent keys and frame')
    offsets = [4]
    for name in SUITES:
        offsets.append(offsets[-1] + SIG[name])
    commitments = [commitment(i, key) for i, key in enumerate(keys)]
    cohort = sha(b'Sitoshi two-erasure ordered cohort v1' + b''.join(commitments))
    full, partial = parity(keys)
    record = cohort + full.to_bytes(LONG, 'little') + partial.to_bytes(SHORT_ROW, 'little')
    panels = [(i,) for i in range(256)]
    panels.extend([(0, 1), (0, 148), (73, 147), (0, 149), (148, 255), (149, 150), (254, 255)])
    shapes = {}
    for missing in panels:
        cache = keys.copy()
        for i in missing:
            cache[i] = None
        request = make_request(cohort, missing)
        reply = serve(request, cohort, keys)
        restored = recover(cache, record, cohort, reply)
        for i, key in restored.items():
            require(commitment(i, key) == commitments[i], 'funding commitment')
            signature = bytes(frame[offsets[i]:offsets[i + 1]])
            with oqs.Signature(SUITES[i]) as algorithm:
                require(algorithm.verify(message(i), signature, key), 'native signature')
        online = len(frame) + len(request) + len(reply)
        expected = LIMIT if len(missing) == 2 and all(SUITES[i] == QR for i in missing) else FRAME
        require(online == expected, 'wire endpoint')
        shape = '+'.join(SUITES[i] for i in missing)
        shapes[shape] = {'request_B': len(request), 'reply_B': len(reply), 'online_B': online,
                         'surviving_key_payload_B': sum(SIZES) - sum(SIZES[i] for i in missing)}
    return {'single_positions_verified': 256, 'two_key_native_panels': len(panels) - 256,
            'record_B': len(record), 'frame_B': len(frame), 'cohort_key_payload_B': sum(SIZES),
            'shapes': shapes}


def archive():
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    section = '''

= Two-key repair for the Turn 2281 first-spend cohort

Turn 2281 measured a 3,983,763 WU regtest block with 149 QRUOV and 107 MAYO-2 first spends. Its ordered signature frame occupies 48,970 bytes. A receiver that already knows the ordered funding commitments can prepay a 46,348-byte record. The record contains a 32-byte cohort identifier, a 23,641-byte XOR row and a 22,675-byte second row. The second row weights each key byte by its slot in the 256-element binary field defined by the AES polynomial. Short keys are zero-padded during arithmetic.

Any single lost key is recoverable from the cache without a request. Two lost MAYO keys or a mixed pair also need no request. For two lost QRUOV keys, a 64-byte request identifies the cohort and both missing positions. The peer returns the final 966 bytes of the lower-indexed key. Both recovered keys must match their funding commitments. The worst online transfer totals 50,000 bytes. It requires 3,788,523 bytes of surviving public keys for the two-QRUOV case, in addition to the prepaid record and previously known commitments.

For two arbitrary opaque 23,641-byte strings, fixed-length repair data and a reply must together convey at least 47,282 bytes when commitments serve only to check the answer. With 966 reply bytes available, Z3 excludes a parity payload below 46,316 bytes in this model. The replay checked all 32,640 column determinants, recovered each of the 256 single losses, and verified seven fresh two-loss cases against their stored funding commitments and liboqs signatures. The block weight comes from Turn 2281. This relay experiment introduces no consensus rule or algorithm ID.
'''
    encoded = section.encode('utf-8')
    if MARKER.encode() in before:
        require(encoded in before, 'existing archive section differs')
        return 'already current'
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        staged = Path(tmp) / 'candidate.typ'
        # Compile beside the canonical source to preserve relative import paths.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as temp:
            candidate = Path(temp.name)
        try:
            candidate.write_bytes(before + encoded)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(staged.with_suffix('.pdf'))], check=True, cwd=ROOT)
            require(draft.read_bytes() == before, 'draft changed during verification')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
    require(sha(public.read_bytes()).hex() == V13, 'v1.3 release checksum')
    require((FRAME, TAIL, SHORT_ROW) == (48970, 966, 22675), 'T2281 frame arithmetic')
    require(sum(SIZES) - 2 * LONG == 3788523, 'surviving key payload')
    proofs = formal_checks()
    native = native_replay()
    require(native['record_B'] == 46348, 'serialized record length')
    draft_state = archive() if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'formal': proofs,
                      'native': native, 'draft': draft_state, 'public_v1.3_sha256': V13}, sort_keys=True))


if __name__ == '__main__':
    main()
