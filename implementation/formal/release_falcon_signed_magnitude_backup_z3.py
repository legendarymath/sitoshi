"""Fixed-width offline backup of both short Falcon-512 secret polynomials."""
import argparse
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
F1 = ROOT / 'specs/drafts/sit_bip_0002_r6_6_f1_fe1_panel_intake.py'
SCHEME = 'Falcon-padded-512'
N = 1024
ENERGY = 16822
RADIUS = (ENERGY + 20 * N) // 9
SLOTS = N + RADIUS
COUNT = math.comb(SLOTS, N)
WIDTH = ((COUNT - 1).bit_length() + 7) // 8
RAW_TAG = 0x59
PACK_TAG = 0xa5
STOCK_BYTES = 1281
TAIL_START = 769
PACK_BYTES = 1 + N // 8 + WIDTH + 512
MARK = '// BEGIN release-falcon-signed-magnitude-backup-v1'
END = '// END release-falcon-signed-magnitude-backup-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def solve(expected, *clauses):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*clauses)
    require(solver.check() == expected, 'unexpected solver result: ' + str(clauses))


def formal():
    m, mass, energy = z3.Ints('m mass energy')
    # Each integer magnitude satisfies (m-4)(m-5) >= 0. Sum over both polynomials.
    solve(z3.unsat, m >= 0, m <= 31, 9*m > m*m + 20)
    solve(z3.unsat, energy <= ENERGY, 9*mass <= energy + 20*N, mass > RADIUS)
    # A vector of fours and fives attains the radius under this predicate.
    fives = z3.Int('fives')
    solve(z3.sat, fives >= 0, fives <= N, 16*N + 9*fives <= ENERGY, 4*N + fives == RADIUS)
    # Pascal's identity partitions colex ranks into subsets omitting or taking the top slot.
    left, right, rank = z3.Ints('left right rank')
    solve(z3.unsat, left >= 0, right >= 0, rank >= left, rank < left + right,
          z3.Or(rank-left < 0, rank-left >= right))
    solve(z3.unsat, left >= 0, right >= 0, rank >= 0, rank < left, rank >= left + right)
    require(COUNT <= 1 << (8*WIDTH) and COUNT > 1 << (8*(WIDTH-1)), 'rank field width')
    require(PACK_BYTES + 32 <= 1140, 'fixed backup target')


def unpack_short(sk):
    require(len(sk) == STOCK_BYTES and sk[0] == RAW_TAG, 'stock key format')
    raw = int.from_bytes(sk[1:TAIL_START], 'big')
    digits = [(raw >> (6*i)) & 63 for i in reversed(range(N))]
    require(32 not in digits, 'reserved six-bit value')
    return [v if v < 32 else v-64 for v in digits]


def pack_short(values):
    raw = 0
    for value in values:
        require(-31 <= value <= 31, 'coefficient range')
        raw = (raw << 6) | (value & 63)
    return raw.to_bytes(768, 'big')


def encode(sk):
    values = unpack_short(sk)
    if sum(v*v for v in values) > ENERGY:
        return sk
    # A separator after each run of magnitude units gives an N-subset of SLOTS.
    mass = signs = rank = 0
    for i, value in enumerate(values):
        signs |= int(value < 0) << i
        mass += abs(value)
        rank += math.comb(mass+i, i+1)
    require(mass <= RADIUS and rank < COUNT, 'subset rank overflow')
    return bytes([PACK_TAG]) + signs.to_bytes(N//8, 'little') + rank.to_bytes(WIDTH, 'big') + sk[TAIL_START:]


def unrank(rank):
    require(0 <= rank < COUNT, 'unused subset rank')
    bars = [0]*N
    pos, need = SLOTS-1, N
    cut = math.comb(pos, need)
    while need:
        if rank >= cut:
            bars[need-1] = pos
            rank -= cut
            if need == 1:
                break
            cut = cut * need // pos
            need -= 1
        else:
            cut = cut * (pos-need) // pos
        pos -= 1
    require(rank == 0, 'subset residual')
    return bars


def restore(record, pin):
    require(bool(record), 'empty backup')
    if record[0] == RAW_TAG:
        unpack_short(record)
        sk = record
    else:
        require(record[0] == PACK_TAG and len(record) == PACK_BYTES, 'compact framing')
        signs = int.from_bytes(record[1:129], 'little')
        bars = unrank(int.from_bytes(record[129:129+WIDTH], 'big'))
        previous = -1
        values = []
        for i, bar in enumerate(bars):
            mag = bar - previous - 1
            negative = (signs >> i) & 1
            require(mag <= 31 and (mag or not negative), 'invalid signed magnitude')
            values.append(-mag if negative else mag)
            previous = bar
        require(sum(v*v for v in values) <= ENERGY, 'compact energy bound')
        sk = bytes([RAW_TAG]) + pack_short(values) + record[-512:]
    require(hmac.compare_digest(hashlib.sha256(sk).digest(), pin), 'enrollment digest mismatch')
    return sk


def must_reject(record, pin):
    try:
        restore(record, pin)
    except ValueError:
        return
    raise AssertionError('accepted invalid backup')


def controls():
    for values, compact in [([0]*N, True), ([5]*48+[4]*(N-48), True), ([-31]*N, False)]:
        sk = bytes([RAW_TAG]) + pack_short(values) + bytes(512)
        pin = hashlib.sha256(sk).digest()
        record = encode(sk)
        require((record[0] == PACK_TAG) == compact and restore(record, pin) == sk, 'boundary round trip')
    zero = bytes([RAW_TAG]) + bytes(1280)
    pin = hashlib.sha256(zero).digest()
    rec = encode(zero)
    must_reject(rec[:1] + bytes([1]) + rec[2:], pin)
    must_reject(rec[:129] + COUNT.to_bytes(WIDTH, 'big') + rec[-512:], pin)
    must_reject(rec[:-1], pin)
    require(unrank(0) == list(range(N)), 'lowest subset')
    require(unrank(COUNT-1) == list(range(RADIUS, SLOTS)), 'highest subset')


def payment_panel():
    public_keys = set()
    sizes = []
    for slot in range(16):
        with oqs.Signature(SCHEME) as enrolled:
            pk = enrolled.generate_keypair()
            sk = enrolled.export_secret_key()
        require(pk not in public_keys, 'duplicate enrollment')
        public_keys.add(pk)
        pin = hashlib.sha256(sk).digest()
        record = encode(sk)
        rebuilt = restore(record, pin)
        require(rebuilt == sk, 'bytewise signing key mismatch')
        changed = bytes([pin[0]^1]) + pin[1:]
        must_reject(record, changed)
        must_reject(record[:-1] + bytes([record[-1]^1]), pin)
        msg = hashlib.sha256(b'Sitoshi backup payment fixture v1' + slot.to_bytes(4, 'big') + pk).digest()
        with oqs.Signature(SCHEME, secret_key=rebuilt) as signer:
            sig = signer.sign(msg)
        with oqs.Signature(SCHEME) as verifier:
            require(verifier.verify(msg, sig, pk), 'enrolled payment failed')
            require(not verifier.verify(bytes([msg[0]^1])+msg[1:], sig, pk), 'changed digest accepted')
        sizes.append(len(record)+len(pin))
    require(sizes == [PACK_BYTES+32]*16, 'panel includes a raw fallback; inspect before archiving')
    return sizes


def replay_f1():
    result = subprocess.run([sys.executable, str(F1)], cwd=ROOT, capture_output=True, text=True, timeout=120)
    if result.returncode:
        raise RuntimeError((result.stdout + result.stderr)[-3000:])
    lines = [s for s in result.stdout.splitlines() if s.startswith('PASS: SIT-BIP-0002 R6.6-F1')]
    require(len(lines) == 1 and '20/20 checks' in lines[0] and 'FE=1817' in lines[0], 'F1 replay mismatch')
    return lines[0]


def archive(section):
    # A failed preview leaves the archival source intact. Reruns retain the first passing section.
    original = DRAFT.read_bytes()
    if MARK.encode() in original:
        require(original.count(MARK.encode()) == 1 and section.encode() in original, 'existing section differs')
        return 'already archived'
    require(END.encode() not in original, 'orphaned section end')
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        candidate = Path(tmp)/'candidate.typ'
        candidate.write_bytes(original + b'\n\n' + section.encode() + b'\n')
        # Place the preview next to the source so relative includes keep their original base.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as preview:
            preview.write(candidate.read_bytes())
            path = Path(preview.name)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(tmp)/'preview.pdf')], cwd=ROOT, check=True, timeout=120)
            require(DRAFT.read_bytes() == original, 'archival source changed during preview')
            os.chmod(path, DRAFT.stat().st_mode & 0o777)
            os.replace(path, DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return 'archived'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v1.3 digest')
    formal()
    controls()
    sizes = payment_panel()
    f1 = replay_f1()
    section = f'''{MARK}
== Standalone Falcon signing-key backup

On the Core pod, all 16 fresh Falcon-padded-512 enrollments restored the original 1,281 signing-key bytes. Each restored key signed a synthetic payment digest that verified under its enrolled public key. Changing that digest invalidated all 16 signatures. Each restore also rejected a changed enrollment digest and a one-byte edit to the stored key tail.

The wallet stores one format byte, 128 sign bytes, a {WIDTH}-byte integer encoding the coefficient magnitudes, and the final 512 stock key bytes. Including a separately authenticated 32-byte enrollment digest, the total is {sizes[0]} bytes per eligible wallet. This saves {1313-sizes[0]} bytes against an intact key plus digest. Restore takes the record and digest as its only inputs. The public key is used afterward to check the payment signatures.

Eligibility is checked on the imported coefficients. For each integer magnitude $m$, $9m <= m^2 + 20$. Summing over 1,024 coefficients with total squared norm at most 16,822 bounds the sum of magnitudes by {RADIUS}. The subset rank encodes every vector inside that magnitude bound with its separate sign bits. A wallet outside the energy bound keeps the full stock key. The record length reveals which format was used. This host test measures storage and key identity. Device memory, side-channel resistance and backup confidentiality require separate evidence.

== Direct FE-1 timing on the Core host

Turn 2546 passed all 15 checks across three direct FE-1 panels. The largest panel ratio was 0.61689 and the re-signature control ratio was 0.51344, against the 1.11609 hold threshold. F2 retained 1,817 WU for FE-1 at the 1,628 WU Falcon anchor. The physical arm64, Apple Silicon and riscv64 reports remain outstanding under the R6.5 veto.
{END}'''
    state = archive(section) if args.archive else 'verification only'
    print(json.dumps({'scheme': SCHEME, 'fresh_keys': len(sizes), 'exact_restores': len(sizes), 'valid_signatures': len(sizes), 'changed_digest_rejections': len(sizes), 'backup_edit_rejections': 2*len(sizes), 'fixed_record_B': PACK_BYTES, 'trusted_digest_B': 32, 'standalone_B': sizes[0], 'stock_plus_digest_B': STOCK_BYTES+32, 'magnitude_radius': RADIUS, 'rank_field_B': WIDTH, 'f1_replay': f1, 'public_v13_sha256': PUBLIC_SHA, 'draft': state}))


if __name__ == '__main__':
    main()
