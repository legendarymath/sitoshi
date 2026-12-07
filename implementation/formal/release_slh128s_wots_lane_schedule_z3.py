"""Prove a WOTS+ lane schedule and check it against signed SLH payment roots."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
X1P = ROOT / 'specs/drafts/sit_bip_0002_r6_5_x1p_alias_deferred_freeze.py'


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def sha(data):
    return hashlib.sha256(data).digest()


def verify_bounds():
    q, height = z3.Ints('checksum longest_chain')
    # q is the sum of the 32 message-chain remainders. The final three
    # remainders are the complements of the three big-endian checksum digits.
    work = q + 45 - (q % 16 + (q / 16) % 16 + q / 256)
    rounds = z3.If(height > (work + 7) / 8, height, (work + 7) / 8)
    common = [q >= 0, q <= 480, height >= 0, height <= 15]
    width, start, length = z3.Ints('strip_width start length')
    spill = start + length - width
    cases = {
        'work_exceeds_510': (common + [work > 510], z3.unsat),
        'schedule_exceeds_64': (common + [rounds > 64], z3.unsat),
        'insufficient_slots_or_chain_depth': (common + [z3.Or(8 * rounds < work, rounds < height)], z3.unsat),
        '63_rounds_at_zero_digest': ([q == 480, work <= 8 * 63], z3.unsat),
        'tight_endpoint': ([q == 480, height == 15, work == 510, rounds == 64], z3.sat),
        'split_chain_overlaps_itself': ([width > 0, start >= 0, start < width, length > 0, length <= width, spill > 0, spill > start], z3.unsat),
    }
    results = {}
    for label, (constraints, expected) in cases.items():
        solver = z3.Solver()
        solver.add(*constraints)
        actual = solver.check()
        require(actual == expected, f'{label}: {actual}')
        results[label] = str(actual)
    return results


def wots_digits(message):
    require(len(message) == 16, 'WOTS message length')
    digits = [v for b in message for v in (b >> 4, b & 15)]
    checksum = sum(15 - v for v in digits)
    return digits + [checksum >> 8, (checksum >> 4) & 15, checksum & 15]


def schedule(digits):
    lengths = [15 - digit for digit in digits]
    work = sum(lengths)
    rounds = max(max(lengths), (work + 7) // 8)
    grid = [[None] * 8 for _ in range(rounds)]
    cursor = 0
    splits = 0

    def put(time, lane, chain, step):
        require(lane < 8 and grid[time][lane] is None, 'lane collision')
        grid[time][lane] = (chain, step)

    # Lay chains end to end along eight strips, each one lane wide. At a
    # boundary the wrapped part occurs earlier in time and gets the first steps.
    for chain, length in enumerate(lengths):
        if length == 0:
            continue
        lane, start = divmod(cursor, rounds)
        tail = min(length, rounds - start)
        early = length - tail
        require(early <= start or early == 0, 'overlapping chain halves')
        splits += int(early > 0)
        for j in range(early):
            put(j, lane + 1, chain, digits[chain] + j)
        for j in range(tail):
            put(start + j, lane, chain, digits[chain] + early + j)
        cursor += length
    require(cursor == work and splits <= 7, 'strip allocation')
    fixed = sum(sorted(lengths, reverse=True)[::8])
    require(rounds <= fixed <= 75 and rounds <= 64, 'schedule bound')
    return grid, {'hashes': work, 'rounds': rounds, 'fixed_group_rounds': fixed, 'split_chains': splits}


def numeric_controls():
    # Every possible checksum gets a concrete 16-byte message. The two
    # endpoints are reachable regardless of which digests occur in payments.
    for q in range(481):
        left = q
        digits = []
        for _ in range(32):
            rem = min(15, left)
            left -= rem
            digits.append(15 - rem)
        message = bytes(16 * digits[i] + digits[i + 1] for i in range(0, 32, 2))
        expected = wots_digits(message)
        grid, _ = schedule(expected)
        progress = list(expected)
        for row in grid:
            active = [job for job in row if job is not None]
            require(len({i for i, _ in active}) == len(active), 'same chain twice in one round')
            for i, step in active:
                require(step == progress[i], 'chain step order')
                progress[i] += 1
        require(progress == [15] * 35, 'incomplete checksum control')
    _, endpoint = schedule(wots_digits(bytes(16)))
    require((endpoint['hashes'], endpoint['fixed_group_rounds'], endpoint['rounds']) == (510, 75, 64), 'endpoint mismatch')
    return endpoint


def select_profile():
    names = {re.sub('[^a-z0-9]', '', name.lower()): name for name in oqs.get_enabled_sig_mechanisms()}
    for label in ('slhdsapuresha2128s', 'slhdsasha2128s', 'sphincssha2128ssimple'):
        if label in names:
            return names[label], label.startswith('slhdsa')
    raise RuntimeError('No supported SHA2-128s simple or pure profile in liboqs')


def payment_root(pk, message, signature, pure):
    require(len(pk) == 32 and len(signature) == 7856, 'profile sizes')
    seed, enrolled = pk[:16], pk[16:]
    randomizer = signature[:16]
    framed = b'\x00\x00' + message if pure else message
    inner = sha(randomizer + pk + framed)
    digest = sha(randomizer + seed + inner + bytes(4))[:30]
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:], 'big') & 511
    forest = int.from_bytes(digest[:21], 'big' if pure else 'little')
    prefix = hashlib.sha256(seed + bytes(48))
    offset = 16

    def take():
        nonlocal offset
        node = signature[offset:offset + 16]
        offset += 16
        require(len(node) == 16, 'truncated node')
        return node

    def hash_at(layer, kind, keypair, field1, field2, payload):
        address = bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind])
        address += b''.join(x.to_bytes(4, 'big') for x in (keypair, field1, field2))
        state = prefix.copy()
        state.update(address + payload)
        return state.digest()[:16]

    def ascend(layer, kind, keypair, index, node, levels):
        for height in range(1, levels + 1):
            sibling = take()
            pair = sibling + node if index & 1 else node + sibling
            index //= 2
            node = hash_at(layer, kind, keypair, height, index, pair)
        return node

    roots = []
    for i in range(14):
        shift = (13 - i if pure else i) * 12
        index = (i << 12) + ((forest >> shift) & 4095)
        node = hash_at(0, 3, leaf, 0, index, take())
        roots.append(ascend(0, 3, leaf, index, node, 12))
    node = hash_at(0, 4, leaf, 0, 0, b''.join(roots))
    layers = []
    for layer in range(7):
        digits = wots_digits(node)
        grid, counts = schedule(digits)
        openings = [take() for _ in digits]
        endpoints = list(openings)
        progress = list(digits)
        for row in grid:
            active = [job for job in row if job is not None]
            require(len({i for i, _ in active}) == len(active), 'dependent lane jobs')
            for i, step in active:
                require(progress[i] == step, 'out-of-order hash address')
                endpoints[i] = hash_at(layer, 0, leaf, i, step, endpoints[i])
                progress[i] += 1
        require(progress == [15] * 35, 'unfinished WOTS layer')
        for i, value in enumerate(openings):
            for step in range(digits[i], 15):
                value = hash_at(layer, 0, leaf, i, step, value)
            require(value == endpoints[i], 'scalar endpoint mismatch')
        node = hash_at(layer, 1, leaf, 0, 0, b''.join(endpoints))
        node = ascend(layer, 2, 0, leaf, node, 9)
        leaf, tree = tree & 511, tree >> 9
        layers.append(counts)
    require(offset == len(signature), 'signature framing')
    return node == enrolled, layers


def signed_panel():
    mechanism, pure = select_profile()
    rows = []
    for i in range(4):
        message = sha(b'Sitoshi WOTS lane schedule payment' + bytes([i]))
        with oqs.Signature(mechanism) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message)
            require(signer.verify(message, sig, pk), 'liboqs positive control')
            ok, layers = payment_root(pk, message, sig, pure)
            require(ok, 'independent enrolled-root check')
            changed = bytearray(sig)
            changed[16 + 14 * 13 * 16 + i * 16] ^= 1
            for other_message, other_sig in ((message, bytes(changed)), (sha(message), sig)):
                require(not signer.verify(other_message, other_sig, pk), 'liboqs negative control')
                require(not payment_root(pk, other_message, other_sig, pure)[0], 'independent negative control')
            rows.append({'key_sha256': sha(pk).hex(), 'signature_sha256': sha(sig).hex(), 'layers': layers})
    return mechanism, rows


def replay_x1p():
    run = subprocess.run([sys.executable, str(X1P)], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300)
    lines = [s for s in run.stdout.splitlines() if s.startswith('PASS: SIT-BIP-0002 R6.5-X1P')]
    require(run.returncode == 0 and len(lines) == 1, run.stdout[-2400:])
    require(all(s in lines[0] for s in ('X1P_ALIAS_DEFERRED_FREEZE_ADOPTED', 'enabled=7 frozen=4', 'ovip_first_ceiling=399000', '49/49 checks')), lines[0])
    return lines[0]


def archive(mechanism):
    marker = '// BEGIN release_slh128s_wots_lane_schedule_z3'
    end = '// END release_slh128s_wots_lane_schedule_z3'
    note = f'''{marker}
== Eight-lane verification of independent hash-based payments

Turn 2405 verified 32 independently keyed payments on one core. Its scalar and eight-lane paths took median times of 132.93 and 121.19 microseconds per payment. The eight-lane path won all 12 paired rounds. These figures apply to that native implementation.

A WOTS+ layer has 35 chains. A chain can change lanes between successive hashes because each hash carries its chain number and step address. With eight independently addressed lanes, a layer with $s$ remaining hashes and longest chain $h$ needs exactly $max(h, ceil(s / 8))$ rounds. The two terms count the serial depth of one chain and the capacity of all eight lanes. To attain the bound, lay the chains end to end across eight equal strips. When a chain crosses a strip boundary, execute its wrapped portion first. At most seven chains cross a boundary.

The WOTS+ checksum caps the layer at 510 hashes. A zero 16-byte layer message attains 510 and takes 64 rounds. Holding each sorted group of eight chains together takes 75 rounds on that same input. The seven-layer schedule has a 448-round upper bound. This count covers WOTS+ chain hashes only. The receipt checked every checksum value from 0 through 480, reconstructed all seven layers of four independently signed messages using `{mechanism}`, and rejected changes to the witness and payment digest. Native costs for rescheduling and transferring lane state await measurement.

The SIT-BIP-0002 X1P replay passed 49 of 49 checks. Report intake covers seven enabled verifiers and freezes four deferred identifiers. The OV-Ip first-spend ceiling is 399,000 WU. T-412 and T-R65-F9-XCPU remain open for independent hardware timing. The lane schedule supplies no change to the consensus charge.
{end}
'''
    before = DRAFT.read_bytes()
    original = before.decode('utf-8')
    if marker in original or end in original:
        require(original.count(marker) == original.count(end) == 1, 'archive markers')
        head, section = original.split(marker, 1)
        _, tail = section.split(end, 1)
        revised = head + note.rstrip('\n') + tail
    else:
        revised = original.rstrip('\r\n') + '\n\n' + note
    if revised == original:
        return 'already current'
    fd, name = tempfile.mkstemp(suffix='.typ', dir=DRAFT.parent)
    candidate = Path(name)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(revised.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=300)
        shutil.copymode(DRAFT, candidate)
        require(DRAFT.read_bytes() == before, 'archival draft changed during verification')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(sha(PUBLIC.read_bytes()).hex() == PUBLIC_SHA, 'public v1.3 digest mismatch')
    proofs = verify_bounds()
    endpoint = numeric_controls()
    mechanism, rows = signed_panel()
    x1p = replay_x1p()
    draft = archive(mechanism) if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'proofs': proofs, 'checksum_values': 481, 'zero_digest_layer': endpoint, 'liboqs_mechanism': mechanism, 'independent_payments': rows, 'rejected_controls': 8, 'x1p': x1p, 'draft': draft, 'public_v13_sha256': PUBLIC_SHA, 'scope': 'Eight independent lane addresses. Counts exclude packing, moves, FORS, authentication paths and WOTS public-key compression. New native latency unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
