"""Check the paired carry field for SR-1's two seed-dependent SHA-512 blocks.

Run directly for verification. Pass --update-draft to privately compile and
append the verified result to the archival Typst source. No public PDF is built.
"""
import argparse
import hashlib
import hmac
import json
import struct
import subprocess
import tempfile
from itertools import product
from pathlib import Path

import oqs
import z3
from sympy import integer_nthroot, primerange

ROOT = Path(__file__).resolve().parents[2]
B = 1 << 32
MASK = (1 << 64) - 1
P = (1 << 64) - (1 << 32) + 1
PAIRS = tuple((e, a) for e in range(6) for a in range(7) if -1 <= a - e <= 2)
INDEX = {p: i for i, p in enumerate(PAIRS)}
PRIMES = list(primerange(2, 410))
IV = tuple(int(integer_nthroot(p << 128, 2)[0]) & MASK for p in PRIMES[:8])
K = tuple(int(integer_nthroot(p << 192, 3)[0]) & MASK for p in PRIMES)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def formal():
    results = {}

    def prove(name, *conditions):
        solver = z3.Solver()
        solver.set(timeout=30000)
        solver.add(*conditions)
        result = solver.check()
        require(result == z3.unsat, f'{name}: {result}')
        results[name] = str(result)

    def domain(e, a):
        return z3.And(e >= 0, e <= 5, a >= 0, a <= 6, a - e >= -1, a - e <= 2)

    s, d, u, v, ei, ai, eo, ao, ew, aw = z3.Ints('s d u v ei ai eo ao ew aw')
    # s is the sum of five limbs. The d, u and v limbs can vary independently.
    inputs = z3.And(s >= 0, s <= 5*(B-1), *[z3.And(x >= 0, x < B) for x in (d, u, v)], domain(ei, ai))
    left_e, left_a = s + d + ei, s + u + v + ai
    outputs = z3.And(ew >= 0, ew < B, aw >= 0, aw < B)
    prove('reachable_pairs_closed', inputs, outputs, left_e == ew + B*eo,
          left_a == aw + B*ao, z3.Not(domain(eo, ao)))
    prove('digit_equations_recover_both_words', inputs, outputs, domain(eo, ao),
          left_e == ew + B*eo, left_a == aw + B*ao,
          z3.Or(ew != left_e % B, aw != left_a % B, eo != left_e / B, ao != left_a / B))
    # If range checks are enforced, each side is already the canonical field representative.
    sides = (left_e, left_a, ew + B*eo, aw + B*ao)
    prove('goldilocks_integer_lifts', inputs, outputs, domain(eo, ao),
          z3.Or(*[z3.Or(x < 0, x >= P) for x in sides]))
    lo, hi = z3.Ints('lo hi')
    n = len(PAIRS)
    code = lo + n*hi
    prove('two_limb_rank_roundtrip', lo >= 0, lo < n, hi >= 0, hi < n,
          z3.Or(code >= 512, code % n != lo, code / n != hi))
    # Exhaustive independent small-radix transition oracle, including carry-in.
    reached = {(0, 0)}
    while True:
        more = set(reached)
        for (pe, pa), ss, dd, uu, vv in product(reached, range(16), range(4), range(4), range(4)):
            more.add(((ss + dd + pe)//4, (ss + uu + vv + pa)//4))
        if more == reached:
            break
        reached = more
    require(reached == set(PAIRS) and n == 22, 'radix-four abstract reachability')
    return results


def rot(x, n):
    return ((x >> n) | (x << (64-n))) & MASK


def compress(state, block, rows=None):
    words = list(struct.unpack('>16Q', block))
    for i in range(16, 80):
        x, y = words[i-15], words[i-2]
        b0 = rot(x, 1) ^ rot(x, 8) ^ (x >> 7)
        b1 = rot(y, 19) ^ rot(y, 61) ^ (y >> 6)
        words.append((words[i-16] + b0 + words[i-7] + b1) & MASK)
    a, b, c, d, e, f, g, h = state
    for k, w in zip(K, words, strict=True):
        shared = (h, rot(e, 14) ^ rot(e, 18) ^ rot(e, 41), g ^ (e & (f ^ g)), k, w)
        u = rot(a, 28) ^ rot(a, 34) ^ rot(a, 39)
        v = (a & b) ^ (a & c) ^ (b & c)
        total = sum(shared)
        new_e, new_a = (total + d) & MASK, (total + u + v) & MASK
        if rows is not None:
            rows.append((shared, d, u, v, new_e, new_a))
        a, b, c, d, e, f, g, h = new_a, a, b, c, new_e, e, f, g
    return tuple((x+y) & MASK for x, y in zip(state, (a, b, c, d, e, f, g, h), strict=True))


def final_block(data):
    require(len(data) == 64, 'specialized 64-byte message')
    return data + bytes([128]) + bytes(47) + (192*8).to_bytes(16, 'big')


def seed_trace(seed, inner_iv, outer_iv):
    rows = []
    inner = struct.pack('>8Q', *compress(inner_iv, final_block(seed), rows))
    digest = struct.pack('>8Q', *compress(outer_iv, final_block(inner), rows))
    require(hmac.digest(b'Bitcoin seed', seed, 'sha512') == digest, 'master HMAC mismatch')
    require(len(rows) == 160, 'incomplete seed-dependent trace')
    return rows


def pack(values, bits):
    require(len(values)*bits % 8 == 0, 'fixture packing requires a whole byte')
    value = 0
    for digit in reversed(values):
        require(0 <= digit < 1 << bits, 'digit overflow')
        value = (value << bits) | digit
    return value.to_bytes(len(values)*bits//8, 'little')


def encode(rows):
    separate, joint = [], []
    for shared, d, u, v, _, _ in rows:
        digits = []
        for width in (32, 64):
            mask = (1 << width) - 1
            # Compute outgoing carries from whole low prefixes, independently of the decoder recurrence.
            low = sum(x & mask for x in shared)
            e = (low + (d & mask)) >> width
            a = (low + (u & mask) + (v & mask)) >> width
            separate.extend((e, a))
            digits.append(INDEX[e, a])
        joint.append(digits[0] + len(PAIRS)*digits[1])
    return pack(separate, 3), pack(joint, 9)


def check_packet(rows, packet, joint):
    bits = 9 if joint else 12
    if len(packet)*8 != len(rows)*bits:
        return False
    stream = int.from_bytes(packet, 'little')
    for shared, d, u, v, new_e, new_a in rows:
        code = stream & ((1 << bits)-1)
        stream >>= bits
        if joint:
            if code >= len(PAIRS)**2:
                return False
            pairs = [PAIRS[code % len(PAIRS)], PAIRS[code // len(PAIRS)]]
        else:
            pairs = [((code >> i) & 7, (code >> (i+3)) & 7) for i in (0, 6)]
        prev_e = prev_a = 0
        for shift, (out_e, out_a) in zip((0, 32), pairs, strict=True):
            def limb(x):
                return (x >> shift) & (B-1)
            common = sum(limb(x) for x in shared)
            if common + limb(d) + prev_e != limb(new_e) + B*out_e:
                return False
            if common + limb(u) + limb(v) + prev_a != limb(new_a) + B*out_a:
                return False
            prev_e, prev_a = out_e, out_a
    return True


def replay_seeds():
    key = b'Bitcoin seed'.ljust(128, b'\0')
    inner_iv, outer_iv = [compress(IV, bytes(x ^ pad for x in key)) for pad in (0x36, 0x5c)]
    seeds = [bytes(64), bytes([255])*64] + [hashlib.sha512(b'SR1/carry/fixture/' + bytes([i])).digest() for i in range(30)]
    controls = 0
    for i, seed in enumerate(seeds):
        rows = seed_trace(seed, inner_iv, outer_iv)
        base, joint = encode(rows)
        require(check_packet(rows, base, False) and check_packet(rows, joint, True), 'carry replay')
        require((len(base), len(joint)) == (240, 180), 'serialized field lengths')
        # Test all individual bit positions once, then both encoding and length errors on every seed.
        if i == 0:
            for bit in range(len(joint)*8):
                damaged = bytearray(joint)
                damaged[bit//8] ^= 1 << (bit % 8)
                require(not check_packet(rows, damaged, True), 'single-bit carry mutation accepted')
                controls += 1
        invalid = bytearray(joint)
        invalid[0] = 255
        invalid[1] |= 1
        for bad in (invalid, joint[:-1], joint + bytes(1)):
            require(not check_packet(rows, bad, True), 'invalid rank or length accepted')
            controls += 1
    return dict(seeds=len(seeds), rounds_per_seed=len(rows), separate_B=len(base), joint_B=len(joint), rejected_controls=controls)


def external_replay():
    available = oqs.get_enabled_sig_mechanisms()
    slh = next((x for x in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple') if x in available), None)
    require(slh in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'), 'standardized SLH mechanism unavailable')
    results = {}
    for alg, pk_len, sig_len, expected in [('ML-DSA-44', 1312, 2420, 3738), (slh, 32, 7856, 7892)]:
        message = b'Sitoshi release carry-field cross-check'
        with oqs.Signature(alg) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message)
            require(signer.verify(message, sig, pk) and not signer.verify(message+b'!', sig, pk), alg)
        require((len(pk), len(sig)) == (pk_len, sig_len), 'external dimensions')
        def item(x):
            n = len(x)
            return (bytes([n]) if n < 253 else b'\xfd'+struct.pack('<H', n)) + x
        measured = len(item(pk) + item(sig))
        n, m = z3.Ints('pk_length sig_length')
        short_size = lambda x: z3.If(x < 253, 1, 3)
        solver = z3.Solver()
        solver.add(n == pk_len, m == sig_len, n+m+short_size(n)+short_size(m) != measured)
        require(measured == expected and solver.check() == z3.unsat, 'Turn 1454 item framing')
        results[alg] = measured
    return results


def check_releases():
    folder = ROOT/'specs/releases'
    checked = {}
    for line in (folder/'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        expected, name = line.split(maxsplit=1)
        name = Path(name.strip().lstrip('*')).name
        actual = hashlib.sha256((folder/name).read_bytes()).hexdigest()
        require(actual == expected.lower() and name not in checked, f'public archive {name}')
        checked[name] = actual
    require(all(f'Sitoshi-PQ-BTC-v0.{i}.pdf' in checked for i in range(1, 8)), 'incomplete historical release manifest')
    require(checked['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'v0.7 pin')
    return checked


def update_draft(stats):
    draft = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    marker = '// SR1_SHA512_PAIRED_CARRY_RECORD_V1'
    section = f'''\n\n{marker}
== SR-1 recovery research: paired SHA-512 carry records

A BIP-32 master HMAC over a 64-byte seed has two seed-dependent SHA-512 compression blocks after precomputing the two public key-pad states. In each round, the new E and A words share five addends. The E update adds one further word and the A update adds two. Splitting each word into 32-bit limbs gives two outgoing carries per limb. Their difference, A carry minus E carry, lies between minus one and two. Z3 verified this bound from a zero carry and its preservation at each limb. All constrained integer expressions fit inside the Goldilocks field when the input and output limb ranges are enforced.

The encoder ranks 22 allowed carry pairs. Both limb ranks fit into nine bits per round. Across {stats['seeds']} seed fixtures, complete master-HMAC digests matched the standard library. The serialized carry field occupied {stats['joint_B']} bytes per seed, compared with {stats['separate_B']} bytes when each carry had its own three-bit field. The decoder rejected {stats['rejected_controls']} altered or incorrectly sized records. Both encodings assume the verifier already has the round wires. A proof system would also have to enforce those wires, their ranges and the rank decoding while keeping the seed private. The effect on proof size and verification time remains unmeasured.

For comparison, Turn 1451 measured a mean opened-seed field of 8,207.25 bytes over 256 packets. Turn 1398 measured 3,020,667 bytes of neighboring transcripts. Neither measurement assigns a separately removable carry field to the existing SR-1 wire format.

The external framing replay verified fresh ML-DSA-44 and SLH-DSA-SHA2-128s signatures. With one CompactSize length per public key and signature, their two items occupied 3,738 and 7,892 bytes respectively. These counts exclude the witness item count, script and control block.
'''
    before = draft.read_bytes()
    if marker.encode() in before:
        require(section.encode() in before, 'archival marker has different results')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        # Place the temporary source beside the draft to preserve relative include paths.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as source:
            path = Path(source.name)
        try:
            path.write_bytes(before + section.encode())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(tmp)/'private.pdf')], check=True)
        finally:
            path.unlink(missing_ok=True)
    with draft.open('r+b') as out:
        require(out.read() == before, 'archival source changed during private build')
        out.write(section.encode())
    return 'privately compiled and appended'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    formal_results = formal()
    stats = replay_seeds()
    external = external_replay()
    hashes = check_releases()
    draft = update_draft(stats) if args.update_draft else 'verification only'
    print(json.dumps(dict(status='PASS', carries=stats, z3=formal_results, z3_version=z3.get_version_string(), external_two_items_B=external, release_sha256=hashes, draft=draft), sort_keys=True))


if __name__ == '__main__':
    main()
