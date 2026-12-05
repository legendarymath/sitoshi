"""Certify the direct opening geometry of a forward-indexed SHA-512 compression trace."""
import argparse
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
OFFSETS = (0, 1, 9, 14, 16)
WORD = (1 << 64) - 1
P = 2013265921
N = 32768
L = 16 * N
GROUPS = L // 4
Q = 121
D = 49152
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
BENCH = 'implementation/consensus/sr1_trace_mask_joint_opening.py'
EXTERNAL = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
R79 = 'specs/drafts/sit_bip_0501_r7_9_extension_mask_oracle.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def constants():
    primes = []
    v = 2
    while len(primes) < 80:
        if all(v % p for p in primes if p * p <= v):
            primes.append(v)
        v += 1
    iv = tuple(math.isqrt(p << 128) & WORD for p in primes[:8])
    return iv, tuple(cube_root(p << 192) & WORD for p in primes)


IV, K = constants()


def rot(x, n):
    return ((x >> n) | (x << (64 - n))) & WORD


def schedule(old, next_word, middle, recent):
    s0 = rot(next_word, 1) ^ rot(next_word, 8) ^ (next_word >> 7)
    s1 = rot(recent, 19) ^ rot(recent, 61) ^ (recent >> 6)
    return (old + s0 + middle + s1) & WORD


def step(state, word, r):
    a, b, c, d, e, f, g, h = state
    e_sum = rot(e, 14) ^ rot(e, 18) ^ rot(e, 41)
    a_sum = rot(a, 28) ^ rot(a, 34) ^ rot(a, 39)
    t = h + e_sum + ((e & f) ^ (~e & g)) + K[r] + word
    maj = (a & b) ^ (a & c) ^ (b & c)
    return ((t + a_sum + maj) & WORD, a, b, c, (d + t) & WORD, e, f, g)


def trace(initial, block):
    words = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 128, 8)]
    for t in range(16, 80):
        words.append(schedule(words[t-16], words[t-15], words[t-7], words[t-2]))
    states = [initial]
    for r, word in enumerate(words):
        states.append(step(states[-1], word, r))
    return words, states


def check_block(initial, block, words, states):
    require(len(words) == 80 and len(states) == 81, 'trace dimensions')
    require(states[0] == initial, 'block input state')
    require(b''.join(w.to_bytes(8, 'big') for w in words[:16]) == block, 'input words')
    seen = {'W': set(), 'state': set()}
    columns = {'W': words, 'state': states}

    def read(column, row, offset):
        require(offset in OFFSETS and 0 <= row + offset < len(columns[column]), 'invalid row read')
        seen[column].add(offset)
        return columns[column][row + offset]

    for r in range(80):
        w = read('W', r, 0)
        require(step(read('state', r, 0), w, r) == read('state', r, 1), 'round equality')
        if r < 64:
            predicted = schedule(w, read('W', r, 1), read('W', r, 9), read('W', r, 14))
            require(predicted == read('W', r, 16), 'schedule equality')
    require(seen == {'W': set(OFFSETS), 'state': {0, 1}}, 'opening manifest drift')
    return tuple((x + y) & WORD for x, y in zip(initial, states[80]))


def checked_hash(message):
    padded = message + b'\x80' + bytes((111 - len(message)) % 128) + (8 * len(message)).to_bytes(16, 'big')
    state = IV
    for start in range(0, len(padded), 128):
        block = padded[start:start+128]
        words, states = trace(state, block)
        state = check_block(state, block, words, states)
    result = b''.join(v.to_bytes(8, 'big') for v in state)
    require(result == hashlib.sha512(message).digest(), 'SHA-512 reference digest')
    return result


def fixtures():
    for n in (0, 1, 63, 64, 111, 112, 127, 128, 129, 239, 240, 256):
        checked_hash(bytes(i % 256 for i in range(n)))
    cases = [(b'Bitcoin seed', bytes(range(n))) for n in (16, 32, 64)]
    cases += [(bytes(range(32)), bytes(range(37))), (b'k' * 129, b'm' * 112)]
    for key, message in cases:
        k = (checked_hash(key) if len(key) > 128 else key).ljust(128, b'\x00')
        inner = checked_hash(bytes(v ^ 0x36 for v in k) + message)
        actual = checked_hash(bytes(v ^ 0x5c for v in k) + inner)
        require(actual == hmac.digest(key, message, 'sha512'), 'HMAC reference digest')
    block = bytes(range(128))
    words, states = trace(IV, block)
    for label, index in [('word', 0), ('word', 16), ('word', 79), ('state', 1), ('state', 80)]:
        bad_words, bad_states = words.copy(), states.copy()
        if label == 'word':
            bad_words[index] ^= 1
        else:
            row = bad_states[index]
            bad_states[index] = (row[0] ^ 1,) + row[1:]
        try:
            check_block(IV, block, bad_words, bad_states)
        except ValueError:
            continue
        raise ValueError(f'accepted corrupted {label} at {index}')
    return {'sha512_messages': 12, 'hmac_messages': len(cases), 'corruptions_rejected': 5}


def unsat(name, *conditions):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*conditions)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')
    return name


def geometry():
    r, i, j, s, t, h = z3.Ints('r i j s t h')
    supported = lambda x: z3.Or(*[x == d for d in OFFSETS])
    # Standard schedule at r+16 reads its predecessors 16, 15, 7 and 2 rows back.
    obligations = [unsat('forward taps agree for every active schedule row', r >= 0, r < 64,
                         z3.Or(*[r + 16 - lag != r + d for lag, d in zip((16, 15, 7, 2), OFFSETS[:4])],
                               r + 16 >= 80))]
    # Explicit query groups spaced by 512. Every shifted group remains in the
    # canonical interval, so equality here is equivalent to equality modulo GROUPS.
    a, b = 512*i + 16*s, 512*j + 16*t
    bounds = (i >= 0, i < Q, j >= 0, j < Q, supported(s), supported(t))
    obligations.append(unsat('witness groups never wrap', *bounds, z3.Or(a < 0, a >= GROUPS)))
    obligations.append(unsat('distinct query and offset pairs occupy distinct groups', *bounds,
                             z3.Or(i != j, s != t), a == b))
    omega = pow(31, (P-1)//L, P)
    require(pow(omega, L, P) == 1 and pow(omega, L//2, P) != 1, 'evaluation root order')
    def sites(queries):
        return {(q + 16*d + k*GROUPS) % L for q in queries for d in OFFSETS for k in range(4)}
    indices = sites(512*i for i in range(Q))
    maximum = 4 * Q * len(OFFSETS)
    require(len(indices) == maximum == 2420, 'attained union bound')
    require(len(sites([0] * Q)) == 20, 'repeated query control')
    require(len(sites([GROUPS - 1])) == 20, 'wraparound control')
    points = {31 * pow(omega, k, P) % P for k in indices}
    require(len(points) == maximum and all(pow(x, N, P) != 1 for x in points), 'Vandermonde prerequisites')
    # Multiplying each evaluation row by its nonzero Z_H(x) preserves rank.
    # Distinct evaluation points give rank min(h, len(points)) for h random coefficients.
    obligations.append(unsat('one fewer coefficient cannot span arbitrary direct openings',
                             h == maximum - 1, h >= len(points)))
    obligations.append(unsat('candidate exceeds carried masked-degree cap',
                             h == maximum, N + 2*h - 1 > D))
    return {'offsets': OFFSETS, 'maximum_direct_points': maximum, 'repeated_query_points': 20,
            'carried_capacity': (D - N + 1)//2, 'z3_unsat': obligations}


def replays():
    expected = [[3701, 121, 92912, 57104, 35808], [3702, 121, 92464, 56880, 35584],
                [3703, 121, 93936, 57616, 36320], [3704, 121, 93808, 57552, 36256]]
    hashes = {}
    # The benchmark writes its own dataset. Replay in a private copy of the sources.
    with tempfile.TemporaryDirectory() as tmp:
        mirror = Path(tmp)
        for directory in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT/directory, mirror/directory, ignore=shutil.ignore_patterns('__pycache__'))
        for rel in (EXTERNAL, R79, BENCH):
            script = mirror/rel
            hashes[rel] = digest(script)
            proc = subprocess.run([sys.executable, str(script)], cwd=mirror, text=True, capture_output=True)
            require(proc.returncode == 0, f'{rel}: {proc.stderr[-1800:]} {proc.stdout[-1200:]}')
            if rel == BENCH:
                records = [json.loads(line) for line in proc.stdout.splitlines() if line.startswith('{') and '"rows"' in line]
                require(len(records) == 1 and records[0]['status'] == 'PASS', 'benchmark report')
                cols = records[0]['columns']
                require(cols[:5] == ['seed', 'distinct_groups', 'separate_opening_B', 'joint_opening_B', 'saved_B'], 'benchmark schema')
                require(sorted(row[:5] for row in records[0]['rows']) == expected, 'benchmark wire mismatch')
    return {'source_sha256': hashes, 'reproduced_wire_panels': expected}


def archive():
    draft = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    marker = '// SR1-F16-forward-sha512-release-check-v1'
    section = '''

// SR1-F16-forward-sha512-release-check-v1
== SR-1 candidate SHA-512 compression layout

At round $r$, the verifier checks the next state at $r+1$. For rounds 0 through 63 it also checks the schedule word at $r+16$ using words at $r$, $r+1$, $r+9$ and $r+14$. These checks cover all 80 rounds and all 64 expanded words. The reference checker matched standard-library SHA-512 and HMAC digests, including Bitcoin seed fixtures.

The five row offsets require at most 2,420 direct evaluations per independently masked trace column for 121 quartet queries. An explicit query set attains that count. Distinct evaluation points outside the trace domain give the mask evaluation matrix full row rank with 2,420 coefficients. The carried R7.9 allowance is 8,192. This result covers local compression reads. The full AIR still needs an opening manifest for padding, state handoff, feed-forward, bit and carry constraints, and the remaining private seed relation. SR1-F16 stays open.

The four Turn 1273 shared Merkle openings reproduced at 57,104, 56,880, 57,616 and 57,552 bytes in seed order. Those fixtures use the earlier single-offset layout. Serialized size for the five-offset candidate remains unmeasured.
'''
    if marker.encode() in original:
        require(section.encode() in original, 'archive marker has different content')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
        preview = Path(handle.name)
    try:
        preview.write_bytes(original + section.encode())
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp)/'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'missing archive preview')
        require(draft.read_bytes() == original, 'archival draft changed during preview')
        shutil.copymode(draft, preview)
        os.replace(preview, draft)
    finally:
        preview.unlink(missing_ok=True)
    return 'recorded after preview'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    release_hash = digest(ROOT/'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf')
    require(release_hash == PUBLIC_HASH, 'published v0.7 digest mismatch')
    result = {'sha512': fixtures(), 'geometry': geometry(), 'replays': replays(),
              'public_v07_sha256': release_hash, 'z3_version': z3.get_version_string(),
              'source_sha256': digest(Path(__file__)), 'scope': 'Fixed direct openings of local compression rows. Full AIR degree, boundary openings, commitment ordering, transcript privacy and recovery-proof bytes remain open.'}
    result['archive'] = archive() if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', **result}, sort_keys=True))


if __name__ == '__main__':
    main()
