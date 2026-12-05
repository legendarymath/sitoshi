"""Check output-directed pruning for the outer BIP-32 master HMAC."""
import argparse
import hashlib
import hmac
import json
import math
import os
import shutil
import stat
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
MASK = (1 << 64) - 1
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARKER = '// release-bip32-chaincode-outer-tail-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


primes = [n for n in range(2, 410) if all(n % k for k in range(2, math.isqrt(n) + 1))][:80]
IV = tuple(math.isqrt(p << 128) & MASK for p in primes[:8])
K = tuple(cube_root(p << 192) & MASK for p in primes)
require(len(K) == 80 and K[79] == 0x6c44198c4a475817, 'SHA-512 constant generation')


def rotate(x, n):
    if isinstance(x, int):
        return ((x >> n) | (x << (64 - n))) & MASK
    return z3.RotateRight(x, n)


def add(*words):
    value = sum(words)
    return value & MASK if isinstance(value, int) else value


def schedule(block):
    require(len(block) == 128, 'SHA-512 block length')
    w = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 128, 8)]
    for t in range(16, 80):
        x, y = w[t - 15], w[t - 2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        w.append(add(w[t - 16], s0, w[t - 7], s1))
    return w


def first_term(e, f, g, h, k, w, count):
    count['choose'] += 1
    count['word_add'] += 4
    sigma = rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)
    return add(h, sigma, g ^ (e & (f ^ g)), k, w)


def full_round(state, k, w, count):
    a, b, c, d, e, f, g, h = state
    t1 = first_term(e, f, g, h, k, w, count)
    sigma = rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)
    majority = a ^ ((a ^ b) & (a ^ c))
    count['majority'] += 1
    count['word_add'] += 3
    return add(t1, add(sigma, majority)), a, b, c, add(d, t1), e, f, g


def full_tail(state, words, count):
    for k, w in zip(K[76:], words, strict=True):
        state = full_round(state, k, w, count)
    return state[4:]


def chain_tail(state, words, count):
    # The next four d values are already present at entry to round 76.
    e, f, g, h = state[4:]
    for d, k, w in zip(reversed(state[:4]), K[76:], words, strict=True):
        t1 = first_term(e, f, g, h, k, w, count)
        count['word_add'] += 1
        e, f, g, h = add(d, t1), e, f, g
    return e, f, g, h


def solver_checks():
    state = z3.BitVecs('a b c d e f g h', 64)
    words = z3.BitVecs('w76 w77 w78 w79', 64)
    plain = full_tail(state, words, Counter())
    short = chain_tail(state, words, Counter())
    base = z3.BitVecs('m4 m5 m6 m7', 64)
    claimed = z3.BitVecs('y4 y5 y6 y7', 64)
    results = {}

    def check(name, claim, expected):
        solver = z3.Solver()
        solver.set(timeout=30000)
        solver.add(z3.simplify(claim))
        outcome = solver.check()
        require(outcome == expected, f'{name}: {outcome}')
        results[name] = str(outcome)

    check('different_tail_words', z3.Or(*(x != y for x, y in zip(plain, short))), z3.unsat)
    # Check feed-forward as a separate lemma for arbitrary intermediate words.
    x = z3.BitVecs('x4 x5 x6 x7', 64)
    original = z3.And(*(u + m == y for u, m, y in zip(x, base, claimed)))
    prepared = z3.And(*(u == y - m for u, m, y in zip(x, base, claimed)))
    check('different_public_predicate', original != prepared, z3.unsat)
    check('last_word_omission_control', z3.And(*(u == y - m for u, m, y in zip(x[:3], base[:3], claimed[:3]))) != original, z3.sat)
    return results


def hmac_fixtures():
    key = b'Bitcoin seed'.ljust(128, b'\0')
    ipad = bytes(b ^ 0x36 for b in key)
    opad = bytes(b ^ 0x5c for b in key)
    outer = IV
    for k, word in zip(K, schedule(opad), strict=True):
        outer = full_round(outer, k, word, Counter())
    outer = tuple(add(a, b) for a, b in zip(IV, outer))
    outputs = hashlib.sha256()
    counts = None
    for i in range(32):
        seed = hashlib.sha512(b'Sitoshi outer tail fixture ' + bytes([i])).digest()
        expected = hmac.digest(b'Bitcoin seed', seed, 'sha512')[32:]
        inner = hashlib.sha512(ipad + seed).digest()
        words = schedule(inner + b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big'))
        state = outer
        for k, word in zip(K[:76], words[:76], strict=True):
            state = full_round(state, k, word, Counter())
        full_count, short_count = Counter(), Counter()
        baseline = full_tail(state, words[76:], full_count)
        actual = b''.join(add(x, m).to_bytes(8, 'big') for x, m in zip(baseline, outer[4:]))
        require(actual == expected, f'full outer HMAC fixture {i}')
        tail = chain_tail(state, words[76:], short_count)

        def accepts(claim):
            y = [int.from_bytes(claim[j:j + 8], 'big') for j in range(0, 32, 8)]
            return tail == tuple((v - m) & MASK for v, m in zip(y, outer[4:]))

        require(accepts(expected), f'pruned outer HMAC fixture {i}')
        for j in (0, 8, 16, 24):
            damaged = bytearray(expected)
            damaged[j] ^= 1
            require(not accepts(damaged), f'changed chain-code word {j // 8}')
        outputs.update(actual)
        pair = (dict(full_count), dict(short_count))
        require(counts is None or counts == pair, 'fixture-dependent operation counts')
        counts = pair
    full, short = counts
    require(full == {'choose': 4, 'majority': 4, 'word_add': 28}, 'baseline count')
    require(short == {'choose': 4, 'word_add': 20}, 'pruned count')
    return {'fixtures': 32, 'changed_chain_codes_rejected': 128, 'chain_codes_sha256': outputs.hexdigest(), 'full_tail': full, 'pruned_tail': short, 'feed_forward_adds_replaced_by_public_subtractions': 4}


def repository_replay():
    # The earlier release check can typeset its own archival note. Isolate that replay.
    with tempfile.TemporaryDirectory() as directory:
        mirror = Path(directory)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / name, mirror / name, ignore=shutil.ignore_patterns('__pycache__', 'target'))
        previous = 'implementation/formal/release_bip32_master_circuit_depth_z3.py'
        run = subprocess.run([sys.executable, previous], cwd=mirror, check=True, stdout=subprocess.PIPE, text=True)
        report = json.loads(run.stdout.strip())
    require(report['status'] == 'PASS', 'Turn 1007 replay status')
    replay = report['repository_replay']
    require(replay['lms_wire_bytes'] == {'39_spread': 49558, '40_spread': 50776, '41_spread': 51994, '44_adjacent': 49568, '45_adjacent': 50722, '46_adjacent': 51812}, 'LMS wire-size reproduction')
    scope = replay['sitoshi_key_scope']
    require(scope['inputs'] == scope['distinct_fixture_digests'] == 16 and scope['admitted_key_counts_for_distinct_digests'] == [16] and scope['atomic_ledger_transition'] == 'proved', 'SIT-BIP-0002 key-scope reproduction')
    return replay


def archive(update, fixture):
    before = DRAFT.read_bytes()
    note = f'''{MARKER}
== Master chain-code recovery: the last four SHA-512 rounds

Turn 1003 measured a 3,307,788-byte packed-carry proof for the master chain code of a private 64-byte seed. Median verification took 86.652 ms across three fresh verifier processes. The statement covers the chain code. Binding it to the Bitcoin output being recovered remains open.

At entry to outer SHA-512 round 76 (rounds numbered 0 through 79), the registers supplying the next four values of `d` are already available in the order `d, c, b, a`. Computing only the final four chain-code words reduces these rounds from {fixture['full_tail']['word_add']} to {fixture['pruned_tail']['word_add']} binary 64-bit additions and removes four majority operations. Both paths perform four choose operations. The verifier can also subtract the four public outer-pad state words from the claimed chain code before evaluating the private circuit. This moves four additional additions out of the circuit.

Z3 checked the tail for arbitrary incoming state and schedule words. Both predicates matched HMAC-SHA512 on 32 deterministic seeds, and all 128 single-word changes to the claimed chain codes failed. These counts describe the specified arithmetic. Serialized proof bytes and verifier time for the pruned circuit await a native measurement.
'''
    encoded = note.encode('utf-8')
    if MARKER.encode() in before:
        require(before.count(MARKER.encode()) == 1 and encoded in before, 'existing archival entry differs')
        candidate = before
    else:
        candidate = before.rstrip(b'\r\n') + b'\n\n' + encoded
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        # Keep the candidate beside the source so relative Typst imports keep their base.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            staged = Path(handle.name)
            handle.write(candidate)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(directory) / 'check.pdf')], cwd=ROOT, check=True)
            if update and candidate != before:
                require(DRAFT.read_bytes() == before, 'archival draft changed during compilation')
                os.chmod(staged, stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'typeset and recorded' if update else 'typeset'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    proofs = solver_checks()
    fixtures = hmac_fixtures()
    replay = repository_replay()
    result = {'z3': proofs, 'hmac': fixtures, 'repository_replay': replay, 'scope': 'Outer master-HMAC arithmetic. Native pruned proof size, latency and output ownership remain open.'}
    result['archive'] = archive(args.update_archive, fixtures)
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
