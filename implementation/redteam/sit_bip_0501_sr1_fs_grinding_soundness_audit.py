#!/usr/bin/env python3
"""Red-Team audit: Fiat-Shamir grinding soundness of SIT-BIP-0501 SR-1.

Target: implementation/consensus/sr1_master_hmac_public_last_round.py (Turn 1093),
loaded unchanged. It is a three-party ZKBoo-style proof of
HMAC-SHA512('Bitcoin seed', seed64) == digest. Each repetition opens two of three
parties, so a prover without the seed survives a repetition with probability 2/3.

Attack (no seed knowledge):
  1. Pick an arbitrary fake seed. Treat the outputs of the last K AND gates as free
     variables; the circuit output is then affine over GF(2) in them. Solve for
     gate values that make the output equal the victim's (public) target.
  2. Run the 3-party MPC on the fake seed. In each repetition one 'deviating'
     party adds the fault (true AND ^ wanted) to its AND shares. The opened pair is
     consistent unless the deviator is the fully recomputed party p, i.e. with
     probability 2/3 per repetition.
  3. Build a pool of candidate repetitions and grind the Fiat-Shamir challenge by
     re-selecting candidates until no repetition opens its deviator as p.
  4. The unmodified verify() must accept the forged proof at reduced R.

Then: exact integer thresholds for 2^-128 / 2^-224 / 2^-256 soundness error and
honest proof bytes + verify CPU at R = 224, 384, 440.
"""
import hashlib
import hmac
import importlib.util
import json
import math
import multiprocessing as mp
import os
import random
import secrets
import statistics
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation/consensus/sr1_master_hmac_public_last_round.py'
T0 = time.time()
POOL_LANES = 256
REQUIRED_R = (16, 24, 32)
BEST_EFFORT_R = (40,)
HONEST_R = (224, 384, 440)
PROFILE = 1  # public_last_round, the smaller SR-1 profile


def log(msg):
    print(f'[sr1-fs {time.time() - T0:7.2f}s] {msg}', file=sys.stderr, flush=True)


def require(ok, msg):
    if not ok:
        print('FAIL: ' + msg, flush=True)
        raise SystemExit(1)


def sha_file(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


SRC_SHA_BEFORE = sha_file(TARGET)
_spec = importlib.util.spec_from_file_location('sr1_t1093_target', TARGET)
M = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(M)
require(M.ROUNDS == 224, 'target no longer uses 224 repetitions')


def set_rounds(r):
    require(r % 8 == 0, 'repetition count must be a multiple of 8 for this encoding')
    M.ROUNDS = r
    M.WIDTH = r // 8
    M.LANES = (1 << r) - 1


def gate_count(profile):
    c = M.Gates('count')
    M.circuit(c, [(0,)] * 512, profile)
    return c.count


# ---------------------------------------------------------------- step 1: GF(2) fault solve
class Sym(M.Gates):
    """Wire = 1-tuple bitmask: bit0 constant, bit k+1 = free AND output k."""

    def __init__(self, start):
        super().__init__('sym')
        self.start = start

    def and_bit(self, a, b):
        if isinstance(a, int):
            return b if a else 0
        if isinstance(b, int):
            return a if b else 0
        i = self.count
        self.count += 1
        if i < self.start:
            require(a[0] in (0, 1) and b[0] in (0, 1), 'symbolic wire before fault window')
            return (a[0] & b[0],)
        return (1 << (i - self.start + 1),)


def solve_faults(fake, digest, profile, gates, K):
    start = gates - K
    M.LANES = 1  # module xor(public 1, wire) then flips only the constant bit
    eng = Sym(start)
    bits = [(b,) for v in M.numbers(fake) for b in M.word(v)]
    out = M.circuit(eng, bits, profile)
    require(eng.count == gates, 'symbolic gate schedule drift')
    expected = M.numbers(M.target(digest, profile))
    basis = {}
    for j, w in enumerate(out):
        for i, bit in enumerate(w):
            want = (expected[j] >> i) & 1
            if isinstance(bit, int):
                require(bit == want, 'public output bit cannot be steered')
                continue
            v, r = bit[0] >> 1, (bit[0] & 1) ^ want
            while v:
                p = v.bit_length() - 1
                if p in basis:
                    v ^= basis[p][0]
                    r ^= basis[p][1]
                else:
                    basis[p] = (v, r)
                    break
            if not v and r:
                return None, len(basis), start
    z = 0
    for p in sorted(basis):
        v, r = basis[p]
        if r ^ ((v & ~(1 << p) & z).bit_count() & 1):
            z |= 1 << p
    return z, len(basis), start


# ---------------------------------------------------------------- step 2: faulted MPC pool
class Faulty(M.Gates):
    def __init__(self, tapes, start, z, devmask):
        super().__init__('prove', tapes)
        self.start, self.z, self.devmask = start, z, devmask

    def and_bit(self, a, b):
        if isinstance(a, int):
            return b if a else 0
        if isinstance(b, int):
            return a if b else 0
        i = self.count
        self.count += 1
        m = [t[i] for t in self.tapes]

        def local(j, k):
            return (a[j] & b[j]) ^ (a[j] & b[k]) ^ (a[k] & b[j]) ^ m[j] ^ m[k]
        out = [local(0, 1), local(1, 2), local(2, 0)]
        if i >= self.start:
            want = M.LANES if (self.z >> (i - self.start)) & 1 else 0
            f = ((a[0] ^ a[1] ^ a[2]) & (b[0] ^ b[1] ^ b[2])) ^ want
            out = [o ^ (f & dm) for o, dm in zip(out, self.devmask)]
        for dest, v in zip(self.log, out):
            dest.append(v)
        return tuple(out)


def build_pool(fake, digest, profile, gates, start, z, P, rng):
    set_rounds(P)
    size = (gates + 7) // 8
    seeds = [[rng.randbytes(32) for _ in range(P)] for _ in range(3)]
    inputs = [[rng.randbytes(64) for _ in range(P)] for _ in range(2)]
    inputs.append([M.bxor(fake, a, b) for a, b in zip(*inputs)])
    dev = [rng.randrange(3) for _ in range(P)]
    devmask = [sum(1 << i for i in range(P) if dev[i] == j) for j in range(3)]
    tapes = [M.columns([hashlib.shake_256(M.DOMAIN + b'tape' + s).digest(size) for s in party], gates)
             for party in seeds]
    eng = Faulty(tapes, start, z, devmask)
    wires = list(zip(*(M.columns([M.swap_words(v) for v in party], 512) for party in inputs)))
    result = M.circuit(eng, wires, profile)
    require(eng.count == gates, 'faulted gate schedule drift')
    outputs = []
    for p in range(3):
        cols = [(M.LANES * bit if isinstance(bit, int) else bit[p]) for w in result for bit in w]
        outputs.append([M.swap_words(row) for row in M.rows_from_columns(cols)])
    views = [M.rows_from_columns(lg) for lg in eng.log]
    expected = M.target(digest, profile)
    hits = sum(M.bxor(*sh) == expected for sh in zip(*outputs))
    require(hits == P, f'faulted MPC hit target in {hits}/{P} lanes')
    commits = [[M.commit(s, x, v) for s, x, v in zip(seeds[p], inputs[p], views[p])] for p in range(3)]
    return {'seeds': seeds, 'inputs': inputs, 'views': views, 'outputs': outputs,
            'commits': commits, 'dev': dev}


# ---------------------------------------------------------------- step 3: grinding
G = {}


def passes(ch, sel, dev):
    idx, counter, R = 0, 0, len(sel)
    while True:
        block = hashlib.sha256(M.DOMAIN + b'open' + ch + counter.to_bytes(4, 'big')).digest()
        for v in block:
            if v < 255:
                if v % 3 == dev[sel[idx]]:
                    return False
                idx += 1
                if idx == R:
                    return True
        counter += 1


def _chunk(args):
    R, seed, n = args
    rng = random.Random(seed)
    dev, blob, head = G['dev'], G['blob'], G['head']
    P = len(dev)
    tries = 0
    while tries < n:
        prefix = rng.sample(range(P), R)[:-1]
        used = set(prefix)
        st = head.copy()
        for c in prefix:
            st.update(blob[c])
        for last in range(P):
            if last in used:
                continue
            s2 = st.copy()
            s2.update(blob[last])
            ch = s2.digest()
            tries += 1
            sel = prefix + [last]
            if passes(ch, sel, dev):
                return sel, ch, tries
            if tries >= n:
                break
    return None, None, tries


def run_grind(R, workers, chunk, time_limit):
    set_rounds(R)
    ctx = mp.get_context('fork')
    total, batch, t = 0, 0, time.time()
    with ctx.Pool(workers) as pl:
        while time.time() - t < time_limit:
            res = pl.map(_chunk, [(R, (R << 40) + batch * workers + k, chunk) for k in range(workers)])
            batch += 1
            total += sum(r[2] for r in res)
            for sel, ch, _ in res:
                if sel is not None:
                    return sel, ch, total, time.time() - t
    return None, None, total, time.time() - t


def serialize(pool, sel, ch, profile):
    chunks = [M.MAGIC, bytes([profile]), ch]
    op = M.openings(ch)
    for i, c in enumerate(sel):
        p = op[i]
        q, h = (p + 1) % 3, (p + 2) % 3
        require(p != pool['dev'][c], 'selected repetition opens its deviator')
        chunks.extend((pool['seeds'][p][c], pool['inputs'][p][c], pool['seeds'][q][c],
                       pool['inputs'][q][c], pool['views'][q][c], pool['commits'][h][c]))
    return b''.join(chunks)


def flip(b, pos):
    return b[:pos] + bytes([b[pos] ^ 1]) + b[pos + 1:]


# ---------------------------------------------------------------- step 4: exact thresholds
LOG2_15 = math.log2(1.5)


def min_reps(bits):
    # smallest R with (2/3)^R <= 2^-bits  <=>  2^(R+bits) <= 3^R (exact integers)
    R = max(1, int(bits / LOG2_15) - 2)
    while (1 << (R + bits)) > 3 ** R:
        R += 1
    require((1 << (R - 1 + bits)) > 3 ** (R - 1), 'threshold not minimal')
    return R


def honest_cost(R, profile, gates):
    set_rounds(R)
    secret = secrets.token_bytes(64)
    digest = hmac.digest(b'Bitcoin seed', secret, 'sha512')
    ctx = hashlib.sha256(b'Sitoshi SR1 red-team honest context').digest()
    t = time.process_time_ns()
    proof = M.prove(secret, digest, ctx, profile, gates)
    prove_ns = time.process_time_ns() - t
    vs = []
    for _ in range(2):
        t = time.process_time_ns()
        ok = M.verify(proof, digest, ctx, profile, gates)
        vs.append(time.process_time_ns() - t)
        require(ok, f'honest proof rejected at R={R}')
    size = (gates + 7) // 8
    require(len(proof) == 37 + R * (224 + size), 'proof length formula drift')
    return {'repetitions': R, 'proof_bytes': len(proof), 'prove_cpu_ms': round(prove_ns / 1e6, 1),
            'median_verify_cpu_ms': round(statistics.median(vs) / 1e6, 1)}


def main():
    workers = max(1, min(32, len(os.sched_getaffinity(0))))
    gates = gate_count(PROFILE)
    size = (gates + 7) // 8
    log(f'profile {PROFILE}: {gates} AND gates, {size} view bytes per repetition, {workers} workers')

    # Victim: only the public digest leaves this function.
    def victim_digest():
        return hmac.digest(b'Bitcoin seed', secrets.token_bytes(64), 'sha512')
    digest = victim_digest()
    context = hashlib.sha256(b'Sitoshi SR1 red-team forged spend context').digest()
    rng = random.Random(0x5121)
    fake = rng.randbytes(64)
    require(hmac.digest(b'Bitcoin seed', fake, 'sha512') != digest, 'fake seed equals victim')

    K, z = 4096, None
    while True:
        K = min(K, gates)
        z, rank, start = solve_faults(fake, digest, PROFILE, gates, K)
        log(f'fault window K={K}: rank {rank}/512, solvable={z is not None}')
        if z is not None or K == gates:
            break
        K *= 2
    require(z is not None, 'no fault assignment reaches the target')

    pool = build_pool(fake, digest, PROFILE, gates, start, z, POOL_LANES, rng)
    log(f'pool of {POOL_LANES} faulted repetitions built; every lane reconstructs the victim target')
    G['dev'] = pool['dev']
    G['blob'] = [b''.join(pool['commits'][p][c] + pool['outputs'][p][c] for p in range(3))
                 for c in range(POOL_LANES)]
    G['head'] = hashlib.sha256(M.DOMAIN + b'challenge' + bytes([PROFILE]) + digest + context)

    forgeries = {}
    for R in REQUIRED_R + BEST_EFFORT_R:
        required = R in REQUIRED_R
        sel, ch, tries, wall = run_grind(R, workers, 20000, 240 if required else 120)
        expected = 1.5 ** R
        row = {'repetitions': R, 'required': required, 'expected_tries': round(expected),
               'tries_spent': tries, 'wall_s': round(wall, 2), 'found': sel is not None}
        if sel is None:
            require(not required, f'no forgery found at R={R} within budget')
            forgeries[str(R)] = row
            log(f'R={R}: not found in {tries} tries (best effort)')
            continue
        set_rounds(R)
        proof = serialize(pool, sel, ch, PROFILE)
        accepted = M.verify(proof, digest, context, PROFILE, gates)
        require(accepted, f'unmodified verifier rejected forged proof at R={R}')
        neg = {'context': M.verify(proof, digest, flip(context, 0), PROFILE, gates),
               'scalar': M.verify(proof, flip(digest, 0), context, PROFILE, gates),
               'hidden_commitment': M.verify(flip(proof, len(proof) - 1), digest, context, PROFILE, gates)}
        require(not any(neg.values()), f'negative control accepted at R={R}: {neg}')
        row.update(proof_bytes=len(proof), proof_sha256=hashlib.sha256(proof).hexdigest(),
                   verify_accepts_forgery=True, negative_controls_rejected=True,
                   tries_over_expected=round(tries / expected, 3))
        forgeries[str(R)] = row
        log(f'R={R}: FORGED in {tries} tries (expected {expected:.0f}), verify() accepted')

    thresholds = {f'{b}_bit_error': min_reps(b) for b in (128, 224, 256)}
    require(thresholds['128_bit_error'] == 219, 'classical 2^-128 threshold should be 219 (Picnic L1)')
    sound = {str(R): {'classical_grinding_bits': round(R * LOG2_15, 2),
                      'grover_qrom_bits': round(R * LOG2_15 / 2, 2),
                      'proof_bytes_formula': 37 + R * (224 + size),
                      'bytes_vs_224': round((37 + R * (224 + size)) / (37 + 224 * (224 + size)), 3)}
             for R in (219, 224, 383, 384, 438, 440)}
    require(sound['224']['grover_qrom_bits'] < 112, 'expected sub-112-bit quantum soundness at R=224')

    set_rounds(224)
    honest = []
    for R in HONEST_R:
        honest.append(honest_cost(R, PROFILE, gates))
        log(f'honest R={R}: {honest[-1]}')

    require(sha_file(TARGET) == SRC_SHA_BEFORE, 'target source changed during audit')
    report = {
        'spec': 'SIT-BIP-0501 SR-1 Fiat-Shamir grinding soundness (blocker SR1-Q1)',
        'status': 'PASS',
        'target': str(TARGET.relative_to(ROOT)),
        'target_sha256': SRC_SHA_BEFORE,
        'profile': PROFILE,
        'and_gates': gates,
        'fault_window_gates': K,
        'fault_rank': rank,
        'pool_repetitions': POOL_LANES,
        'workers': workers,
        'forgeries_without_seed': forgeries,
        'exact_min_repetitions': thresholds,
        'soundness_by_repetitions': sound,
        'honest_cost': honest,
        'red_team_reading': ('A prover who does not know the seed passes each repetition with probability 2/3 '
                             'and can grind the Fiat-Shamir challenge offline. At 224 repetitions the classical work '
                             'is about 2^131, and the QROM Fiat-Shamir bound O(q^2)*eps reduces it to about 2^65.5 '
                             'Grover iterations (2^64 at 219 repetitions). SR-1 targets a quantum adversary, so '
                             'soundness must meet the >=112-bit quantum floor: at least 383 repetitions '
                             '(384 with byte alignment), or a protocol with lower soundness error per repetition.'),
        'scope': ('Soundness of the Turn 1093 Python SR-1 reference only; reduced-R forgeries use the unmodified '
                  'verify(); quantum bits use the generic QROM Fiat-Shamir bound, not a circuit-level Grover cost; '
                  'honest CPU is Python with bit-sliced repetitions.'),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    got = [r for r in forgeries.values() if r['found']]
    print(f"PASS: SR-1 forged without seed at R={','.join(str(r['repetitions']) for r in got)}; "
          f"R=224 gives {sound['224']['classical_grinding_bits']}-bit classical / "
          f"{sound['224']['grover_qrom_bits']}-bit quantum; >=112-bit quantum needs R>={thresholds['224_bit_error']}")


if __name__ == '__main__':
    main()
