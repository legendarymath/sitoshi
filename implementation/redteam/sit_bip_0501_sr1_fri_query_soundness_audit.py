'''Red-Team audit of SR-1 Booleanity FRI (Turns 1163 and 1166).

Checks query soundness, the rate mismatch between the two fixtures, and serialized bytes at secure query counts.
Soundness arithmetic is exact. Bytes come from honest re-commitment with the unmodified Turn 1163 prover and verifier.
'''
import hashlib
import importlib.util
import json
import math
import statistics
import sys
import time
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
SRC_1163 = ROOT / 'implementation' / 'crypto' / 'sr1_fri_boolean_trace_openings.py'
SRC_1166 = ROOT / 'implementation' / 'formal' / 'release_sr1_quadratic_fold_selector_z3.py'
BUDGET = 29999
CLASSICAL = 128
QUANTUM = 112
# Fiat-Shamir transcript grinding: Grover gives a quadratic speedup (same convention as Turn 1146).
GROVER = 2 * QUANTUM
HONEST_Q = (32, 75, 150)
SWEEP_Q = (32, 43, 64, 75, 86, 112, 150)
START = time.time()


def log(msg):
    print(f'[sr1fri {time.time() - START:7.2f}s] {msg}', file=sys.stderr, flush=True)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def min_queries(num, den, scale, target):
    # Smallest q with (num/den)**(q/scale) <= 2**-target, using exact integers.
    q = 1
    while num ** q * 2 ** (scale * target) > den ** q:
        q += 1
    return q


def regimes(blowup):
    rho = Fraction(1, blowup)
    unique = (1 + rho) / 2
    return {
        'conjectured_list_decoding': (rho.numerator, rho.denominator, 1),
        'johnson_proven': (rho.numerator, rho.denominator, 2),
        'unique_decoding_proven': (unique.numerator, unique.denominator, 1),
    }


def soundness_table(blowup, q):
    table = {}
    for name, (num, den, scale) in regimes(blowup).items():
        b = round(q * math.log2(den / num) / scale, 3)
        table[name] = {
            'classical_bits': b,
            'quantum_bits_grover': round(b / 2, 3),
            'queries_for_128_classical': min_queries(num, den, scale, CLASSICAL),
            'queries_for_112_quantum': min_queries(num, den, scale, GROVER),
        }
    return table


def z3_checks():
    q = z3.Int('q')
    out = {}
    # Each case is (bits per query) * q >= target, scaled to integers.
    cases = [
        ('rate8_conjectured', 3, GROVER, (1, 8, 1)),
        ('rate8_johnson', 3, 2 * GROVER, (1, 8, 2)),
        ('rate4_conjectured', 2, GROVER, (1, 4, 1)),
        ('rate4_johnson', 1, GROVER, (1, 4, 2)),
    ]
    for label, coef, need, exact in cases:
        qmin = -(-need // coef)
        require(qmin == min_queries(*exact, GROVER), label + ' exact cross-check')
        s = z3.Solver()
        s.add(coef * q >= need, q < qmin, q >= 1)
        below = str(s.check())
        s = z3.Solver()
        s.add(coef * q >= need, q == qmin)
        at = str(s.check())
        require(below == 'unsat' and at == 'sat', label + ' z3')
        out[label] = {'min_queries_112_quantum': qmin, 'fewer_queries_reach_target': below, 'min_queries_reach_target': at}
    s = z3.Solver()
    s.add(q == 32, 3 * q >= GROVER)
    out['q32_rate8_conjectured_reaches_112_quantum'] = str(s.check())
    s = z3.Solver()
    s.add(q == 32, 3 * q >= CLASSICAL)
    out['q32_rate8_conjectured_reaches_128_classical'] = str(s.check())
    s = z3.Solver()
    s.add(q == 32, 3 * q >= 2 * CLASSICAL)
    out['q32_rate8_johnson_reaches_128_classical'] = str(s.check())
    s = z3.Solver()
    s.add(q == 32, 2 * q >= CLASSICAL)
    out['q32_rate4_conjectured_reaches_128_classical'] = str(s.check())
    for key in ('q32_rate8_conjectured_reaches_112_quantum', 'q32_rate8_conjectured_reaches_128_classical', 'q32_rate8_johnson_reaches_128_classical', 'q32_rate4_conjectured_reaches_128_classical'):
        require(out[key] == 'unsat', key)
    return out


def layer0_collisions(mod, n, q, trials):
    mod.QUERIES = q
    stride = mod.RATE * n // 4
    short = 0
    fewest = q
    for t in range(trials):
        state = hashlib.sha256(b'redteam-collide' + t.to_bytes(4, 'little')).digest()
        rows = len({p % stride for p in mod.positions(state, mod.RATE * n)})
        short += rows < q
        fewest = min(fewest, rows)
    return {
        'trials': trials, 'queries': q, 'layer0_rows': stride,
        'transcripts_losing_a_query': short, 'fraction': round(short / trials, 5),
        'fewest_distinct_layer0_rows': fewest,
        'birthday_estimate': round(1 - math.exp(-q * (q - 1) / 2 / stride), 5),
    }


def honest(mod, values, n, q):
    mod.QUERIES = q
    t0 = time.thread_time_ns()
    inst = mod.commit(values)
    commit_ns = time.thread_time_ns() - t0
    wire, parts = mod.serialize(inst, True)
    root = inst[0][0][1][-1][0]
    t0 = time.thread_time_ns()
    mod.verify(wire, n, root, True)
    verify_ns = time.thread_time_ns() - t0
    rejected = None
    try:
        mod.verify(wire[:-1] + bytes([wire[-1] ^ 1]), n, root, True)
    except ValueError as error:
        rejected = str(error)
    require(rejected is not None, 'tampered proof accepted')
    report = {
        'queries': q, 'bytes': len(wire), 'parts_bytes': parts,
        'over_budget_bytes': len(wire) - BUDGET, 'budget_multiple': round(len(wire) / BUDGET, 3),
        'commit_thread_ms': round(commit_ns / 1e6, 1), 'verify_thread_ms': round(verify_ns / 1e6, 1),
        'tamper_rejected': rejected, 'sha256': hashlib.sha256(wire).hexdigest(),
    }
    return report, inst


def resampled(mod, inst, n, q, samples):
    layers, rem, _ = inst
    mod.QUERIES = q
    sizes = []
    for s in range(samples):
        state = hashlib.sha256(b'redteam-bytes' + q.to_bytes(2, 'little') + s.to_bytes(2, 'little')).digest()
        pos = mod.positions(state, mod.RATE * n)
        sizes.append(len(mod.serialize((layers, rem, pos), True)[0]))
    return {'samples': samples, 'min': min(sizes), 'median': statistics.median(sizes), 'max': max(sizes)}


def blowup_1166(m):
    p, size = m.P, m.N
    require(pow(m.OMEGA, 4 * size, p) == 1 and pow(m.OMEGA, 2 * size, p) != 1, 'Turn 1166 domain order')
    # trace_coset interpolates N bits and evaluates on 4N points.
    return 4


def main():
    m1163 = load(SRC_1163, 'sr1_fri_1163')
    m1166 = load(SRC_1166, 'sr1_fold_1166')
    base_q = m1163.QUERIES
    require(base_q == 32 and m1166.QUERIES == 32, 'fixture query counts')
    b1163 = m1163.RATE
    b1166 = blowup_1166(m1166)
    require(b1163 == 8, 'Turn 1163 blowup')
    log(f'blowups: T1163={b1163} T1166={b1166}; queries 32 each; no grinding field in either transcript')

    z3_out = z3_checks()
    log('z3 query bounds done')

    seed = hashlib.sha512(m1163.DOMAIN + b'public fixture').digest()
    coords, mac = m1163.hmac_trace(seed)
    n = 1 << (len(coords) - 1).bit_length()
    values = list(coords) + [0] * (n - len(coords))

    runs, inst32 = {}, None
    for q in HONEST_Q:
        report, inst = honest(m1163, values, n, q)
        runs[str(q)] = report
        if q == 32:
            inst32 = inst
        log(f'honest q={q}: {report[chr(98) + chr(121) + chr(116) + chr(101) + chr(115)]} B, verify {report[chr(118) + chr(101) + chr(114) + chr(105) + chr(102) + chr(121) + chr(95) + chr(116) + chr(104) + chr(114) + chr(101) + chr(97) + chr(100) + chr(95) + chr(109) + chr(115)]} ms')
    sweep = {str(q): resampled(m1163, inst32, n, q, 8) for q in SWEEP_Q}
    collide = layer0_collisions(m1163, n, 32, 20000)
    m1163.QUERIES = base_q
    log('byte sweep and collision sampling done')

    t1163 = soundness_table(b1163, 32)
    t1166 = soundness_table(b1166, 32)
    conj = t1163['conjectured_list_decoding']
    john = t1163['johnson_proven']
    secure_conj = runs['75']['bytes']
    secure_john = runs['150']['bytes']
    blockers = [
        f'SR1-F1: Turn 1163 FRI (rate 1/8, 32 queries, no grinding) reaches at most {conj[chr(99)+chr(108)+chr(97)+chr(115)+chr(115)+chr(105)+chr(99)+chr(97)+chr(108)+chr(95)+chr(98)+chr(105)+chr(116)+chr(115)]}-bit classical under the conjectured bound and {john[chr(99)+chr(108)+chr(97)+chr(115)+chr(115)+chr(105)+chr(99)+chr(97)+chr(108)+chr(95)+chr(98)+chr(105)+chr(116)+chr(115)]}-bit under the proven Johnson bound; halve both for Grover.',
        f'SR1-F2: 112-bit quantum needs 75 queries (conjectured) or 150 (Johnson). Measured Booleanity-only proof: {secure_conj} B and {secure_john} B against the {BUDGET} B budget.',
        'SR1-F3: Turn 1166 measures its selector saving at rate 1/4 (4N domain), not Turn 1163 rate 1/8; re-measure at the shipped rate and query count.',
        'SR1-F4: no proof-of-work grinding parameter is bound into either transcript; any grinding credit must be specified and counted at half value against a quantum prover.',
    ]
    result = {
        'status': 'PASS',
        'spec': 'SIT-BIP-0501 SR-1 Booleanity FRI (Turns 1163, 1166): Red-Team query-soundness audit',
        'sources': {'turn_1163': sha(SRC_1163), 'turn_1166': sha(SRC_1166), 'self': sha(Path(__file__))},
        'fixture_hmac': mac.hex(), 'trace_coordinates': len(coords), 'padded_n': n,
        'blowup': {'turn_1163': b1163, 'turn_1166': b1166, 'match': b1163 == b1166},
        'soundness_at_32_queries': {'turn_1163_rate_1_8': t1163, 'turn_1166_rate_1_4': t1166},
        'z3': z3_out, 'z3_version': z3.get_version_string(),
        'honest_recommit_and_verify': runs,
        'resampled_position_bytes': sweep,
        'layer0_query_collisions': collide,
        'budget_bytes': BUDGET,
        'blockers': blockers,
        'scope': 'Booleanity component only; HMAC transitions, privacy, spend binding and other SR-1 parts add bytes. Quantum bits use the Grover-halving convention for Fiat-Shamir grinding. Johnson bits ignore the small proximity-parameter loss, so true proven security is slightly lower. Python thread timings, one host.',
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    print(f'PASS: SR-1 FRI 32 queries = {conj[chr(113)+chr(117)+chr(97)+chr(110)+chr(116)+chr(117)+chr(109)+chr(95)+chr(98)+chr(105)+chr(116)+chr(115)+chr(95)+chr(103)+chr(114)+chr(111)+chr(118)+chr(101)+chr(114)]}-bit quantum (conjectured); 112q needs 75/150 queries -> {secure_conj}/{secure_john} B vs {BUDGET} B; T1166 rate 1/{b1166} vs T1163 1/{b1163}')


if __name__ == '__main__':
    main()
