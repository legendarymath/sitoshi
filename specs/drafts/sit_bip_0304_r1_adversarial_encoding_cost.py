#!/usr/bin/env python3
'''SIT-BIP-0304 R1: adversarial encoding cost for FE-1 first disclosures (leaf 0xc4).

Turn 1075 priced FE-1 from Turn 1069's honest-key timing. R1 asks whether a
witness shaped to maximise verifier work can push FE-1 CPU above its weight.

Witness-dependent work in the FE-1 verifier (FE-1.2 V1-V5):
  W1 unary bits of s2. The signature field is fixed at 625 bytes, so at most
     625*8 - 512*9 = 392 extra unary bits exist, and they add no weight.
  W2 unary bits of s1. Every 8 extra bits add one witness byte (1 WU).
  W3 zero slots of NTT(s2). Each removes one field division and adds 2 bytes.
  W4 HashToPoint needing more than 1,280 XOF bytes. For one salt the
     probability is P(Bin(640, 5q/2^16) < 512), about 2^-98. That is NOT
     negligible against a salt-grinding attacker, so R1 prices it rather than
     dismissing it. A second doubling (fewer than 512 accepted words out of 1,280)
     is checked below to be < 2^-128, so the worst case to price is exactly one
     re-derivation with a 2,560-byte SHAKE256 output plus a 1,280-word rejection scan.
Everything else is fixed size: two forward NTTs, 512 divisions and SHA-256 over 897 bytes.

Normative text
  R1.1 r_FE in FE-1.5 is the largest paired ratio, over profiles P0 (honest
       liboqs signatures), P1 (W1 maximal, minimum-weight s1) and P2 (W1 maximal,
       W2 maximal under the norm bound), of FE-1 verification CPU to a stock
       liboqs check of an honest key on the same pinned core, plus the measured
       worst-case W4 extension cost expressed in stock checks.
  R1.2 If ceil(r_FE * K) <= 1,483 WU (the smallest legal FE-1 input), the FE-1.5
       charge equals weight for every legal input. Otherwise
       charge = max(weight, ceil(r_FE * K)).
  R1.3 Every legal FE-1 operand with an empty tail weighs less than an FD-1
       disclosure. This is checked below against the exact norm-bounded maximum.

Threat model. P1 and P2 choose (s1, s2) first and then define the key as
h = NTT^-1((NTT(c) - NTT(s1)) / NTT(s2)). liboqs must accept each crafted vector
as a stock Falcon signature for that key, and this script checks it does. A real
spender must commit to the key before the sighash exists, so cannot do this;
the profiles over-approximate attacker control. W3 only removes work. W4 is
charged as if the attacker always obtains one extension.
Scope: one pinned core, T1069's native C verifier, stand-in messages. No block
replay or Bitcoin Core relay test.
'''
import ctypes as ct
import hashlib
import heapq
import importlib.util
import json
import math
import os
import random
import statistics
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FE1 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_falcon_evaluation_committed_key.py'
T1060 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_21_fd1_falcon_key_frame.py'
T1069 = ROOT / 'implementation' / 'consensus' / 'falcon_eval_commitment_cost.py'
T1032_DATA = ROOT / 'benchmarks' / 'falcon_first_disclosure_radix.json'
SCHEME = 'Falcon-padded-512'
Q, N = 12289, 512
NORM_BOUND = 34034726
S2_FIELD_BITS = 625 * 8
S2_FREE_UNARY = S2_FIELD_BITS - 9 * N
FD1_FRAME, FD1_INPUT_WU = 874, 1780
XOF_BASE = 1280
KEYS, REPEATS, PASSES, SEED = 16, 8, 24, 1076


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


def unary_bits(vals):
    return sum(abs(v) // 128 for v in vals)


def log2_binom_lower_tail(n, need, p):
    '''log2 P(Bin(n, p) < need), via a log-sum-exp over the exact pmf terms.'''
    lp, lq = math.log(p), math.log(1 - p)
    terms = [math.lgamma(n + 1) - math.lgamma(j + 1) - math.lgamma(n - j + 1) + j * lp + (n - j) * lq
             for j in range(need)]
    mx = max(terms)
    return (mx + math.log(sum(math.exp(t - mx) for t in terms))) / math.log(2)


def greedy_unary(base, budget, cap):
    '''Maximise unary bits subject to sum of squares <= budget. Costs are separable and convex, so greedy is optimal.'''
    k = [0] * len(base)
    spent = sum(v * v for v in base)
    heap = [(128 * 128 - base[i] * base[i], i) for i in range(len(base))]
    heapq.heapify(heap)
    added = 0
    while heap and (cap is None or added < cap):
        d, i = heapq.heappop(heap)
        if spent + d > budget:
            break
        k[i] += 1
        spent += d
        added += 1
        if k[i] < 48:
            heapq.heappush(heap, ((128 * (k[i] + 1)) ** 2 - (128 * k[i]) ** 2, i))
    return k, spent


def interpolate_matrix(fe):
    ninv = pow(N, Q - 2, Q)
    rinv = [pow(r, Q - 2, Q) for r in fe.ROOTS]
    m = np.empty((N, N), dtype=np.int64)
    row = [1] * N
    for i in range(N):
        m[i] = row
        row = [a * b % Q for a, b in zip(row, rinv)]
    return m, ninv


def craft(fe, rng, profile, m, ninv, verifier):
    while True:
        s2 = [rng.choice((-2, -1, 1, 2)) for _ in range(N)]
        for i in rng.sample(range(N), S2_FREE_UNARY):
            s2[i] = rng.choice((-128, 128))
        eb = fe.evals(s2)
        if all(eb):
            break
    base = [rng.choice((-2, -1, 1, 2)) for _ in range(N)]
    budget = NORM_BOUND - sum(v * v for v in s2)
    k, spent = greedy_unary(base, budget, 0 if profile == 'P1' else None)
    s1 = [rng.choice((-1, 1)) * 128 * k[i] if k[i] else base[i] for i in range(N)]
    require(sum(v * v for v in s1) == spent and spent <= budget, 'norm accounting')
    salt, msg = rng.randbytes(40), rng.randbytes(32)
    enc2 = fe.encode_signed(s2)
    require(len(enc2) == 625, 's2 must fill the 625-byte signature field')
    sig = bytes([0x39]) + salt + enc2
    op = bytes([0xd1]) + fe.encode_signed(s1)
    c = fe.hash_to_point(salt, msg)
    ea = fe.evals([ci - si for ci, si in zip(c, s1)])
    e = [x * fe.INV[y] % Q for x, y in zip(ea, eb)]
    com = fe.eval_commitment(e)
    require(fe.fe1_verify(com, msg, sig, op) == e, 'normative FE-1 must accept crafted ' + profile)
    h = [int(v) * ninv % Q for v in (m @ np.array(e, dtype=np.int64)) % Q]
    require(fe.evals(h) == e, 'interpolation round trip')
    pk = bytes([0x09]) + fe.pack14(h)
    stock_ok = bool(verifier.verify(msg, sig, pk))
    row = {'msg': msg.hex(), 'sig': sig.hex(), 'pk': pk.hex(), 'coeff': hashlib.sha256(pk).hexdigest(),
           'eval': com.hex(), 'op': op.hex()}
    st = {'s1_unary': unary_bits(s1), 's2_unary': unary_bits(s2), 'op_bytes': len(op),
          'norm': spent + sum(v * v for v in s2), 'stock_accepts': stock_ok}
    return row, st


def time_extension():
    '''Worst-pass per-call CPU of one W4 extension: SHAKE256 to 2*XOF_BASE bytes plus a rejection scan.
    Python/numpy call overhead is included, so this over-estimates the native cost (conservative).'''
    rng = random.Random(SEED + 2)
    inputs = [rng.randbytes(72) for _ in range(256)]
    per_call = []
    for _ in range(PASSES):
        t = time.thread_time_ns()
        got = 0
        for x in inputs:
            w = np.frombuffer(hashlib.shake_256(x).digest(2 * XOF_BASE), dtype='>u2')
            v = w[w < 5 * Q] % Q
            got += min(int(v.size), N)
        el = time.thread_time_ns() - t
        require(el > 0 and got == N * len(inputs), 'extension timing sanity')
        per_call.append(el / len(inputs))
    return max(per_call), statistics.median(per_call)


def solve(*cs):
    s = z3.Solver()
    s.set('timeout', 60000)
    s.add(*cs)
    return str(s.check())


def qr(fr):
    return z3.Q(fr.numerator, fr.denominator)


def main():
    t0 = time.time()
    fe = load(FE1, 'fe1')
    fd1 = load(T1060, 'r6_21')
    t69 = load(T1069, 't1069')
    require(fe.Q == Q and fe.N == N and fe.NORM_BOUND == NORM_BOUND and t69.PSI == fe.PSI, 'parameter drift')
    require(S2_FREE_UNARY == 392, 's2 free unary bits')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})

    def input_wu(n):
        return (fd1.STRIPPED_INPUT_WU + 1 + fd1.cs_len(fd1.SIG_BYTES) + fd1.SIG_BYTES
                + fd1.cs_len(n) + n + 1 + fd1.SCRIPT_B + 1 + fd1.CONTROL_B)

    require(input_wu(FD1_FRAME) == FD1_INPUT_WU, 'FD-1 weight drift')
    BLOCK, H, FLOOR = fd1.BLOCK_WU, fd1.H_FALCON, fd1.FLOOR_WU
    budget = F(12, 10) * H
    K = F(BLOCK) / budget
    require(math.ceil(K) == FLOOR, 'R6.5 Falcon constant drift')
    op_floor = 1 + (N * 9 + 7) // 8
    w_floor = input_wu(op_floor)

    kmax, _ = greedy_unary([0] * N, NORM_BOUND - 1, None)
    max_bits = 9 * N + sum(kmax)
    max_op = 1 + (max_bits + 7) // 8
    max_wu = input_wu(max_op)
    require(max_wu < FD1_INPUT_WU, 'R1.3: tail-free FE-1 must weigh less than FD-1')

    # W4: one extension is grindable (about 2^-98 per salt), so it is priced below.
    # A second doubling must be negligible, so at most one extension needs pricing.
    p_acc = 5 * Q / 65536
    words = XOF_BASE // 2
    log2_ext1 = log2_binom_lower_tail(words, N, p_acc)
    log2_ext2 = log2_binom_lower_tail(2 * words, N, p_acc)
    require(log2_ext2 < -128, 'HashToPoint second doubling must be ungrindable')
    require(log2_ext1 > log2_ext2, 'extension tail monotonicity')

    rng = random.Random(SEED)
    m, ninv = interpolate_matrix(fe)
    honest, p1, p2 = [], [], []
    stats = {'P1': [], 'P2': []}
    with oqs.Signature(SCHEME) as signer, oqs.Signature(SCHEME) as verifier:
        for i in range(KEYS):
            pk = signer.generate_keypair()
            msg = hashlib.sha256(b'SIT-BIP-0304 R1 honest' + i.to_bytes(4, 'big')).digest()
            sig = signer.sign(msg)
            require(signer.verify(msg, sig, pk), 'stock honest verify')
            honest.append(t69.fixture(pk, msg, sig))
            for name, bucket in (('P1', p1), ('P2', p2)):
                row, st = craft(fe, rng, name, m, ninv, verifier)
                bucket.append(row)
                stats[name].append(st)
    for name in stats:
        require(all(s['stock_accepts'] for s in stats[name]), 'FE-1.3: liboqs must accept every crafted ' + name)
        require(all(s['norm'] <= NORM_BOUND for s in stats[name]), 'norm bound ' + name)
    require(all(s['op_bytes'] == op_floor for s in stats['P1']), 'P1 operands are minimum weight')
    require(all(s['s2_unary'] == S2_FREE_UNARY for n in stats for s in stats[n]), 'all free s2 bits used')

    oqslib, _ = t69.already_loaded_oqs()
    stock = ct.cast(oqslib.OQS_SIG_verify, ct.c_void_p)
    alg = oqslib.OQS_SIG_new(SCHEME.encode())
    require(alg, 'native Falcon backend')
    samples = {}
    try:
        with tempfile.TemporaryDirectory() as tmp:
            lib = t69.native_library(Path(tmp))
            r0, r1, r2 = (t69.as_native(r) for r in (honest, p1, p2))
            modes = {'std_honest': (r0, 0), 'fe_honest': (r0, 2), 'fe_P1': (r1, 2), 'fe_P2': (r2, 2), 'std_P2': (r2, 0)}
            for name, (recs, mode) in modes.items():
                require(lib.batch(recs, KEYS, 1, mode, alg, stock) == KEYS, 'all records valid: ' + name)
            for recs in (r1, r2):
                recs[0].eval[0] ^= 1
                require(lib.batch(ct.byref(recs[0]), 1, 1, 2, alg, stock) == 0, 'flipped commitment rejected')
                recs[0].eval[0] ^= 1
                recs[0].op[1] ^= 0x80
                require(lib.batch(ct.byref(recs[0]), 1, 1, 2, alg, stock) == 0, 'flipped s1 sign rejected')
                recs[0].op[1] ^= 0x80
                require(lib.batch(ct.byref(recs[0]), 1, 1, 2, alg, stock) == 1, 'restored record accepted')
            names = list(modes)
            samples = {k: [] for k in names}
            order_rng = random.Random(SEED + 1)
            for _ in range(PASSES):
                order = names[:]
                order_rng.shuffle(order)
                for name in order:
                    recs, mode = modes[name]
                    t = time.thread_time_ns()
                    cnt = lib.batch(recs, KEYS, REPEATS, mode, alg, stock)
                    el = time.thread_time_ns() - t
                    require(cnt == KEYS * REPEATS and el > 0, 'timed pass ' + name)
                    samples[name].append(el)
    finally:
        oqslib.OQS_SIG_free(alg)

    ext_ns_worst, ext_ns_median = time_extension()

    med = statistics.median
    per_us = {k: med(v) / (KEYS * REPEATS * 1000) for k, v in samples.items()}
    std_ns = med(samples['std_honest']) / (KEYS * REPEATS)
    require(std_ns > 0, 'stock check time')
    r_ext = ext_ns_worst / std_ns

    def paired(a, b):
        return [x / y for x, y in zip(samples[a], samples[b])]

    ratios = {k: paired(k, 'std_honest') for k in ('fe_honest', 'fe_P1', 'fe_P2', 'std_P2')}
    r_fe_base = max(max(ratios[k]) for k in ('fe_honest', 'fe_P1', 'fe_P2'))
    r_fe = r_fe_base + r_ext
    cpu_charge = math.ceil(F(r_fe) * K)
    weight_bound = cpu_charge <= w_floor
    w_cap = max(w_floor, cpu_charge)

    if T1032_DATA.exists():
        d = json.loads(T1032_DATA.read_text())['profiles']
        base = F(d['standard']['median_cpu_ns_per_payment'])
        extra = F(d['radix_stream32']['median_paired_extra_cpu_ns_per_payment'])
    else:
        base, extra = F(37813.6328125), F(1570.4453125)
    r_fd1 = (base + extra) / base

    a, b, c = z3.Ints('n_fd1 n_fe n_ref')
    r, w = z3.Real('r'), z3.Int('w')
    cap = [a >= 0, b >= 0, c >= 0, FD1_INPUT_WU * a + w_cap * b + FLOOR * c <= BLOCK]

    def load_expr(rfe):
        return z3.ToReal(a) * qr(r_fd1) + z3.ToReal(b) * rfe + z3.ToReal(c)

    zr = {
        'adversarial_gate_exceeds_weight': solve(r >= 0, r <= qr(F(r_fe)), w >= w_floor, r * qr(K) > z3.ToReal(w)),
        'mixed_block_over_budget': solve(*cap, load_expr(qr(F(r_fe))) > qr(budget)),
        'mixed_block_control_above_cap': solve(*cap, load_expr(qr(F(w_cap) / K + F(1, 20))) > qr(budget)),
    }
    want = {'adversarial_gate_exceeds_weight': 'unsat' if weight_bound else 'sat',
            'mixed_block_over_budget': 'unsat', 'mixed_block_control_above_cap': 'sat'}
    require(zr == want, 'z3 results ' + json.dumps(zr))

    def describe(v):
        return {'min': round(min(v), 4), 'median': round(med(v), 4), 'max': round(max(v), 4)}

    prof = {}
    for name in ('P1', 'P2'):
        ops = [s['op_bytes'] for s in stats[name]]
        prof[name] = {'operand_bytes_min_max': [min(ops), max(ops)],
                      'input_wu_min_max': [input_wu(min(ops)), input_wu(max(ops))],
                      's1_unary_median': med([s['s1_unary'] for s in stats[name]]),
                      's2_unary': S2_FREE_UNARY,
                      'stock_liboqs_accepts': sum(s['stock_accepts'] for s in stats[name])}
    hops = [len(bytes.fromhex(x['op'])) for x in honest]
    prof['P0'] = {'operand_bytes_min_max': [min(hops), max(hops)],
                  'input_wu_min_max': [input_wu(min(hops)), input_wu(max(hops))]}

    out = {
        'status': 'PASS',
        'rule': 'SIT-BIP-0304 R1: r_FE = max paired FE-1/stock CPU ratio over honest, P1 (free s2 decode bits at minimum weight) and P2 (maximum decode bits under the norm bound), plus one worst-case HashToPoint extension; charge = weight iff ceil(r_FE*K) <= 1483 WU',
        'imports': {'fe1_sha256': sha(FE1), 't1060_sha256': sha(T1060), 't1069_sha256': sha(T1069)},
        'core': core, 'keys_per_profile': KEYS, 'repeats': REPEATS, 'passes': PASSES,
        'profiles': prof,
        'cpu_us_per_input_median': {k: round(v, 3) for k, v in per_us.items()},
        'paired_over_std_honest': {k: describe(v) for k, v in ratios.items()},
        'fe_P2_over_std_P2_median': round(med(paired('fe_P2', 'std_P2')), 4),
        'decode_overhead_us_P2_vs_honest': round(per_us['fe_P2'] - per_us['fe_honest'], 3),
        'w4_hash_extension': {
            'log2_p_extension_per_salt': round(log2_ext1, 2),
            'log2_p_second_doubling_per_salt': round(log2_ext2, 2),
            'treated_as': 'grindable: always charged once',
            'extension_xof_bytes': 2 * XOF_BASE,
            'extension_us_worst_pass': round(ext_ns_worst / 1000, 3),
            'extension_us_median_pass': round(ext_ns_median / 1000, 3),
            'r_ext_stock_checks': round(r_ext, 4),
        },
        'gate': {'r_fe_without_w4': round(r_fe_base, 4), 'r_fe': round(r_fe, 4),
                 'K_wu_per_standard_check': round(float(K), 4),
                 'cpu_charge_wu': cpu_charge, 'min_legal_input_wu': w_floor,
                 'weight_bound_ratio_limit': round(float(F(w_floor) / K), 4),
                 'charge_equals_weight': weight_bound,
                 'charge_rule': 'weight' if weight_bound else 'max(weight, %d)' % cpu_charge,
                 'per_input_cap_wu_in_z3': w_cap},
        'r1_3': {'max_tail_free_operand_bytes': max_op, 'max_tail_free_input_wu': max_wu,
                 'fd1_input_wu': FD1_INPUT_WU},
        'r_fd1': round(float(r_fd1), 4),
        'z3': zr,
        'elapsed_s': round(time.time() - t0, 1),
    }
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
