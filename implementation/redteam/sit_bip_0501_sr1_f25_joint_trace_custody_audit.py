#!/usr/bin/env python3
'''Red-Team SR1-F25: R7.13c shared-position batching makes one prover hold every owner's BIP-32 seed.

Target: SIT-BIP-0501 R7.15 (frozen for v0.8) and R7.15.1 Annex L (Turn 1474).

R7.13c (still in force under R7.14/R7.15) reads: A single prover proves n statements with one
joint trace tree, where leaf i holds the n rows at position i. R7.15d puts the 30,720 B
per-recovery class at n in [n_min, N_STD]. An SR-1 statement's witness is the 64-byte BIP-32
seed. Rows 0..7 of the seed-bearing SHA-512 block carry the message words W0..W7, which are
the seed itself. A Merkle leaf is a hash of all n rows, so nobody can compute the joint root
without every owner's rows in the clear.

Consequence: a single-seed owner either
  (a) proves alone (n = 1) and pays SHARED + PER bytes, about 8.7x the 30,720 B target, or
  (b) hands the seed to a batch prover, who can then derive every key of that wallet.
(b) is a custodian, which the constitution forbids. R6.3's permissionless aggregator worked
over zero-knowledge inner proofs; R7.13c replaced it with a witness-holding prover and no
witness-locality clause.

This audit
  1. checks the R6/R7.13/R7.14/R7.15 rule text and that no witness-locality clause exists;
  2. builds HMAC-SHA512 traces for n_min owners with a SHA-512 written here (checked against
     hashlib/hmac), forms R7.13c joint leaves, and extracts every owner's seed and BIP-32
     master key from the leaves alone; a 1-bit change in any owner's row changes the root;
  3. reads SHARED/PER/n_min/N_STD live from the frozen R7.15 ledger via R7.15.1 (unmodified);
  4. Z3: a single-seed owner never reaches 30,720 B without >= n_min-1 foreign seeds;
  5. a lower-bound model for the obvious repair (generic 2-party MPC of the joint trace tree).
Fix R7.15e (0 consensus bytes, text only) is reported in the JSON.
'''
import hashlib
import hmac
import importlib.util
import json
import math
import os
import random
import struct
import sys
import time
from fractions import Fraction

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
DRAFTS = os.path.join(ROOT, 'specs', 'drafts')
P_R6 = os.path.join(DRAFTS, 'sit_bip_0501_r6_batch_receipt_floor.py')
P_R713 = os.path.join(DRAFTS, 'sit_bip_0501_r7_13_strict_descriptor_batch_ledger.py')
P_R714 = os.path.join(DRAFTS, 'sit_bip_0501_r7_14_coset_shift_full_oracle_ledger.py')
P_R715 = os.path.join(DRAFTS, 'sit_bip_0501_r7_15_max_ledger_standard_cap_freeze.py')
P_R7151 = os.path.join(DRAFTS, 'sit_bip_0501_r7_15_1_annex_l_batch_amortization.py')
T0 = time.time()
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def log(msg):
    print('[rt-sr1f25 %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr, flush=True)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def read(path):
    with open(path, encoding='utf-8') as fh:
        return fh.read()


# ---- 1. rule text ----
def rule_text():
    t6, t13, t14, t15, t151 = (read(p) for p in (P_R6, P_R713, P_R714, P_R715, P_R7151))
    found = dict(
        r713c_single_prover='A single prover proves n statements' in t13,
        r713c_joint_leaf='leaf i holds the n rows at position i' in t13,
        r714_joint_leaf='joint trace leaf i = the n rows' in t14,
        r715_keeps_r713='R7.13 schema gate' in t15,
        r715_l0_2p19='2^19 oracle' in t15,
        r63_zk_aggregator='zero-knowledge inner proofs may aggregate' in t6,
    )
    for k, v in found.items():
        need(v, 'rule text missing: %s' % k)
    clauses = ('custod', 'same owner', 'own seeds', 'witness-local', 'witness locality', 'must not export')
    hits = sorted({c for c in clauses for t in (t13, t14, t15, t151) if c in t.lower()})
    found['witness_locality_clauses_found'] = hits
    need(not hits, 'a witness-locality clause already exists: %s' % hits)
    return found


# ---- 2. SHA-512 with exposed rows ----
M64 = (1 << 64) - 1


def first_primes(k):
    out, c = [], 2
    while len(out) < k:
        if all(c % p for p in out if p * p <= c):
            out.append(c)
        c += 1
    return out


def icbrt(x):
    lo, hi = 0, 1 << (x.bit_length() // 3 + 2)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid * mid <= x:
            lo = mid
        else:
            hi = mid - 1
    return lo


PRIMES = first_primes(80)
K512 = [icbrt(p << 192) & M64 for p in PRIMES]
H512 = [math.isqrt(p << 128) & M64 for p in PRIMES[:8]]


def rotr(x, n):
    return ((x >> n) | (x << (64 - n))) & M64


def compress(H, block):
    W = list(struct.unpack('>16Q', block))
    for t in range(16, 80):
        s0 = rotr(W[t - 15], 1) ^ rotr(W[t - 15], 8) ^ (W[t - 15] >> 7)
        s1 = rotr(W[t - 2], 19) ^ rotr(W[t - 2], 61) ^ (W[t - 2] >> 6)
        W.append((W[t - 16] + s0 + W[t - 7] + s1) & M64)
    a, b, c, d, e, f, g, h = H
    rows = []
    for t in range(80):
        rows.append(struct.pack('>9Q', W[t], a, b, c, d, e, f, g, h))
        S1 = rotr(e, 14) ^ rotr(e, 18) ^ rotr(e, 41)
        ch = (e & f) ^ ((e ^ M64) & g)
        t1 = (h + S1 + ch + K512[t] + W[t]) & M64
        S0 = rotr(a, 28) ^ rotr(a, 34) ^ rotr(a, 39)
        mj = (a & b) ^ (a & c) ^ (b & c)
        t2 = (S0 + mj) & M64
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M64, c, b, a, (t1 + t2) & M64
    return [(x + y) & M64 for x, y in zip(H, (a, b, c, d, e, f, g, h))], rows


def sha512_rows(msg):
    m = msg + bytes([0x80])
    m += bytes((112 - len(m)) % 128)
    m += (8 * len(msg)).to_bytes(16, 'big')
    H, blocks = list(H512), []
    for i in range(0, len(m), 128):
        H, rows = compress(H, m[i:i + 128])
        blocks.append(rows)
    return b''.join(struct.pack('>Q', x) for x in H), blocks


HMAC_KEY = b'Bitcoin seed'
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ROW_B = 72
SEED_ROWS = 8


def master_trace(seed):
    k = HMAC_KEY.ljust(128, bytes(1))
    ipad = bytes(x ^ 0x36 for x in k)
    opad = bytes(x ^ 0x5C for x in k)
    inner, iblocks = sha512_rows(ipad + seed)
    outer, oblocks = sha512_rows(opad + inner)
    need(len(iblocks) == 2 and len(oblocks) == 2, 'unexpected block count')
    return outer, iblocks[1] + oblocks[1]


def extract_seed(rows):
    return b''.join(r[:8] for r in rows[:SEED_ROWS])


def master_key(seed):
    I = hmac.new(HMAC_KEY, seed, hashlib.sha512).digest()
    return int.from_bytes(I[:32], 'big'), I[32:]


def merkle_root(leaves):
    lvl = [hashlib.sha256(bytes([0]) + x).digest() for x in leaves]
    while len(lvl) & (len(lvl) - 1):
        lvl.append(bytes(32))
    while len(lvl) > 1:
        lvl = [hashlib.sha256(bytes([1]) + lvl[i] + lvl[i + 1]).digest() for i in range(0, len(lvl), 2)]
    return lvl[0]


def custody_demo(n, rng):
    for L in (0, 1, 64, 111, 112, 127, 128, 192, 300):
        msg = bytes(rng.getrandbits(8) for _ in range(L))
        need(sha512_rows(msg)[0] == hashlib.sha512(msg).digest(), 'sha512 mismatch len %d' % L)
    seeds = [bytes(rng.getrandbits(8) for _ in range(64)) for _ in range(n)]
    traces = []
    for s in seeds:
        out, rows = master_trace(s)
        need(out == hmac.new(HMAC_KEY, s, hashlib.sha512).digest(), 'HMAC trace mismatch')
        need(len(rows) == 160 and all(len(r) == ROW_B for r in rows), 'row shape')
        traces.append(rows)
    leaves = [b''.join(traces[j][i] for j in range(n)) for i in range(160)]
    root = merkle_root(leaves)
    recovered, keys_ok = 0, 0
    for j in range(n):
        rows_j = [leaf[j * ROW_B:(j + 1) * ROW_B] for leaf in leaves]
        s = extract_seed(rows_j)
        recovered += s == seeds[j]
        k, cc = master_key(s)
        k0, cc0 = master_key(seeds[j])
        keys_ok += (k == k0 and cc == cc0 and 0 < k < SECP_N)
    sensitive = 0
    for j in range(n):
        row0 = bytearray(traces[j][0])
        row0[0] ^= 1
        leaf0 = b''.join(bytes(row0) if jj == j else traces[jj][0] for jj in range(n))
        sensitive += merkle_root([leaf0] + leaves[1:]) != root
    need(recovered == n, 'seed extraction %d/%d' % (recovered, n))
    need(keys_ok == n, 'master key extraction %d/%d' % (keys_ok, n))
    need(sensitive == n, 'root sensitivity %d/%d' % (sensitive, n))
    return dict(owners=n, rows_per_owner=160, row_B=ROW_B, joint_leaf_B=n * ROW_B,
                joint_root_prefix=root.hex()[:16], seeds_recovered_from_leaves=recovered,
                master_keys_and_chaincodes_recovered=keys_ok,
                owners_whose_1bit_row_change_moves_root=sensitive,
                seed_location='inner HMAC block 2, rows 0..7: W0..W7 are the seed words',
                row_layout_note='9 words per row (W_t plus a..h); any R7.13b row carries >= 512 secret bits')


# ---- 3. economics from the frozen R7.15 ledger ----
def economics(R):
    shared, per = float(R.SHARED), float(R.PER)
    nmin, nstd, budget = R.NORM.get('n_min'), int(R.N_STD), int(R.BUDGET)
    need(nmin is not None, 'R7.15 window empty')
    nmin = int(nmin)
    single = shared + per
    need(single > budget, 'single recovery fits budget')
    need((shared + per * nmin) / nmin <= budget, 'n_min batch does not fit')
    need(nmin == 1 or (shared + per * (nmin - 1)) / (nmin - 1) > budget, 'n_min not minimal')
    by_seeds = {str(s): round((shared + per * s) / s, 1) for s in range(1, nstd + 1)}
    return dict(shared_B=shared, per_statement_B=per, n_min=nmin, n_std=nstd, budget_B=budget,
                single_seed_recovery_B=single, single_over_budget_x=round(single / budget, 3),
                single_seed_witness_vB=math.ceil(single / 4),
                single_seed_fee_sat_at_10_sat_vB=10 * math.ceil(single / 4),
                foreign_seeds_needed_by_single_seed_owner=nmin - 1,
                per_recovery_B_for_owner_proving_s_own_seeds=by_seeds)


# ---- 4. Z3 ----
def q(x):
    fr = Fraction(x)
    return z3.Q(fr.numerator, fr.denominator)


EXPECTED = {
    'solo_single_seed_fits_budget': 'unsat',
    'witness_local_fit_below_n_min_own_seeds': 'unsat',
    'witness_local_fit_with_n_min_own_seeds': 'sat',
    'single_seed_fit_with_fewer_than_n_min_minus_1_foreign': 'unsat',
    'single_seed_fit_with_n_min_minus_1_foreign': 'sat',
}


def z3_lemmas(e):
    sh, pe, B = q(e['shared_B']), q(e['per_statement_B']), e['budget_B']
    nmin, nstd = e['n_min'], e['n_std']
    n, s, f = z3.Ints('n s f')
    fits = sh + pe * n <= B * n
    base = [n >= 1, n <= nstd]
    res = {}

    def chk(label, *cs):
        sv = z3.Solver()
        sv.add(*base)
        sv.add(*cs)
        res[label] = str(sv.check())

    chk('solo_single_seed_fits_budget', n == 1, fits)
    chk('witness_local_fit_below_n_min_own_seeds', n <= s, s >= 1, s <= nmin - 1, fits)
    chk('witness_local_fit_with_n_min_own_seeds', s == nmin, n == s, fits)
    chk('single_seed_fit_with_fewer_than_n_min_minus_1_foreign', s == 1, f == n - s, f <= nmin - 2, fits)
    chk('single_seed_fit_with_n_min_minus_1_foreign', s == 1, f == n - s, f == nmin - 1, fits)
    need(res == EXPECTED, 'z3 mismatch: %s' % res)
    return res


# ---- 5. MPC-prover repair floor (model, lower bound) ----
AND_PER_SHA256 = 22573   # Bristol Fashion SHA-256 compression circuit
HALF_GATES_B = 32        # 2 x 128-bit ciphertexts per AND gate, 2-party half-gates
L0_LOG2 = 19             # R7.15a: the 2^19 committed oracle


def mpc_floor(n):
    leaf_blocks = -(-(1 + 64 * n + 9) // 64)
    comps = (1 << L0_LOG2) * leaf_blocks + ((1 << L0_LOG2) - 1)
    ands = comps * AND_PER_SHA256
    return dict(n=n, leaf_sha256_blocks=leaf_blocks, sha256_compressions=comps, and_gates=ands,
                comm_bytes_lower=ands * HALF_GATES_B, comm_TB_lower=round(ands * HALF_GATES_B / 1e12, 2),
                scope='trace-tree commitment only, 64 B rows, 1 compression per internal node, 2 parties; '
                      'FRI layers, quotient, mask and n-party overhead all add to this')


FIX = dict(
    id='R7.15e', consensus_bytes=0,
    a='Witness locality (normative wallet rule): every statement in an R7.13c shared-position batch MUST be '
      'witnessed by the prover. A wallet MUST NOT export a seed, trace or LDE to a batch builder.',
    b='Claim scope: the 30,720 B per-recovery class [n_min, N_STD] applies only to an owner proving at least '
      'n_min of their own master seeds. A single-seed recovery is SHARED + PER bytes.',
    c='Cross-owner pooling only via R6.2 SR-B (permissionless aggregation over zero-knowledge inner proofs). '
      'Its A(N) is unmeasured, so Grand Challenge C (< 30 KB) remains open for single-seed owners.')


def main():
    log('import R7.15.1 (unmodified; loads frozen R7.15 ledger)')
    R = load('sit_r7151_for_sr1f25', P_R7151)
    need(not R.FAILS, 'R7.15.1 module-level checks: %s' % R.FAILS)
    log('rule text')
    text = rule_text()
    log('economics')
    eco = economics(R)
    log('custody demo (n = n_min owners)')
    demo = custody_demo(eco['n_min'], random.Random(0x0501F25))
    log('z3')
    z = z3_lemmas(eco)
    mpc = mpc_floor(eco['n_min'])
    out = dict(
        finding='SR1-F25: R7.13c shared-position batch requires one prover holding all n BIP-32 seeds',
        target='SIT-BIP-0501 R7.13c/R7.14/R7.15 (frozen v0.8) and R7.15.1 Annex L only-route claim',
        rule_text=text, custody_demo=demo, economics=eco, z3=z, z3_expected=EXPECTED,
        mpc_repair_floor=mpc, fix=FIX,
        scope=('Seed extraction uses this audit row layout over the real HMAC-SHA512 trace; any trace that '
               'commits the seed-bearing block exposes W0..W7. Economics are the frozen R7.15 ledger, not a new '
               'wire measurement. MPC floor is a model lower bound. Consensus cannot see who proved, so R7.15e is a '
               'wallet and claim-scope rule.'),
        z3_version=z3.get_version_string())
    out['elapsed_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: VETO on SIT-BIP-0501 30 KiB claim. SR1-F25: R7.13c joint leaves expose %d/%d seeds and %d/%d '
          'master keys; 1-bit row change moves root for %d/%d owners. Solo recovery %.0f B = %.3fx budget %d B '
          '(%d sat at 10 sat/vB); 30 KiB class needs n_min=%d, i.e. %d foreign seeds for a single-seed owner. '
          'MPC repair floor n=%d: %.3g AND gates, >= %.2f TB. Z3 %s. Fix R7.15e (0 B).'
          % (demo['seeds_recovered_from_leaves'], demo['owners'], demo['master_keys_and_chaincodes_recovered'],
             demo['owners'], demo['owners_whose_1bit_row_change_moves_root'], demo['owners'],
             eco['single_seed_recovery_B'], eco['single_over_budget_x'], eco['budget_B'],
             eco['single_seed_fee_sat_at_10_sat_vB'], eco['n_min'], eco['foreign_seeds_needed_by_single_seed_owner'],
             mpc['n'], mpc['and_gates'], mpc['comm_TB_lower'], z))
    log('done')


if __name__ == '__main__':
    main()
