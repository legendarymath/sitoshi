#!/usr/bin/env python3
'''RT-WGR (Red-Team): digest grinding against variable-work Winternitz.

Turn 2198 fit 64 radix-4096 Winternitz signatures in 49,286 B with a
208.7 ms median verify over 3,374,280 chain steps. Classic WOTS verify
work depends on the signed digest: the verifier walks w-1-d_i steps per
chain. The spender controls the digest (nLockTime, nSequence, outputs),
so it can grind for low digits and push verifier work toward the
maximum while its own signing gets cheaper.

This gate measures that exactly for w = 4096 over a 256-bit digest
(22 message chains, 2 checksum chains):
  A  exact distribution of verify steps (big-integer convolution, 2^256 mass)
  Z  Z3: max verify steps = 94,185; fixed-sum non-forgeability lemma
  G  live 2^20-candidate grind in numpy against the exact tail
  L  real keygen/sign/verify of a median and a ground digest, paired timing
  P  CPU-density charge floor relative to ML-DSA-44's frozen 3,907 WU
  C  counter-design: fixed-sum Winternitz (WOTS+C style) gives identical
     verify work for every message, so grinding gains nothing

Scope: own reference Winternitz (sha256 chains, 1 call per step), not
T2198's binary. No Core acceptance test. Frozen v1.2 table unchanged.
'''
import hashlib, json, math, statistics, sys, time
from itertools import accumulate
import numpy as np
from z3 import Int, Solver, Sum, Or

T0 = time.time()


def log(*a):
    print('[rt-wgr %6.2fs]' % (time.time() - T0), *a, flush=True)


LOGW = 12
W = 1 << LOGW
WM = W - 1
NBITS = 256
LEN1 = -(-NBITS // LOGW)
LAST_BITS = NBITS - (LEN1 - 1) * LOGW
LAST_MAX = (1 << LAST_BITS) - 1
MSG_STEP_MAX = LEN1 * WM
LEN2 = 1
while W ** LEN2 <= MSG_STEP_MAX:
    LEN2 += 1
LEN = LEN1 + LEN2
NODE_B = 32
CTR_B = 4
MLDSA_CHARGE_WU = 3907
T2198_STEPS_64 = 3374280
T2198_BATCH_B = 49286
CHECKS = {}


def check(name, ok, detail=None):
    CHECKS[name] = bool(ok)
    log('CHECK', name, 'ok' if ok else 'FAIL', '' if detail is None else detail)


def msg_digits(d32):
    x = int.from_bytes(d32, 'big')
    out = [(x >> (NBITS - LOGW * (i + 1))) & WM for i in range(LEN1 - 1)]
    out.append(x & LAST_MAX)
    return out


def cs_digits(s):
    out = []
    for _ in range(LEN2):
        out.append(s & WM)
        s >>= LOGW
    return out[::-1]


def classic_digits(d32):
    m = msg_digits(d32)
    return m + cs_digits(sum(WM - v for v in m))


def classic_steps_from_D(D):
    s = MSG_STEP_MAX - D
    return s + sum(WM - c for c in cs_digits(s))


def box(counts, width):
    pre = [0]
    pre.extend(accumulate(counts))
    L = len(counts)
    out = []
    for s in range(L + width - 1):
        a = s - width + 1
        if a < 0:
            a = 0
        b = s if s < L else L - 1
        out.append(pre[b + 1] - pre[a])
    return out


def F(seed, i, j, x):
    return hashlib.sha256(seed + i.to_bytes(2, 'big') + j.to_bytes(2, 'big') + x).digest()


def chain(seed, i, x, start, steps):
    for j in range(start, start + steps):
        x = F(seed, i, j, x)
    return x


def keygen(tag, nch):
    seed = hashlib.sha256(b'rt-wgr/seed' + tag).digest()
    sks = [hashlib.sha256(b'rt-wgr/sk' + tag + i.to_bytes(2, 'big')).digest() for i in range(nch)]
    ends = [chain(seed, i, sks[i], 0, WM) for i in range(nch)]
    return seed, sks, hashlib.sha256(seed + b''.join(ends)).digest()


def sign(seed, sks, digits):
    return [chain(seed, i, sks[i], 0, digits[i]) for i in range(len(digits))]


def verify(seed, pk, sig, digits):
    if len(sig) != len(digits):
        return False, 0
    ends = []
    steps = 0
    for i, (s, d) in enumerate(zip(sig, digits)):
        ends.append(chain(seed, i, s, d, WM - d))
        steps += WM - d
    return hashlib.sha256(seed + b''.join(ends)).digest() == pk, steps


# ---------------- A: exact distribution ----------------
TOT = 1 << NBITS
counts = [1]
for _ in range(LEN1 - 1):
    counts = box(counts, W)
counts = box(counts, LAST_MAX + 1)
DMAX = len(counts) - 1
check('A0_params', LOGW == 12 and LEN1 == 22 and LEN2 == 2 and LAST_BITS == 4, {'len1': LEN1, 'len2': LEN2, 'last_bits': LAST_BITS})
check('A1_mass_is_2^256', sum(counts) == TOT and DMAX == (LEN1 - 1) * WM + LAST_MAX, {'dmax': DMAX})
step_lut = [classic_steps_from_D(D) for D in range(DMAX + 1)]
tot_counts = {}
for D, c in enumerate(counts):
    t = step_lut[D]
    tot_counts[t] = tot_counts.get(t, 0) + c
mean_num = sum(t * c for t, c in tot_counts.items())
mean_steps = mean_num / TOT
sd_steps = math.sqrt(sum(t * t * c for t, c in tot_counts.items()) / TOT - mean_steps ** 2)
asc = sorted(tot_counts)
cum = 0
median_steps = None
for t in asc:
    cum += tot_counts[t]
    if 2 * cum >= TOT:
        median_steps = t
        break
desc = asc[::-1]


def grind_t(k):
    thr = TOT >> k
    acc = 0
    for t in desc:
        acc += tot_counts[t]
        if acc >= thr:
            return t
    return desc[-1]


max_total = desc[0]
GK = (16, 20, 32, 40, 48, 64)
grind = {k: grind_t(k) for k in GK}
max_D_values = sum(1 for D in range(DMAX + 1) if step_lut[D] == max_total)
log('A mean %.1f sd %.1f median %d max %d (attained by %d digit sums)' % (mean_steps, sd_steps, median_steps, max_total, max_D_values))
log('A best-of-2^k', grind)
check('A2_max_steps_94185', max_total == 94185, max_total)
check('A3_grind20_breaks_1.2x_mean_charge', grind[20] / mean_steps > 1.2, round(grind[20] / mean_steps, 4))


# ---------------- Z: Z3 ----------------
def z3_checks():
    out = {}
    d = [Int('d%d' % i) for i in range(LEN1)]
    s = Solver()
    for i, v in enumerate(d):
        s.add(v >= 0, v <= (WM if i < LEN1 - 1 else LAST_MAX))
    S = Sum([WM - v for v in d])
    tot = S + (WM - S / W) + (WM - S % W)
    s.push()
    s.add(tot > 94185)
    out['classic_steps_above_94185'] = str(s.check())
    s.pop()
    s.push()
    s.add(tot == 94185)
    out['classic_steps_equal_94185'] = str(s.check())
    s.pop()
    e = [Int('e%d' % i) for i in range(LEN1)]
    s2 = Solver()
    for i in range(LEN1):
        hi = WM if i < LEN1 - 1 else LAST_MAX
        s2.add(d[i] >= 0, d[i] <= hi, e[i] >= d[i], e[i] <= hi)
    s2.add(Sum(d) == Sum(e))
    s2.add(Or([e[i] != d[i] for i in range(LEN1)]))
    out['fixed_sum_chain_advance_forgery'] = str(s2.check())
    s3 = Solver()
    ST = Int('ST')
    for i, v in enumerate(d):
        s3.add(v >= 0, v <= (WM if i < LEN1 - 1 else LAST_MAX))
    s3.add(Sum(d) == ST, Sum([WM - v for v in d]) != MSG_STEP_MAX - ST)
    out['fixed_sum_steps_vary'] = str(s3.check())
    return out


z = z3_checks()
log('Z', z)
check('Z1_z3', z['classic_steps_above_94185'] == 'unsat' and z['classic_steps_equal_94185'] == 'sat'
      and z['fixed_sum_chain_advance_forgery'] == 'unsat' and z['fixed_sum_steps_vary'] == 'unsat')

# ---------------- G: live grind ----------------
NG = 1 << 20
raw = b''.join(hashlib.sha256(b'rt-wgr/grind' + i.to_bytes(8, 'big')).digest() for i in range(NG))
arr = np.frombuffer(raw, dtype=np.uint8).reshape(NG, 32).astype(np.int32)
g = arr[:, :30].reshape(NG, 10, 3)
Dv = (((g[:, :, 0] << 4) | (g[:, :, 1] >> 4)).sum(1) + (((g[:, :, 1] & 15) << 8) | g[:, :, 2]).sum(1)
      + ((arr[:, 30] << 4) | (arr[:, 31] >> 4)) + (arr[:, 31] & 15))
scalar_ok = all(sum(msg_digits(raw[32 * i:32 * i + 32])) == int(Dv[i]) for i in range(2000))
lut = np.array(step_lut, dtype=np.int64)
Tv = lut[Dv]
best = int(np.argmax(Tv))
emp_max = int(Tv[best])
emp_mean = float(Tv.mean())
honest = int(np.argmin(np.abs(Tv - median_steps)))
above20 = int((Tv >= grind[20]).sum())
log('G candidates %d emp_mean %.1f emp_max %d (exact 2^20 quantile %d, hits %d)' % (NG, emp_mean, emp_max, grind[20], above20))
check('G1_vector_digits_match_scalar', scalar_ok)
check('G2_empirical_mean_matches_exact', abs(emp_mean / mean_steps - 1) < 0.005, round(emp_mean, 1))
check('G3_live_grind_reaches_2^16_tail', emp_max >= grind[16], emp_max)

# ---------------- L: live sign / verify ----------------
dg_h = raw[32 * honest:32 * honest + 32]
dg_g = raw[32 * best:32 * best + 32]
kh = keygen(b'honest', LEN)
kg = keygen(b'ground', LEN)
dh = classic_digits(dg_h)
dgd = classic_digits(dg_g)
sig_h = sign(kh[0], kh[1], dh)
sig_g = sign(kg[0], kg[1], dgd)
okh, sth = verify(kh[0], kh[2], sig_h, dh)
okg, stg = verify(kg[0], kg[2], sig_g, dgd)
check('L1_live_verify_and_step_counts', okh and okg and sth == int(Tv[honest]) and stg == emp_max, {'honest_steps': sth, 'ground_steps': stg})
td = bytearray(dg_g)
td[0] ^= 1
neg_digest = verify(kg[0], kg[2], sig_g, classic_digits(bytes(td)))[0]
sig_bad = list(sig_g)
sig_bad[3] = bytes(32)
neg_sig = verify(kg[0], kg[2], sig_bad, dgd)[0]
neg_key = verify(kh[0], kh[2], sig_g, dgd)[0]
check('L2_negatives_reject', not neg_digest and not neg_sig and not neg_key)
sign_steps_h = sum(dh)
sign_steps_g = sum(dgd)
th, tg = [], []
for r in range(7):
    order = (0, 1) if r % 2 == 0 else (1, 0)
    for o in order:
        t = time.perf_counter_ns()
        if o == 0:
            verify(kh[0], kh[2], sig_h, dh)
            th.append(time.perf_counter_ns() - t)
        else:
            verify(kg[0], kg[2], sig_g, dgd)
            tg.append(time.perf_counter_ns() - t)
med_h = statistics.median(th)
med_g = statistics.median(tg)
log('L verify ms honest %.3f ground %.3f ratio %.3f | sign steps honest %d ground %d' % (med_h / 1e6, med_g / 1e6, med_g / med_h, sign_steps_h, sign_steps_g))
check('L3_ground_verify_slower', med_g > med_h, round(med_g / med_h, 3))

# ---------------- P: pricing ----------------
blob = bytes(64 << 20)
ts = []
for _ in range(3):
    t = time.perf_counter_ns()
    hashlib.sha256(blob).digest()
    ts.append(time.perf_counter_ns() - t)
ns_comp = min(ts) / (len(blob) / 64)
import oqs
with oqs.Signature('ML-DSA-44') as sgn:
    mpk = sgn.generate_keypair()
    mm = hashlib.sha256(b'rt-wgr/mldsa').digest()
    msig = sgn.sign(mm)
    for _ in range(20):
        sgn.verify(mm, msig, mpk)
    mts = []
    mok = True
    for _ in range(400):
        t = time.perf_counter_ns()
        mok = sgn.verify(mm, msig, mpk) and mok
        mts.append(time.perf_counter_ns() - t)
mldsa_ns = statistics.median(mts)


def charge(steps):
    return math.ceil(MLDSA_CHARGE_WU * steps * ns_comp / mldsa_ns)


price = {
    'native_sha256_ns_per_compression': round(ns_comp, 3),
    'mldsa44_verify_ns_median_incl_python': mldsa_ns,
    'model': 'lower bound: 1 SHA-256 compression per chain step; ML-DSA time includes Python call overhead (favours WOTS)',
    'charge_wu_median': charge(median_steps),
    'charge_wu_mean': charge(mean_steps),
    'charge_wu_best_of_2^20': charge(grind[20]),
    'charge_wu_best_of_2^40': charge(grind[40]),
    'charge_wu_max': charge(max_total),
    'serialized_sig_B': LEN * NODE_B,
    'block_wu_64_inputs_at_2^40_charge': 64 * charge(grind[40]),
}
log('P', price)
check('P0_mldsa_verifies', mok)
check('P1_cpu_charge_exceeds_serialized_bytes', price['charge_wu_best_of_2^40'] > LEN * NODE_B)

# ---------------- C: fixed-sum counter-design ----------------
S_MODE = max(range(DMAX + 1), key=counts.__getitem__)
sd_D = math.sqrt((LEN1 - 1) * (W * W - 1) / 12 + ((LAST_MAX + 1) ** 2 - 1) / 12)
tradeoff = []
for k in range(4):
    S = S_MODE + int(round(k * sd_D))
    tradeoff.append({'target_sum': S, 'verify_steps': MSG_STEP_MAX - S, 'sign_steps': S,
                     'expected_counter_grinds': round(TOT / counts[S], 1), 'digest_space_bits': round(math.log2(counts[S]), 3)})


def wc_digest(msg, ctr):
    return hashlib.sha256(b'rt-wgr/wotsc' + msg + ctr.to_bytes(CTR_B, 'big')).digest()


def wc_sign(seed, sks, msg, S):
    ctr = 0
    while True:
        d = msg_digits(wc_digest(msg, ctr))
        if sum(d) == S:
            return ctr, sign(seed, sks, d)
        ctr += 1


def wc_verify(seed, pk, msg, ctr, sig, S):
    d = msg_digits(wc_digest(msg, ctr))
    if sum(d) != S:
        return False, 0
    return verify(seed, pk, sig, d)


wc_rows = []
wc_ok = True
wc_neg = True
for i in range(3):
    seed, sks, pk = keygen(b'wc' + bytes([i]), LEN1)
    msg = hashlib.sha256(b'rt-wgr/wc-msg' + bytes([i])).digest()
    ctr, sig = wc_sign(seed, sks, msg, S_MODE)
    ok, st = wc_verify(seed, pk, msg, ctr, sig, S_MODE)
    wc_ok = wc_ok and ok and st == MSG_STEP_MAX - S_MODE
    wc_neg = wc_neg and not wc_verify(seed, pk, msg, ctr + 1, sig, S_MODE)[0]
    wc_neg = wc_neg and not wc_verify(seed, pk, msg + b'x', ctr, sig, S_MODE)[0]
    wc_rows.append({'counter': ctr, 'verify_steps': st, 'ok': ok})
log('C mode %d fixed steps %d rows %s' % (S_MODE, MSG_STEP_MAX - S_MODE, wc_rows))
check('C1_fixed_sum_constant_work', wc_ok and S_MODE == DMAX // 2)
check('C2_fixed_sum_negatives_reject', wc_neg)
check('C3_fixed_sum_digest_space_ge_224_bits', tradeoff[0]['digest_space_bits'] >= 224, tradeoff[0]['digest_space_bits'])
check('C4_fixed_sum_smaller_witness', LEN1 * NODE_B + CTR_B < LEN * NODE_B)
check('C5_fixed_sum_beats_ground_and_mean', MSG_STEP_MAX - S_MODE < mean_steps and MSG_STEP_MAX - S_MODE < grind[20])

t2198_per_input = T2198_STEPS_64 / 64
out = {
    'rule': 'RT-WGR',
    'params': {'w': W, 'len1': LEN1, 'len2': LEN2, 'last_digit_bits': LAST_BITS, 'node_B': NODE_B,
               'classic_sig_B': LEN * NODE_B, 'fixed_sum_sig_B': LEN1 * NODE_B + CTR_B},
    'classic_exact': {'mean_steps': round(mean_steps, 1), 'sd_steps': round(sd_steps, 1), 'median_steps': median_steps,
                      'max_steps': max_total, 'max_over_mean': round(max_total / mean_steps, 4),
                      'digit_sums_attaining_max': max_D_values,
                      'best_of_2^k_steps': {str(k): grind[k] for k in GK},
                      'best_of_2^k_over_mean': {str(k): round(grind[k] / mean_steps, 4) for k in GK}},
    'grind_live': {'candidates': NG, 'empirical_mean': round(emp_mean, 1), 'empirical_max': emp_max,
                   'empirical_max_over_mean': round(emp_max / mean_steps, 4), 'hits_at_exact_2^20_quantile': above20},
    'live': {'honest_verify_steps': sth, 'ground_verify_steps': stg, 'honest_sign_steps': sign_steps_h,
             'ground_sign_steps': sign_steps_g, 'honest_verify_ms_median': round(med_h / 1e6, 3),
             'ground_verify_ms_median': round(med_g / 1e6, 3), 'ground_over_honest_ms': round(med_g / med_h, 4),
             'hashlib_ns_per_step': round(med_g / stg, 1)},
    'pricing': price,
    'fixed_sum': {'target_sum': S_MODE, 'verify_steps_every_message': MSG_STEP_MAX - S_MODE,
                  'tradeoff': tradeoff, 'live_rows': wc_rows,
                  'fixed_over_classic_mean': round((MSG_STEP_MAX - S_MODE) / mean_steps, 4),
                  'fixed_over_classic_best_of_2^40': round((MSG_STEP_MAX - S_MODE) / grind[40], 4)},
    'z3': z,
    't2198_crosscheck': {'per_input_steps': t2198_per_input,
                         'z_vs_exact_mean_of_64': round((t2198_per_input - mean_steps) / (sd_steps / 8), 3),
                         'sig_bytes_64': 64 * LEN * NODE_B, 'published_batch_B': T2198_BATCH_B},
    'checks': CHECKS,
    'scope': 'Own reference Winternitz (w=4096, sha256 chains); not T2198 binary. Pricing is a CPU-density lower bound vs ML-DSA-44 frozen 3,907 WU. No Core acceptance test. Frozen v1.2 table unchanged.',
    'runtime_s': round(time.time() - T0, 2),
}
allok = all(CHECKS.values())
out['verdict'] = 'RTWGR_GRIND_BREAKS_MEAN_CHARGE_FIXED_SUM_CLOSES' if allok else 'RTWGR_FAIL'
print(json.dumps(out, indent=1, sort_keys=True))
if allok:
    print('PASS: RT-WGR | max %d steps (%.3fx mean) | best-of-2^20 %.3fx | best-of-2^40 %.3fx | fixed-sum %d steps, %d B' % (
        max_total, max_total / mean_steps, grind[20] / mean_steps, grind[40] / mean_steps, MSG_STEP_MAX - S_MODE, LEN1 * NODE_B + CTR_B))
    sys.exit(0)
print('FAIL: RT-WGR', [k for k, v in CHECKS.items() if not v])
sys.exit(1)
