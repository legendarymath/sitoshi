#!/usr/bin/env python3
'''RT-WFS (Red-Team): SIT-BIP-0414 priced at its exact verifier charge.

RT-WGR (Turn 2206) proposed SIT-BIP-0414: radix-4096 Winternitz in which
the signer grinds a 4-byte counter until the 22 digits sum to 43,005, so
every valid signature costs exactly 47,085 verify steps. Constant work is
necessary for a fair charge. This gate asks whether it is sufficient.

  C  calibrate WU per chain step against ML-DSA-44's frozen 3,907 WU,
     on this host and from published T2198/T2205 numbers
  S  0414 as written: CPU charge per input, inputs per block, the T2202
     64-input batch, and the 4,080 steps its 4-bit last chain wastes (Z3)
  A  spec ambiguity: a 4095-step and a 15-step last chain give disjoint
     key sets (live keygen/sign/verify both ways)
  O  exact sweep over w = 2^1..2^12, target sum chosen under a 2^16
     (and 2^20) expected signer grind budget; charged weight under
     max(bytes, cpu) and bytes + cpu
  L  live sign/verify at the optimum, exact step count, negatives
  Z  Z3 fixed-sum non-forgeability and constant work at the optimum

Scope: own reference (sha256 chains). Pricing assumes 1 SHA-256
compression per chain step (seed midstate cached), a lower bound.
Host ML-DSA timing includes Python call overhead, which favours
Winternitz. No Core acceptance test. Frozen v1.2 table unchanged.
'''
import hashlib, json, math, statistics, sys, time
from itertools import accumulate
from z3 import Int, Solver, Sum, Or

T0 = time.time()


def log(*a):
    print('[rt-wfs %6.2fs]' % (time.time() - T0), *a, flush=True)


NBITS = 256
NODE_B = 32
CTR_B = 4
TOT = 1 << NBITS
MLDSA_WU = 3907
FALCON_WU = 1471
SLH_WU = 28105
BLOCK_WU = 4000000
G_MAIN = 16
G_ALT = 20
SPEC_T = 43005
SPEC_STEPS = 47085
SPEC_SIG_B = 708
T2202_INPUTS = 64
T2205_SCALAR_MS_64 = 67.7436705
T2205_STEPS_64 = 1405632
T2198_MLDSA_MS_64 = 1.200115
CHECKS = {}


def check(name, ok, detail=None):
    CHECKS[name] = bool(ok)
    log('CHECK', name, 'ok' if ok else 'FAIL', '' if detail is None else detail)


def params(logw):
    w = 1 << logw
    len1 = -(-NBITS // logw)
    last_bits = NBITS - (len1 - 1) * logw
    maxes = [w - 1] * (len1 - 1) + [(1 << last_bits) - 1]
    return w, len1, last_bits, maxes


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


def sum_dist(maxes):
    c = [1]
    for m in maxes:
        c = box(c, m + 1)
    return c


def pk_comp(len1):
    return (32 + len1 * NODE_B + 9 + 63) // 64


def F(seed, i, j, x):
    return hashlib.sha256(seed + i.to_bytes(2, 'big') + j.to_bytes(2, 'big') + x).digest()


def chain(seed, i, x, start, steps):
    for j in range(start, start + steps):
        x = F(seed, i, j, x)
    return x


def keygen(tag, maxes):
    seed = hashlib.sha256(b'rt-wfs/seed' + tag).digest()
    sks = [hashlib.sha256(b'rt-wfs/sk' + tag + i.to_bytes(2, 'big')).digest() for i in range(len(maxes))]
    ends = [chain(seed, i, sks[i], 0, m) for i, m in enumerate(maxes)]
    return seed, sks, hashlib.sha256(seed + b''.join(ends)).digest()


def digits(d32, logw, len1, last_bits):
    x = int.from_bytes(d32, 'big')
    wm = (1 << logw) - 1
    out = [(x >> (NBITS - logw * (i + 1))) & wm for i in range(len1 - 1)]
    out.append(x & ((1 << last_bits) - 1))
    return out


def fs_digest(msg, ctr):
    return hashlib.sha256(b'rt-wfs/fs' + msg + ctr.to_bytes(CTR_B, 'big')).digest()


def fs_sign(key, msg, T, P, limit=1 << 26):
    seed, sks, _ = key
    for ctr in range(limit):
        d = digits(fs_digest(msg, ctr), *P)
        if sum(d) == T:
            return ctr, [chain(seed, i, sks[i], 0, d[i]) for i in range(len(d))], d
    raise RuntimeError('no counter')


def fs_verify(seed, pk, maxes, msg, ctr, sig, T, P):
    d = digits(fs_digest(msg, ctr), *P)
    if sum(d) != T or len(sig) != len(maxes):
        return False, 0
    steps = 0
    ends = []
    for i, (s, di, m) in enumerate(zip(sig, d, maxes)):
        if di > m:
            return False, 0
        ends.append(chain(seed, i, s, di, m - di))
        steps += m - di
    return hashlib.sha256(seed + b''.join(ends)).digest() == pk, steps


# ---------------- C: calibration ----------------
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
    mm = hashlib.sha256(b'rt-wfs/mldsa').digest()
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
K_HOST = MLDSA_WU * ns_comp / mldsa_ns
pub_ns_step = T2205_SCALAR_MS_64 * 1000000 / T2205_STEPS_64
pub_mldsa_ns = T2198_MLDSA_MS_64 * 1000000 / 64
K_PUB = MLDSA_WU * pub_ns_step / pub_mldsa_ns
log('C ns/comp %.3f mldsa ns %.0f -> %.3f WU/step host | pub %.2f ns/step %.0f ns mldsa -> %.3f WU/step' % (ns_comp, mldsa_ns, K_HOST, pub_ns_step, pub_mldsa_ns, K_PUB))
check('C0_mldsa_verifies', mok)


def cpu_wu(total, k):
    return math.ceil(total * k)


# ---------------- S: 0414 as written ----------------
spec_total = SPEC_STEPS + pk_comp(22) + 1
short_total = (SPEC_STEPS - 4080) + pk_comp(22) + 1
spec = {
    'verify_steps': SPEC_STEPS, 'total_compressions': spec_total, 'sig_B': SPEC_SIG_B,
    'cpu_wu_host': cpu_wu(spec_total, K_HOST), 'cpu_wu_pub': cpu_wu(spec_total, K_PUB),
    'short_last_chain_verify_steps': SPEC_STEPS - 4080,
    'short_last_chain_cpu_wu_host': cpu_wu(short_total, K_HOST),
}
spec['inputs_per_block_host'] = BLOCK_WU // max(SPEC_SIG_B, spec['cpu_wu_host'])
spec['inputs_per_block_pub'] = BLOCK_WU // max(SPEC_SIG_B, spec['cpu_wu_pub'])
spec['t2202_batch_wu_host'] = T2202_INPUTS * spec['cpu_wu_host']
spec['t2202_batch_wu_pub'] = T2202_INPUTS * spec['cpu_wu_pub']
spec['over_mldsa_host'] = round(spec['cpu_wu_host'] / MLDSA_WU, 2)
log('S', spec)
check('S1_t2202_batch_exceeds_block_both_calibrations', min(spec['t2202_batch_wu_host'], spec['t2202_batch_wu_pub']) > BLOCK_WU)
check('S2_spec_charge_exceeds_slh', min(spec['cpu_wu_host'], spec['cpu_wu_pub']) > SLH_WU)

zd = [Int('d%d' % i) for i in range(22)]
zs = Solver()
for i, v in enumerate(zd):
    zs.add(v >= 0, v <= (4095 if i < 21 else 15))
zs.add(Sum(zd) == SPEC_T)
zs.push()
feas = str(zs.check())
zs.pop()
zs.add(Sum([4095 - v for v in zd]) - Sum([(4095 if i < 21 else 15) - v for i, v in enumerate(zd)]) != 4080)
waste = str(zs.check())
check('S3_z3_last_chain_waste_exactly_4080', feas == 'sat' and waste == 'unsat', {'feasible': feas, 'waste_ne_4080': waste})

# ---------------- A: spec ambiguity split ----------------
P12 = (12, 22, 4)
mA = [4095] * 22
mB = [4095] * 21 + [15]
kA = keygen(b'specA', mA)
kB = keygen(b'specB', mB)
amsg = hashlib.sha256(b'rt-wfs/amb').digest()
ctrA, sigA, dA = fs_sign(kA, amsg, SPEC_T, P12)
ctrB, sigB, dB = fs_sign(kB, amsg, SPEC_T, P12)
okAA, stAA = fs_verify(kA[0], kA[2], mA, amsg, ctrA, sigA, SPEC_T, P12)
okBB, stBB = fs_verify(kB[0], kB[2], mB, amsg, ctrB, sigB, SPEC_T, P12)
okAB = fs_verify(kA[0], kA[2], mB, amsg, ctrA, sigA, SPEC_T, P12)[0]
okBA = fs_verify(kB[0], kB[2], mA, amsg, ctrB, sigB, SPEC_T, P12)[0]
amb = {'counter_A': ctrA, 'reading_A_self': okAA, 'reading_A_steps': stAA, 'reading_B_self': okBB,
       'reading_B_steps': stBB, 'A_key_on_B_node': okAB, 'B_key_on_A_node': okBA}
log('A', amb)
check('A1_two_readings_disjoint', okAA and okBB and not okAB and not okBA and stAA == SPEC_STEPS and stBB == SPEC_STEPS - 4080)

# ---------------- O: sweep ----------------
rows = []
mass_ok = True
spec_mode_ok = None
for logw in range(1, 13):
    w, len1, lb, maxes = params(logw)
    dist = sum_dist(maxes)
    ms = sum(maxes)
    mass_ok = mass_ok and sum(dist) == TOT and len(dist) == ms + 1
    mode = max(range(ms + 1), key=dist.__getitem__)
    if logw == 12:
        spec_mode_ok = (mode == SPEC_T)
    for g in (G_MAIN, G_ALT):
        thr = TOT >> g
        T = mode
        while T + 1 <= ms and dist[T + 1] >= thr:
            T += 1
        vs = ms - T
        tot = vs + pk_comp(len1) + 1
        wit = len1 * (NODE_B + 1) + CTR_B + 1
        ch = cpu_wu(tot, K_HOST)
        chp = cpu_wu(tot, K_PUB)
        rows.append({'logw': logw, 'w': w, 'len1': len1, 'last_bits': lb, 'max_sum': ms, 'mode': mode,
                     'grind_budget_log2': g, 'target_sum': T, 'verify_steps': vs, 'total_compressions': tot,
                     'expected_grinds_log2': round(NBITS - math.log2(dist[T]), 3),
                     'digest_space_bits': round(math.log2(dist[T]), 3), 'witness_B': wit,
                     'cpu_wu_host': ch, 'cpu_wu_pub': chp,
                     'charged_lower_host': max(wit, ch), 'charged_upper_host': wit + ch,
                     'charged_upper_pub': wit + chp,
                     'inputs_per_block_upper_host': BLOCK_WU // (wit + ch)})
    log('O w=2^%d len %d maxsum %d mode %d' % (logw, len1, ms, mode), [(r['grind_budget_log2'], r['verify_steps'], r['charged_lower_host'], r['charged_upper_host']) for r in rows[-2:]])
check('O0_exact_mass_2^256_all_w', mass_ok)
check('O0b_spec_target_is_true_mode', spec_mode_ok)
main = [r for r in rows if r['grind_budget_log2'] == G_MAIN]
alt = [r for r in rows if r['grind_budget_log2'] == G_ALT]
opt_u = min(main, key=lambda r: r['charged_upper_host'])
opt_l = min(main, key=lambda r: r['charged_lower_host'])
opt_pub = min(main, key=lambda r: r['charged_upper_pub'])
opt_alt = min(alt, key=lambda r: r['charged_upper_host'])
log('O opt upper', opt_u)
log('O opt lower', opt_l)
check('O1_opt_upper_below_third_of_slh', opt_u['charged_upper_host'] < SLH_WU / 3, opt_u['charged_upper_host'])
check('O2_opt_small_radix', opt_u['logw'] <= 6 and opt_pub['logw'] <= 6, {'host': opt_u['w'], 'pub': opt_pub['w']})
check('O3_spec_cpu_ge_20x_opt', spec['cpu_wu_host'] >= 20 * opt_u['charged_upper_host'])
check('O4_opt_digest_space_ge_224', opt_u['digest_space_bits'] >= 224, opt_u['digest_space_bits'])

# ---------------- L: live at optimum ----------------
w, len1, lb, maxes = params(opt_u['logw'])
P = (opt_u['logw'], len1, lb)
T = opt_u['target_sum']
live = []
live_ok = True
neg_ok = True
for k in range(2):
    key = keygen(b'opt' + bytes([k]), maxes)
    msg = hashlib.sha256(b'rt-wfs/msg' + bytes([k])).digest()
    t = time.perf_counter()
    ctr, sig, d = fs_sign(key, msg, T, P)
    sign_s = time.perf_counter() - t
    ok, st = fs_verify(key[0], key[2], maxes, msg, ctr, sig, T, P)
    live_ok = live_ok and ok and st == opt_u['verify_steps'] and sum(d) == T
    bad = list(sig)
    bad[1] = bytes(32)
    other = keygen(b'other' + bytes([k]), maxes)
    neg_ok = neg_ok and not fs_verify(key[0], key[2], maxes, msg, ctr + 1, sig, T, P)[0]
    neg_ok = neg_ok and not fs_verify(key[0], key[2], maxes, msg + b'x', ctr, sig, T, P)[0]
    neg_ok = neg_ok and not fs_verify(key[0], key[2], maxes, msg, ctr, bad, T, P)[0]
    neg_ok = neg_ok and not fs_verify(other[0], other[2], maxes, msg, ctr, sig, T, P)[0]
    live.append({'counter': ctr, 'counter_log2': round(math.log2(ctr + 1), 2), 'verify_steps': st, 'ok': ok, 'sign_s_python': round(sign_s, 3)})
log('L', live)
check('L1_live_exact_constant_steps', live_ok)
check('L2_negatives_reject', neg_ok)

# ---------------- Z: Z3 at optimum ----------------
n = len(maxes)
d = [Int('a%d' % i) for i in range(n)]
e = [Int('b%d' % i) for i in range(n)]
s1 = Solver()
for i in range(n):
    s1.add(d[i] >= 0, d[i] <= maxes[i], e[i] >= d[i], e[i] <= maxes[i])
s1.add(Sum(d) == T, Sum(e) == T, Or([e[i] != d[i] for i in range(n)]))
z_forge = str(s1.check())
s2 = Solver()
for i in range(n):
    s2.add(d[i] >= 0, d[i] <= maxes[i])
s2.add(Sum(d) == T, Sum([maxes[i] - d[i] for i in range(n)]) != opt_u['verify_steps'])
z_vary = str(s2.check())
z = {'opt_chain_advance_forgery': z_forge, 'opt_steps_vary': z_vary, 'spec_waste_feasible': feas, 'spec_waste_ne_4080': waste}
log('Z', z)
check('Z1_opt_z3', z_forge == 'unsat' and z_vary == 'unsat')

out = {
    'rule': 'RT-WFS',
    'calibration': {'ns_per_compression_host': round(ns_comp, 3), 'mldsa44_verify_ns_host_incl_python': mldsa_ns,
                    'wu_per_step_host': round(K_HOST, 4), 'ns_per_step_t2205_scalar': round(pub_ns_step, 3),
                    'mldsa44_ns_t2198': round(pub_mldsa_ns, 1), 'wu_per_step_pub': round(K_PUB, 4),
                    'host_over_t2205_ns': round(ns_comp / pub_ns_step, 3)},
    'spec_0414_as_written': spec,
    'ambiguity': amb,
    'optimum_2^16_upper_host': opt_u, 'optimum_2^16_lower_host': opt_l,
    'optimum_2^16_upper_pub': opt_pub, 'optimum_2^20_upper_host': opt_alt,
    'opt_over_mldsa_upper': round(opt_u['charged_upper_host'] / MLDSA_WU, 3),
    'opt_over_mldsa_lower': round(opt_l['charged_lower_host'] / MLDSA_WU, 3),
    'opt_over_falcon_upper': round(opt_u['charged_upper_host'] / FALCON_WU, 3),
    'slh_over_opt_upper': round(SLH_WU / opt_u['charged_upper_host'], 2),
    'sweep': rows,
    'live': live,
    'z3': z,
    'checks': CHECKS,
    'scope': 'Own reference fixed-sum Winternitz (sha256 chains, per-chain maxima). Charge = 3,907 WU x step time / ML-DSA-44 verify time, 1 compression per step (lower bound). Witness counted as len1 x 33 B items + 5 B counter item. No Core acceptance test. Frozen v1.2 table unchanged.',
    'runtime_s': round(time.time() - T0, 2),
}
allok = all(CHECKS.values())
out['verdict'] = 'RTWFS_W4096_UNCHARGEABLE_SMALL_RADIX_REQUIRED' if allok else 'RTWFS_FAIL'
print(json.dumps(out, indent=1, sort_keys=True))
if allok:
    print('PASS: RT-WFS | 0414 as written %d WU/input (%d/block) | waste 4080 steps | opt w=%d T=%d %d steps %d-%d WU (%.2fx ML-DSA upper)' % (
        spec['cpu_wu_host'], spec['inputs_per_block_host'], opt_u['w'], opt_u['target_sum'], opt_u['verify_steps'],
        opt_l['charged_lower_host'], opt_u['charged_upper_host'], opt_u['charged_upper_host'] / MLDSA_WU))
    sys.exit(0)
print('FAIL: RT-WFS', [k for k, v in CHECKS.items() if not v])
sys.exit(1)
