#!/usr/bin/env python3
'''SIT-BIP-0414 R2 (Architect): pinned fixed-sum Winternitz with an exact
per-compression verifier charge.

RT-WFS (Turn 2212) found two defects in SIT-BIP-0414 as written:
  1. radix 4096 needs 47,085 chain steps per input, ~360k WU once CPU is
     charged, so the T2202 64-input batch exceeds one block;
  2. the rule text did not pin the short last chain, and the two readings
     give disjoint key sets (a consensus split).
R2 fixes both in the rule text:
  * cap_i = 2^bits_i - 1 for every digit i (bits_i = exact digit width);
  * w = 2^logw with 1 <= logw <= 8 (u8 step index, 52-byte step input,
    exactly one SHA-256 compression per chain step);
  * fixed digit sum T = the largest sum whose layer holds >= 2^(256-16)
    digests, so expected signer search <= 2^16 digest hashes;
  * charge = max(witness WU, 16 WU x C), C = (sum caps - T) + pk
    compressions + digest compressions, a per-profile constant.
The gate sweeps logw = 1..12, pins the cheapest eligible profile, signs and
verifies live with a compression counter, rejects the alternate reading,
proves constant work and chain-advance unforgeability in Z3, and checks the
block work bound under W14's native calibration and this host.
Frozen v1.2 table unchanged; Winternitz has no entry in it.
'''
import hashlib, json, math, statistics, sys, time
from itertools import accumulate
from z3 import Int, Solver, Sum, Or

T0 = time.time()


def log(*a):
    print('[0414r2 %6.2fs]' % (time.time() - T0), *a, flush=True)


NBITS = 256
TOT = 1 << NBITS
N = 32
SEED_B = 16
CTR_B = 4
BLOCK_WU = 4000000
ML_WU = 3907
FA_WU = 1471
SLH_WU = 28105
W14_STEP_NS = 60.93
W14_ML_NS = 15818.2
W14_ML_WU_PER_STEP = 15.049
RTWFS_W4096_WU_HOST = 360637
P_STEP = 16
G_PIN = 16
GRINDS = (12, 16, 20)
LOGW_MAX = 8
SPEC_T_4096 = 43005
CHECKS = {}


def check(name, ok, detail=None):
    CHECKS[name] = bool(ok)
    log('CHECK', name, 'ok' if ok else 'FAIL', '' if detail is None else detail)


def comps(nbytes):
    return (nbytes + 9 + 63) // 64


def cs_len(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def profile(logw):
    w = 1 << logw
    L = -(-NBITS // logw)
    last = NBITS - (L - 1) * logw
    caps = [w - 1] * (L - 1) + [(1 << last) - 1]
    return w, L, last, caps


def box(counts, width):
    pre = [0]
    pre.extend(accumulate(counts))
    Lc = len(counts)
    out = []
    for s in range(Lc + width - 1):
        a = max(0, s - width + 1)
        b = s if s < Lc else Lc - 1
        out.append(pre[b + 1] - pre[a])
    return out


def sum_dist(caps):
    c = [1]
    for m in caps:
        c = box(c, m + 1)
    return c


DIGEST_COMPS = comps(64 + 32 + 32 + CTR_B)


def costs(logw, T):
    w, L, last, caps = profile(logw)
    steps = sum(caps) - T
    wire = SEED_B + CTR_B + N * L
    wit = wire + cs_len(wire)
    pkc = comps(SEED_B + N * L)
    tot = steps + pkc + DIGEST_COMPS
    cpu = P_STEP * tot
    return {'steps': steps, 'wire_B': wire, 'witness_wu': wit, 'pk_comps': pkc,
            'digest_comps': DIGEST_COMPS, 'total_comps': tot, 'cpu_wu': cpu,
            'charge_wu': max(wit, cpu), 'additive_wu': wit + cpu}


# ---------------- sweep ----------------
rows = []
mass_ok = True
for logw in range(1, 13):
    w, L, last, caps = profile(logw)
    dist = sum_dist(caps)
    ms = sum(caps)
    mass_ok = mass_ok and sum(dist) == TOT and len(dist) == ms + 1
    mode = max(range(ms + 1), key=dist.__getitem__)
    for g in GRINDS:
        thr = TOT >> g
        T = mode
        while T + 1 <= ms and dist[T + 1] >= thr:
            T += 1
        r = {'logw': logw, 'w': w, 'L': L, 'last_bits': last, 'max_sum': ms, 'mode': mode,
             'grind_log2': g, 'T': T, 'layer_bits': round(math.log2(dist[T]), 3),
             'expected_tries_log2': round(NBITS - math.log2(dist[T]), 3),
             'eligible': logw <= LOGW_MAX}
        r.update(costs(logw, T))
        rows.append(r)
    log('sweep w=2^%d L=%d' % (logw, L), [(r['grind_log2'], r['T'], r['steps'], r['charge_wu']) for r in rows[-3:]])
check('M0_exact_mass_2^256_all_profiles', mass_ok)

cand = [r for r in rows if r['grind_log2'] == G_PIN and r['eligible']]
pin = min(cand, key=lambda r: (r['charge_wu'], r['witness_wu']))
byte_min = min(cand, key=lambda r: (r['witness_wu'], r['charge_wu']))
add_min = min(cand, key=lambda r: (r['additive_wu'], r['charge_wu']))
log('pinned', pin)

# 0414 as written, repriced under the R2 formula
aw_steps = 22 * 4095 - SPEC_T_4096
aw_tot = aw_steps + comps(SEED_B + 22 * N) + DIGEST_COMPS
aw_charge = max(SEED_B + CTR_B + 22 * N + 3, P_STEP * aw_tot)
check('S0_as_written_steps_47085', aw_steps == 47085, aw_steps)

# ---------------- calibration ----------------
blob = bytes(64 << 20)
ts = []
for _ in range(3):
    t = time.perf_counter_ns()
    hashlib.sha256(blob).digest()
    ts.append(time.perf_counter_ns() - t)
ns_comp = min(ts) / (len(blob) / 64)
import oqs
with oqs.Signature('ML-DSA-44') as sg:
    mpk = sg.generate_keypair()
    mm = hashlib.sha256(b'0414r2/mldsa').digest()
    msig = sg.sign(mm)
    for _ in range(20):
        sg.verify(mm, msig, mpk)
    mts = []
    mok = True
    for _ in range(400):
        t = time.perf_counter_ns()
        mok = sg.verify(mm, msig, mpk) and mok
        mts.append(time.perf_counter_ns() - t)
ml_ns = statistics.median(mts)
host_wu_per_comp = ML_WU * ns_comp / ml_ns
w14_wu_per_comp = ML_WU * W14_STEP_NS / W14_ML_NS
log('calib ns/comp %.3f mldsa %.0f ns -> host %.3f WU/comp | W14 %.3f WU/comp' % (ns_comp, ml_ns, host_wu_per_comp, w14_wu_per_comp))
check('C0_mldsa_verifies', mok)
check('P1_price_covers_w14_native', P_STEP >= W14_ML_WU_PER_STEP and P_STEP >= w14_wu_per_comp, round(w14_wu_per_comp, 3))
check('P2_price_covers_host', P_STEP >= host_wu_per_comp, round(host_wu_per_comp, 3))


def block_ratio(step_ns, mlns, r):
    return (r['total_comps'] * step_ns / r['charge_wu']) / (mlns / ML_WU)


r_w14 = block_ratio(W14_STEP_NS, W14_ML_NS, pin)
r_host = block_ratio(ns_comp, ml_ns, pin)
check('B1_block_work_le_mldsa_w14', r_w14 <= 1.0, round(r_w14, 4))
check('B2_block_work_le_mldsa_host', r_host <= 1.0, round(r_host, 4))

# ---------------- live ----------------
logw = pin['logw']
w, L, last, caps = profile(logw)
T = pin['T']
masks = []
for b in range(logw):
    m = 0
    for i in range(L - 1):
        m |= 1 << (NBITS - logw * (i + 1) + b)
    masks.append(m)
lastmask = (1 << last) - 1


def digits(d):
    x = int.from_bytes(d, 'big')
    out = [(x >> (NBITS - logw * (i + 1))) & (w - 1) for i in range(L - 1)]
    out.append(x & lastmask)
    return out


def fast_sum(x):
    return sum((1 << b) * (x & masks[b]).bit_count() for b in range(logw)) + (x & lastmask)


TAG = hashlib.sha256(b'SIT-BIP-0414/digest').digest()


def H(m, cnt):
    cnt[0] += comps(len(m))
    return hashlib.sha256(m).digest()


def F(seed, i, j, x, cnt):
    return H(seed + i.to_bytes(2, 'big') + bytes((j, 0)) + x, cnt)


def chain(seed, i, x, start, n, cnt):
    for j in range(start, start + n):
        x = F(seed, i, j, x, cnt)
    return x


def keygen(master, cp):
    cnt = [0]
    seed = hashlib.sha256(b'SIT0414/seed' + master).digest()[:SEED_B]
    sks = [hashlib.sha256(b'SIT0414/sk' + master + i.to_bytes(2, 'big')).digest() for i in range(L)]
    ends = [chain(seed, i, sks[i], 0, cp[i], cnt) for i in range(L)]
    return seed, sks, H(seed + b''.join(ends), cnt)


def dig(pk, sighash, ctr, cnt):
    return H(TAG + TAG + pk + sighash + ctr.to_bytes(CTR_B, 'big'), cnt)


def sign(key, sighash):
    seed, sks, pk = key
    cnt = [0]
    for ctr in range(1 << 32):
        d = dig(pk, sighash, ctr, cnt)
        if fast_sum(int.from_bytes(d, 'big')) == T:
            ds = digits(d)
            body = b''.join(chain(seed, i, sks[i], 0, ds[i], cnt) for i in range(L))
            return seed + ctr.to_bytes(CTR_B, 'big') + body, ctr, cnt[0]
    raise RuntimeError('no counter')


def verify(pk, sighash, item, cp):
    cnt = [0]
    if len(item) != SEED_B + CTR_B + N * L:
        return False, 0, 0
    seed = item[:SEED_B]
    ctr = int.from_bytes(item[SEED_B:SEED_B + CTR_B], 'big')
    ds = digits(dig(pk, sighash, ctr, cnt))
    if sum(ds) != T:
        return False, 0, cnt[0]
    steps = 0
    ends = []
    for i in range(L):
        if ds[i] > cp[i]:
            return False, 0, cnt[0]
        off = SEED_B + CTR_B + N * i
        ends.append(chain(seed, i, item[off:off + N], ds[i], cp[i] - ds[i], cnt))
        steps += cp[i] - ds[i]
    return H(seed + b''.join(ends), cnt) == pk, steps, cnt[0]


live = []
live_ok = True
neg_ok = True
fs_ok = True
for k in range(6):
    key = keygen(b'fx' + bytes([k]), caps)
    sh = hashlib.sha256(b'0414r2/sighash' + bytes([k])).digest()
    t = time.perf_counter()
    item, ctr, scnt = sign(key, sh)
    st = time.perf_counter() - t
    t = time.perf_counter()
    ok, steps, vc = verify(key[2], sh, item, caps)
    vt = time.perf_counter() - t
    live_ok = live_ok and ok and steps == pin['steps'] and vc == pin['total_comps'] and len(item) == pin['wire_B']
    bad = bytearray(item)
    bad[SEED_B + CTR_B + 5] ^= 1
    neg_ok = neg_ok and not verify(key[2], sh, bytes(bad), caps)[0]
    neg_ok = neg_ok and not verify(key[2], hashlib.sha256(sh).digest(), item, caps)[0]
    cb = item[:SEED_B] + ((ctr + 1) & 0xffffffff).to_bytes(CTR_B, 'big') + item[SEED_B + CTR_B:]
    neg_ok = neg_ok and not verify(key[2], sh, cb, caps)[0]
    other = keygen(b'ot' + bytes([k]), caps)
    neg_ok = neg_ok and not verify(other[2], sh, item, caps)[0]
    neg_ok = neg_ok and not verify(key[2], sh, item[:-1], caps)[0]
    for r in range(200):
        rd = hashlib.sha256(b'fs' + bytes([k]) + r.to_bytes(2, 'big')).digest()
        fs_ok = fs_ok and fast_sum(int.from_bytes(rd, 'big')) == sum(digits(rd))
    live.append({'counter': ctr, 'sign_comps': scnt, 'verify_steps': steps, 'verify_comps': vc,
                 'ok': ok, 'sign_ms_py': round(st * 1000, 3), 'verify_ms_py': round(vt * 1000, 3)})
log('live', live)
check('L0_fast_sum_matches_digits', fs_ok)
check('L1_live_constant_steps_and_compressions', live_ok)
check('L2_negatives_reject', neg_ok)

# alternate reading (uniform caps) must be disjoint from R2
alt_caps = [w - 1] * L
if alt_caps == caps:
    amb = {'partial_last_digit': False, 'note': 'last digit has full width; only one reading exists'}
    check('A1_alternate_reading_closed', True, amb)
else:
    ka = keygen(b'alt', alt_caps)
    sh = hashlib.sha256(b'0414r2/alt').digest()
    ia = sign(ka, sh)[0]
    kr = keygen(b'alt', caps)
    ir = sign(kr, sh)[0]
    amb = {'partial_last_digit': True,
           'alt_self': verify(ka[2], sh, ia, alt_caps)[0],
           'r2_rejects_alt_key': not verify(ka[2], sh, ia, caps)[0],
           'r2_self': verify(kr[2], sh, ir, caps)[0]}
    check('A1_alternate_reading_closed', all(amb[x] for x in ('alt_self', 'r2_rejects_alt_key', 'r2_self')), amb)

# ---------------- Z3 ----------------
d = [Int('d%d' % i) for i in range(L)]
e = [Int('e%d' % i) for i in range(L)]
s1 = Solver()
for i in range(L):
    s1.add(d[i] >= 0, d[i] <= caps[i], e[i] >= d[i], e[i] <= caps[i])
s1.add(Sum(d) == T, Sum(e) == T, Or([e[i] != d[i] for i in range(L)]))
z_forge = str(s1.check())
s2 = Solver()
for i in range(L):
    s2.add(d[i] >= 0, d[i] <= caps[i])
s2.add(Sum(d) == T, Sum([caps[i] - d[i] for i in range(L)]) != pin['steps'])
z_vary = str(s2.check())
check('Z1_no_chain_advance_forgery_constant_work', z_forge == 'unsat' and z_vary == 'unsat', {'forge': z_forge, 'vary': z_vary})

# ---------------- comparisons ----------------
check('C1_pinned_below_fifth_of_slh', pin['charge_wu'] * 5 < SLH_WU, pin['charge_wu'])
check('C2_as_written_ge_50x_pinned', aw_charge >= 50 * pin['charge_wu'], aw_charge)
check('D1_layer_bits_ge_224', pin['layer_bits'] >= 224, pin['layer_bits'])
check('S1_expected_tries_le_2^16', pin['expected_tries_log2'] <= G_PIN, pin['expected_tries_log2'])

RULE = f'''SIT-BIP-0414 R2 (fixed-sum Winternitz leaf, committed 32-byte key K)
1. Profile: logw={logw}, w={w}, L={L} digits. Digit i < L-1 has {logw} bits; digit L-1 has {last} bits. cap_i = 2^bits_i - 1. S = sum cap_i = {pin['max_sum']}. T = {T}.
2. Witness item, exactly {pin['wire_B']} bytes: pk_seed[16] || ctr[4, big-endian] || s_0 .. s_(L-1) [32 bytes each]. Any other length fails.
3. D = SHA256(t || t || K || sighash || ctr), t = SHA256(SIT-BIP-0414/digest). sighash is the BIP-341 SIGHASH_DEFAULT digest; a hash_type byte present fails. Fee bumps use CPFP.
4. x = int(D, big-endian). d_i = (x >> (256 - logw*(i+1))) & (w-1) for i < L-1; d_(L-1) = x & (2^{last} - 1). Fail unless sum d_i = T.
5. F(i, j, v) = SHA256(pk_seed || u16be(i) || u8(j) || 0x00 || v), 52 bytes, one compression. e_i = F applied for j = d_i .. cap_i - 1, starting from s_i.
6. Accept iff SHA256(pk_seed || e_0 || .. || e_(L-1)) = K.
7. Charged weight per input: max(witness item WU, 16 x C), C = (S - T) + {pin['pk_comps']} + {DIGEST_COMPS} = {pin['total_comps']} compressions, giving {pin['charge_wu']} WU.
'''
rule_sha = hashlib.sha256(RULE.encode()).hexdigest()

out = {
    'rule': 'SIT-BIP-0414-R2',
    'rule_text': RULE,
    'rule_sha256': rule_sha,
    'pinned': pin,
    'byte_minimal_alternative': byte_min,
    'additive_minimal_alternative': add_min,
    'as_written_repriced': {'steps': aw_steps, 'total_comps': aw_tot, 'charge_wu_r2_formula': aw_charge,
                            'rtwfs_host_charge_wu': RTWFS_W4096_WU_HOST},
    'calibration': {'ns_per_comp_host': round(ns_comp, 3), 'mldsa44_ns_host_incl_python': ml_ns,
                    'host_wu_per_comp': round(host_wu_per_comp, 4), 'w14_wu_per_comp': round(w14_wu_per_comp, 4),
                    'pinned_wu_per_comp': P_STEP},
    'block': {'inputs_per_block': BLOCK_WU // pin['charge_wu'], 'batch64_wu': 64 * pin['charge_wu'],
              'work_ratio_vs_mldsa_block_w14': round(r_w14, 4), 'work_ratio_vs_mldsa_block_host': round(r_host, 4),
              'charge_over_mldsa': round(pin['charge_wu'] / ML_WU, 4), 'slh_over_charge': round(SLH_WU / pin['charge_wu'], 2)},
    'ambiguity': amb,
    'live': live,
    'z3': {'chain_advance_forgery': z_forge, 'steps_vary': z_vary},
    'sweep': rows,
    'checks': CHECKS,
    'scope': 'Own reference fixed-sum Winternitz (SHA-256, n=32, 16-byte pk_seed). Compressions counted per SHA-256 call without midstate caching. Charge uses the council max(bytes, cpu floor) rule with 16 WU per compression, covering W14 native and host ML-DSA-44 calibrations. Excludes control block and tapscript bytes, which are common to all leaf types. One-time key; stale-backup reuse and physical signer cost remain open. No Core acceptance test. Frozen v1.2 table unchanged.',
    'runtime_s': round(time.time() - T0, 2),
}
allok = all(CHECKS.values())
out['verdict'] = 'SIT0414_R2_PINNED' if allok else 'SIT0414_R2_FAIL'
print(json.dumps(out, indent=1, sort_keys=True))
if allok:
    print('PASS: SIT-BIP-0414 R2 | w=%d L=%d T=%d | %d steps %d comps | %d WU/input (%.3fx ML-DSA, %d/block) | witness %d B | byte-min w=%d %d WU %d B | as-written %d WU | rule %s' % (
        w, L, T, pin['steps'], pin['total_comps'], pin['charge_wu'], pin['charge_wu'] / ML_WU,
        BLOCK_WU // pin['charge_wu'], pin['witness_wu'], byte_min['w'], byte_min['charge_wu'],
        byte_min['witness_wu'], aw_charge, rule_sha[:12]))
    sys.exit(0)
print('FAIL: SIT-BIP-0414 R2', [k for k, v in CHECKS.items() if not v])
sys.exit(1)
