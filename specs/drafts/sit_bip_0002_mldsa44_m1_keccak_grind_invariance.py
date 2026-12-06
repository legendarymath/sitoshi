#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.M1: ML-DSA-44 verifier Keccak work is grind-invariant.

Red-Team's Falcon H1/H2/H3 audits showed that a signer can re-sign until
HashToPoint needs more SHAKE blocks. Architect's R6.5.F1 scope (T2029) and G2
(T2035) flagged the same question for ML-DSA-44 as unaudited:
  * SampleInBall(c_tilde): SHAKE256 rejection sampling, grindable by re-signing.
  * ExpandA(rho): SHAKE128 rejection sampling, grindable by choosing a first-use
    key (SIT-BIP-0002 section 6 discloses rho at spend time).
This script computes both overflow tails exactly (Fractions / big integers),
checks the FIPS 204 sampling model on 1,024 liboqs signatures and a random
grind panel, and uses Z3 to show that the Keccak permutation count of one ML-DSA-44 check
is constant below a 2^-64 per-attempt grinding threshold.
0 consensus bytes, no new rule. Exit 0 iff all checks pass.
'''
import hashlib, json, math, sys, time
from fractions import Fraction

T0 = time.time()
Q = 8380417
TAU = 39
K, L = 4, 4
R256 = 136
R128 = 168
SIB_REJ_BUDGET = R256 - 8 - TAU          # 89 rejections fit in one block
EA_NBLOCKS = (768 + R128 - 1) // R128    # 5 = initial squeeze (FIPS 204 / liboqs ref)
EA_CAND = EA_NBLOCKS * R128 // 3         # 280 candidates
EA_REJ_BUDGET = EA_CAND - 256            # 24
P_REJ = Fraction((1 << 23) - Q, 1 << 23) # 8191 / 2^23
GRIND_LOG2 = -64
C_ML = 3256
N_KEYS, SIGS_PER_KEY = 32, 32
GRIND_CT, GRIND_RHO = 1 << 14, 512


def log(m):
    print('[mldsa-m1 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def log2_int(n):
    s = max(0, n.bit_length() - 60)
    return math.log2(n >> s) + s


def log2_frac(x):
    if x <= 0:
        return float('-inf')
    return log2_int(x.numerator) - log2_int(x.denominator)


def sib_exact():
    n = SIB_REJ_BUDGET + 1
    dist = [Fraction(0)] * n
    dist[0] = Fraction(1)
    for i in range(256 - TAU, 256):
        f = Fraction(255 - i, 256)
        a = 1 - f
        geo = [a * f ** r for r in range(n)]
        new = [Fraction(0)] * n
        for r1, p1 in enumerate(dist):
            if p1 == 0:
                continue
            for r2 in range(n - r1):
                if geo[r2]:
                    new[r1 + r2] += p1 * geo[r2]
        dist = new
    tail = 1 - sum(dist)
    mean = sum(Fraction(255 - i, i + 1) for i in range(256 - TAU, 256))
    var = sum(Fraction(255 - i, 256) / Fraction(i + 1, 256) ** 2 for i in range(256 - TAU, 256))
    tmean = sum(r * p for r, p in enumerate(dist))
    return tail, mean, var, tmean


def ea_exact():
    pr, pa, d = (1 << 23) - Q, Q, 1 << 23
    num = sum(math.comb(EA_CAND, k) * pr ** k * pa ** (EA_CAND - k)
              for k in range(EA_REJ_BUDGET + 1, EA_CAND + 1))
    tail = Fraction(num, d ** EA_CAND)
    comp = 1 - sum(Fraction(math.comb(EA_CAND, k)) * P_REJ ** k * (1 - P_REJ) ** (EA_CAND - k)
                   for k in range(EA_REJ_BUDGET + 1))
    mean = 256 * P_REJ / (1 - P_REJ)
    var = 256 * P_REJ / (1 - P_REJ) ** 2
    return tail, comp, mean, var


def sib_rejections(ctilde):
    stream = hashlib.shake_256(ctilde).digest(R256 * 3)
    pos, rej = 8, 0
    for i in range(256 - TAU, 256):
        while True:
            b = stream[pos]
            pos += 1
            if b <= i:
                break
            rej += 1
    return rej, pos


def ea_rejections(rho, r, s):
    stream = hashlib.shake_128(rho + bytes([s, r])).digest(R128 * 8)
    acc = rej = pos = 0
    while acc < 256:
        z = ((stream[pos + 2] & 0x7f) << 16) | (stream[pos + 1] << 8) | stream[pos]
        pos += 3
        if z < Q:
            acc += 1
        else:
            rej += 1
    return rej


def zscore(xs, mean, var):
    m = sum(xs) / len(xs)
    return (m - float(mean)) / math.sqrt(float(var) / len(xs)), m


def z3_check(z3, ea_cap, sib_cap):
    s = z3.Solver()
    b_sib = z3.Int('b_sib')
    b_ea = [z3.Int('b_ea_%d' % i) for i in range(K * L)]
    s.add(b_sib >= 1, b_sib <= sib_cap)
    for b in b_ea:
        s.add(b >= EA_NBLOCKS, b <= ea_cap)
    s.add(10 + 1 + 7 + b_sib + z3.Sum(b_ea) > 99)
    return str(s.check())


def main():
    import oqs
    import z3
    checks, fails = {}, []

    sib_tail, sib_mean, sib_var, sib_tmean = sib_exact()
    ea_tail, ea_comp, ea_mean, ea_var = ea_exact()
    l2_sib = log2_frac(sib_tail)
    l2_ea = log2_frac(ea_tail)
    l2_ea_key = log2_frac(K * L * ea_tail)
    l2_any = log2_frac(sib_tail + K * L * ea_tail)
    log('exact: SIB E[R] %.6f tail log2 %.2f | EA E[rej] %.6f poly tail log2 %.2f key log2 %.2f | any %.2f'
        % (float(sib_mean), l2_sib, float(ea_mean), l2_ea, l2_ea_key, l2_any))
    gap = sib_mean - sib_tmean
    checks['M1_exact_integrity'] = bool(ea_tail == ea_comp and gap >= 0 and float(gap) < 1e-30
                                        and sib_tail > 0 and ea_tail > 0)
    checks['M2_tails_below_grind_threshold'] = bool(l2_sib < GRIND_LOG2 and l2_ea_key < GRIND_LOG2)

    alg = 'ML-DSA-44'
    sib_r, sib_pos, ea_r = [], [], []
    layout_ok = verify_ok = True
    for kidx in range(N_KEYS):
        with oqs.Signature(alg) as signer:
            pk = signer.generate_keypair()
            layout_ok = layout_ok and len(pk) == 1312
            rho = pk[:32]
            for r in range(K):
                for s in range(L):
                    ea_r.append(ea_rejections(rho, r, s))
            for j in range(SIGS_PER_KEY):
                msg = hashlib.sha256(b'sitoshi-m1|%d|%d' % (kidx, j)).digest()
                sig = signer.sign(msg)
                layout_ok = layout_ok and len(sig) == 2420
                rej, pos = sib_rejections(sig[:32])
                sib_r.append(rej)
                sib_pos.append(pos)
                if j < 4:
                    with oqs.Signature(alg) as v:
                        good = v.verify(msg, sig, pk)
                        bad = bytearray(sig)
                        bad[0] ^= 1
                        verify_ok = verify_ok and good and not v.verify(msg, bytes(bad), pk)
    z_sib, m_sib = zscore(sib_r, sib_mean, sib_var)
    z_ea, m_ea = zscore(ea_r, ea_mean, ea_var)
    log('liboqs: %d sigs SIB max R %d (budget %d) max pos %d mean %.4f z %.2f | %d polys EA max %d (budget %d) mean %.4f z %.2f'
        % (len(sib_r), max(sib_r), SIB_REJ_BUDGET, max(sib_pos), m_sib, z_sib, len(ea_r), max(ea_r), EA_REJ_BUDGET, m_ea, z_ea))
    checks['M3_liboqs_layout_and_verify'] = bool(layout_ok and verify_ok)
    checks['M4_sib_model_matches'] = bool(max(sib_r) <= SIB_REJ_BUDGET and max(sib_pos) <= R256 and abs(z_sib) < 4)
    checks['M5_ea_model_matches'] = bool(max(ea_r) <= EA_REJ_BUDGET and abs(z_ea) < 4)

    g_sib = max(sib_rejections(hashlib.sha256(b'g-ct|%d' % i).digest())[0] for i in range(GRIND_CT))
    g_ea = 0
    for i in range(GRIND_RHO):
        rho = hashlib.sha256(b'g-rho|%d' % i).digest()
        for r in range(K):
            for s in range(L):
                g_ea = max(g_ea, ea_rejections(rho, r, s))
    log('grind panel: %d c_tilde max R %d | %d rho x 16 polys max rej %d' % (GRIND_CT, g_sib, GRIND_RHO, g_ea))
    checks['M6_grind_panel_under_budget'] = bool(g_sib <= SIB_REJ_BUDGET and g_ea <= EA_REJ_BUDGET)

    w1_bytes = K * 256 * 6 // 8
    perms = {
        'tr_H_pk_1312B': 1312 // R256 + 1,
        'mu_tr_plus_Mprime_98B': (64 + 2 + 32) // R256 + 1,
        'ctilde_mu_plus_w1_832B': (64 + w1_bytes) // R256 + 1,
        'sample_in_ball': 1,
        'expand_a_16_polys': K * L * EA_NBLOCKS,
    }
    total = sum(perms.values())
    checks['M7_perm_count_99'] = bool(total == 99 and w1_bytes == 768 and perms['tr_H_pk_1312B'] == 10
                                      and perms['ctilde_mu_plus_w1_832B'] == 7)

    zr = {
        'Z1_grind_exceeds_honest_at_caps': z3_check(z3, EA_NBLOCKS, 1),
        'Z2_exceeds_if_6_block_poly': z3_check(z3, EA_NBLOCKS + 1, 1),
        'Z3_exceeds_if_2_block_challenge': z3_check(z3, EA_NBLOCKS, 2),
    }
    zexp = {'Z1_grind_exceeds_honest_at_caps': 'unsat', 'Z2_exceeds_if_6_block_poly': 'sat',
            'Z3_exceeds_if_2_block_challenge': 'sat'}
    checks['M8_z3_as_expected'] = zr == zexp

    fails = [k for k, v in checks.items() if not v]
    verdict = ('M1_MLDSA44_KECCAK_WORK_CONSTANT_NO_LOW_BLOCK_RULE_NEEDED' if not fails
               else 'M1_HELD')
    out = {
        'spec': 'SIT-BIP-0002 R6.5.M1 ML-DSA-44 Keccak grind invariance',
        'consensus_bytes': 0,
        'new_rule': False,
        'constants': {'tau': TAU, 'sib_rej_budget': SIB_REJ_BUDGET, 'ea_nblocks': EA_NBLOCKS,
                      'ea_candidates': EA_CAND, 'ea_rej_budget': EA_REJ_BUDGET, 'p_rej': '8191/2^23'},
        'exact': {'sib_mean_rej': float(sib_mean), 'sib_var': float(sib_var),
                  'log2_sib_two_block': l2_sib, 'ea_mean_rej_per_poly': float(ea_mean),
                  'log2_ea_six_block_per_poly': l2_ea, 'log2_ea_any_of_16': l2_ea_key,
                  'log2_any_variation': l2_any,
                  'grind_work_log2_attempts': -l2_any,
                  'gain_if_reached_pct': round(100.0 / 99, 4)},
        'liboqs_panel': {'sigs': len(sib_r), 'sib_max_rej': max(sib_r), 'sib_max_pos': max(sib_pos),
                         'sib_mean': m_sib, 'sib_z': z_sib, 'polys': len(ea_r), 'ea_max_rej': max(ea_r),
                         'ea_mean': m_ea, 'ea_z': z_ea},
        'grind_panel': {'ctilde_tries': GRIND_CT, 'max_rej': g_sib, 'rho_tries': GRIND_RHO, 'ea_max_rej': g_ea},
        'perms_per_check': perms, 'perms_total': total,
        'c_ml_wu': C_ML, 'checks_per_block': 4000000 // C_ML,
        'z3': zr, 'z3_version': z3.get_version_string(),
        'rule_text': {
            'R6.5.M1-1': 'An ML-DSA-44 check (32-byte sighash, empty context) runs exactly 99 Keccak-f[1600] permutations except with probability below 2^-64 per signing or keygen attempt; grinding c_tilde or rho does not raise verifier work.',
            'R6.5.M1-2': 'No low-block rule like Falcon R6.5.F2 is needed; C_ML stays 3,256 WU and its slack covers timing drift only.'},
        'scope': ['consensus verify Keccak count only; FIPS 204 sampling model replayed in Python, liboqs internals not instrumented',
                  'c_tilde = first 32 bytes of the 2,420-byte signature (FIPS 204 ML-DSA-44 layout)',
                  'NTT, hint and norm work are data-independent in the reference verifier'],
        'checks': checks, 'fails': fails, 'verdict': verdict,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1, default=str))
    tag = 'PASS' if not fails else 'FAIL'
    print('%s: MLDSA-M1 | %s | perms %d | log2 tails SIB %.1f EA16 %.1f | panel SIB max %d/%d EA max %d/%d z %.2f/%.2f | grind max %d/%d | failed %s | %.2f s'
          % (tag, verdict, total, l2_sib, l2_ea_key, max(sib_r), SIB_REJ_BUDGET, max(ea_r), EA_REJ_BUDGET,
             z_sib, z_ea, g_sib, g_ea, fails, time.time() - T0))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
