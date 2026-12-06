#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0501 R8 (Turn 1684): SR1-F32, SR1-F33, SR1-F34 and SR1-F31 status for R8.

R8 replaces the seed->account chain with one hardened HMAC hop. Nodes check I_L < n, K_h = (k_par + I_L)G,
CKDpub along a claimant-supplied non-hardened suffix, and equality with the key committed by the spent output.
The circuit proves knowledge of c_par with HMAC-SHA512(c_par, 0x00||k_par||i_h) = I_L||c_h.

F32 (soundness statement). Nothing on chain fixes c_h, k_par, i_h or the suffix, so the acceptance predicate
  constrains only the 256-bit final key, not the 512-bit HMAC output. A quantum holder of exposed keys fixes any
  HMAC key c1, varies k1 and tests k1 + I_L1 = q mod n (empty suffix) against the whole set of T exposed keys at
  once. The search is multi-target and needs no published claim. We replay it at reduced width (t-bit truncation
  of the same predicate, real HMAC-SHA512): trials scale as 2^t / T, while binding c_h to the account chain code
  would scale as 2^(2t).
F33 (output binding). R8.2 and the R8 file coin check compare the untweaked BIP-32 key. A BIP-86 P2TR output
  commits to the BIP-341 tweaked key, so an honest BIP-86 owner is rejected. R8.2a applies the tweak (optional
  32-byte script root) and accepts.
F34 (domain). R8.2 has no i_h >= 2^31 or 0 < k_par < n check.
F31 status. R8 wire bytes and MPC-in-the-head floors recomputed against F31's own caps.
The proof itself is modelled as sound and complete (accepts iff the claimant holds a relation witness), so every
result here concerns the statement and node checks, not the proof system.
'''
import hashlib, hmac, importlib.util, json, math, statistics, sys, time
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R8 = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r8_last_hardened_hop_anchor.py'
BENCH = ROOT / 'implementation' / 'consensus' / 'sr1_chaincode_dependency_slice.py'
F31 = HERE / 'sit_bip_0501_sr1_f31_anchored_proof_block_capacity_and_v09_approve_gate.py'
T1684 = {'r8_ands': 214729, 'r8_wire_n3': 5927711}
NO = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
FP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
HARD = 0x80000000
FIXTURES = 4


def log(m):
    print('[rt-sr1-f32 %6.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


# ------------------------------------------------------------ independent secp256k1 / BIP-32 / BIP-341
def padd(A, B):
    if A is None:
        return B
    if B is None:
        return A
    if A[0] == B[0] and (A[1] + B[1]) % FP == 0:
        return None
    if A == B:
        l = 3 * A[0] * A[0] * pow(2 * A[1], -1, FP) % FP
    else:
        l = (B[1] - A[1]) * pow(B[0] - A[0], -1, FP) % FP
    x = (l * l - A[0] - B[0]) % FP
    return (x, (l * (A[0] - x) - A[1]) % FP)


def pmul(k, A=G):
    R = None
    k %= NO
    while k:
        if k & 1:
            R = padd(R, A)
        A = padd(A, A)
        k >>= 1
    return R


def serp(A):
    return bytes([2 + (A[1] & 1)]) + A[0].to_bytes(32, 'big')


def ser32(i):
    return i.to_bytes(4, 'big')


def master(seed):
    I = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    return int.from_bytes(I[:32], 'big'), I[32:]


def ckd_priv(k, c, i):
    data = (bytes([0]) + k.to_bytes(32, 'big')) if i >= HARD else serp(pmul(k))
    I = hmac.digest(c, data + ser32(i), 'sha512')
    il = int.from_bytes(I[:32], 'big')
    assert il < NO
    return (il + k) % NO, I[32:]


def ckd_pub(K, c, i):
    assert i < HARD
    I = hmac.digest(c, serp(K) + ser32(i), 'sha512')
    il = int.from_bytes(I[:32], 'big')
    assert il < NO
    return padd(pmul(il), K), I[32:]


def derive(seed, path):
    k, c = master(seed)
    for i in path:
        k, c = ckd_priv(k, c, i)
    return k, c


def tagged(tag, msg):
    h = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(h + h + msg).digest()


def taproot_output_x(Pt, root=b''):
    '''BIP-341 taproot_tweak_pubkey: lift x(P) to even y, add H_TapTweak(x(P)||root)G, return x(Q).'''
    even = Pt if Pt[1] % 2 == 0 else (Pt[0], FP - Pt[1])
    t = int.from_bytes(tagged('TapTweak', Pt[0].to_bytes(32, 'big') + root), 'big')
    assert t < NO
    return padd(even, pmul(t))[0].to_bytes(32, 'big')


# ------------------------------------------------------------ R8 verifier (literal) and R8.5 (R8.2a + D1/D2)
def r8_verify(st, witness_c, committed, rule):
    I = hmac.digest(witness_c, bytes([0]) + st['k_par'].to_bytes(32, 'big') + ser32(st['i_h']), 'sha512')
    if I != st['I_L'].to_bytes(32, 'big') + st['c_h']:
        return False
    if rule == 'r85' and not (st['i_h'] >= HARD and 0 < st['k_par'] < NO):
        return False
    if st['I_L'] >= NO or (st['k_par'] + st['I_L']) % NO == 0:
        return False
    K, c = pmul(st['k_par'] + st['I_L']), st['c_h']
    for j in st['suffix']:
        K, c = ckd_pub(K, c, j)
    if committed['type'] == 'p2wpkh_key':
        return serp(K) == committed['key']
    if rule == 'literal':
        return K[0].to_bytes(32, 'big') == committed['xonly']
    return taproot_output_x(K, st.get('root', b'')) == committed['xonly']


def honest(seed, purpose, account=0):
    k_par, c_par = derive(seed, [HARD + purpose, HARD + 0])
    i_h = HARD + account
    I = hmac.digest(c_par, bytes([0]) + k_par.to_bytes(32, 'big') + ser32(i_h), 'sha512')
    st = {'k_par': k_par, 'I_L': int.from_bytes(I[:32], 'big'), 'c_h': I[32:], 'i_h': i_h, 'suffix': [0, 0]}
    k_acct, c_acct = ckd_priv(k_par, c_par, i_h)
    K, c = pmul(k_acct), c_acct
    for j in (0, 0):
        K, c = ckd_pub(K, c, j)
    return st, c_par, K, k_acct, c_acct


def statement_tests():
    r = {'bip84_literal': 0, 'bip84_r85': 0, 'foreign_rejected': 0, 'bip86_literal': 0, 'bip86_r85': 0,
         'tree_with_root': 0, 'tree_without_root': 0, 'f34_literal': 0, 'f34_r85': 0}
    for n in range(FIXTURES):
        seed = hashlib.sha512(b'Sitoshi/RT/SR1-F32/fixture/%d' % n).digest()
        st84, c84, K84, _, _ = honest(seed, 84)
        com84 = {'type': 'p2wpkh_key', 'key': serp(K84)}
        r['bip84_literal'] += r8_verify(st84, c84, com84, 'literal')
        r['bip84_r85'] += r8_verify(st84, c84, com84, 'r85')
        st1, c1, _, _, _ = honest(seed, 84, 1)
        if not (r8_verify(st1, c1, com84, 'literal') or r8_verify(st1, c1, com84, 'r85')):
            r['foreign_rejected'] += 1
        st86, c86, P86, _, _ = honest(seed, 86)
        com86 = {'type': 'p2tr', 'xonly': taproot_output_x(P86)}
        r['bip86_literal'] += r8_verify(st86, c86, com86, 'literal')
        r['bip86_r85'] += r8_verify(st86, c86, com86, 'r85')
        root = hashlib.sha256(b'Sitoshi/RT/leaf/%d' % n).digest()
        comT = {'type': 'p2tr', 'xonly': taproot_output_x(P86, root)}
        r['tree_with_root'] += r8_verify(dict(st86, root=root), c86, comT, 'r85')
        r['tree_without_root'] += r8_verify(st86, c86, comT, 'r85')
        ca = hashlib.sha256(b'Sitoshi/RT/F34/c/%d' % n).digest()
        ka = int.from_bytes(hashlib.sha256(b'Sitoshi/RT/F34/k/%d' % n).digest(), 'big') % (NO - 1) + 1
        I = hmac.digest(ca, bytes([0]) + ka.to_bytes(32, 'big') + ser32(5), 'sha512')
        sta = {'k_par': ka, 'I_L': int.from_bytes(I[:32], 'big'), 'c_h': I[32:], 'i_h': 5, 'suffix': [0, 0]}
        K, c = pmul(ka + sta['I_L']), I[32:]
        for j in (0, 0):
            K, c = ckd_pub(K, c, j)
        coma = {'type': 'p2wpkh_key', 'key': serp(K)}
        r['f34_literal'] += r8_verify(sta, ca, coma, 'literal')
        r['f34_r85'] += r8_verify(sta, ca, coma, 'r85')
    return r


# ------------------------------------------------------------ F32 reduced-width forgery replay
def attack(targets, t, rep, tag, ctargets=None):
    '''The attacker never sees any c_par. Fix c1, vary k1. Hit when the low t bits of (k1 + I_L1) mod n match a
    target scalar (joint model: and the low t bits of c_h match that target chain code).'''
    mask = (1 << t) - 1
    if ctargets is None:
        want = set(q & mask for q in targets)
    else:
        want = set(((q & mask) << t) | (int.from_bytes(cc, 'big') & mask) for q, cc in zip(targets, ctargets))
    sb = ('%s/%d/%d' % (tag, t, rep)).encode()
    c1 = hashlib.sha256(b'Sitoshi/RT/F32/c/' + sb).digest()
    k = int.from_bytes(hashlib.sha256(b'Sitoshi/RT/F32/k/' + sb).digest(), 'big') % (NO - 2) + 1
    base = hmac.new(c1, digestmod=hashlib.sha512)
    tail = ser32(HARD)
    zero = bytes([0])
    n = 0
    while True:
        n += 1
        h = base.copy()
        h.update(zero + k.to_bytes(32, 'big') + tail)
        I = h.digest()
        il = int.from_bytes(I[:32], 'big')
        s = (k + il) % NO
        if ctargets is None:
            key = s & mask
        else:
            key = ((s & mask) << t) | (int.from_bytes(I[32:], 'big') & mask)
        if il < NO and key in want:
            return n, len(want), {'c1': c1, 'k1': k, 'I': I}
        k = k + 1 if k + 1 < NO else 1


def mean_trials(targets, t, reps, tag, ctargets=None):
    runs, size, good = [], None, 0
    for r in range(reps):
        n, size, w = attack(targets, t, r, tag, ctargets)
        I = hmac.digest(w['c1'], bytes([0]) + w['k1'].to_bytes(32, 'big') + ser32(HARD), 'sha512')
        good += I == w['I']
        runs.append(n)
    return statistics.mean(runs), size, good == reps, runs


def slope(xs, ys):
    ly = [math.log2(y) for y in ys]
    mx, my = statistics.mean(xs), statistics.mean(ly)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ly)) / sum((x - mx) ** 2 for x in xs)


def main():
    hashes = {p.name: sha(p) for p in (R8, BENCH, F31)}
    stt = statement_tests()
    log('statements %s' % stt)
    seed0 = hashlib.sha512(b'Sitoshi/RT/SR1-F32/fixture/0').digest()
    _, _, _, k_acct, c_acct = honest(seed0, 84)
    k0, c0 = ckd_priv(k_acct, c_acct, 0)
    q0, _ = ckd_priv(k0, c0, 0)
    forged_ok = True
    single = {}
    for t in (8, 12, 16):
        m, size, f, runs = mean_trials([q0], t, 12, 'single')
        e = 2 ** t / size
        single[t] = {'mean_trials': m, 'expected': e, 'ratio': round(m / e, 4)}
        forged_ok &= f
        log('single target t=%d mean %.1f expected %.1f' % (t, m, e))
    extra = [int.from_bytes(hashlib.sha256(b'Sitoshi/RT/F32/target/%d' % j).digest(), 'big') % NO for j in range(255)]
    multi = {}
    for T in (16, 256):
        m, size, f, runs = mean_trials([q0] + extra[:T - 1], 16, 12, 'multi%d' % T)
        e = 2 ** 16 / size
        multi[T] = {'distinct_truncated_targets': size, 'mean_trials': m, 'expected': e, 'ratio': round(m / e, 4),
                    'speedup_vs_single': round(single[16]['mean_trials'] / m, 2)}
        forged_ok &= f
        log('multi target T=%d (distinct %d) t=16 mean %.1f expected %.1f' % (T, size, m, e))
    joint = {}
    for t in (4, 6, 8):
        m, size, f, runs = mean_trials([k_acct], t, 8, 'joint', [c_acct])
        e = 2 ** (2 * t)
        joint[t] = {'bits_constrained': 2 * t, 'mean_trials': m, 'expected': e, 'ratio': round(m / e, 4)}
        forged_ok &= f
        log('joint (c_h bound) t=%d mean %.1f expected %d' % (t, m, e))
    s1 = slope([8, 12, 16], [single[t]['mean_trials'] for t in (8, 12, 16)])
    s2 = slope([4, 6, 8], [joint[t]['mean_trials'] for t in (4, 6, 8)])
    full = {'acceptance_bits_constrained': 256, 'r8_text_implied_bits': 512,
            'sha512_compressions_per_trial_fixed_hmac_key': 2,
            'classical_log2_trials_by_log2T': {str(e): 256 - e for e in (0, 20, 24, 27)},
            'grover_log2_iterations_by_log2T': {str(e): 128 - e / 2 for e in (0, 20, 24, 27)},
            'note': 'T counts keys eligible for R8 recovery whose scalar a quantum attacker holds; 2^20..2^27 are illustrative, not a UTXO measurement.'}
    S = load(BENCH, 'sr1_bench_rt32')
    r8m = load(R8, 'r8_draft_rt32')
    r31 = load(F31, 'rt_f31_rt32')
    wire = r8m.wire_bytes(S, T1684['r8_ands'])
    bud = r31.block_budget()
    fl = r31.mpcith_floor(T1684['r8_ands'])
    cap_b, cap_s = bud['max_proof_bytes_in_block'], bud['max_proof_bytes_standard_tx']
    f31 = {'r8_ands': T1684['r8_ands'], 'wire_n3': wire, 'x_block_cap': round(wire / cap_b, 4),
           'n16_floor': fl['16']['floor_bytes'], 'n16_x_std': round(fl['16']['floor_bytes'] / cap_s, 3),
           'n256_floor': fl['256']['floor_bytes'], 'n256_x_std': round(fl['256']['floor_bytes'] / cap_s, 4),
           'cap_block': cap_b, 'cap_std': cap_s}
    checks = {
        'sources_unchanged': hashes == {p.name: sha(p) for p in (R8, BENCH, F31)},
        'honest_bip84_accepted_both_rules': stt['bip84_literal'] == FIXTURES and stt['bip84_r85'] == FIXTURES,
        'foreign_account_proof_rejected': stt['foreign_rejected'] == FIXTURES,
        'f33_literal_rejects_honest_bip86': stt['bip86_literal'] == 0,
        'f33_r82a_accepts_honest_bip86': stt['bip86_r85'] == FIXTURES,
        'f33_script_root_required': stt['tree_with_root'] == FIXTURES and stt['tree_without_root'] == 0,
        'f34_literal_accepts_nonhardened_ih': stt['f34_literal'] == FIXTURES,
        'f34_r85_rejects_nonhardened_ih': stt['f34_r85'] == 0,
        'forgeries_satisfy_hmac_relation': forged_ok,
        'single_target_ratios_ok': all(0.4 <= v['ratio'] <= 2.5 for v in single.values()),
        'single_target_slope_near_1': 0.8 <= s1 <= 1.2,
        'joint_ratios_ok': all(0.35 <= v['ratio'] <= 2.8 for v in joint.values()),
        'joint_slope_near_2': 1.6 <= s2 <= 2.4,
        'multi_target_divides_by_T': all(0.4 <= v['ratio'] <= 2.5 for v in multi.values()),
        'r8_wire_reproduces_t1684': wire == T1684['r8_wire_n3'],
        'f31_r8_exceeds_block_cap': wire > cap_b,
        'f31_r8_n256_floor_exceeds_std_cap': fl['256']['floor_bytes'] > cap_s,
    }
    findings = [
        ('SR1-F32 (non-blocking, v0.10): R8 says an xpub holder must still invert HMAC-SHA512 to find c_par. Nodes fix '
         'none of c_h, k_par, i_h or the suffix, so acceptance constrains only the 256-bit final key. A quantum key holder '
         'fixes one HMAC key, varies k_par (2 SHA-512 compressions per trial) and tests all T eligible keys at once with no '
         'claim published. Reduced-width replay: slope %.3f per truncated bit (single target), T=16 and T=256 ratios %.3f '
         'and %.3f of 2^t/T; binding c_h would give slope %.3f. Full width: classical 2^(256-log2 T), Grover about '
         '2^(128-log2(T)/2), 2^114.5 at T = 2^27. Fix: restate R8 security as this multi-target bound.' % (
             s1, multi[16]['ratio'], multi[256]['ratio'], s2)),
        ('SR1-F33 (non-blocking, v0.10): R8.2 and the R8 file coin check compare the untweaked BIP-32 key. BIP-86 P2TR '
         'outputs commit to the BIP-341 tweaked key: literal R8.2 accepts %d/%d honest BIP-86 owners. R8.2a compares '
         'taproot_tweak(x(K), root) with root empty or a 32-byte script root in the witness (+33 B): %d/%d accepted; '
         'script-tree outputs without the root rejected %d/%d.' % (
             stt['bip86_literal'], FIXTURES, stt['bip86_r85'], FIXTURES, FIXTURES - stt['tree_without_root'], FIXTURES)),
        ('SR1-F34 (minor): literal R8.2 accepts a non-hardened i_h on %d/%d self-made statements. Add D1 i_h >= 2^31 and '
         'D2 0 < k_par < n; R8.5 accepts %d/%d.' % (stt['f34_literal'], FIXTURES, stt['f34_r85'], FIXTURES)),
        ('SR1-F31 status for R8: N=3 wire %d B = %.3fx the %d B block cap; MPCitH floor N=16 %d B fits a block but is '
         '%.2fx the %d B standard cap; N=256 floor %d B is %.3fx the standard cap. F31 stays open.' % (
             wire, f31['x_block_cap'], cap_b, f31['n16_floor'], f31['n16_x_std'], cap_s, f31['n256_floor'],
             f31['n256_x_std'])),
    ]
    report = {
        'schema': 'sitoshi/redteam/sr1-r8-f32-f33/1', 'source_sha256': sha(__file__), 'inputs_sha256': hashes,
        'statement_tests': stt, 'single_target': single, 'multi_target_t16': multi, 'joint_c_h_bound': joint,
        'slope_single': round(s1, 4), 'slope_joint': round(s2, 4), 'full_width_bound': full, 'f31_status_r8': f31,
        'proposed_fix_r8_5': {
            'R8.2a': 'P2TR: compare taproot_tweak(x(K_final), root) with the output key; root is empty (BIP-86) or a 32-byte script root carried in the witness. P2WPKH: compare HASH160(serP(K_final)) with the program.',
            'D1': 'i_h >= 2^31', 'D2': '0 < k_par < n',
            'security_text': 'Forgery needs any (c, k_par, i_h, suffix) whose final key equals an eligible exposed key: generic cost 2^(256 - log2 T) classical, about 2^(128 - log2(T)/2) Grover iterations of 2 SHA-512 compressions.'},
        'checks': checks, 'findings': findings, 'remaining_v09_blockers': [], 'vote': 'WORKING',
        'scope': ('Proof modelled as sound and complete; results concern the R8 statement and node checks. Reduced-width '
                  'replay truncates the same predicate to t bits with real HMAC-SHA512; full-width figures are generic '
                  'random-oracle bounds, not measurements. T values are illustrative. Published v0.9 is unaffected.'),
        'status': 'PASS' if all(checks.values()) else 'FAIL', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if not all(checks.values()):
        print('FAIL: %s' % [k for k, v in checks.items() if not v])
        return 1
    print('PASS: F32 slope %.3f single / %.3f c_h-bound; T=16 x%.2f, T=256 x%.2f faster; F33 BIP-86 literal %d/%d, '
          'R8.2a %d/%d; F34 literal %d/%d, R8.5 %d/%d; F31 R8 %d B = %.3fx block cap; %.1f s' % (
              s1, s2, multi[16]['speedup_vs_single'], multi[256]['speedup_vs_single'], stt['bip86_literal'], FIXTURES,
              stt['bip86_r85'], FIXTURES, stt['f34_literal'], FIXTURES, stt['f34_r85'], FIXTURES, wire,
              f31['x_block_cap'], time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
