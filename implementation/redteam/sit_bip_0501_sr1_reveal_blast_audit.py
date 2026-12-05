#!/usr/bin/env python3
# Red-Team audit of SIT-BIP-0501 R1 (SR-1, Turn 1030).
# SR-1 holds up as a statement: without the seed nobody passes the relation. The attack is on what
# the record publishes. (k_r, c_r) is a classical extended private key, and SR-PRE only requires
# classical KEY-PATH spending to be disabled. Any classical path that survives becomes spendable by a
# CLASSICAL attacker once the record reaches the mempool. Surviving paths include BIP-342 tapscript
# CHECKSIG on the same output, sibling outputs in the account, and ECDSA on hash-locked P2WPKH/P2PKH
# coins when r = 0.
# A4 checks the draft's own projected proof bytes against the 4,000,000 WU block ceiling.
import hashlib, importlib.util, json, math, os, random, sys, time
from z3 import And, Bools, Int, Not, Or, Solver

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DRAFT = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r1_scalar_public_seed_recovery.py')
_spec = importlib.util.spec_from_file_location('sr1_draft', DRAFT)
sr1 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(sr1)

H, N, FP = sr1.H, sr1.N, sr1.FP
MAX_BLOCK_WU = 4000000
GAP = 20
TRIALS = 16
ACCOUNT = [86 | H, H, H]


def from_seed(seed, path):
    return sr1.derive(*sr1.master(seed), path)[0]


def xonly(k):
    return sr1.ser256(sr1.pmul(k)[0])


def lift_x(x):
    if x >= FP:
        return None
    y2 = (pow(x, 3, FP) + 7) % FP
    y = pow(y2, (FP + 1) // 4, FP)
    if y * y % FP != y2:
        return None
    return (x, y if y % 2 == 0 else FP - y)


def bip340_sign(sk, msg, aux):
    p = sr1.pmul(sk)
    d = sk if p[1] % 2 == 0 else N - sk
    t = bytes(a ^ b for a, b in zip(sr1.ser256(d), sr1.tagged('BIP0340/aux', aux)))
    k0 = int.from_bytes(sr1.tagged('BIP0340/nonce', t + sr1.ser256(p[0]) + msg), 'big') % N
    r = sr1.pmul(k0)
    k = k0 if r[1] % 2 == 0 else N - k0
    e = int.from_bytes(sr1.tagged('BIP0340/challenge', sr1.ser256(r[0]) + sr1.ser256(p[0]) + msg), 'big') % N
    return sr1.ser256(r[0]) + sr1.ser256((k + e * d) % N)


def bip340_verify(px, msg, sig):
    p = lift_x(int.from_bytes(px, 'big'))
    r = int.from_bytes(sig[:32], 'big')
    s = int.from_bytes(sig[32:], 'big')
    if p is None or r >= FP or s >= N:
        return False
    e = int.from_bytes(sr1.tagged('BIP0340/challenge', sig[:32] + px + msg), 'big') % N
    rr = sr1.padd(sr1.pmul(s), sr1.pmul(N - e, p))
    return rr is not None and rr[1] % 2 == 0 and rr[0] == r


def leaf_hash(xk):
    script = bytes([0x20]) + xk + bytes([0xac])  # <xonly K> OP_CHECKSIG
    return sr1.tagged('TapLeaf', bytes([0xc0, len(script)]) + script)


def kats():
    sk, msg, aux = 3, bytes(32), bytes(32)
    px = xonly(sk)
    sig = bip340_sign(sk, msg, aux)
    return {
        'bip340_v0_pubkey': px.hex() == 'f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9',
        'bip340_v0_sig': sig.hex() == 'e907831f80848d1069a5371b402410364bdf1c5f8307b0084c55f1ce2dca821525f66a4a85ea8b71e482a74f382d2ce5ebeee8fdb2172f477df4900d310536c0',
        'bip340_v0_verify': bip340_verify(px, msg, sig),
        'sr1_draft_kats': all(sr1.kats().values()),
    }


def cs_len(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def main():
    t0 = time.time()
    rng = random.Random(50141)
    kat = kats()

    # A1: same-output tapscript race. Wallet output = BIP-86 internal key m/86'/0'/0'/0/t plus one
    # leaf <K> CHECKSIG with K = m/86'/0'/0'/1/t (a same-account key, as in common Miniscript policies).
    # Owner reveals at r=3. Attacker sees only the record and the output key.
    a1 = {'trials': TRIALS, 'honest_sr1_accepts': 0, 'public_check_passes_for_anyone': 0, 'leaf_found': 0,
          'leaf_equals_owner_key': 0, 'classical_sig_valid': 0, 'wrong_msg_rejected': 0, 'guesses': []}
    fx = []
    for t in range(TRIALS):
        seed = bytes(rng.getrandbits(8) for _ in range(64))
        path = ACCOUNT + [0, t]
        k_int = from_seed(seed, path)
        k_leaf = from_seed(seed, ACCOUNT + [1, t])
        root = leaf_hash(xonly(k_leaf))
        q = sr1.taproot_output(k_int, root)[1]
        rec = sr1.build(seed, path, 3, root)
        a1['honest_sr1_accepts'] += sr1.sr1_verify(rec, q, seed)[0]
        st = sr1.sr1_public(rec, q)
        a1['public_check_passes_for_anyone'] += 1
        found, guesses = None, 0
        for chain in (0, 1):
            kc, cc = sr1.ckd_priv(st['k'], st['c'], chain)
            for idx in range(GAP):
                guesses += 1
                kk = sr1.ckd_priv(kc, cc, idx)[0]
                xk = xonly(kk)
                if leaf_hash(xk) == st['root']:
                    found = (kk, xk)
                    break
            if found:
                break
        a1['guesses'].append(guesses)
        if found:
            a1['leaf_found'] += 1
            a1['leaf_equals_owner_key'] += found[0] == k_leaf
            msg = hashlib.sha256(b'attacker-script-path-sweep' + bytes([t])).digest()
            sig = bip340_sign(found[0], msg, bytes(32))
            a1['classical_sig_valid'] += bip340_verify(found[1], msg, sig)
            a1['wrong_msg_rejected'] += not bip340_verify(found[1], hashlib.sha256(msg).digest(), sig)
        fx.append((seed, path, root, q, st, found is not None))
    a1['max_guesses'] = max(a1['guesses'])

    # A2: sibling outputs in the same account are classically keyed by the r=3 record.
    a2 = {'cases': 0, 'matches': 0}
    for t, (seed, path, root, q, st, _) in enumerate(fx):
        for ch, idx in ((0, (t + 1) % GAP), (1, (t + 2) % GAP), (0, GAP - 1), (1, 0)):
            a2['cases'] += 1
            a2['matches'] += sr1.derive(st['k'], st['c'], [ch, idx])[0] == from_seed(seed, ACCOUNT + [ch, idx])

    # A3: r=0 reveal exposes hash-locked (pubkey never on chain) BIP-84 P2WPKH and BIP-44 P2PKH keys.
    a3 = {'owner_r0_accepts': 0, 'bip84': 0, 'bip44': 0, 'r3_reaches_bip84': 0}
    for seed, path, root, q, st, _ in fx:
        rec0 = sr1.build(seed, path, 0, root)
        a3['owner_r0_accepts'] += sr1.sr1_verify(rec0, q, seed)[0]
        st0 = sr1.decode(rec0)
        p84, p44 = [84 | H, H, H, 0, 0], [44 | H, H, H, 0, 0]
        k84 = from_seed(seed, p84)
        a3['bip84'] += sr1.derive(st0['k'], st0['c'], p84)[0] == k84
        a3['bip44'] += sr1.derive(st0['k'], st0['c'], p44)[0] == from_seed(seed, p44)
        a3['r3_reaches_bip84'] += sr1.derive(st['k'], st['c'], [0, 0])[0] == k84

    # Policy replay: SR-PRE as written disables only key-path; SR-PRE-1 disables every secp256k1 check.
    policies = {'SR-PRE_as_written': {'keypath': False, 'tapscript': True, 'ecdsa': True},
                'SR-PRE-1_proposed': {'keypath': False, 'tapscript': False, 'ecdsa': False}}
    replay = {}
    for name, pol in policies.items():
        replay[name] = {'A1_same_output_steals': (a1['classical_sig_valid'] if pol['tapscript'] else 0),
                        'A3_hashlocked_wallet_steals': (a3['bip84'] if pol['ecdsa'] else 0),
                        'owner_sr1_still_accepts': a1['honest_sr1_accepts']}

    exposed, kp, ts, ec = Bools('exposed keypath_classical tapscript_classical ecdsa_classical')
    same_out = And(exposed, Or(kp, ts))
    wallet = And(exposed, Or(kp, ts, ec))

    def chk(cons, goal):
        s = Solver()
        s.add(*cons)
        s.add(goal)
        return str(s.check())

    zpol = {'SRPRE_same_output_theft': chk([exposed, Not(kp)], same_out),
            'SRPRE_r0_wallet_theft': chk([exposed, Not(kp)], wallet),
            'SRPRE1_same_output_theft': chk([exposed, Not(kp), Not(ts)], same_out),
            'SRPRE1_r0_wallet_theft': chk([exposed, Not(kp), Not(ts), Not(ec)], wallet)}

    # A4: block-weight feasibility of the draft's own linear projection.
    L = sr1.T1019_RIPPLE_PROOF_BYTES
    half = L // 2
    weight = {}
    for r in range(4):
        sc = sr1.secret_compressions(r, 64)
        proof = L * sc // 2
        wit = 1 + cs_len(proof) + proof + cs_len(121) + 121
        total = 4 * (4 + 1 + 41 + 1 + 43 + 4) + 2 + wit
        weight[str(r)] = {'secret_sha512_compressions': sc, 'projected_proof_bytes': proof, 'tx_weight_wu': total,
                          'fraction_of_block': round(total / MAX_BLOCK_WU, 4),
                          'recoveries_per_block': MAX_BLOCK_WU // total,
                          'reduction_needed_for_30kB': round(proof / 30000, 1)}
    rr = Int('r')
    s = Solver()
    s.add(rr >= 1, rr <= 3, half * (2 + 4 * rr) <= MAX_BLOCK_WU)
    c = Int('c')
    s3 = Solver()
    s3.add(c >= 3, half * c <= MAX_BLOCK_WU)
    s2 = Solver()
    s2.add(c == 2, half * c <= MAX_BLOCK_WU)
    zw = {'r_ge_1_fits_block': str(s.check()), 'three_compressions_fit': str(s3.check()),
          'two_compressions_fit': str(s2.check()), 'L_even': L % 2 == 0,
          'compressions_2_plus_4r': all(sr1.secret_compressions(r, 64) == 2 + 4 * r for r in range(4))}

    # A5 (advisory): the record states seed_len; a quantum seed search costs 2^(4*seed_len) Grover iterations.
    grover = {}
    for sl in (16, 32, 64):
        sc = sr1.secret_compressions(3, sl)
        grover[str(sl)] = {'grover_iterations_log2': 4 * sl, 'sha512_per_iteration_r3': sc,
                           'total_log2': round(4 * sl + math.log2(sc), 2)}

    checks = {
        'kats': all(kat.values()),
        'A1_owner_sr1_accepts': a1['honest_sr1_accepts'] == TRIALS,
        'A1_leaf_key_recovered_from_record': a1['leaf_found'] == TRIALS and a1['leaf_equals_owner_key'] == TRIALS,
        'A1_classical_sig_valid': a1['classical_sig_valid'] == TRIALS and a1['wrong_msg_rejected'] == TRIALS,
        'A1_guesses_within_gap': a1['max_guesses'] <= 2 * GAP,
        'A2_siblings_exposed': a2['matches'] == a2['cases'] == 4 * TRIALS,
        'A3_r0_hashlocked_exposed': a3['owner_r0_accepts'] == TRIALS and a3['bip84'] == TRIALS and a3['bip44'] == TRIALS,
        'A3_r3_control': a3['r3_reaches_bip84'] == 0,
        'A4_only_r0_fits_block': weight['0']['recoveries_per_block'] == 1 and all(weight[str(r)]['recoveries_per_block'] == 0 for r in (1, 2, 3)),
        'A4_z3': zw['r_ge_1_fits_block'] == 'unsat' and zw['three_compressions_fit'] == 'unsat' and zw['two_compressions_fit'] == 'sat' and zw['L_even'] and zw['compressions_2_plus_4r'],
        'policy_z3': zpol['SRPRE_same_output_theft'] == 'sat' and zpol['SRPRE_r0_wallet_theft'] == 'sat' and zpol['SRPRE1_same_output_theft'] == 'unsat' and zpol['SRPRE1_r0_wallet_theft'] == 'unsat',
        'policy_replay': replay['SR-PRE_as_written']['A1_same_output_steals'] == TRIALS and replay['SR-PRE_as_written']['A3_hashlocked_wallet_steals'] == TRIALS and replay['SR-PRE-1_proposed']['A1_same_output_steals'] == 0 and replay['SR-PRE-1_proposed']['A3_hashlocked_wallet_steals'] == 0,
    }
    out = {
        'audit': 'Red-Team audit of SIT-BIP-0501 R1 / SR-1 (Turn 1030)',
        'status': 'PASS' if all(checks.values()) else 'FAIL',
        'checks': checks, 'kats': kat, 'trials': TRIALS, 'seed': 50141,
        'A1_same_output_tapscript_race': a1, 'A2_sibling_exposure': a2, 'A3_r0_cross_purpose': a3,
        'policy_replay': replay, 'z3_policy': zpol, 'A4_block_weight': weight, 'z3_weight': zw,
        'A5_seed_len_grover_advisory': grover,
        'blockers': {
            'B1': 'SR-PRE disables only classical key-path spending. The record publishes a classical xprv. Same-output BIP-342 CHECKSIG leaves, sibling outputs, and (at r=0) hash-locked P2WPKH/P2PKH coins become classically spendable from the mempool.',
            'B2': 'Using the draft\'s own Turn 1019 linear projection, only r=0 fits under 4,000,000 WU (one recovery per block, about 77% of the block). r=1..3 (9.2 / 15.4 / 21.5 MB) cannot be mined at all.'
        },
        'proposed_fix': {
            'SR-PRE-1': 'SR-1 spends are valid only at heights where consensus rejects every secp256k1 signature check for outputs of that class: BIP-340 key path, BIP-342 CHECKSIG/CHECKSIGVERIFY/CHECKSIGADD and ECDSA in v0/legacy scripts. Otherwise a revealed (k_r, c_r) becomes a classical theft key.',
            'W-SR-SWEEP': 'wallet rule: a revealing transaction sweeps every UTXO the wallet holds below depth r in the same transaction; r=0 is forbidden unless the wallet holds no coin outside the target account.',
            'SR-SIZE': 'no activation until a measured proof for r=3 (14 secret compressions) is at most 30,000 B (717x below the projection), so about 133 recoveries fit per block.'
        },
        'scope': 'Pure-Python secp256k1, BIP-32, BIP-340 and BIP-341, using the unmodified SR-1 draft. Attacker inputs are limited to the record and the output key. The sighash is modelled as a 32-byte message. Proof bytes are the draft\'s linear projection, not a measurement. The policy model is boolean, and no live node is used.',
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    sys.exit(0 if out['status'] == 'PASS' else 1)


if __name__ == '__main__':
    main()
