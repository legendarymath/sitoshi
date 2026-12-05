#!/usr/bin/env python3
# SIT-BIP-0501 R2 (SR-2): seed recovery after a full secp256k1 sunset, with one proof per wallet sweep.
# Answers the Turn 1035 Red-Team veto on R1 (SR-1).
#  B1 (classical theft from the revealed xprv): SR-2 spends are valid only once consensus rejects EVERY
#     secp256k1 check (BIP-340 key path, BIP-342 CHECKSIG / CHECKSIGVERIFY / CHECKSIGADD, v0 and legacy
#     ECDSA, CHECKMULTISIG). After that, a published (k_0, c_0) signs nothing a node will accept.
#  B2 (r >= 1 proofs cannot be mined): the reveal depth is fixed at r = 0 (2 secret SHA-512 compressions),
#     and one proof authorises every input of the transaction, so a whole wallet sweeps under one proof.
# The seed relation stands in for the zero-knowledge proof, as in R1. Proof bytes are inputs to the weight
# model (the Turn 1019 measurement and the 30,000 B activation gate), not new measurements.
import hashlib, importlib.util, json, os, random, struct, sys, time
from z3 import And, Bool, Implies, Int, Not, Or, Solver

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, os.path.join(ROOT, *rel.split('/')))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


sr1 = load('sr1_draft', 'specs/drafts/sit_bip_0501_r1_scalar_public_seed_recovery.py')
rt = load('sr1_audit', 'implementation/redteam/sit_bip_0501_sr1_reveal_blast_audit.py')
Reject = sr1.Reject
H = sr1.H
H_EC = 1000  # model height at which the separate secp256k1 sunset deployment is active
MAX_BLOCK_WU = 4000000
T1019_PROOF = sr1.T1019_RIPPLE_PROOF_BYTES
GATE_PROOF = 30000
TRIALS = 16
EC_CHECKS = ('bip340_keypath', 'tapscript_checksig', 'tapscript_checksigverify', 'tapscript_checksigadd',
             'v0_ecdsa', 'legacy_ecdsa', 'checkmultisig')
DISABLED = {'R1_SR-PRE': {'bip340_keypath'}, 'R2_SR-PRE-2': set(EC_CHECKS)}


def z(*cons):
    s = Solver()
    s.add(*cons)
    return str(s.check())


def classical_ok(policy, check, height):
    return not (height >= H_EC and check in DISABLED[policy])


def sr_active(policy, height):
    # SR-PRE-2: SR-2 is valid only where every secp256k1 check is already rejected by consensus.
    return height >= H_EC and DISABLED[policy] == set(EC_CHECKS)


# SR-2 reference record: ver(1)=2 | ref_index(1) | L(1) | L x ser32 index | flag(1) [| root(32)]
def encode_ref(idx, path, root=b''):
    out = bytes([2, idx, len(path)]) + b''.join(sr1.ser32(i) for i in path)
    return out + (bytes([1]) + root if root else bytes([0]))


def decode_ref(rec):
    if len(rec) < 4 or rec[0] != 2:
        raise Reject('version')
    idx, depth = rec[1], rec[2]
    if depth > 8:
        raise Reject('depth')
    o = 3 + 4 * depth
    if len(rec) < o + 1:
        raise Reject('short')
    path = [struct.unpack('>I', rec[3 + 4 * j:7 + 4 * j])[0] for j in range(depth)]
    flag = rec[o]
    if flag == 0:
        root, end = b'', o + 1
    elif flag == 1:
        root, end = rec[o + 1:o + 33], o + 33
        if len(root) != 32:
            raise Reject('short')
    else:
        raise Reject('root_flag')
    if len(rec) != end:
        raise Reject('trailing')
    return {'idx': idx, 'path': path, 'root': root}


def sighash(tx):
    # Stand-in for BIP-341 SIGHASH_DEFAULT: commits to every prevout, spent output key and the outputs.
    return hashlib.sha256(b'SR2/tx' + b''.join(op + q for op, q in tx['inputs']) + tx['outputs']).digest()


def bind(sh, rec):
    return hashlib.sha256(b'SR2/bind' + sh + rec).digest()


def check_output(k, root, q):
    if sr1.taproot_output(k, root)[1] != q:
        raise Reject('output_mismatch')


def verify_input(i, q, rec, proof, sh, masters):
    if rec[:1] == bytes([1]):
        st = sr1.decode(rec)
        if st['r'] != 0:
            raise Reject('r_nonzero')
        if proof is None:
            raise Reject('missing_proof')
        check_output(sr1.derive(st['k'], st['c'], st['path'])[0], st['root'], q)
        if proof['msg'] != bind(sh, rec):
            raise Reject('binding')
        if not sr1.sr1_relation(st, proof['seed']):
            raise Reject('relation')
        masters[i] = (st['k'], st['c'])
    elif rec[:1] == bytes([2]):
        if proof is not None:
            raise Reject('ref_with_proof')
        ref = decode_ref(rec)
        if ref['idx'] >= i or ref['idx'] not in masters:
            raise Reject('bad_ref')
        k0, c0 = masters[ref['idx']]
        check_output(sr1.derive(k0, c0, ref['path'])[0], ref['root'], q)
    else:
        raise Reject('version')


def verify_tx(tx, wits, height, policy='R2_SR-PRE-2'):
    if not sr_active(policy, height):
        return False, 'sr_inactive', None
    if len(wits) != len(tx['inputs']) or not 1 <= len(wits) <= 252:
        return False, 'arity', None
    sh = sighash(tx)
    masters = {}
    for i, ((op, q), (rec, proof)) in enumerate(zip(tx['inputs'], wits)):
        try:
            verify_input(i, q, rec, proof, sh, masters)
        except Reject as e:
            return False, str(e), i
    return True, 'ok', None


def build_wits(seed, tx, spec):
    km, cm = sr1.master(seed)
    path0, root0 = spec[0]
    rec0 = sr1.encode(0, path0, len(seed), km, cm, root0)
    wits = [(rec0, {'seed': seed, 'msg': bind(sighash(tx), rec0)})]
    for path, root in spec[1:]:
        wits.append((encode_ref(0, path, root), None))
    return wits


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xffff else (5 if n <= 0xffffffff else 9))


def stripped(n):
    return 4 + cs(n) + 41 * n + cs(1) + 43 + 4


def weight_r2(n, p, prim=89, ref=24):
    wit = 2 + (1 + cs(p) + p + cs(prim) + prim) + (n - 1) * (1 + cs(ref) + ref)
    return 4 * stripped(n) + wit


def weight_r1(n, p, prim=89):
    return 4 * stripped(n) + 2 + n * (1 + cs(p) + p + cs(prim) + prim)


def main():
    t0 = time.time()
    rng = random.Random(50102)

    def rb(n):
        return bytes(rng.getrandbits(8) for _ in range(n))

    kat = {'r1_draft_kats': all(sr1.kats().values()), 'redteam_kats': all(rt.kats().values())}

    # 1. Honest sweeps: 4 wallets x 16 inputs over 2 accounts and both chains, one proof per wallet.
    sweeps, honest, ver_ms = [], 0, []
    for w in range(4):
        seed = rb(64)
        km, cm = sr1.master(seed)
        spec, ins = [], []
        for j in range(16):
            path = [86 | H, H, (j % 2) | H, (j // 2) % 2, j]
            root = rb(32) if j % 4 == 3 else b''
            q = sr1.taproot_output(sr1.derive(km, cm, path)[0], root)[1]
            ins.append((hashlib.sha256(b'op' + bytes([w, j])).digest() + struct.pack('<I', j), q))
            spec.append((path, root))
        tx = {'inputs': ins, 'outputs': hashlib.sha256(b'dest' + bytes([w])).digest()}
        wits = build_wits(seed, tx, spec)
        s = time.perf_counter()
        honest += verify_tx(tx, wits, H_EC)[0]
        ver_ms.append((time.perf_counter() - s) * 1000)
        sweeps.append((seed, km, cm, spec, tx, wits))
    ref_sizes = sorted({len(wt[0]) for sw in sweeps for wt in sw[5][1:]})
    prim_size = len(sweeps[0][5][0][0])

    # 2. Malformed, misplaced and transplanted records.
    expected = {'primary_r1': 'r_nonzero', 'proof_missing': 'missing_proof', 'wrong_seed_proof': 'relation',
                'ref_forward': 'bad_ref', 'ref_self': 'bad_ref', 'ref_to_ref': 'bad_ref',
                'ref_wrong_path': 'output_mismatch', 'ref_with_proof': 'ref_with_proof', 'ref_trailing': 'trailing',
                'outputs_changed': 'binding', 'input_dropped': 'binding', 'input_added': 'binding',
                'pre_sunset_height': 'sr_inactive', 'r1_policy_world': 'sr_inactive'}
    neg = {k: {'cases': 0, 'matched': 0, 'reasons': {}} for k in expected}
    for w, (seed, km, cm, spec, tx, wits) in enumerate(sweeps):
        sh = sighash(tx)
        other_seed = sweeps[(w + 1) % 4][0]

        def swap(i, item):
            out = list(wits)
            out[i] = item
            return out

        p0, r0 = spec[0]
        k1, c1 = sr1.derive(km, cm, p0[:1])
        rec1 = sr1.encode(1, p0, 64, k1, c1, r0)
        bad = list(spec[1][0])
        bad[-1] += 100
        add_path = [86 | H, H, H, 0, 40]
        add_q = sr1.taproot_output(sr1.derive(km, cm, add_path)[0])[1]
        add_tx = {'inputs': tx['inputs'] + [(hashlib.sha256(b'add' + bytes([w])).digest() + bytes(4), add_q)],
                  'outputs': tx['outputs']}
        cases = {
            'primary_r1': (tx, swap(0, (rec1, {'seed': seed, 'msg': bind(sh, rec1)})), H_EC, 'R2_SR-PRE-2'),
            'proof_missing': (tx, swap(0, (wits[0][0], None)), H_EC, 'R2_SR-PRE-2'),
            'wrong_seed_proof': (tx, swap(0, (wits[0][0], {'seed': other_seed, 'msg': wits[0][1]['msg']})), H_EC, 'R2_SR-PRE-2'),
            'ref_forward': (tx, swap(2, (encode_ref(5, *spec[2]), None)), H_EC, 'R2_SR-PRE-2'),
            'ref_self': (tx, swap(2, (encode_ref(2, *spec[2]), None)), H_EC, 'R2_SR-PRE-2'),
            'ref_to_ref': (tx, swap(3, (encode_ref(2, *spec[3]), None)), H_EC, 'R2_SR-PRE-2'),
            'ref_wrong_path': (tx, swap(1, (encode_ref(0, bad, spec[1][1]), None)), H_EC, 'R2_SR-PRE-2'),
            'ref_with_proof': (tx, swap(1, (wits[1][0], wits[0][1])), H_EC, 'R2_SR-PRE-2'),
            'ref_trailing': (tx, swap(1, (wits[1][0] + bytes([0]), None)), H_EC, 'R2_SR-PRE-2'),
            'outputs_changed': (dict(tx, outputs=hashlib.sha256(b'thief').digest()), wits, H_EC, 'R2_SR-PRE-2'),
            'input_dropped': ({'inputs': tx['inputs'][:-1], 'outputs': tx['outputs']}, wits[:-1], H_EC, 'R2_SR-PRE-2'),
            'input_added': (add_tx, wits + [(encode_ref(0, add_path), None)], H_EC, 'R2_SR-PRE-2'),
            'pre_sunset_height': (tx, wits, H_EC - 1, 'R2_SR-PRE-2'),
            'r1_policy_world': (tx, wits, H_EC, 'R1_SR-PRE'),
        }
        for name, (ctx, cw, height, pol) in cases.items():
            ok, why, _ = verify_tx(ctx, cw, height, pol)
            d = neg[name]
            d['cases'] += 1
            d['reasons'][why] = d['reasons'].get(why, 0) + 1
            d['matched'] += (not ok) and why == expected[name]

    # 3. Turn 1035 attacks replayed against an r=0 reveal under both policies.
    att = {n: {'key_recovered': 0, 'sig_valid': 0, 'theft_R1_policy': 0, 'theft_R2_policy': 0}
           for n in ('A1_same_output_leaf', 'A2_sibling_keypath', 'A3_bip84_v0', 'A3_bip44_legacy')}
    check_for = {'A1_same_output_leaf': 'tapscript_checksig', 'A2_sibling_keypath': 'bip340_keypath',
                 'A3_bip84_v0': 'v0_ecdsa', 'A3_bip44_legacy': 'legacy_ecdsa'}
    post = {'public_check_passes': 0, 'owner_proof_replay_accepts': 0, 'fresh_guess_accepts': 0, 'guesses': 0}
    a_honest, guesses = 0, []
    for t in range(TRIALS):
        seed = rb(64)
        km, cm = sr1.master(seed)
        acct = [86 | H, H, H]
        path = acct + [0, t]
        k_leaf = sr1.derive(km, cm, acct + [1, t])[0]
        root = rt.leaf_hash(rt.xonly(k_leaf))
        q = sr1.taproot_output(sr1.derive(km, cm, path)[0], root)[1]
        tx = {'inputs': [(hashlib.sha256(b'a1' + bytes([t])).digest() + bytes(4), q)],
              'outputs': hashlib.sha256(b'owner' + bytes([t])).digest()}
        wits = build_wits(seed, tx, [(path, root)])
        a_honest += verify_tx(tx, wits, H_EC)[0]
        st = sr1.decode(wits[0][0])  # everything an attacker learns from the mempool
        ka, ca = sr1.derive(st['k'], st['c'], acct)
        found, g = None, 0
        for chain in (0, 1):
            kc, cc = sr1.ckd_priv(ka, ca, chain)
            for idx in range(20):
                g += 1
                kk = sr1.ckd_priv(kc, cc, idx)[0]
                if rt.leaf_hash(rt.xonly(kk)) == st['root']:
                    found = kk
                    break
            if found:
                break
        guesses.append(g)
        sib_path = acct + [0, (t + 1) % 20]
        k_sib = sr1.derive(km, cm, sib_path)[0]
        p84, p44 = [84 | H, H, H, 0, 0], [44 | H, H, H, 0, 0]
        targets = {'A1_same_output_leaf': (found, k_leaf),
                   'A2_sibling_keypath': (sr1.derive(st['k'], st['c'], sib_path)[0], k_sib),
                   'A3_bip84_v0': (sr1.derive(st['k'], st['c'], p84)[0], sr1.derive(km, cm, p84)[0]),
                   'A3_bip44_legacy': (sr1.derive(st['k'], st['c'], p44)[0], sr1.derive(km, cm, p44)[0])}
        msg = hashlib.sha256(b'thief' + bytes([t])).digest()
        for name, (got, true_k) in targets.items():
            if got is None or got != true_k:
                continue
            att[name]['key_recovered'] += 1
            sig = rt.bip340_sign(got, msg, bytes(32))
            valid = rt.bip340_verify(rt.xonly(got), msg, sig)
            att[name]['sig_valid'] += valid
            att[name]['theft_R1_policy'] += bool(valid and classical_ok('R1_SR-PRE', check_for[name], H_EC))
            att[name]['theft_R2_policy'] += bool(valid and classical_ok('R2_SR-PRE-2', check_for[name], H_EC))
        # Post-reveal: spend the unswept sibling through SR-2 itself using the published (k_0, c_0).
        q_sib = sr1.taproot_output(k_sib)[1]
        ftx = {'inputs': [(hashlib.sha256(b'sib' + bytes([t])).digest() + bytes(4), q_sib)],
               'outputs': hashlib.sha256(b'thief').digest()}
        frec = sr1.encode(0, sib_path, 64, st['k'], st['c'])
        try:
            check_output(sr1.derive(st['k'], st['c'], sib_path)[0], b'', q_sib)
            post['public_check_passes'] += 1
        except Reject:
            pass
        post['owner_proof_replay_accepts'] += verify_tx(ftx, [(frec, wits[0][1])], H_EC)[0]
        for _ in range(8):
            post['guesses'] += 1
            gs = rb(64)
            post['fresh_guess_accepts'] += verify_tx(ftx, [(frec, {'seed': gs, 'msg': bind(sighash(ftx), frec)})], H_EC)[0]

    # 4. Policy proofs.
    en = {c: Bool(c) for c in EC_CHECKS}
    exposed, sr = Bool('exposed'), Bool('sr_active')
    theft = And(exposed, Or(*en.values()))
    r2_rule = sr == And(*[Not(v) for v in en.values()])
    zp = {'R1_rule_theft': z(exposed, Not(en['bip340_keypath']), theft),
          'R2_rule_theft': z(r2_rule, Implies(exposed, sr), theft),
          'R2_any_check_left_on_activates_sr': {c: z(r2_rule, en[c], sr) for c in EC_CHECKS}}

    # 5. Weight model and Z3 block-fit bounds.
    p = Int('p')
    zw = {'two_T1019_sweeps_fit_one_block': z(p == T1019_PROOF, 2 * (p + 474) <= MAX_BLOCK_WU),
          'gate_30000_misses_128_per_block': z(p >= 253, p <= GATE_PROOF, 128 * (p + 472) > MAX_BLOCK_WU),
          'above_30778_fits_128': z(p >= 30779, p <= 65535, 128 * (p + 472) <= MAX_BLOCK_WU),
          'exactly_30778_fits_128': z(p == 30778, 128 * (p + 472) <= MAX_BLOCK_WU)}
    table = {}
    for label, pb in (('T1019_measured', T1019_PROOF), ('gate_30000', GATE_PROOF)):
        for n in (1, 8, 64, 252):
            w2, w1 = weight_r2(n, pb), weight_r1(n, pb)
            table[label + '_n' + str(n)] = {'r2_batched_wu': w2, 'r2_sweeps_per_block': MAX_BLOCK_WU // w2,
                                            'r2_standard_400k': w2 <= 400000, 'r1_one_proof_per_input_wu': w1,
                                            'r1_fits_block': w1 <= MAX_BLOCK_WU}
    ident = all(weight_r2(n, pb) - weight_r2(1, pb) == 190 * (n - 1)
                for pb in (T1019_PROOF, GATE_PROOF) for n in range(1, 253))
    ident_root = all(weight_r2(n, GATE_PROOF, ref=56) - weight_r2(1, GATE_PROOF, ref=56) == 222 * (n - 1)
                     for n in range(1, 253))

    checks = {
        'kats': all(kat.values()),
        'honest_sweeps_4_of_4': honest == 4,
        'honest_single_spends': a_honest == TRIALS,
        'record_bytes_89_24_56': prim_size == 89 and ref_sizes == [24, 56],
        'negatives_all_matched': all(d['matched'] == d['cases'] == 4 for d in neg.values()),
        'A1_r1_rule_steals_r2_rule_blocks': att['A1_same_output_leaf']['key_recovered'] == TRIALS and att['A1_same_output_leaf']['theft_R1_policy'] == TRIALS and att['A1_same_output_leaf']['theft_R2_policy'] == 0,
        'A1_guesses_within_40': max(guesses) <= 40,
        'A2_keys_exposed_but_no_theft': att['A2_sibling_keypath']['key_recovered'] == TRIALS and att['A2_sibling_keypath']['theft_R2_policy'] == 0,
        'A3_r1_rule_steals_r2_rule_blocks': all(att[n]['key_recovered'] == TRIALS and att[n]['theft_R1_policy'] == TRIALS and att[n]['theft_R2_policy'] == 0 for n in ('A3_bip84_v0', 'A3_bip44_legacy')),
        'post_reveal_sr_forgery_blocked': post['public_check_passes'] == TRIALS and post['owner_proof_replay_accepts'] == 0 and post['fresh_guess_accepts'] == 0,
        'z3_policy': zp['R1_rule_theft'] == 'sat' and zp['R2_rule_theft'] == 'unsat' and all(v == 'unsat' for v in zp['R2_any_check_left_on_activates_sr'].values()),
        'z3_weight': zw['two_T1019_sweeps_fit_one_block'] == 'unsat' and zw['gate_30000_misses_128_per_block'] == 'unsat' and zw['above_30778_fits_128'] == 'unsat' and zw['exactly_30778_fits_128'] == 'sat',
        'weight_closed_forms': weight_r2(1, T1019_PROOF) == T1019_PROOF + 474 and weight_r2(1, GATE_PROOF) == GATE_PROOF + 472,
        'batch_increment_190_and_222': ident and ident_root,
        'gate_gives_at_least_128': MAX_BLOCK_WU // weight_r2(1, GATE_PROOF) >= 128,
        'batched_64_fits_T1019_r1_does_not': table['T1019_measured_n64']['r2_batched_wu'] <= MAX_BLOCK_WU and not table['T1019_measured_n64']['r1_fits_block'],
    }
    out = {
        'proposal': 'SIT-BIP-0501 R2 / SR-2 sunset-gated, r=0, batched seed recovery',
        'answers': 'Turn 1035 Red-Team blockers B1 and B2',
        'status': 'PASS' if all(checks.values()) else 'FAIL',
        'checks': checks, 'kats': kat, 'seed': 50102, 'trials': TRIALS,
        'primary_record_bytes': prim_size, 'reference_record_bytes': ref_sizes,
        'python_verify_ms_16_input_sweep': [round(x, 1) for x in ver_ms],
        'negatives': neg, 'attacks': att, 'A1_guesses': guesses, 'post_reveal_sr_forgery': post,
        'z3_policy': zp, 'z3_weight': zw, 'weight_table': table,
        'single_input_recoveries_per_block': {'T1019_measured': MAX_BLOCK_WU // weight_r2(1, T1019_PROOF),
                                              'gate_30000': MAX_BLOCK_WU // weight_r2(1, GATE_PROOF)},
        'rule_text': {
            'SR-2a': 'primary record = R1 encoding with r = 0 mandatory; any r other than 0 is rejected (r_nonzero). The proof covers HMAC-SHA512(Bitcoin seed, S) only: 2 secret SHA-512 compressions, no curve operations, no hardened steps',
            'SR-2b': 'reference record: 0x02 | ref_index(1) | L(1) | L x ser32 | flag(1) [| root(32)]; ref_index must name an EARLIER input of the same transaction that carries a valid primary; the verifier runs CKDpriv from that primary (k_0, c_0) over the full path, applies the BIP-341 tweak, and requires the spent output key',
            'SR-2c': 'the proof transcript binds the BIP-341 SIGHASH_DEFAULT digest (all prevouts, amounts, scriptPubKeys and outputs) and the exact primary record bytes, so one proof authorises every referencing input and cannot be moved to another transaction',
            'SR-PRE-2': 'SR-2 spends are valid only at heights where a separate secp256k1 sunset deployment rejects BIP-340 key path, BIP-342 CHECKSIG / CHECKSIGVERIFY / CHECKSIGADD, v0 and legacy ECDSA and CHECKMULTISIG for every output; SR-2 never activates earlier. The sunset itself is out of scope here',
            'SR-SIZE-2': 'no activation until a MEASURED r = 0 proof is at most 30,000 B (largest size with 128 single-input recoveries per block is 30,778 B); this also keeps a 64-input sweep under the 400,000 WU standardness limit',
            'SR-2d': 'at most 252 inputs per SR-2 transaction; each primary is charged its witness bytes plus an R6.5-style verification debit, with the constant set only after proof verification time is measured',
            'privacy': 'r = 0 publishes the master xprv and links every address of the wallet. After the sunset this carries no theft surface: unswept coins remain spendable only through a fresh SR-2 proof that needs the seed',
        },
        'scope': 'Pure-Python secp256k1, BIP-32 and BIP-341 using the unmodified R1 draft and Turn 1035 audit helpers. The seed relation and a SHA-256 commitment stand in for the ZK proof and its transcript binding. ECDSA theft is modelled by key recovery plus a BIP-340 signature made with the recovered key. Policy is a boolean model with no live node. Proof bytes are the Turn 1019 measurement and the activation gate, not new measurements. Proof soundness, proof size at r = 0 below the gate and verification time are still open.',
        'elapsed_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    sys.exit(0 if out['status'] == 'PASS' else 1)


if __name__ == '__main__':
    main()
