#!/usr/bin/env python3
# SIT-BIP-0501 R1: scalar-public BIP-32 seed recovery statement (SR-1).
# A quantum attacker can compute every exposed secp256k1 scalar, so SR-1 makes the scalar at the
# reveal depth r public. The proof then covers only HMAC-SHA512 from the secret seed through hardened
# steps to depth r, with no elliptic-curve arithmetic inside the circuit. The verifier performs every
# remaining derivation step and the BIP-341 tweak in the clear. Here the seed relation stands in for the
# zero-knowledge proof; proof size and proof soundness are not measured in this file.
import hashlib, hmac, json, random, statistics, struct, sys, time

FP = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
H = 0x80000000
T1019_RIPPLE_PROOF_BYTES = 3073478  # Turn 1019 measured proof, 2 secret SHA-512 compressions


class Reject(Exception):
    pass


def padd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % FP == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], -1, FP) % FP
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], -1, FP) % FP
    x = (lam * lam - a[0] - b[0]) % FP
    return (x, (lam * (a[0] - x) - a[1]) % FP)


def pmul(k, pt=G):
    acc = None
    while k:
        if k & 1:
            acc = padd(acc, pt)
        pt = padd(pt, pt)
        k >>= 1
    return acc


def ser32(i):
    return struct.pack('>I', i)


def ser256(k):
    return k.to_bytes(32, 'big')


def serp(pt):
    return bytes([2 + (pt[1] & 1)]) + ser256(pt[0])


def master(seed):
    i = hmac.new(b'Bitcoin seed', seed, hashlib.sha512).digest()
    k = int.from_bytes(i[:32], 'big')
    if k == 0 or k >= N:
        raise Reject('master_invalid')
    return k, i[32:]


def ckd_priv(k, c, idx):
    data = (bytes([0]) + ser256(k)) if idx >= H else serp(pmul(k))
    i = hmac.new(c, data + ser32(idx), hashlib.sha512).digest()
    il = int.from_bytes(i[:32], 'big')
    if il >= N:
        raise Reject('il_ge_n')
    kc = (il + k) % N
    if kc == 0:
        raise Reject('child_zero')
    return kc, i[32:]


def derive(k, c, path):
    for idx in path:
        k, c = ckd_priv(k, c, idx)
    return k, c


def tagged(tag, msg):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + msg).digest()


def taproot_output(k, root=b''):
    pt = pmul(k)
    if pt[1] & 1:
        pt = (pt[0], FP - pt[1])
    t = int.from_bytes(tagged('TapTweak', ser256(pt[0]) + root), 'big')
    if t >= N:
        raise Reject('tweak')
    q = padd(pt, pmul(t))
    return ser256(pt[0]), ser256(q[0])


# SR-1 record: ver(1)=1 | r(1) | L(1) | seed_len(1) | L x ser32 index | k_r(32) | c_r(32) | flag(1) [| root(32)]
def encode(r, path, seed_len, k, c, root=b''):
    out = bytes([1, r, len(path), seed_len]) + b''.join(ser32(i) for i in path) + ser256(k) + c
    return out + (bytes([1]) + root if root else bytes([0]))


def decode(rec):
    if len(rec) < 4 or rec[0] != 1:
        raise Reject('version')
    r, depth, seed_len = rec[1], rec[2], rec[3]
    if depth > 8 or r > depth:
        raise Reject('depth')
    if not 16 <= seed_len <= 64:
        raise Reject('seed_len')
    o = 4 + 4 * depth
    if len(rec) < o + 65:
        raise Reject('short')
    path = [struct.unpack('>I', rec[4 + 4 * j:8 + 4 * j])[0] for j in range(depth)]
    if any(idx < H for idx in path[:r]):
        raise Reject('unhardened_prefix')
    k = int.from_bytes(rec[o:o + 32], 'big')
    if not 0 < k < N:
        raise Reject('scalar')
    c = rec[o + 32:o + 64]
    flag = rec[o + 64]
    if flag == 0:
        root, end = b'', o + 65
    elif flag == 1:
        root, end = rec[o + 65:o + 97], o + 97
        if len(root) != 32:
            raise Reject('short')
    else:
        raise Reject('root_flag')
    if len(rec) != end:
        raise Reject('trailing')
    return {'r': r, 'path': path, 'seed_len': seed_len, 'k': k, 'c': c, 'root': root}


def sr1_public(rec, out_key):
    st = decode(rec)
    k, _ = derive(st['k'], st['c'], st['path'][st['r']:])
    if taproot_output(k, st['root'])[1] != out_key:
        raise Reject('output_mismatch')
    return st


def sr1_relation(st, seed):
    # Stand-in for the ZK proof: a seed whose master HMAC plus hardened steps yields (k_r, c_r).
    if len(seed) != st['seed_len']:
        return False
    try:
        k, c = derive(*master(seed), st['path'][:st['r']])
    except Reject:
        return False
    return k == st['k'] and c == st['c']


def sr1_verify(rec, out_key, seed):
    try:
        st = sr1_public(rec, out_key)
    except Reject as e:
        return False, str(e)
    return (True, 'ok') if sr1_relation(st, seed) else (False, 'relation')


def build(seed, path, r, root=b''):
    k, c = derive(*master(seed), path[:r])
    return encode(r, path, len(seed), k, c, root)


def blocks(n):
    return (n + 17 + 127) // 128


def secret_compressions(r, seed_len):
    # Master key is the constant string, so its ipad and opad blocks are public precomputation.
    master_cost = (blocks(128 + seed_len) - 1) + (blocks(128 + 64) - 1)
    # A hardened step is keyed by a secret chain code, so every block is secret (data = 0x00||k||i, 37 B).
    return master_cost + r * (blocks(128 + 37) + blocks(128 + 64))


def cc_only_verify(seed, c_claim):
    # Turn 1003 statement shape: knowledge of a seed with master chain code c_claim; no output binding.
    return hmac.new(b'Bitcoin seed', seed, hashlib.sha512).digest()[32:] == c_claim


def kats():
    tv1 = bytes(range(16))
    km, cm = master(tv1)
    ok = {
        'bip32_tv1_m_chain': cm.hex() == '873dff81c02f525623fd1fe5167eac3a55a049de3d314bb42ee227ffed37d508',
        'bip32_tv1_m_priv': ser256(km).hex() == 'e8f32e723decf4051aefac8e2c93c9c5b214313817cdb01a1494b917c8436b35',
        'bip32_tv1_m_pub': serp(pmul(km)).hex() == '0339a36013301597daef41fbe593a02cc513d0b55527ec2df1050e2e8ff49c85c2',
        'bip32_tv1_m_0h_priv': ser256(derive(km, cm, [H])[0]).hex() == 'edb2e14f9ee77d26dd93b4ecede8d16ed408ce149b6cd80b0715a2d911a0afea',
        'bip32_tv1_m_0h_1_priv': ser256(derive(km, cm, [H, 1])[0]).hex() == '3c6cb8d0f6a264c91ea8b5030fadaa8e538b020f0a387421a12de9319dc93368',
    }
    words = ' '.join(['abandon'] * 11 + ['about'])
    seed86 = hashlib.pbkdf2_hmac('sha512', words.encode(), b'mnemonic', 2048)
    path86 = [86 | H, H, H, 0, 0]
    internal, q = taproot_output(derive(*master(seed86), path86)[0])
    ok['bip86_internal_key'] = internal.hex() == 'cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115'
    ok['bip86_output_key'] = q.hex() == 'a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c'
    ok['bip86_sr1_r0_to_r3'] = all(sr1_verify(build(seed86, path86, r), q, seed86)[0] for r in range(4))
    return ok


def main():
    rng = random.Random(50101)
    trials = 16
    kat = kats()
    fx = []
    for t in range(trials):
        seed = bytes(rng.getrandbits(8) for _ in range(64))
        path = [86 | H, H, H, 0, t]
        kfull = derive(*master(seed), path)[0]
        root = bytes(rng.getrandbits(8) for _ in range(32))
        fx.append((seed, path, taproot_output(kfull)[1], root, taproot_output(kfull, root)[1]))

    honest, sizes, ver_ns = {}, {}, []
    for r in range(4):
        acc = 0
        for seed, path, q, root, q_root in fx:
            rec = build(seed, path, r)
            sizes[r] = len(rec)
            t0 = time.perf_counter_ns()
            ok, _ = sr1_verify(rec, q, seed)
            ver_ns.append(time.perf_counter_ns() - t0)
            acc += ok
        honest[str(r)] = acc
    root_acc = sum(sr1_verify(build(s, p, 0, rt), qr, s)[0] for s, p, q, rt, qr in fx)
    root_size = len(build(fx[0][0], fx[0][1], 0, fx[0][3]))

    neg = {}

    def tally(name, ok, why):
        d = neg.setdefault(name, {'cases': 0, 'rejected': 0, 'reasons': {}})
        d['cases'] += 1
        if not ok:
            d['rejected'] += 1
            d['reasons'][why] = d['reasons'].get(why, 0) + 1

    for j, (seed, path, q, root, q_root) in enumerate(fx):
        rec = build(seed, path, 3)
        o = 4 + 4 * len(path)
        b = bytearray(rec)
        b[o + 31] ^= 1
        tally('flip_scalar_bit', *sr1_verify(bytes(b), q, seed))
        b = bytearray(rec)
        b[o + 32] ^= 1
        tally('flip_chaincode_bit', *sr1_verify(bytes(b), q, seed))
        tally('wrong_seed', *sr1_verify(rec, q, fx[(j + 1) % trials][0]))
        tally('wrong_output', *sr1_verify(rec, fx[(j + 1) % trials][2], seed))
        tally('trailing_byte', *sr1_verify(rec + bytes([0]), q, seed))
        b = bytearray(rec)
        b[o:o + 32] = bytes(32)
        tally('zero_scalar', *sr1_verify(bytes(b), q, seed))
        k4, c4 = derive(*master(seed), path[:4])
        tally('unhardened_prefix_r4', *sr1_verify(encode(4, path, 64, k4, c4), q, seed))
        tally('root_flag_on_keypath_output', *sr1_verify(build(seed, path, 0, root), q, seed))
        tally('missing_root_on_script_output', *sr1_verify(build(seed, path, 0), q_root, seed))
        b = bytearray(rec)
        b[1] = 6
        tally('reveal_depth_above_path', *sr1_verify(bytes(b), q, seed))

    att = {'A1_own_seed_vs_victim': {'unbound_statement_accepts': 0, 'sr1_accepts': 0},
           'A2a_xpub_shor_reroot_r0': {'public_pass': 0, 'sr1_accepts': 0, 'seed_guesses': 0},
           'A2b_xpub_shor_r3': {'public_pass': 0, 'sr1_accepts': 0, 'seed_guesses': 0}}
    for seed, path, q, root, q_root in fx:
        own = bytes(rng.getrandbits(8) for _ in range(64))
        att['A1_own_seed_vs_victim']['unbound_statement_accepts'] += cc_only_verify(own, master(own)[1])
        att['A1_own_seed_vs_victim']['sr1_accepts'] += sr1_verify(build(own, path, 0), q, own)[0]
        ka, ca = derive(*master(seed), path[:3])  # xpub chain code plus Shor-recovered account scalar
        for name, rec in (('A2a_xpub_shor_reroot_r0', encode(0, path[3:], 64, ka, ca)),
                          ('A2b_xpub_shor_r3', encode(3, path, 64, ka, ca))):
            try:
                st = sr1_public(rec, q)
                att[name]['public_pass'] += 1
            except Reject:
                st = None
            for _ in range(8):
                guess = bytes(rng.getrandbits(8) for _ in range(64))
                att[name]['seed_guesses'] += 1
                if st is not None and sr1_relation(st, guess):
                    att[name]['sr1_accepts'] += 1

    exposure = {'r0_reveal_derives_other_account': 0, 'r3_public_derivation_matches_other_account': 0}
    for seed, path, q, root, q_root in fx:
        other = [86 | H, H, 1 | H, 0, path[4]]
        q_other = taproot_output(derive(*master(seed), other)[0])[1]
        st0 = decode(build(seed, path, 0))
        exposure['r0_reveal_derives_other_account'] += taproot_output(derive(st0['k'], st0['c'], other)[0])[1] == q_other
        st3 = decode(build(seed, path, 3))
        cand = taproot_output(derive(st3['k'], st3['c'], [0, path[4]])[0])[1]
        exposure['r3_public_derivation_matches_other_account'] += cand == q_other

    cost = {}
    for r in range(4):
        sc = secret_compressions(r, 64)
        cost[str(r)] = {'secret_sha512_compressions': sc, 'in_circuit_ec_scalar_mults': 0,
                        'in_circuit_mod_n_adds': r, 'record_bytes': sizes[r],
                        'projected_proof_bytes_t1019_linear': T1019_RIPPLE_PROOF_BYTES * sc // 2}

    checks = {
        'kats': all(kat.values()),
        'honest_all_depths': all(v == trials for v in honest.values()),
        'honest_script_root': root_acc == trials,
        'negatives_all_rejected': all(d['rejected'] == d['cases'] == trials for d in neg.values()),
        'A1_unbound_statement_forgeable': att['A1_own_seed_vs_victim']['unbound_statement_accepts'] == trials,
        'A1_sr1_rejects': att['A1_own_seed_vs_victim']['sr1_accepts'] == 0,
        'A2_public_part_alone_forgeable': att['A2a_xpub_shor_reroot_r0']['public_pass'] == trials and att['A2b_xpub_shor_r3']['public_pass'] == trials,
        'A2_seed_relation_blocks': att['A2a_xpub_shor_reroot_r0']['sr1_accepts'] == 0 and att['A2b_xpub_shor_r3']['sr1_accepts'] == 0,
        'compressions_2_6_10_14': [cost[str(r)]['secret_sha512_compressions'] for r in range(4)] == [2, 6, 10, 14],
        'record_bytes_89_and_121': sizes[0] == 89 and root_size == 121,
        'r0_exposes_whole_wallet': exposure['r0_reveal_derives_other_account'] == trials,
        'r3_scoped_to_account': exposure['r3_public_derivation_matches_other_account'] == 0,
    }
    out = {
        'proposal': 'SIT-BIP-0501 R1 / SR-1 scalar-public seed recovery statement',
        'status': 'PASS' if all(checks.values()) else 'FAIL',
        'checks': checks, 'kats': kat, 'trials': trials, 'seed': 50101,
        'honest_accepts_by_reveal_depth': honest, 'honest_script_root_accepts': root_acc,
        'record_bytes_with_script_root': root_size,
        'median_public_check_plus_relation_ns_python': int(statistics.median(ver_ns)),
        'costs_by_reveal_depth': cost, 'negatives_r3': neg, 'attacks': att, 'exposure': exposure,
        'rule_text': {
            'SR-1a': 'parse the record canonically: version 1, L <= 8, r <= L, seed_len 16..64, 0 < k_r < n, root flag 0 or 1, no trailing bytes; path[0..r-1] must all be hardened, so no curve point of a secret scalar is needed in-proof',
            'SR-1b': 'public check: CKDpriv from (k_r, c_r) over path[r..L-1] (reject IL >= n or a zero child), then BIP-341 TapTweak with the optional root; the x-only result must equal the spent output key',
            'SR-1c': 'proof relation R_r: there is a seed S of seed_len bytes with HMAC-SHA512(Bitcoin seed, S) followed by r hardened CKDpriv steps equal to (k_r, c_r); always anchored at the master HMAC, never at a supplied xpub',
            'SR-1d': 'the proof transcript must bind the BIP-341 SIGHASH_DEFAULT digest of the spending transaction and the exact record bytes (not modelled here)',
            'SR-PRE': 'valid only for outputs whose classical key-path spending is already disabled at that height; revealing k_r gives everyone the classical keys of every sibling below depth r',
            'reveal_depth': 'r=0 has the cheapest proof but links and exposes the whole wallet; r=3 (BIP-86 account) costs 14 compressions and stays within one account',
        },
        'scope': 'Pure-Python secp256k1, BIP-32 and BIP-341 on 16 synthetic seeds plus public BIP-32 and BIP-86 vectors. The seed relation stands in for the ZK proof; proof soundness, transaction binding and proof bytes are not measured. Projected bytes scale Turn 1019 linearly by secret compressions and are not a measurement.',
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    sys.exit(0 if out['status'] == 'PASS' else 1)


if __name__ == '__main__':
    main()
