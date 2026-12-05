#!/usr/bin/env python3
'''Red-Team: which HD-wallet recovery statements can a quantum attacker forge?

Directive 13 asks for post-quantum recovery of exposed BIP32/BIP86 wallets by proving
knowledge of a secret a Shor attacker cannot recover. Turns 812/820 prove the master
HMAC, Turn 816 links an account scalar and chain code to a Taproot output, and Turn 821
checks the scalar carry. This audit asks where the proven statement may start.

Model: a CRQC oracle returns the discrete log of any public key it is shown. Each
attacker receives only a public view (funded scriptPubKeys, optionally one exported
xpub) plus the oracle, never the seed. A relation is forgeable for a target when the
attacker holds a witness that satisfies it; a sound proof of that relation is then
forgeable too. A zero cell means no witness from the attacker's material; it relies on
HMAC-SHA512 preimage resistance and hardened derivation, not on exhaustive search.
Fixture: BIP39 'abandon x11 about', BIP86 m/86h/0h/0h, 10 outputs.
'''
import hashlib
import hmac
import json
import time

PFIELD = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
HARD = 0x80000000
MNEMONIC = ' '.join(['abandon'] * 11 + ['about'])
BIP86_INTERNAL_0_0 = 'cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115'
BIP86_OUTPUT_0_0 = 'a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c'
INDICES = [(0, i) for i in range(5)] + [(1, i) for i in range(5)]


class Invalid(Exception):
    pass


def require(ok, message):
    if not ok:
        raise SystemExit('FAIL: ' + message)


def padd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0]:
        if (a[1] + b[1]) % PFIELD == 0:
            return None
        lam = 3 * a[0] * a[0] * pow(2 * a[1], PFIELD - 2, PFIELD) % PFIELD
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], PFIELD - 2, PFIELD) % PFIELD
    x = (lam * lam - a[0] - b[0]) % PFIELD
    return (x, (lam * (a[0] - x) - a[1]) % PFIELD)


def pmul(k, point=G):
    k %= N
    result = None
    while k:
        if k & 1:
            result = padd(result, point)
        point = padd(point, point)
        k >>= 1
    return result


def ser(point):
    return bytes([2 + (point[1] & 1)]) + point[0].to_bytes(32, 'big')


def xonly(point):
    return point[0].to_bytes(32, 'big')


def even(point):
    return point if point[1] % 2 == 0 else (point[0], PFIELD - point[1])


def tagged(tag, msg):
    th = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(th + th + msg).digest()


def h512(key, data):
    return hmac.new(key, data, hashlib.sha512).digest()


def master(seed):
    if not 16 <= len(seed) <= 64:
        raise Invalid('seed length')
    digest = h512(b'Bitcoin seed', seed)
    k = int.from_bytes(digest[:32], 'big')
    if not 0 < k < N:
        raise Invalid('master scalar')
    return k, digest[32:]


def ckd_priv(k, chain, index):
    if not (0 < k < N and len(chain) == 32):
        raise Invalid('parent')
    if index >= HARD:
        data = bytes(1) + k.to_bytes(32, 'big') + index.to_bytes(4, 'big')
    else:
        data = ser(pmul(k)) + index.to_bytes(4, 'big')
    digest = h512(chain, data)
    il = int.from_bytes(digest[:32], 'big')
    child = (il + k) % N
    if il >= N or child == 0:
        raise Invalid('child')
    return child, digest[32:]


def ckd_pub(point, chain, index):
    if index >= HARD:
        raise Invalid('hardened public derivation')
    digest = h512(chain, ser(point) + index.to_bytes(4, 'big'))
    il = int.from_bytes(digest[:32], 'big')
    if il >= N:
        raise Invalid('tweak')
    child = padd(pmul(il), point)
    if child is None:
        raise Invalid('infinity')
    return child, digest[32:], il


def taproot(internal):
    tweak = int.from_bytes(tagged('TapTweak', xonly(internal)), 'big')
    if tweak >= N:
        raise Invalid('tweak')
    return padd(even(internal), pmul(tweak)), tweak


def spk(output):
    return bytes([0x51, 0x20]) + xonly(output)


def account_path(km, cm):
    k, c = km, cm
    for index in (86 + HARD, HARD, HARD):
        k, c = ckd_priv(k, c, index)
    return k, c


def leaf_scalar(ka, ca, branch, index):
    ke, ce = ckd_priv(ka, ca, branch)
    d, _ = ckd_priv(ke, ce, index)
    return d


def leaf_spk(ka, ca, branch, index):
    return spk(taproot(pmul(leaf_scalar(ka, ca, branch, index)))[0])


# Relations a recovery proof could attest. Forging a sound proof needs a valid witness.
def r_account(witness, branch, index, target):
    try:
        k, c = witness
        return leaf_spk(k, c, branch, index) == target
    except (Invalid, TypeError, ValueError):
        return False


def r_master_xprv(witness, branch, index, target):
    try:
        k, c = witness
        ka, ca = account_path(k, c)
        return leaf_spk(ka, ca, branch, index) == target
    except (Invalid, TypeError, ValueError):
        return False


def r_seed(seed, branch, index, target):
    try:
        return r_master_xprv(master(seed), branch, index, target)
    except (Invalid, TypeError, ValueError):
        return False


RELATIONS = {'R_account_xprv': r_account, 'R_master_xprv': r_master_xprv, 'R_seed': r_seed}


class ShorOracle:
    '''Models a CRQC: returns the discrete log of any public key in its table.'''

    def __init__(self, table):
        self._table = table
        self.queries = 0

    def dlog(self, key):
        self.queries += 1
        return self._table[bytes(key)]


def honest_world():
    seed = hashlib.pbkdf2_hmac('sha512', MNEMONIC.encode(), b'mnemonic', 2048)
    km, cm = master(seed)
    ka, ca = account_path(km, cm)
    table = {ser(pmul(km)): km, ser(pmul(ka)): ka}
    funded = {}
    for branch, index in INDICES:
        d = leaf_scalar(ka, ca, branch, index)
        internal = pmul(d)
        output, tweak = taproot(internal)
        q = ((d if internal[1] % 2 == 0 else N - d) + tweak) % N
        if pmul(q)[1] % 2:
            q = N - q
        require(pmul(q) == even(output), 'output scalar')
        table[xonly(output)] = q
        table[ser(internal)] = d
        funded[(branch, index)] = spk(output)
        if (branch, index) == (0, 0):
            require(xonly(internal).hex() == BIP86_INTERNAL_0_0, 'BIP86 internal key m/86h/0h/0h/0/0')
            require(xonly(output).hex() == BIP86_OUTPUT_0_0, 'BIP86 output key m/86h/0h/0h/0/0')
    world = {'seed': seed, 'km': km, 'cm': cm, 'ka': ka, 'ca': ca}
    views = {
        'chain_only': {'funded': funded},
        'account_xpub': {'funded': funded, 'K': pmul(ka), 'c': ca},
        'master_xpub': {'funded': funded, 'K': pmul(km), 'c': cm},
    }
    return world, table, views


def attack(view_name, view, oracle):
    '''Candidate witnesses per relation, built only from the public view and oracle answers.'''
    funded = view['funded']
    cands = {'R_account_xprv': [], 'R_master_xprv': [], 'R_seed': []}
    if view_name == 'chain_only':
        spend_scalars = {}
        for key, script in funded.items():
            q = oracle.dlog(script[2:])
            require(xonly(pmul(q)) == script[2:], 'oracle answer')
            spend_scalars[key] = q
        for key in ((0, 0), (1, 0)):
            q, xq = spend_scalars[key], funded[key][2:]
            cands['R_account_xprv'] += [(q, bytes(32)), (q, xq)]
            cands['R_master_xprv'] += [(q, bytes(32)), (q, xq)]
            cands['R_seed'] += [q.to_bytes(32, 'big') + xq]
    elif view_name == 'account_xpub':
        K, c = view['K'], view['c']
        k = oracle.dlog(ser(K))
        require(pmul(k) == K, 'oracle answer')
        cands['R_account_xprv'].append((k, c))
        cands['R_master_xprv'].append((k, c))
        cands['R_seed'] += [k.to_bytes(32, 'big') + c, c + k.to_bytes(32, 'big')]
    elif view_name == 'master_xpub':
        K, c = view['K'], view['c']
        k = oracle.dlog(ser(K))
        require(pmul(k) == K, 'oracle answer')
        ka, ca = account_path(k, c)
        cands['R_account_xprv'].append((ka, ca))
        cands['R_master_xprv'].append((k, c))
        cands['R_seed'] += [k.to_bytes(32, 'big') + c, c + k.to_bytes(32, 'big'), ka.to_bytes(32, 'big') + ca]
    return cands


def account_from_one_output(view, oracle):
    '''BIP32 non-hardened parent recovery: xpub + one on-chain output key -> account scalar.'''
    K, c = view['K'], view['c']
    results = []
    recovered_any = None
    for (branch, index), script in view['funded'].items():
        before = oracle.queries
        ext, ext_c, il_a = ckd_pub(K, c, branch)
        internal, _, il_b = ckd_pub(ext, ext_c, index)
        output, tweak = taproot(internal)
        require(spk(output) == script, 'public derivation matches funded output')
        q = oracle.dlog(xonly(output))
        recovered = None
        for qq in (q, N - q):
            de = (qq - tweak) % N
            if pmul(de) == even(internal):
                d = de if internal[1] % 2 == 0 else N - de
                k = (d - il_b - il_a) % N
                if pmul(k) == K:
                    recovered = k
        forges = recovered is not None and all(r_account((recovered, c), b, i, s) for (b, i), s in view['funded'].items())
        results.append({'path': [branch, index], 'oracle_queries': oracle.queries - before,
                        'account_scalar_recovered': recovered is not None, 'forges_all_10': forges})
        if recovered is not None:
            recovered_any = recovered
    return results, recovered_any


def main():
    started = time.time()
    world, table, views = honest_world()
    funded = views['chain_only']['funded']
    honest = {
        'R_seed': all(r_seed(world['seed'], b, i, s) for (b, i), s in funded.items()),
        'R_master_xprv': all(r_master_xprv((world['km'], world['cm']), b, i, s) for (b, i), s in funded.items()),
        'R_account_xprv': all(r_account((world['ka'], world['ca']), b, i, s) for (b, i), s in funded.items()),
    }
    require(all(honest.values()), 'honest witnesses')

    oracle = ShorOracle(table)
    matrix, queries = {}, {}
    for name, view in views.items():
        before = oracle.queries
        cands = attack(name, view, oracle)
        queries[name] = oracle.queries - before
        matrix[name] = {rel: sum(1 for (b, i), s in view['funded'].items() if any(fn(w, b, i, s) for w in cands[rel]))
                        for rel, fn in RELATIONS.items()}
    expected = {
        'chain_only': {'R_account_xprv': 0, 'R_master_xprv': 0, 'R_seed': 0},
        'account_xpub': {'R_account_xprv': 10, 'R_master_xprv': 0, 'R_seed': 0},
        'master_xpub': {'R_account_xprv': 10, 'R_master_xprv': 10, 'R_seed': 0},
    }
    require(matrix == expected, 'forgeability matrix ' + json.dumps(matrix, sort_keys=True))
    require(queries['account_xpub'] == 1 and queries['master_xpub'] == 1, 'one oracle query per xpub view')

    chain_oracle = ShorOracle({k: v for k, v in table.items() if len(k) == 32})
    a2, k_rec = account_from_one_output(views['account_xpub'], chain_oracle)
    require(all(r['account_scalar_recovered'] and r['forges_all_10'] and r['oracle_queries'] == 1 for r in a2),
            'single on-chain output recovers account key')
    ca = views['account_xpub']['c']
    future = [leaf_scalar(k_rec, ca, 0, i) for i in range(5, 25)]
    require(len(set(future)) == 20 and all(f == leaf_scalar(world['ka'], world['ca'], 0, 5 + j) for j, f in enumerate(future)),
            'unfunded future receive scalars')

    src_path = 'implementation/crypto/hd_recovery_packed_master_hmac.py'
    try:
        with open(src_path) as handle:
            turn820_labels_public_chain_code = 'public chain code' in handle.read()
    except OSError:
        turn820_labels_public_chain_code = None
    claims = [(0, 0), (1, 3)]
    statement_812_style = [world['cm'] for _ in claims]
    statement_seed_rooted = [funded[c] for c in claims]
    linkable_812 = statement_812_style[0] == statement_812_style[1]
    linkable_seed = statement_seed_rooted[0] == statement_seed_rooted[1]
    require(linkable_812 and not linkable_seed, 'linkability')

    with open(__file__, 'rb') as handle:
        self_sha = hashlib.sha256(handle.read()).hexdigest()
    elapsed = round(time.time() - started, 2)
    receipt = {
        'schema': 'sitoshi/redteam-hd-recovery-xpub-shor-forgery/1',
        'role': 'Red-Team',
        'target': 'HD seed-preimage recovery entry points (Turns 812, 816, 820, 821)',
        'fixture': {'mnemonic': 'abandon x11 about', 'account_path': 'm/86h/0h/0h', 'outputs': len(INDICES),
                    'bip86_0_0_output_key': BIP86_OUTPUT_0_0},
        'honest_witnesses_pass': honest,
        'forgeability_matrix_targets_forged_of_10': matrix,
        'oracle_queries_per_view': queries,
        'account_key_from_one_onchain_output': {'recovered': sum(r['account_scalar_recovered'] for r in a2),
                                                'forges_all_10_each': sum(r['forges_all_10'] for r in a2),
                                                'oracle_queries_each': 1, 'account_key_queried': False,
                                                'unfunded_future_receive_scalars_derived': len(future)},
        'master_chain_code_statement': {'turn820_source_labels_public_chain_code': turn820_labels_public_chain_code,
                                        'two_claims_linkable_turn812_style': linkable_812,
                                        'two_claims_linkable_seed_rooted_spk_statement': linkable_seed},
        'lift_conditions_for_hd_recovery': [
            'Root the relation at the BIP32 seed bytes; derive the master scalar and chain code from the same in-circuit HMAC, left and right halves.',
            'Admit no extended key (depth 0 or deeper) as a witness entry point; exported xpubs plus a CRQC yield those witnesses.',
            'Keep every chain code and intermediate scalar private; publish only the funded output, outpoint and destination or session commitment.',
            'Require the hardened account path inside the proof.'],
        'scope': 'Offline model. The oracle stands in for a CRQC and answers only for keys in the honest table. Zero cells mean no witness from attacker material, relying on HMAC-SHA512 preimage resistance and hardened derivation. Proof soundness, zero knowledge, size and cost are out of scope. No funds at risk; consensus, R6.20 and v0.6 unchanged.',
        'source_sha256': self_sha,
        'result': 'PASS',
        'wall_seconds': elapsed,
        'verify_cmd': 'python3 implementation/redteam/hd_recovery_xpub_shor_forgery_audit.py',
    }
    print(json.dumps(receipt, sort_keys=True, indent=1))
    print('PASS Red-Team HD recovery entry-point audit: account xpub + 1 query forges R_account 10/10; '
          'one on-chain output query recovers the account key 10/10 without querying it; master xpub forges '
          'R_master_xprv 10/10; R_seed 0/10 in all 3 views; master-chain-code statement links claims; %.2fs' % elapsed)


if __name__ == '__main__':
    main()
