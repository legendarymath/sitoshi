# Red-Team audit of Turn 832 (implementation/crypto/dormant_p2wpkh_private_hash160.py).
# Question: who besides the owner can produce a valid private-HASH160 recovery proof
# for a dormant P2WPKH output, and who can additionally sign for it with a CRQC?
# Model: the BIP84 test wallet (abandon x11 about), 20 receive + 20 change addresses,
# 42 synthetic dormant deposits. The quantum computer is an oracle that returns d for a
# public key in the honest table and nothing else. Offline; no funds at risk.
import hashlib
import hmac
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SURVEYOR = ROOT / 'implementation' / 'crypto' / 'dormant_p2wpkh_private_hash160.py'
VERIFY = 'python3 implementation/redteam/dormant_hash160_preimage_exposure_audit.py'
MNEMONIC = ' '.join(['abandon'] * 11 + ['about'])
HARD = 0x80000000
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
CHARSET = 'qpzry9x8gf2tvdw0s3jn54khce6mua7l'
B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
PUBLISHED_ZPUB = 'zpub6rFR7y4Q2AijBEqTUquhVz398htDFrtymD9xYYfG1m4wAcvPhXNfE3EfH1r1ADqtfSdVCToUG868RvUUkgDKf31mGDtKsAYz2oz2AGutZYs'
OWNER_DEST = bytes.fromhex('0020') + hashlib.sha256(b'rt833 owner destination').digest()
THIEF_DEST = bytes.fromhex('0020') + hashlib.sha256(b'rt833 attacker destination').digest()


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def h160(data):
    return hashlib.new('ripemd160', hashlib.sha256(data).digest()).digest()


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], -1, P) % P
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], -1, P) % P
    x = (lam * lam - a[0] - b[0]) % P
    return (x, (lam * (a[0] - x) - a[1]) % P)


def mul(k, pt=G):
    out = None
    k %= N
    while k:
        if k & 1:
            out = add(out, pt)
        pt = add(pt, pt)
        k >>= 1
    return out


def ser(pt):
    return bytes([2 + (pt[1] & 1)]) + pt[0].to_bytes(32, 'big')


def deser(b):
    require(len(b) == 33 and b[0] in (2, 3), 'compressed key')
    x = int.from_bytes(b[1:], 'big')
    rhs = (x * x * x + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    require(y * y % P == rhs, 'point not on curve')
    if (y & 1) != (b[0] & 1):
        y = P - y
    return (x, y)


def hm(key, data):
    return hmac.new(key, data, hashlib.sha512).digest()


def master(seed):
    i = hm(b'Bitcoin seed', seed)
    return int.from_bytes(i[:32], 'big'), i[32:]


def ckd_priv(k, c, idx):
    if idx >= HARD:
        data = bytes(1) + k.to_bytes(32, 'big')
    else:
        data = ser(mul(k))
    i = hm(c, data + idx.to_bytes(4, 'big'))
    il = int.from_bytes(i[:32], 'big')
    require(il < N, 'IL out of range')
    child = (il + k) % N
    require(child != 0, 'zero child')
    return child, i[32:]


def ckd_pub(K, c, idx):
    require(idx < HARD, 'public derivation of a hardened index')
    i = hm(c, ser(K) + idx.to_bytes(4, 'big'))
    il = int.from_bytes(i[:32], 'big')
    require(il < N, 'IL out of range')
    return add(mul(il), K), i[32:], il


def polymod(values):
    gen = [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]
    chk = 1
    for v in values:
        top = chk >> 25
        chk = ((chk & 0x1ffffff) << 5) ^ v
        for i in range(5):
            if (top >> i) & 1:
                chk ^= gen[i]
    return chk


def convertbits(data, frm, to):
    acc, bits, ret, maxv = 0, 0, [], (1 << to) - 1
    for v in data:
        acc = (acc << frm) | v
        bits += frm
        while bits >= to:
            bits -= to
            ret.append((acc >> bits) & maxv)
    if bits:
        ret.append((acc << (to - bits)) & maxv)
    return ret


def p2wpkh_addr(prog):
    hrp = 'bc'
    expand = [ord(x) >> 5 for x in hrp] + [0] + [ord(x) & 31 for x in hrp]
    data = [0] + convertbits(prog, 8, 5)
    pm = polymod(expand + data + [0] * 6) ^ 1
    chk = [(pm >> 5 * (5 - i)) & 31 for i in range(6)]
    return 'bc1' + ''.join(CHARSET[d] for d in data + chk)


def b58check(payload):
    data = payload + hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    n = int.from_bytes(data, 'big')
    out = ''
    while n:
        n, r = divmod(n, 58)
        out = B58[r] + out
    pad = len(data) - len(data.lstrip(bytes(1)))
    return '1' * pad + out


def ecdsa_sign(d, z):
    k = int.from_bytes(hmac.new(d.to_bytes(32, 'big'), z, hashlib.sha256).digest(), 'big') % N
    require(k != 0, 'nonce')
    r = mul(k)[0] % N
    s = pow(k, -1, N) * (int.from_bytes(z, 'big') + r * d) % N
    return r, min(s, N - s)


def ecdsa_verify(pt, z, sig):
    r, s = sig
    if not (0 < r < N and 0 < s < N):
        return False
    w = pow(s, -1, N)
    e = int.from_bytes(z, 'big')
    R = add(mul(e * w % N), mul(r * w % N, pt))
    return R is not None and R[0] % N == r


class Oracle:
    # Stand-in for a CRQC running Shor: answers d only for keys in the honest table.
    def __init__(self, table):
        self.table = table
        self.queries = 0

    def __call__(self, pub):
        self.queries += 1
        return self.table.get(pub)


def statement(dep, digest, dest):
    # Exactly the Turn 832 142-byte claim layout, with a chosen destination.
    chain = hashlib.sha256(b'sitoshi synthetic chain').digest()
    return (chain + dep['txid'] + dep['vout'].to_bytes(4, 'little') + dep['amount'].to_bytes(8, 'little')
            + bytes.fromhex('160014') + digest + (dep['amount'] - 1000).to_bytes(8, 'little')
            + bytes([len(dest)]) + dest)


def transfer_digest(dep, dest):
    body = b'rt833 CR-R4 style transfer' + dep['txid'] + dep['vout'].to_bytes(4, 'little') + dest
    return hashlib.sha256(hashlib.sha256(body).digest()).digest()


def build_wallet():
    seed = hashlib.pbkdf2_hmac('sha512', MNEMONIC.encode(), b'mnemonic', 2048)
    require(seed.hex().startswith('5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc1'), 'BIP39 seed vector')
    m, mc = master(seed)
    fp = h160(ser(mul(m)))[:4]
    require(fp.hex() == '73c5da0a', 'master fingerprint vector')
    k, c, parent_pub = m, mc, None
    for idx in (84 | HARD, HARD, HARD):
        parent_pub = mul(k)
        k, c = ckd_priv(k, c, idx)
    acc_priv, acc_cc = k, c
    acc_pub = mul(acc_priv)
    table, keys = {}, {}
    for chain in (0, 1):
        kc, cc = ckd_priv(acc_priv, acc_cc, chain)
        for idx in range(20):
            d, _ = ckd_priv(kc, cc, idx)
            pub = ser(mul(d))
            table[pub] = d
            keys[(chain, idx)] = pub
    require(keys[(0, 0)].hex() == '0330d54fd0dd420a6e5f8d3624f5f3482cae350f79d5f0753bf5beef9c2d91af3c', 'BIP84 receive/0 key')
    require(p2wpkh_addr(h160(keys[(0, 0)])) == 'bc1qcr8te4kr609gcawutmrza0j4xv80jy8z306fyu', 'BIP84 receive/0 address')
    require(p2wpkh_addr(h160(keys[(1, 0)])) == 'bc1q8c6fshw2dlwun7ekn9qwf37cu2rn755upcp6el', 'BIP84 change/0 address')
    xpub78 = (bytes.fromhex('04b24746') + bytes([3]) + h160(ser(parent_pub))[:4]
              + HARD.to_bytes(4, 'big') + acc_cc + ser(acc_pub))
    require(len(xpub78) == 78, 'xpub length')
    return {'fp': fp, 'acc_pub': acc_pub, 'acc_cc': acc_cc, 'table': table, 'keys': keys, 'xpub78': xpub78}


def make_deposit(keys, path, n, label=b'rt833 funding '):
    txid = hashlib.sha256(label + bytes([path[0], path[1], n])).digest()
    return {'path': path, 'n': n, 'txid': txid, 'vout': n % 2,
            'amount': 50000 + 1000 * (path[0] * 20 + path[1]) + 7 * n,
            'spk': bytes.fromhex('0014') + h160(keys[path])}


def xpub_parse(ext78):
    require(len(ext78) == 78, 'xpub length')
    return deser(ext78[45:78]), ext78[13:45]


def derive_from_xpub(K, c):
    pubs = {}
    for chain in (0, 1):
        Kc, cc, _ = ckd_pub(K, c, chain)
        for idx in range(20):
            Ki, _, _ = ckd_pub(Kc, cc, idx)
            pubs[(chain, idx)] = ser(Ki)
    return pubs


def bip32_path(fp, steps):
    return fp + b''.join(s.to_bytes(4, 'little') for s in steps)


def psbt_fields(w, with_global_xpub):
    # BIP174 key-value records a coordinator receives for one payment from receive/1
    # with change to change/0. Types: global 0x01 XPUB, input 0x06 and output 0x02 BIP32_DERIVATION.
    fields = []
    if with_global_xpub:
        fields.append(('global', bytes([1]) + w['xpub78'], bip32_path(w['fp'], (84 | HARD, HARD, HARD))))
    fields.append(('input', bytes([6]) + w['keys'][(0, 1)], bip32_path(w['fp'], (84 | HARD, HARD, HARD, 0, 1))))
    fields.append(('output', bytes([2]) + w['keys'][(1, 0)], bip32_path(w['fp'], (84 | HARD, HARD, HARD, 1, 0))))
    return fields


def coordinator_view(fields):
    pubs, xpubs = set(), []
    for scope, key, _value in fields:
        if scope == 'global' and key[0] == 1 and len(key) == 79:
            xpubs.append(key[1:])
        if scope in ('input', 'output') and key[0] in (2, 6) and len(key) == 34:
            pubs.add(key[1:])
    return pubs, xpubs


def evaluate(dormant, known_pubs, chain_view, table):
    known_hash = {h160(p) for p in known_pubs}
    dormant_hash = {d['spk'][2:] for d in dormant}
    relation = sum(1 for d in dormant if d['spk'][2:] in known_hash)
    oracle = Oracle(table)
    privs = {}
    if chain_view is not None:
        K, c = chain_view
        Kc, cc, il_chain = ckd_pub(K, c, 0)
        K5, _, il_idx = ckd_pub(Kc, cc, 5)
        d5 = oracle(ser(K5))
        require(d5 is not None, 'oracle answer')
        d_acc = (d5 - il_idx - il_chain) % N
        require(mul(d_acc) == K, 'non-hardened parent recovery')
        for chain in (0, 1):
            kc, ccx = ckd_priv(d_acc, c, chain)
            for idx in range(20):
                d, _ = ckd_priv(kc, ccx, idx)
                privs[ser(mul(d))] = d
    else:
        for p in sorted(known_pubs):
            if h160(p) in dormant_hash:
                d = oracle(p)
                if d is not None:
                    privs[p] = d
    by_hash = {h160(p): (p, d) for p, d in privs.items()}
    signed = 0
    for dep in dormant:
        hit = by_hash.get(dep['spk'][2:])
        if hit is None:
            continue
        z = transfer_digest(dep, THIEF_DEST)
        if ecdsa_verify(deser(hit[0]), z, ecdsa_sign(hit[1], z)):
            signed += 1
    return {'dormant_deposits': len(dormant), 'hash160_relation_forgeable': relation,
            'ecdsa_transfer_forgeable': signed, 'oracle_queries': oracle.queries}


def load_surveyor():
    spec = importlib.util.spec_from_file_location('t832_private_hash160', SURVEYOR)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def fresh_verify(stmt, proof):
    with tempfile.TemporaryDirectory() as tmp:
        sp, pp = Path(tmp) / 'statement.bin', Path(tmp) / 'proof.bin'
        sp.write_bytes(stmt)
        pp.write_bytes(proof)
        out = subprocess.check_output([sys.executable, str(SURVEYOR), '--verify', str(sp), str(pp)], text=True, timeout=600)
    return json.loads(out.strip().splitlines()[-1])


def main():
    t0 = time.time()
    w = build_wallet()
    keys, table = w['keys'], w['table']
    zpub = b58check(w['xpub78'])
    require(zpub.startswith('zpub'), 'zpub prefix')
    deposits = [make_deposit(keys, path, 0) for path in sorted(keys)]
    deposits += [make_deposit(keys, (0, 0), 1), make_deposit(keys, (0, 0), 2)]
    require(len(deposits) == 42, 'deposit count')

    # Attacker material per view. No view touches the honest table except through the oracle.
    xK, xc = xpub_parse(w['xpub78'])
    xpub_pubs = derive_from_xpub(xK, xc)
    require(all(xpub_pubs[p] == keys[p] for p in keys), 'watch-only derivation matches wallet')

    reuse_spent = deposits[0]
    require(reuse_spent['path'] == (0, 0), 'reuse fixture')
    psbt_spent = [d for d in deposits if d['path'] == (0, 1)][0]
    psbt_change = make_deposit(keys, (1, 0), 3, b'rt833 psbt change ')
    plain_pubs, plain_x = coordinator_view(psbt_fields(w, False))
    gx_pubs, gx_x = coordinator_view(psbt_fields(w, True))
    require(not plain_x and len(gx_x) == 1, 'psbt xpub presence')
    gK, gc = xpub_parse(gx_x[0])
    psbt_dormant = [d for d in deposits if d is not psbt_spent] + [psbt_change]

    views = {
        'chain_only': evaluate(deposits, set(), None, table),
        'account_xpub': evaluate(deposits, set(xpub_pubs.values()), (xK, xc), table),
        'address_reuse_one_spend': evaluate(deposits[1:], {keys[(0, 0)]}, None, table),
        'psbt_bip32_derivation_fields': evaluate(psbt_dormant, plain_pubs, None, table),
        'psbt_with_global_xpub': evaluate(psbt_dormant, set(derive_from_xpub(gK, gc).values()) | gx_pubs, (gK, gc), table),
    }
    expected = {
        'chain_only': (42, 0, 0, 0),
        'account_xpub': (42, 42, 42, 1),
        'address_reuse_one_spend': (41, 2, 2, 1),
        'psbt_bip32_derivation_fields': (42, 2, 2, 1),
        'psbt_with_global_xpub': (42, 42, 42, 1),
    }
    for name, (dd, rel, sig, q) in expected.items():
        v = views[name]
        got = (v['dormant_deposits'], v['hash160_relation_forgeable'], v['ecdsa_transfer_forgeable'], v['oracle_queries'])
        require(got == (dd, rel, sig, q), name + ' expected ' + str((dd, rel, sig, q)) + ' got ' + str(got))

    # Real Turn 832 proofs: owner versus watch-only attacker on change/7, opposite destinations.
    mod = load_surveyor()
    target = [d for d in deposits if d['path'] == (1, 7)][0]
    digest = target['spk'][2:]
    s_owner = statement(target, digest, OWNER_DEST)
    s_thief = statement(target, digest, THIEF_DEST)
    require(len(s_owner) == 142 and mod.claim_hash(s_owner) == digest and mod.claim_hash(s_thief) == digest, 'claim layout')
    require(s_owner[:107] == s_thief[:107] and s_owner != s_thief, 'claims differ only in destination output')
    tp = time.perf_counter()
    proof_owner, gates = mod.prove(s_owner, keys[(1, 7)])
    proof_thief, _ = mod.prove(s_thief, xpub_pubs[(1, 7)])
    prove_s = time.perf_counter() - tp
    v_owner = fresh_verify(s_owner, proof_owner)
    v_thief = fresh_verify(s_thief, proof_thief)
    require(v_owner['result'] == 'PASS' and v_thief['result'] == 'PASS', 'both claims verify')
    try:
        mod.verify(s_owner, proof_thief)
        cross = 'ACCEPTED'
    except ValueError as err:
        cross = str(err)
    require(cross != 'ACCEPTED', 'proof transfers between destinations')
    try:
        mod.prove(s_thief, os.urandom(33))
        chain_only_prove = 'ACCEPTED'
    except ValueError as err:
        chain_only_prove = str(err)
    require(chain_only_prove != 'ACCEPTED', 'random preimage accepted')

    report = {
        'schema': 'sitoshi/redteam-dormant-hash160-preimage-exposure/1',
        'role': 'Red-Team',
        'target': 'Turn 832 private HASH160 relation as dormant P2WPKH recovery authorization (Directive 13 class 1)',
        'fixture': {'mnemonic': 'abandon x11 about', 'account_path': 'm/84h/0h/0h', 'addresses': 40, 'deposits': 42,
                    'zpub_matches_published_bip84_vector': zpub == PUBLISHED_ZPUB, 'master_fingerprint': w['fp'].hex()},
        'views': views,
        'turn832_proof_replay': {
            'target_path': 'm/84h/0h/0h/1/7',
            'owner_claim_verifies_fresh_process': v_owner['result'] == 'PASS',
            'attacker_claim_verifies_fresh_process': v_thief['result'] == 'PASS',
            'attacker_used_only_xpub_material': True,
            'claims_differ_only_in_destination': True,
            'conflicting_claims_both_verify': True,
            'attacker_proof_on_owner_statement': cross,
            'chain_only_random_preimage': chain_only_prove,
            'proof_bytes_owner': len(proof_owner),
            'proof_bytes_attacker': len(proof_thief),
            'matches_turn832_size_11012643': len(proof_thief) == 11012643,
            'and_words_per_party': gates,
            'two_proofs_prove_seconds': round(prove_s, 2),
            'verify_ms_owner': v_owner['verify_ms'],
            'verify_ms_attacker': v_thief['verify_ms'],
        },
        'findings': [
            'The HASH160 relation proves knowledge of a public key. A watch-only account xpub yields that witness for every address in the account with zero quantum queries.',
            'With one CRQC query on any derived key, BIP32 non-hardened parent recovery returns the account private key, so commit-reveal transfers are forgeable for every dormant deposit.',
            'A PSBT shown to a coordinator discloses the change output key (PSBT_OUT_BIP32_DERIVATION) before that coin is ever spent; PSBT_GLOBAL_XPUB reduces to the full xpub view.',
            'Owner and attacker claims for one outpoint both verify, so the relation alone cannot choose a winner. Any exclusivity rule must rely on a commitment made before the key leaked, which consensus cannot observe.',
        ],
        'lift_conditions': [
            'Cite HASH160-preimage or pubkey-reveal recovery only for outputs whose key never left the signer: no xpub or descriptor export, no PSBT BIP32 fields, no address reuse, no recoverable signed message.',
            'For any output with an HD origin, require the seed-rooted relation from Turn 825 (R_seed); do not offer the HASH160 relation as an alternative path.',
            'Treat CR-R4 dormant protection as conditional on key secrecy until the commitment reaches depth; state this limit wherever unenrolled dormant wallets are discussed.',
        ],
        'scope': 'Offline model on public test material. The oracle answers only for honest-table keys. HASH160 preimage resistance underlies the chain-only zero. Turn 832 prover and verifier run unmodified. No funds at risk; consensus, R6.20, v0.6 and v0.7 rule text unchanged.',
        'verify_cmd': VERIFY,
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'turn832_source_sha256': hashlib.sha256(SURVEYOR.read_bytes()).hexdigest(),
        'result': 'PASS',
        'wall_seconds': round(time.time() - t0, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS Red-Team dormant HASH160 exposure: chain-only 0/42; account xpub relation 42/42 with 0 queries, ECDSA 42/42 with 1 query; reuse 2/41; PSBT derivation 2/42; PSBT global xpub 42/42; owner and attacker Turn 832 proofs both verify (' + str(len(proof_thief)) + ' B); ' + str(report['wall_seconds']) + 's')


if __name__ == '__main__':
    main()
