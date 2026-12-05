'''Red-Team: a co-key-holder inside one Taproot leaf can re-witness a payment.

Turn 778 scoped a detached PQ approval to the approver's own inputs and hashed
every witness item of those inputs except the control block. That still breaks
when one of the approver's inputs is itself jointly controlled. BIP340
signatures are not unique and a BIP341 script-path sighash does not depend on
the other witness items, so:

1. Bob, who shares a 2-of-2 leaf with Alice, can re-sign with a fresh nonce
   (same 64 bytes, same vsize) or with SIGHASH_ALL (65 bytes);
2. Carol, in a 2-of-3 CHECKSIGADD leaf, can swap Bob's signature for her own
   after seeing the broadcast spend.

Each gives the same txid and a new wtxid without Alice. The Turn 778 subject
then fails on a payment Alice approved. The proposed signer-scoped subject
commits, per own input, to the index, prevout scriptPubKey, amount, the
approver's x-only key, the hash type of the approver's own signature and the
BIP341 signature message that signature verifies against. Co-signer changes
leave it unchanged; an approver SIGHASH_ALL re-sign changes it; a witness that
omits the approver's signature yields no subject.

Pure-Python BIP340/341/342 subset (pinned to BIP340 vector 0, cross-checked by
Core 28 acceptance of every variant and rejection of a tampered one) plus one
Core 28 regtest payment. Wallet-approval identity only; consensus, R6.20 and
the v0.6 fee display are unchanged.
'''
import hashlib
import importlib.util
import json
import time
from decimal import Decimal
from pathlib import Path

import oqs

T778_FILE = Path(__file__).with_name('hybrid_approval_cosigner_rewitness_audit.py')
VERIFY_CMD = 'python3 implementation/redteam/hybrid_approval_leaf_cosigner_rewitness_audit.py'
LABEL = b'Sitoshi/redteam-signer-scoped-subject/v1' + bytes([0])
FP = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
NUMS_X = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
OP_PUSH32, OP_CHECKSIG, OP_CHECKSIGVERIFY, OP_CHECKSIGADD, OP_2, OP_NUMEQUAL = 0x20, 0xac, 0xad, 0xba, 0x52, 0x9c
MODES = ('txid', 'wtxid', 't778_own_input_scoped', 'signer_scoped')
VARIANTS = ('joint', 'bob_renonce', 'bob_all', 'carol_swap', 'cosigners_both',
            'alice_renonce', 'alice_all', 'bc_without_alice')
VIEWS = VARIANTS + ('mined',)
MINED = 'cosigners_both'
FEE = 20000


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


# ---- secp256k1 / BIP340 -------------------------------------------------

def padd(p, q):
    if p is None:
        return q
    if q is None:
        return p
    if p[0] == q[0] and (p[1] + q[1]) % FP == 0:
        return None
    if p == q:
        lam = 3 * p[0] * p[0] * pow(2 * p[1] % FP, FP - 2, FP) % FP
    else:
        lam = (q[1] - p[1]) * pow((q[0] - p[0]) % FP, FP - 2, FP) % FP
    x = (lam * lam - p[0] - q[0]) % FP
    return (x, (lam * (p[0] - x) - p[1]) % FP)


def pmul(p, k):
    r = None
    k %= N
    while k:
        if k & 1:
            r = padd(r, p)
        p = padd(p, p)
        k >>= 1
    return r


def xb(p):
    return p[0].to_bytes(32, 'big')


def lift_x(xbytes):
    x = int.from_bytes(xbytes, 'big')
    if x >= FP:
        return None
    y2 = (pow(x, 3, FP) + 7) % FP
    y = pow(y2, (FP + 1) // 4, FP)
    if y * y % FP != y2:
        return None
    return (x, y if y % 2 == 0 else FP - y)


def th(tag, data):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + data).digest()


def sign(d, msg, aux):
    pt = pmul(G, d)
    if pt[1] % 2:
        d = N - d
    t = (d ^ int.from_bytes(th('BIP0340/aux', aux), 'big')).to_bytes(32, 'big')
    k0 = int.from_bytes(th('BIP0340/nonce', t + xb(pt) + msg), 'big') % N
    r = pmul(G, k0)
    k = k0 if r[1] % 2 == 0 else N - k0
    e = int.from_bytes(th('BIP0340/challenge', xb(r) + xb(pt) + msg), 'big') % N
    return xb(r) + ((k + e * d) % N).to_bytes(32, 'big')


def verify(px, msg, sig):
    pt = lift_x(px)
    if pt is None or len(sig) != 64:
        return False
    r = int.from_bytes(sig[:32], 'big')
    s = int.from_bytes(sig[32:], 'big')
    if r >= FP or s >= N:
        return False
    e = int.from_bytes(th('BIP0340/challenge', sig[:32] + px + msg), 'big') % N
    rp = padd(pmul(G, s), pmul(pt, N - e))
    return rp is not None and rp[1] % 2 == 0 and rp[0] == r


def bip340_vector0():
    pk = xb(pmul(G, 3))
    require(pk.hex().upper() == 'F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9',
            'BIP340 vector 0 public key')
    sig = sign(3, bytes(32), bytes(32))
    want = bytes.fromhex('E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA8215'
                         '25F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0')
    require(sig == want, 'BIP340 vector 0 signature ' + sig.hex())
    require(verify(pk, bytes(32), sig), 'BIP340 vector 0 verify')
    require(not verify(pk, bytes([1]) + bytes(31), sig), 'BIP340 wrong-message control')
    return True


# ---- BIP341 / BIP342 subset ----------------------------------------------

def compact(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def ser_script(b):
    return compact(len(b)) + b


def leaf_hash(script):
    return th('TapLeaf', bytes([0xc0]) + ser_script(script))


def taproot_output(internal_x, merkle):
    pt = lift_x(internal_x)
    require(pt is not None, 'internal key not on curve')
    t = int.from_bytes(th('TapTweak', internal_x + merkle), 'big')
    require(t < N, 'tweak out of range')
    q = padd(pt, pmul(G, t))
    return xb(q), q[1] % 2


def make_leaf(script):
    lh = leaf_hash(script)
    qx, par = taproot_output(NUMS_X, lh)
    return {'script': script, 'hash': lh, 'spk': bytes([0x51, 0x20]) + qx,
            'cb': bytes([0xc0 | par]) + NUMS_X}


def check_cb(spk, script, cb):
    if len(cb) != 33 or (cb[0] & 0xfe) != 0xc0:
        return False
    qx, par = taproot_output(cb[1:], leaf_hash(script))
    return qx == spk[2:] and par == (cb[0] & 1)


def sighash(tx, idx, spent, hash_type, leaf=None, annex=None):
    require(hash_type in (0, 1), 'profile covers SIGHASH_DEFAULT and SIGHASH_ALL only')
    sha = lambda b: hashlib.sha256(b).digest()
    m = bytes([0, hash_type]) + tx['version'].to_bytes(4, 'little') + tx['locktime'].to_bytes(4, 'little')
    m += sha(b''.join(t + v.to_bytes(4, 'little') for t, v, _ in tx['vin']))
    m += sha(b''.join(a.to_bytes(8, 'little') for a, _ in spent))
    m += sha(b''.join(ser_script(s) for _, s in spent))
    m += sha(b''.join(q.to_bytes(4, 'little') for _, _, q in tx['vin']))
    m += sha(b''.join(v.to_bytes(8, 'little') + ser_script(s) for v, s in tx['vout']))
    m += bytes([(2 if leaf is not None else 0) + (1 if annex is not None else 0)])
    m += idx.to_bytes(4, 'little')
    if annex is not None:
        m += sha(ser_script(annex))
    if leaf is not None:
        m += leaf + bytes([0]) + bytes([0xff] * 4)
    return th('TapSighash', m)


def ser(tx, with_wit=True):
    out = tx['version'].to_bytes(4, 'little')
    if with_wit:
        out += bytes([0, 1])
    out += compact(len(tx['vin']))
    for t, v, q in tx['vin']:
        out += t + v.to_bytes(4, 'little') + bytes([0]) + q.to_bytes(4, 'little')
    out += compact(len(tx['vout']))
    for val, s in tx['vout']:
        out += val.to_bytes(8, 'little') + ser_script(s)
    if with_wit:
        for w in tx['wit']:
            out += compact(len(w)) + b''.join(ser_script(i) for i in w)
    return out + tx['locktime'].to_bytes(4, 'little')


def dsha(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def txid(tx):
    return dsha(ser(tx, False))[::-1].hex()


def wtxid(tx):
    return dsha(ser(tx, True))[::-1].hex()


def num(b):
    require(len(b) <= 4 and (not b or (b[-1] & 0x80) == 0), 'script number outside fixture range')
    return int.from_bytes(b, 'little')


def enc(n):
    return n.to_bytes((n.bit_length() + 8) // 8, 'little') if n else b''


def sig_check(pk, sig, msg_for):
    # True = valid, False = empty signature, None = script failure (BIP342)
    require(len(pk) == 32, 'fixture keys are 32-byte x-only')
    if len(sig) == 0:
        return False
    if len(sig) == 64:
        ht = 0
    elif len(sig) == 65 and sig[64] == 1:
        ht = 1
    else:
        return None
    return True if verify(pk, msg_for(ht), sig[:64]) else None


def run_tapscript(script, stack, msg_for):
    st = list(stack)
    i = 0
    try:
        while i < len(script):
            op = script[i]
            i += 1
            if op == OP_PUSH32:
                st.append(script[i:i + 32])
                i += 32
            elif op in (OP_CHECKSIG, OP_CHECKSIGVERIFY, OP_CHECKSIGADD):
                pk = st.pop()
                n = num(st.pop()) if op == OP_CHECKSIGADD else 0
                ok = sig_check(pk, st.pop(), msg_for)
                if ok is None:
                    return False
                if op == OP_CHECKSIG:
                    st.append(enc(1) if ok else b'')
                elif op == OP_CHECKSIGVERIFY:
                    if not ok:
                        return False
                else:
                    st.append(enc(n + (1 if ok else 0)))
            elif op == OP_2:
                st.append(enc(2))
            elif op == OP_NUMEQUAL:
                st.append(enc(1) if num(st.pop()) == num(st.pop()) else b'')
            else:
                return False
    except IndexError:
        return False
    return st == [enc(1)]


def validate(tx, spent):
    for idx, w in enumerate(tx['wit']):
        items = list(w)
        annex = None
        if len(items) >= 2 and items[-1][:1] == bytes([0x50]):
            annex = items.pop()
        spk = spent[idx][1]
        if len(spk) != 34 or spk[:2] != bytes([0x51, 0x20]) or not items:
            return False
        if len(items) == 1:
            ok = sig_check(spk[2:], items[0], lambda ht: sighash(tx, idx, spent, ht, None, annex))
            if ok is not True:
                return False
        else:
            script, cb = items[-2], items[-1]
            if not check_cb(spk, script, cb):
                return False
            lh = leaf_hash(script)
            if not run_tapscript(script, items[:-2], lambda ht: sighash(tx, idx, spent, ht, lh, annex)):
                return False
    return True


# ---- proposed subject -----------------------------------------------------

def signer_scoped(tx, spent, own_keys):
    '''SHA256(label, txid, per own input: index, prevout spk, amount, approver key,
    hash type and BIP341 message of the unique approver signature found there).
    Returns None when the witness carries no (or an ambiguous) approver signature.'''
    h = hashlib.sha256(LABEL + bytes.fromhex(txid(tx)))
    h.update(len(own_keys).to_bytes(4, 'little'))
    for idx in sorted(own_keys):
        pk = own_keys[idx]
        items = list(tx['wit'][idx])
        annex = None
        if len(items) >= 2 and items[-1][:1] == bytes([0x50]):
            annex = items.pop()
        if len(items) == 1:
            leaf, cands = None, items
        else:
            leaf, cands = leaf_hash(items[-2]), items[:-2]
        found = set()
        for s in cands:
            if len(s) == 64:
                ht = 0
            elif len(s) == 65 and s[64] == 1:
                ht = 1
            else:
                continue
            m = sighash(tx, idx, spent, ht, leaf, annex)
            if verify(pk, m, s[:64]):
                found.add((ht, m))
        if len(found) != 1:
            return None
        ht, m = found.pop()
        amount, spk = spent[idx]
        h.update(idx.to_bytes(4, 'little') + ser_script(spk) + amount.to_bytes(8, 'little')
                 + pk + bytes([ht]) + m)
    return h.digest()


# ---- fixtures ---------------------------------------------------------------

def key(name):
    return int.from_bytes(hashlib.sha256(b'sitoshi-rt779-' + name.encode()).digest(), 'big') % N


def aux(i):
    return bytes([i]) * 32


def offline_key_path():
    a = key('alice-key-path')
    pa = pmul(G, a)
    ix = xb(pa)
    t = int.from_bytes(th('TapTweak', ix), 'big')
    dq = ((a if pa[1] % 2 == 0 else N - a) + t) % N
    qx, _ = taproot_output(ix, b'')
    spk = bytes([0x51, 0x20]) + qx
    tx = {'version': 2, 'locktime': 0, 'vin': [(bytes(32), 0, 0xfffffffd)],
          'vout': [(90000, bytes([0x51, 0x20]) + bytes(32))], 'wit': [[]]}
    spent = [(100000, spk)]
    m_def = sighash(tx, 0, spent, 0)
    m_all = sighash(tx, 0, spent, 1)
    v = {'signed': dict(tx, wit=[[sign(dq, m_def, aux(1))]]),
         'renonce': dict(tx, wit=[[sign(dq, m_def, aux(2))]]),
         'resigned_all': dict(tx, wit=[[sign(dq, m_all, aux(1)) + bytes([1])]])}
    require(all(validate(x, spent) for x in v.values()), 'key-path variants must validate')
    require(len({wtxid(x) for x in v.values()}) == 3, 'key-path variants must have 3 wtxids')
    subj = {k: signer_scoped(x, spent, {0: qx}) for k, x in v.items()}
    got = {'key_path_signed_bound': subj['signed'] is not None,
           'key_path_renonce_equal': subj['renonce'] == subj['signed'],
           'key_path_all_resign_equal': subj['resigned_all'] == subj['signed']}
    want = {'key_path_signed_bound': True, 'key_path_renonce_equal': True, 'key_path_all_resign_equal': False}
    require(got == want, 'key-path vectors ' + json.dumps(got, sort_keys=True))
    return got


def build_variants(tx, spent, keys, leaves):
    a, b, c = keys['alice'], keys['bob'], keys['carol']
    l0, l1 = leaves
    m0 = sighash(tx, 0, spent, 0, l0['hash'])
    m0_all = sighash(tx, 0, spent, 1, l0['hash'])
    m1 = sighash(tx, 1, spent, 0, l1['hash'])
    s = {'a0': sign(a, m0, aux(1)), 'b0': sign(b, m0, aux(2)), 'b0r': sign(b, m0, aux(3)),
         'b0all': sign(b, m0_all, aux(2)) + bytes([1]), 'a0r': sign(a, m0, aux(4)),
         'a0all': sign(a, m0_all, aux(1)) + bytes([1]),
         'a1': sign(a, m1, aux(5)), 'b1': sign(b, m1, aux(6)), 'c1': sign(c, m1, aux(7))}

    def w0(sa, sb):
        return [sb, sa, l0['script'], l0['cb']]

    def w1(sa, sb, sc):
        return [sc, sb, sa, l1['script'], l1['cb']]

    j0, j1 = w0(s['a0'], s['b0']), w1(s['a1'], s['b1'], b'')
    wits = {'joint': [j0, j1],
            'bob_renonce': [w0(s['a0'], s['b0r']), j1],
            'bob_all': [w0(s['a0'], s['b0all']), j1],
            'carol_swap': [j0, w1(s['a1'], b'', s['c1'])],
            'cosigners_both': [w0(s['a0'], s['b0r']), w1(s['a1'], b'', s['c1'])],
            'alice_renonce': [w0(s['a0r'], s['b0']), j1],
            'alice_all': [w0(s['a0all'], s['b0']), j1],
            'bc_without_alice': [j0, w1(b'', s['b1'], s['c1'])]}
    bad = bytearray(s['a0'])
    bad[63] ^= 1
    tampered = dict(tx, wit=[w0(bytes(bad), s['b0']), j1])
    return {k: dict(tx, wit=v) for k, v in wits.items()}, tampered


def sats(v):
    return int((Decimal(v) * 100000000).to_integral_exact())


def live(rpc, keys, leaves):
    core = rpc('getnetworkinfo')['subversion']
    rpc('createwallet', 'miner')
    maddr = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 101, maddr)
    pay_spk = bytes.fromhex(rpc('getaddressinfo', maddr, wallet='miner')['scriptPubKey'])
    funded = []
    for lf in leaves:
        desc = rpc('getdescriptorinfo', 'rawtr(' + lf['spk'][2:].hex() + ')')['descriptor']
        addr = rpc('deriveaddresses', desc)[0]
        funded.append(rpc('sendtoaddress', addr, 1.0, wallet='miner'))
    rpc('generatetoaddress', 1, maddr)
    vin, spent = [], []
    for ftxid, lf in zip(funded, leaves):
        dec = rpc('decoderawtransaction', rpc('gettransaction', ftxid, wallet='miner')['hex'])
        outs = [o for o in dec['vout'] if o['scriptPubKey']['hex'] == lf['spk'].hex()]
        require(len(outs) == 1, 'funding output not found')
        vin.append((bytes.fromhex(ftxid)[::-1], int(outs[0]['n']), 0xfffffffd))
        spent.append((sats(outs[0]['value']), lf['spk']))
    tx = {'version': 2, 'locktime': 0, 'vin': vin,
          'vout': [(sum(a for a, _ in spent) - FEE, pay_spk)], 'wit': [[], []]}
    variants, tampered = build_variants(tx, spent, keys, leaves)
    for k in VARIANTS:
        require(validate(variants[k], spent), k + ': python validator rejected')
    require(not validate(tampered, spent), 'python validator accepted tampered witness')
    ids = {txid(v) for v in variants.values()}
    require(len(ids) == 1, 'variants must share one txid')
    the_txid = ids.pop()
    require(len({wtxid(v) for v in variants.values()}) == len(VARIANTS), 'variants must have distinct wtxids')
    vsize, wits = {}, {}
    for k in VARIANTS:
        hx = ser(variants[k]).hex()
        dec = rpc('decoderawtransaction', hx)
        require(dec['txid'] == the_txid and dec['hash'] == wtxid(variants[k]), k + ': Core ids differ from python')
        res, = rpc('testmempoolaccept', [hx])
        require(res.get('allowed') is True, k + ': ' + json.dumps(res, default=str))
        vsize[k] = int(res['vsize'])
        wits[k] = [[len(i) for i in w[:-2]] for w in variants[k]['wit']]
    bad, = rpc('testmempoolaccept', [ser(tampered).hex()])
    require(bad.get('allowed') is False, 'Core accepted the tampered witness')
    rpc('sendrawtransaction', ser(variants[MINED]).hex())
    late, = rpc('testmempoolaccept', [ser(variants['joint']).hex()])
    require(late.get('allowed') is False, 'late joint witness admitted')
    block = rpc('generatetoaddress', 1, maddr)[0]
    mined = rpc('getrawtransaction', the_txid, True, block)
    require(mined['hash'] == wtxid(variants[MINED]), 'mined witness is not the co-signer variant')
    mined_tx = dict(variants['joint'], wit=[[bytes.fromhex(x) for x in v.get('txinwitness', [])] for v in mined['vin']])
    require(wtxid(mined_tx) == mined['hash'], 'mined witness reparse mismatch')
    views = dict(variants)
    views['mined'] = mined_tx
    record = {'core': core, 'txid': the_txid, 'wtxid': {k: wtxid(v) for k, v in views.items()},
              'vsize': vsize, 'signature_item_bytes': wits, 'fee_sat': FEE,
              'tampered_reject': bad.get('reject-reason'), 'late_joint_reject': late.get('reject-reason'),
              'mined_wtxid_is': MINED, 'core_accepted': str(len(vsize)) + '/' + str(len(VARIANTS))}
    return record, views, spent


def expected():
    one = {v: v == 'joint' for v in VIEWS}
    scoped = dict.fromkeys(VIEWS, True)
    scoped['alice_all'] = False
    scoped['bc_without_alice'] = False
    return {'txid': dict.fromkeys(VIEWS, True), 'wtxid': dict(one),
            't778_own_input_scoped': dict(one), 'signer_scoped': scoped}


def subjects(t778, tx, spent, own_keys):
    dec = {'txid': txid(tx), 'hash': wtxid(tx),
           'vin': [{'txinwitness': [i.hex() for i in w]} for w in tx['wit']]}
    own_spent = [(i, spk, amt) for i, (amt, spk) in enumerate(spent)]
    return {'txid': bytes.fromhex(dec['txid']), 'wtxid': bytes.fromhex(dec['hash']),
            't778_own_input_scoped': t778.own_input_scoped(dec, own_spent),
            'signer_scoped': signer_scoped(tx, spent, own_keys)}


def approval_matrix(t778, views, spent, own_keys):
    subj = {v: subjects(t778, views[v], spent, own_keys) for v in VIEWS}
    require(subj['joint']['signer_scoped'] is not None, 'joint witness must yield a signer-scoped subject')
    table, sig_bytes = {}, 0
    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
        pk = signer.generate_keypair()
        for mode in MODES:
            approval = signer.sign(subj['joint'][mode])
            sig_bytes = len(approval)
            table[mode] = {v: subj[v][mode] is not None and bool(verifier.verify(subj[v][mode], approval, pk))
                           for v in VIEWS}
    require(table == expected(), 'approval matrix: ' + json.dumps(table, sort_keys=True))
    return table, sig_bytes


def main():
    t0 = time.monotonic()
    t778, t778_sha = load(T778_FILE, 't778_cosigner')
    bip340_vector0()
    key_path = offline_key_path()
    keys = {n: key(n) for n in ('alice', 'bob', 'carol')}
    A, B, C = (xb(pmul(G, keys[n])) for n in ('alice', 'bob', 'carol'))
    p32 = bytes([OP_PUSH32])
    leaf0 = make_leaf(p32 + A + bytes([OP_CHECKSIGVERIFY]) + p32 + B + bytes([OP_CHECKSIG]))
    leaf1 = make_leaf(p32 + A + bytes([OP_CHECKSIG]) + p32 + B + bytes([OP_CHECKSIGADD])
                      + p32 + C + bytes([OP_CHECKSIGADD, OP_2, OP_NUMEQUAL]))
    with t778.regtest() as rpc:
        record, views, spent = live(rpc, keys, (leaf0, leaf1))
    own_keys = {0: A, 1: A}
    table, sig_bytes = approval_matrix(t778, views, spent, own_keys)
    out = {'role': 'Red-Team', 'schema': 'sitoshi/redteam-leaf-cosigner-rewitness/1', 'result': 'PASS',
           'payment': record, 'leaves': {'input0': '2-of-2 <A> CHECKSIGVERIFY <B> CHECKSIG',
                                         'input1': '2-of-3 <A> CHECKSIG <B> CHECKSIGADD <C> CHECKSIGADD 2 NUMEQUAL',
                                         'internal_key': 'BIP341 NUMS H'},
           'approval_profile': 'ML-DSA-44', 'approval_signature_bytes': sig_bytes,
           'approvals': table, 'key_path_vectors': key_path, 'bip340_vector0': True,
           'source_sha256': {'implementation/redteam/hybrid_approval_cosigner_rewitness_audit.py': t778_sha,
                             'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'finding': ('A co-key-holder inside the approver own Taproot leaf can re-witness the spend without the '
                       'approver: Bob by a fresh BIP340 nonce or SIGHASH_ALL, Carol by swapping in her 2-of-3 '
                       'signature. Same txid, new wtxid. The Turn 778 own-input subject hashes those co-signer '
                       'items and fails on the mined payment Alice approved.'),
           'proposed_rule': ('Approval subject = SHA256(label, txid, for each own input: index, prevout scriptPubKey, '
                             'amount, approver x-only key, hash type of the unique approver signature in the witness, '
                             'and the BIP341 signature message it verifies against). No approver signature: no subject.'),
           'scope': ('Single Core 28 regtest node; depth-0 single-leaf trees; SIGHASH_DEFAULT/ALL; no annex. '
                     'Wallet-approval identity only; no funds at risk; consensus, R6.20 and v0.6 fee display unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 1)}
    print(json.dumps(out, indent=1, sort_keys=True))
    vs = record['vsize']
    print('PASS Red-Team leaf co-signer re-witness: one txid, ' + str(len(VARIANTS)) + ' wtxids, Core accepted '
          + record['core_accepted'] + ', tampered reject ' + str(record['tampered_reject'])
          + '; vsize joint/bob_renonce/carol_swap ' + str(vs['joint']) + '/' + str(vs['bob_renonce']) + '/'
          + str(vs['carol_swap']) + ' vB; mined ' + MINED + ', late joint reject ' + str(record['late_joint_reject'])
          + '; on mined: wtxid ' + str(table['wtxid']['mined']) + ', t778 ' + str(table['t778_own_input_scoped']['mined'])
          + ', signer-scoped ' + str(table['signer_scoped']['mined'])
          + '; alice ALL re-sign signer-scoped ' + str(table['signer_scoped']['alice_all'])
          + '; B+C without Alice: txid ' + str(table['txid']['bc_without_alice']) + ', signer-scoped '
          + str(table['signer_scoped']['bc_without_alice']) + '; key-path 3/3; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()
