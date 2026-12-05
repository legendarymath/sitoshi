'''Red-Team: a co-signer or a keyless miner can change the txid of a joint payment.

Turn 784 proposed a signer-scoped approval subject: SHA256 over the txid plus,
for each approver input, the index, prevout script, amount, approver key, hash
type and the BIP341 message the approver signature verifies against. Every
audit since Turn 774 assumed the txid is fixed once all inputs are signed.
That holds only when every input is a witness input. BIP341 messages commit to
outpoints, amounts, scripts, sequences and outputs, but not to scriptSigs.
When a co-signer funds a legacy P2PKH input:

1. the co-signer can re-sign with a fresh ECDSA nonce (standard, relayable);
2. anyone, with no key, can flip S to N - S (consensus-valid, non-standard);
3. anyone, with no key, can re-encode the signature push as OP_PUSHDATA1
   (consensus-valid, non-standard).

Each yields a new txid while the approver Taproot signature and its BIP341
message stay byte-identical. A miner can confirm variant 2 or 3 directly.
This audit broadcasts the signed joint payment, then mines the keyless high-S
variant with generateblock on Core 28 regtest.

Proposed fix: drop the txid and input index; per approver input commit to the
outpoint, prevout script, amount, approver key, hash type and BIP341 message.
For SIGHASH_DEFAULT/ALL that message already commits to every outpoint,
amount, script, sequence, output, version and locktime, so only scriptSig
bytes, which the approver never signed, are left out. Conflicting variants
spend the same outpoints, so at most one can confirm.

Wallet-approval identity only; no funds at risk; consensus, R6.20 and the v0.6
fee display are unchanged.
'''
import hashlib
import importlib.util
import json
import time
from decimal import Decimal
from pathlib import Path

import oqs

HERE = Path(__file__).parent
T784_FILE = HERE / 'hybrid_approval_leaf_cosigner_rewitness_audit.py'
T778_FILE = HERE / 'hybrid_approval_cosigner_rewitness_audit.py'
VERIFY_CMD = 'python3 implementation/redteam/hybrid_approval_legacy_txid_malleation_audit.py'
LABEL = b'Sitoshi/redteam-outpoint-scoped-subject/v1' + bytes([0])
FEE = 20000
MODES = ('txid', 'wtxid', 't784_signer_scoped', 'outpoint_scoped')
MALLEATED = ('joint', 'bob_renonce', 'high_s', 'nonminimal_push')
VIEWS = MALLEATED + ('alice_all', 'redirected_output', 'mined')
MINED = 'high_s'


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


T, T784_SHA = load(T784_FILE, 't784_leaf')
N, G = T.N, T.G


def key(name):
    return int.from_bytes(hashlib.sha256(b'sitoshi-rt785-' + name.encode()).digest(), 'big') % N


def sats(v):
    return int((Decimal(v) * 100000000).to_integral_exact())


# ---- legacy ECDSA / P2PKH -------------------------------------------------

def der(r, s):
    def enc_int(x):
        b = x.to_bytes(max(1, (x.bit_length() + 7) // 8), 'big')
        if b[0] & 0x80:
            b = bytes([0]) + b
        return bytes([2, len(b)]) + b
    body = enc_int(r) + enc_int(s)
    return bytes([0x30, len(body)]) + body


def ecdsa_sign(d, z, tag):
    ctr = 0
    while True:
        seed = b'sitoshi-rt785-k' + d.to_bytes(32, 'big') + z.to_bytes(32, 'big') + tag + bytes([ctr])
        ctr += 1
        k = int.from_bytes(hashlib.sha256(seed).digest(), 'big') % N
        if k == 0:
            continue
        r = T.pmul(G, k)[0] % N
        if r == 0:
            continue
        s = pow(k, N - 2, N) * (z + r * d) % N
        if s == 0:
            continue
        return r, (N - s if s > N // 2 else s)


def ecdsa_verify(pub, z, r, s):
    if not (0 < r < N and 0 < s < N):
        return False
    w = pow(s, N - 2, N)
    p = T.padd(T.pmul(G, z * w % N), T.pmul(pub, r * w % N))
    return p is not None and p[0] % N == r


def legacy_sighash(tx, idx, spk):
    out = tx['version'].to_bytes(4, 'little') + T.compact(len(tx['vin']))
    for i, (t, v, q) in enumerate(tx['vin']):
        out += t + v.to_bytes(4, 'little') + T.ser_script(spk if i == idx else b'') + q.to_bytes(4, 'little')
    out += T.compact(len(tx['vout']))
    for val, s in tx['vout']:
        out += val.to_bytes(8, 'little') + T.ser_script(s)
    out += tx['locktime'].to_bytes(4, 'little') + (1).to_bytes(4, 'little')
    return int.from_bytes(T.dsha(out), 'big')


def script_sig(der_sig, pub, nonminimal=False):
    s = der_sig + bytes([1])
    push = (bytes([0x4c, len(s)]) if nonminimal else bytes([len(s)])) + s
    return push + bytes([len(pub)]) + pub


def ser2(tx, with_wit=True):
    out = tx['version'].to_bytes(4, 'little')
    if with_wit:
        out += bytes([0, 1])
    out += T.compact(len(tx['vin']))
    for i, (t, v, q) in enumerate(tx['vin']):
        out += t + v.to_bytes(4, 'little') + T.ser_script(tx['ss'][i]) + q.to_bytes(4, 'little')
    out += T.compact(len(tx['vout']))
    for val, s in tx['vout']:
        out += val.to_bytes(8, 'little') + T.ser_script(s)
    if with_wit:
        for w in tx['wit']:
            out += T.compact(len(w)) + b''.join(T.ser_script(i) for i in w)
    return out + tx['locktime'].to_bytes(4, 'little')


def txid2(tx):
    return T.dsha(ser2(tx, False))[::-1].hex()


def wtxid2(tx):
    return T.dsha(ser2(tx, True))[::-1].hex()


# ---- approval subjects ------------------------------------------------------

def own_parts(tx, spent, own_keys):
    parts = []
    for idx in sorted(own_keys):
        pk = own_keys[idx]
        items = list(tx['wit'][idx])
        annex = None
        if len(items) >= 2 and items[-1][:1] == bytes([0x50]):
            annex = items.pop()
        if not items:
            return None
        if len(items) == 1:
            leaf, cands = None, items
        else:
            leaf, cands = T.leaf_hash(items[-2]), items[:-2]
        found = set()
        for s in cands:
            if len(s) == 64:
                ht = 0
            elif len(s) == 65 and s[64] == 1:
                ht = 1
            else:
                continue
            m = T.sighash(tx, idx, spent, ht, leaf, annex)
            if T.verify(pk, m, s[:64]):
                found.add((ht, m))
        if len(found) != 1:
            return None
        ht, m = found.pop()
        parts.append((idx, pk, ht, m))
    return parts


def t784_subject(tx, spent, parts):
    '''Turn 784 formula, with the txid computed over the real scriptSigs.'''
    if parts is None:
        return None
    h = hashlib.sha256(T.LABEL + bytes.fromhex(txid2(tx)))
    h.update(len(parts).to_bytes(4, 'little'))
    for idx, pk, ht, m in parts:
        amount, spk = spent[idx]
        h.update(idx.to_bytes(4, 'little') + T.ser_script(spk) + amount.to_bytes(8, 'little') + pk + bytes([ht]) + m)
    return h.digest()


def outpoint_scoped(tx, spent, parts):
    '''Proposed: no txid, no index; outpoint + script + amount + key + hash type + BIP341 message.'''
    if parts is None:
        return None
    h = hashlib.sha256(LABEL + len(parts).to_bytes(4, 'little'))
    for idx, pk, ht, m in parts:
        t, v, _ = tx['vin'][idx]
        amount, spk = spent[idx]
        h.update(t + v.to_bytes(4, 'little') + T.ser_script(spk) + amount.to_bytes(8, 'little') + pk + bytes([ht]) + m)
    return h.digest()


# ---- fixtures ---------------------------------------------------------------

def alice_key():
    a = key('alice-key-path')
    pa = T.pmul(G, a)
    ix = T.xb(pa)
    t = int.from_bytes(T.th('TapTweak', ix), 'big')
    dq = ((a if pa[1] % 2 == 0 else N - a) + t) % N
    qx, _ = T.taproot_output(ix, b'')
    require(T.xb(T.pmul(G, dq)) == qx, 'alice tweaked key mismatch')
    return dq, qx


def offline_vectors():
    dq, qx = alice_key()
    spk = bytes([0x51, 0x20]) + qx
    tx = {'version': 2, 'locktime': 0, 'vin': [(bytes(32), 0, 0xfffffffd)],
          'vout': [(90000, bytes([0x51, 0x20]) + bytes(32))], 'wit': [[]], 'ss': [b'']}
    spent = [(100000, spk)]
    m_def = T.sighash(tx, 0, spent, 0)
    m_all = T.sighash(tx, 0, spent, 1)
    v = {'signed': dict(tx, wit=[[T.sign(dq, m_def, T.aux(1))]]),
         'renonce': dict(tx, wit=[[T.sign(dq, m_def, T.aux(2))]]),
         'resigned_all': dict(tx, wit=[[T.sign(dq, m_all, T.aux(1)) + bytes([1])]])}
    own = {0: qx}
    new = {k: outpoint_scoped(x, spent, own_parts(x, spent, own)) for k, x in v.items()}
    old = {k: T.signer_scoped(x, spent, own) for k, x in v.items()}
    got = {'renonce_equal_new_old': [new['renonce'] == new['signed'], old['renonce'] == old['signed']],
           'all_resign_equal_new_old': [new['resigned_all'] == new['signed'], old['resigned_all'] == old['signed']]}
    require(got == {'renonce_equal_new_old': [True, True], 'all_resign_equal_new_old': [False, False]},
            'offline key-path vectors ' + json.dumps(got))
    return got


def build_variants(base, spent, dq, db, pb, pub):
    m_def = T.sighash(base, 0, spent, 0)
    m_all = T.sighash(base, 0, spent, 1)
    sa = T.sign(dq, m_def, T.aux(1))
    sa_all = T.sign(dq, m_all, T.aux(1)) + bytes([1])
    z = legacy_sighash(base, 1, spent[1][1])
    r1, s1 = ecdsa_sign(db, z, b'joint')
    r2, s2 = ecdsa_sign(db, z, b'renonce')
    require((r1, s1) != (r2, s2), 'renonce produced the same ECDSA signature')
    require(ecdsa_verify(pb, z, r1, s1) and ecdsa_verify(pb, z, r2, s2), 'ECDSA self-check')
    require(ecdsa_verify(pb, z, r1, N - s1), 'high-S twin must verify (ECDSA symmetry)')
    ss = {'joint': script_sig(der(r1, s1), pub),
          'bob_renonce': script_sig(der(r2, s2), pub),
          'high_s': script_sig(der(r1, N - s1), pub),
          'nonminimal_push': script_sig(der(r1, s1), pub, True)}
    v = {k: dict(base, wit=[[sa], []], ss=[b'', ss[k]]) for k in MALLEATED}
    v['alice_all'] = dict(base, wit=[[sa_all], []], ss=[b'', ss['joint']])
    tampered = dict(base, wit=[[sa], []], ss=[b'', script_sig(der(r1 ^ 1, s1), pub)])
    redirected = dict(v['joint'], vout=[(base['vout'][0][0], bytes([0x51, 0x20]) + bytes(range(32)))])
    for k, var in v.items():
        require(T.sighash(var, 0, spent, 0) == m_def, k + ': BIP341 message changed')
        require(legacy_sighash(var, 1, spent[1][1]) == z, k + ': legacy sighash changed')
    require(T.sighash(redirected, 0, spent, 0) != m_def, 'redirected output must change the BIP341 message')
    return v, tampered, redirected


def live(rpc):
    core = rpc('getnetworkinfo')['subversion']
    rpc('createwallet', 'miner')
    maddr = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 101, maddr)
    pay_spk = bytes.fromhex(rpc('getaddressinfo', maddr, wallet='miner')['scriptPubKey'])
    dq, qx = alice_key()
    db = key('bob-p2pkh')
    pb = T.pmul(G, db)
    pub = bytes([2 + (pb[1] & 1)]) + T.xb(pb)
    descs = [rpc('getdescriptorinfo', 'rawtr(' + qx.hex() + ')')['descriptor'],
             rpc('getdescriptorinfo', 'pkh(' + pub.hex() + ')')['descriptor']]
    addrs = [rpc('deriveaddresses', d)[0] for d in descs]
    funded = [rpc('sendtoaddress', a, 1.0, wallet='miner') for a in addrs]
    rpc('generatetoaddress', 1, maddr)
    vin, spent = [], []
    for ftxid, addr in zip(funded, addrs):
        dec = rpc('decoderawtransaction', rpc('gettransaction', ftxid, wallet='miner')['hex'])
        outs = [o for o in dec['vout'] if o['scriptPubKey'].get('address') == addr]
        require(len(outs) == 1, 'funding output not found for ' + addr)
        vin.append((bytes.fromhex(ftxid)[::-1], int(outs[0]['n']), 0xfffffffd))
        spent.append((sats(outs[0]['value']), bytes.fromhex(outs[0]['scriptPubKey']['hex'])))
    require(spent[0][1] == bytes([0x51, 0x20]) + qx, 'alice output is not rawtr(Q)')
    b_spk = spent[1][1]
    require(len(b_spk) == 25 and b_spk[:3] == bytes([0x76, 0xa9, 0x14]) and b_spk[-2:] == bytes([0x88, 0xac]),
            'bob output is not P2PKH')
    base = {'version': 2, 'locktime': 0, 'vin': vin,
            'vout': [(sum(a for a, _ in spent) - FEE, pay_spk)], 'wit': [[], []], 'ss': [b'', b'']}
    v, tampered, redirected = build_variants(base, spent, dq, db, pb, pub)
    ids = {k: txid2(x) for k, x in v.items()}
    require(ids['joint'] == ids['alice_all'], 'alice witness re-sign must keep the txid')
    require(len({ids[k] for k in MALLEATED}) == 4, 'scriptSig variants must give 4 distinct txids')
    require(len({wtxid2(x) for x in v.values()}) == 5, 'variants must give 5 distinct wtxids')
    own = {0: qx}
    eq = dict(v['joint'], ss=[b'', b''])
    require(T.txid(eq) == txid2(eq), 'serializer differs from Turn 784 on empty scriptSigs')
    require(T.signer_scoped(eq, spent, own) == t784_subject(eq, spent, own_parts(eq, spent, own)),
            'reimplemented Turn 784 subject differs from the Turn 784 file')
    vsize, ss_bytes, tma = {}, {}, {}
    for k, x in v.items():
        hx = ser2(x).hex()
        dec = rpc('decoderawtransaction', hx)
        require(dec['txid'] == ids[k] and dec['hash'] == wtxid2(x), k + ': Core ids differ from python')
        vsize[k] = int(dec['vsize'])
        ss_bytes[k] = len(x['ss'][1])
        res, = rpc('testmempoolaccept', [hx])
        tma[k] = {'allowed': bool(res.get('allowed')), 'reject': res.get('reject-reason')}
    for k in ('joint', 'bob_renonce', 'alice_all'):
        require(tma[k]['allowed'], k + ' must be standard: ' + json.dumps(tma[k]))
    for k in ('high_s', 'nonminimal_push'):
        require(not tma[k]['allowed'] and not str(tma[k]['reject']).startswith('mandatory'),
                k + ' must be a policy (non-mandatory) reject: ' + json.dumps(tma[k]))
    bad, = rpc('testmempoolaccept', [ser2(tampered).hex()])
    require(bad.get('allowed') is False and str(bad.get('reject-reason')).startswith('mandatory'),
            'tampered must fail consensus: ' + json.dumps(bad, default=str))
    consensus_ok = {}
    for k in ('high_s', 'nonminimal_push'):
        rpc('generateblock', maddr, [ser2(v[k]).hex()], False)
        consensus_ok[k] = True
    try:
        rpc('generateblock', maddr, [ser2(tampered).hex()], False)
        tampered_block = 'accepted'
    except RuntimeError as exc:
        tampered_block = str(exc)[:160]
    require(tampered_block != 'accepted', 'generateblock(submit=false) accepted the tampered tx')
    sent = rpc('sendrawtransaction', ser2(v['joint']).hex())
    require(sent == ids['joint'], 'sendrawtransaction txid mismatch')
    require(rpc('getrawmempool') == [ids['joint']], 'joint not alone in mempool')
    blk = rpc('generateblock', maddr, [ser2(v[MINED]).hex()])['hash']
    mem_after = rpc('getrawmempool')
    require(mem_after == [], 'joint must be evicted as a conflict')
    btx = rpc('getblock', blk, 1)['tx']
    require(ids[MINED] in btx and ids['joint'] not in btx, 'block must carry the keyless variant only')
    mined = rpc('getrawtransaction', ids[MINED], True, blk)
    require(mined['hex'] == ser2(v[MINED]).hex(), 'mined bytes differ from the high-S variant')
    try:
        rpc('getrawtransaction', ids['joint'], True, blk)
        joint_lookup = 'found'
    except RuntimeError as exc:
        joint_lookup = str(exc)[:120]
    require(joint_lookup != 'found', 'joint txid must not be in the block')
    views = dict(v)
    views['redirected_output'] = redirected
    views['mined'] = v[MINED]
    record = {'core': core, 'txid': ids, 'wtxid': {k: wtxid2(x) for k, x in v.items()},
              'vsize': vsize, 'bob_scriptsig_bytes': ss_bytes, 'testmempoolaccept': tma,
              'tampered_reject': bad.get('reject-reason'), 'generateblock_nosubmit_valid': consensus_ok,
              'generateblock_nosubmit_tampered': tampered_block, 'broadcast': 'joint', 'mined': MINED,
              'mined_block': blk, 'mempool_after_block': len(mem_after), 'joint_txid_lookup_in_block': joint_lookup,
              'bip341_message_identical_across_txids': True, 'fee_sat': FEE}
    return record, views, spent, own


def expected():
    f = dict.fromkeys(VIEWS, False)
    return {'txid': dict(f, joint=True, alice_all=True), 'wtxid': dict(f, joint=True),
            't784_signer_scoped': dict(f, joint=True),
            'outpoint_scoped': dict(f, joint=True, bob_renonce=True, high_s=True, nonminimal_push=True, mined=True)}


def approval_matrix(views, spent, own):
    subj = {}
    for name, tx in views.items():
        parts = own_parts(tx, spent, own)
        subj[name] = {'txid': bytes.fromhex(txid2(tx)), 'wtxid': bytes.fromhex(wtxid2(tx)),
                      't784_signer_scoped': t784_subject(tx, spent, parts),
                      'outpoint_scoped': outpoint_scoped(tx, spent, parts)}
    require(subj['joint']['t784_signer_scoped'] is not None and subj['joint']['outpoint_scoped'] is not None,
            'joint witness must yield both subjects')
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
    T.bip340_vector0()
    t778, t778_sha = load(T778_FILE, 't778_cosigner')
    offline = offline_vectors()
    with t778.regtest() as rpc:
        record, views, spent, own = live(rpc)
    table, sig_bytes = approval_matrix(views, spent, own)
    out = {'role': 'Red-Team', 'schema': 'sitoshi/redteam-legacy-txid-malleation/1', 'result': 'PASS',
           'payment': record, 'inputs': {'input0': 'Alice P2TR key path (rawtr Q), SIGHASH_DEFAULT',
                                         'input1': 'Bob legacy P2PKH, ECDSA SIGHASH_ALL'},
           'approval_profile': 'ML-DSA-44', 'approval_signature_bytes': sig_bytes, 'approvals': table,
           'offline_key_path_vectors': offline, 'bip340_vector0': True,
           'source_sha256': {'implementation/redteam/hybrid_approval_leaf_cosigner_rewitness_audit.py': T784_SHA,
                             'implementation/redteam/hybrid_approval_cosigner_rewitness_audit.py': t778_sha,
                             'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'finding': ('BIP341 messages do not commit to scriptSigs. With a legacy co-signer input, a fresh ECDSA '
                       'nonce (co-signer) or a keyless S flip / non-minimal push (anyone, mined directly) gives a new '
                       'txid while the approver Taproot signature and message stay identical. The Turn 784 subject '
                       'hashes the txid and fails on the mined payment Alice signed.'),
           'proposed_rule': ('Approval subject = SHA256(label, for each own input: outpoint, prevout scriptPubKey, '
                             'amount, approver x-only key, hash type of the unique approver signature, and the BIP341 '
                             'message it verifies against). No txid, no index. No approver signature: no subject. '
                             'Wallets locate the confirmation by the spend of the approver outpoint, not by txid.'),
           'scope': ('Single Core 28 regtest node; Taproot key path + legacy P2PKH; SIGHASH_DEFAULT/ALL; no annex. '
                     'ANYONECANPAY/NONE/SINGLE deferred. Wallet-approval identity only; no funds at risk; '
                     'consensus, R6.20 and v0.6 fee display unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 1)}
    print(json.dumps(out, indent=1, sort_keys=True))
    tm = record['testmempoolaccept']
    vs = record['vsize']
    print('PASS Red-Team legacy txid malleation: 4 txids, 1 BIP341 message; TMA joint/renonce/alice_all allowed, '
          + 'high_s reject ' + str(tm['high_s']['reject']) + ', nonminimal reject ' + str(tm['nonminimal_push']['reject'])
          + '; generateblock(submit=false) high_s/nonminimal valid, tampered rejected; vsize joint/high_s/nonminimal '
          + str(vs['joint']) + '/' + str(vs['high_s']) + '/' + str(vs['nonminimal_push'])
          + ' vB; broadcast joint, mined high_s, mempool after ' + str(record['mempool_after_block'])
          + '; on mined: txid ' + str(table['txid']['mined']) + ', wtxid ' + str(table['wtxid']['mined'])
          + ', t784 ' + str(table['t784_signer_scoped']['mined']) + ', outpoint-scoped '
          + str(table['outpoint_scoped']['mined']) + '; alice ALL re-sign outpoint-scoped '
          + str(table['outpoint_scoped']['alice_all']) + '; redirected ' + str(table['outpoint_scoped']['redirected_output'])
          + '; offline key-path 2/2; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()
