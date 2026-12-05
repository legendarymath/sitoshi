#!/usr/bin/env python3
'''SIT-BIP-0002 R6.10: normative PQ tapscript signing digest and transaction-derived vectors.

R6.10 rule. OP_CHECKSIGPQ in a SIT-BIP-0002 tapleaf verifies its signature over
  D = TaggedHash('TapSighash', 0x00 || SigMsg(hash_type, ext_flag=2) || ext_pq)
  ext_pq = tapleaf_hash (32) || key_version 0x00 (1) || codesep_pos (4, LE) || alg_id (1) || pk_commit (32)
SigMsg is the BIP-341 common signature message, unchanged. ext_flag=2 makes spend_type 4 or 5,
so a PQ preimage never equals a key-path (spend_type 0/1) or BIP-342 (2/3) preimage.
Signature encoding: a signature of the algorithm's exact length means hash_type 0x00; one extra
byte is an explicit hash_type, which must be nonzero and in {0x01,0x02,0x03,0x81,0x82,0x83}.

Vector scope: each vector supplies the digest inputs a verifier extracts from the leaf
(leaf_hash, alg_id, pk_commit) plus pk and sig. Checking pk against pk_commit and the leaf
against the Taproot output is covered by the control-path vectors, not here.

Hard-asserted checks (the file reverts if any fails):
 1. Bitcoin Core control: the SigMsg code below signs a regtest Taproot key-path spend under all
    7 hash types; Core accepts all 7, rejects a wrong-amount signature, and mines the 0x00 spend.
 2. 30 ML-DSA-44 vectors with full unsigned transactions, spent outputs and expected digests.
    Each vector is re-parsed from hex and its digest and verdict recomputed. Base + 23 mutations
    (the Red-Team Turn 269 mutation names) give 24 pairwise-distinct digests.
'''
import base64, copy, glob, hashlib, json, os, shutil, socket, struct, subprocess, sys, tempfile, time
import urllib.error, urllib.request
from decimal import Decimal

HERE = os.path.dirname(os.path.abspath(__file__))
PQ_EXT_FLAG = 2
ALG_MLDSA44 = 0x01
ALG_NAME = 'ML-DSA-44'
PK_LEN, SIG_LEN = 1312, 2420
OP_CHECKSIGPQ = 0xbb  # OP_SUCCESS187 redefined by the soft fork; byte value is a draft placeholder
VALID_HT = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
CODESEP_NONE = 0xffffffff
MUTATIONS = ['version', 'locktime', 'other_txid', 'other_vout', 'own_amount', 'other_amount',
             'own_spk', 'other_sequence', 'own_sequence', 'output_value', 'output_spk',
             'append_output', 'drop_output', 'swap_inputs', 'input_index_replay', 'leaf_hash',
             'annex_a', 'annex_b', 'alg_id', 'pk_commit', 'hash_type', 'codesep', 'cross_tx_replay']


def sha256(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha256(tag.encode())
    return sha256(t + t + msg)


def ser_compact(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def ser_bytes(b):
    return ser_compact(len(b)) + b


def flip(b, i=0):
    return b[:i] + bytes([b[i] ^ 1]) + b[i + 1:]


def ser_outpoint(i):
    return i['txid'] + struct.pack('<I', i['vout'])


def ser_output(o):
    return struct.pack('<q', o['value']) + ser_bytes(o['spk'])


def ser_tx(tx, witnesses=None):
    has_w = witnesses is not None and any(witnesses)
    r = struct.pack('<i', tx['version'])
    if has_w:
        r += b'\x00\x01'
    r += ser_compact(len(tx['inputs']))
    for i in tx['inputs']:
        r += ser_outpoint(i) + b'\x00' + struct.pack('<I', i['sequence'])
    r += ser_compact(len(tx['outputs']))
    for o in tx['outputs']:
        r += ser_output(o)
    if has_w:
        for w in witnesses:
            r += ser_compact(len(w)) + b''.join(ser_bytes(x) for x in w)
    r += struct.pack('<I', tx['locktime'])
    return r


def txid_of(tx):
    return sha256(sha256(ser_tx(tx)))[::-1].hex()


def parse_tx(b):
    p = 0

    def take(n):
        nonlocal p
        r = b[p:p + n]
        if len(r) != n:
            raise ValueError('truncated')
        p += n
        return r

    def cs():
        f = take(1)[0]
        if f < 0xfd:
            return f
        return int.from_bytes(take({0xfd: 2, 0xfe: 4, 0xff: 8}[f]), 'little')

    tx = {'version': struct.unpack('<i', take(4))[0], 'inputs': [], 'outputs': []}
    n_in = cs()
    if n_in == 0:
        raise ValueError('corpus transactions use the non-witness serialization')
    for _ in range(n_in):
        txid = take(32)
        vout = struct.unpack('<I', take(4))[0]
        if cs() != 0:
            raise ValueError('scriptSig must be empty')
        seq = struct.unpack('<I', take(4))[0]
        tx['inputs'].append({'txid': txid, 'vout': vout, 'sequence': seq})
    for _ in range(cs()):
        val = struct.unpack('<q', take(8))[0]
        spk = take(cs())
        tx['outputs'].append({'value': val, 'spk': spk})
    tx['locktime'] = struct.unpack('<I', take(4))[0]
    if p != len(b):
        raise ValueError('trailing bytes')
    return tx


def sig_msg(tx, spent, idx, hash_type, ext_flag, annex=None):
    '''BIP-341 common signature message (SigMsg), unchanged.'''
    if hash_type not in VALID_HT:
        raise ValueError('hash_type')
    out_type = hash_type & 3
    acp = hash_type & 0x80
    m = bytes([hash_type]) + struct.pack('<i', tx['version']) + struct.pack('<I', tx['locktime'])
    if not acp:
        m += sha256(b''.join(ser_outpoint(i) for i in tx['inputs']))
        m += sha256(b''.join(struct.pack('<q', s['value']) for s in spent))
        m += sha256(b''.join(ser_bytes(s['spk']) for s in spent))
        m += sha256(b''.join(struct.pack('<I', i['sequence']) for i in tx['inputs']))
    if out_type not in (2, 3):
        m += sha256(b''.join(ser_output(o) for o in tx['outputs']))
    m += bytes([ext_flag * 2 + (1 if annex is not None else 0)])
    if acp:
        i = tx['inputs'][idx]
        m += ser_outpoint(i) + struct.pack('<q', spent[idx]['value']) + ser_bytes(spent[idx]['spk'])
        m += struct.pack('<I', i['sequence'])
    else:
        m += struct.pack('<I', idx)
    if annex is not None:
        m += sha256(ser_bytes(annex))
    if out_type == 3:
        if idx >= len(tx['outputs']):
            raise ValueError('single_no_output')
        m += sha256(ser_output(tx['outputs'][idx]))
    return m


def keypath_digest(tx, spent, idx, ht):
    return tagged('TapSighash', b'\x00' + sig_msg(tx, spent, idx, ht, 0))


def pq_digest(tx, spent, idx, ht, leaf_hash, codesep_pos, alg_id, pk_commit, annex=None):
    m = sig_msg(tx, spent, idx, ht, PQ_EXT_FLAG, annex)
    m += leaf_hash + b'\x00' + struct.pack('<I', codesep_pos) + bytes([alg_id]) + pk_commit
    return tagged('TapSighash', b'\x00' + m)


# ---------------- secp256k1 / BIP-340 (control only) ----------------
Pp = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def ec_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    if A[0] == B[0] and (A[1] + B[1]) % Pp == 0:
        return None
    if A == B:
        lam = 3 * A[0] * A[0] * pow(2 * A[1], Pp - 2, Pp) % Pp
    else:
        lam = (B[1] - A[1]) * pow(B[0] - A[0], Pp - 2, Pp) % Pp
    x = (lam * lam - A[0] - B[0]) % Pp
    return (x, (lam * (A[0] - x) - A[1]) % Pp)


def ec_mul(P, k):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P)
        P = ec_add(P, P)
        k >>= 1
    return R


def xb(P):
    return P[0].to_bytes(32, 'big')


def lift_x(x):
    y2 = (pow(x, 3, Pp) + 7) % Pp
    y = pow(y2, (Pp + 1) // 4, Pp)
    assert y * y % Pp == y2
    return (x, y if y % 2 == 0 else Pp - y)


def schnorr_verify(px, msg, sig):
    P = lift_x(int.from_bytes(px, 'big'))
    r = int.from_bytes(sig[:32], 'big')
    s = int.from_bytes(sig[32:], 'big')
    if r >= Pp or s >= N:
        return False
    e = int.from_bytes(tagged('BIP0340/challenge', sig[:32] + px + msg), 'big') % N
    eP = ec_mul(P, e)
    R = ec_add(ec_mul(G, s), (eP[0], Pp - eP[1]))
    return R is not None and R[1] % 2 == 0 and R[0] == r


def schnorr_sign(seckey, msg, aux=b'\x00' * 32):
    P = ec_mul(G, seckey)
    d = seckey if P[1] % 2 == 0 else N - seckey
    t = (d ^ int.from_bytes(tagged('BIP0340/aux', aux), 'big')).to_bytes(32, 'big')
    k0 = int.from_bytes(tagged('BIP0340/nonce', t + xb(P) + msg), 'big') % N
    assert k0 != 0
    R = ec_mul(G, k0)
    k = k0 if R[1] % 2 == 0 else N - k0
    e = int.from_bytes(tagged('BIP0340/challenge', xb(R) + xb(P) + msg), 'big') % N
    sig = xb(R) + ((k + e * d) % N).to_bytes(32, 'big')
    assert schnorr_verify(xb(P), msg, sig)
    return sig


# ---------------- Bitcoin Core control ----------------
def find_bitcoind():
    cands = [shutil.which('bitcoind')]
    for pat in ('/usr/local/bin/bitcoind', '/usr/bin/bitcoind', '/opt/*/bin/bitcoind',
                '/root/*/bin/bitcoind', '/workspace/*/bin/bitcoind', '/workspace/*/*/bin/bitcoind'):
        cands += sorted(glob.glob(pat))
    for c in cands:
        if c and os.access(c, os.X_OK):
            return c
    return None


def free_port():
    s = socket.socket()
    s.bind(('127.0.0.1', 0))
    p = s.getsockname()[1]
    s.close()
    return p


class RPC:
    def __init__(self, port):
        self.port = port
        self.auth = base64.b64encode(b'u:p').decode()

    def call(self, method, *params, wallet=None):
        url = 'http://127.0.0.1:%d/' % self.port + ('wallet/' + wallet if wallet else '')
        body = json.dumps({'jsonrpc': '1.0', 'id': 's', 'method': method, 'params': list(params)}).encode()
        req = urllib.request.Request(url, body, {'Authorization': 'Basic ' + self.auth,
                                                 'Content-Type': 'application/json'})
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                resp = json.loads(r.read(), parse_float=Decimal)
        except urllib.error.HTTPError as e:
            resp = json.loads(e.read(), parse_float=Decimal)
        if resp.get('error'):
            raise RuntimeError('%s: %s' % (method, resp['error']))
        return resp['result']


def core_control():
    exe = find_bitcoind()
    assert exe, 'bitcoind not found on RunPod'
    d = tempfile.mkdtemp(prefix='sit_r610_')
    rp, pp = free_port(), free_port()
    proc = subprocess.Popen([exe, '-regtest', '-datadir=' + d, '-rpcuser=u', '-rpcpassword=p',
                             '-rpcport=%d' % rp, '-port=%d' % pp, '-listen=0', '-server=1',
                             '-fallbackfee=0.0001', '-dnsseed=0', '-discover=0', '-printtoconsole=0'],
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    rpc = RPC(rp)
    try:
        for _ in range(240):
            try:
                rpc.call('getblockchaininfo')
                break
            except Exception:
                if proc.poll() is not None:
                    raise RuntimeError('bitcoind exited during startup')
                time.sleep(0.5)
        else:
            raise RuntimeError('bitcoind did not start')
        subversion = rpc.call('getnetworkinfo')['subversion']
        rpc.call('createwallet', 'w')
        W = lambda m, *a: rpc.call(m, *a, wallet='w')
        mine_addr = W('getnewaddress')
        rpc.call('generatetoaddress', 101, mine_addr)
        q = int.from_bytes(sha256(b'sitoshi r6.10 core control key'), 'big') % N
        qx = xb(ec_mul(G, q))
        spk = b'\x51\x20' + qx
        desc = rpc.call('getdescriptorinfo', 'rawtr(' + qx.hex() + ')')['descriptor']
        addr = rpc.call('deriveaddresses', desc)[0]
        fund_txid = W('sendtoaddress', addr, 1.0)
        rpc.call('generatetoaddress', 1, mine_addr)
        dec = rpc.call('decoderawtransaction', W('gettransaction', fund_txid)['hex'])
        out = next(o for o in dec['vout'] if o['scriptPubKey']['hex'] == spk.hex())
        amount = int(out['value'] * 100000000)
        dest = bytes.fromhex(W('getaddressinfo', W('getnewaddress'))['scriptPubKey'])
        tx = {'version': 2, 'locktime': 0,
              'inputs': [{'txid': bytes.fromhex(fund_txid)[::-1], 'vout': out['n'], 'sequence': 0xfffffffd}],
              'outputs': [{'value': amount - 10000, 'spk': dest}]}
        spent = [{'value': amount, 'spk': spk}]
        accepted = {}
        hex0 = None
        for ht in VALID_HT:
            sig = schnorr_sign(q, keypath_digest(tx, spent, 0, ht)) + (bytes([ht]) if ht else b'')
            raw = ser_tx(tx, [[sig]]).hex()
            res = rpc.call('testmempoolaccept', [raw])[0]
            assert res['allowed'], (hex(ht), res)
            assert res['txid'] == txid_of(tx), (res['txid'], txid_of(tx))
            accepted['0x%02x' % ht] = True
            if ht == 0:
                hex0 = raw
        bad = [{'value': amount + 1, 'spk': spk}]
        sig_bad = schnorr_sign(q, keypath_digest(tx, bad, 0, 0))
        res_bad = rpc.call('testmempoolaccept', [ser_tx(tx, [[sig_bad]]).hex()])[0]
        assert not res_bad['allowed'], res_bad
        mined_txid = rpc.call('sendrawtransaction', hex0)
        block = rpc.call('generatetoaddress', 1, mine_addr)[0]
        got = rpc.call('getrawtransaction', mined_txid, True, block)
        assert got['blockhash'] == block and mined_txid == txid_of(tx)
        return {'subversion': subversion, 'hash_types_accepted': sorted(accepted),
                'wrong_amount_reason': res_bad.get('reject-reason'), 'mined_txid': mined_txid,
                'mined_block': block, 'spent_amount_sat': amount}
    finally:
        try:
            rpc.call('stop')
        except Exception:
            pass
        try:
            proc.wait(timeout=60)
        except Exception:
            proc.kill()
        shutil.rmtree(d, ignore_errors=True)


# ---------------- PQ corpus ----------------
def leaf_hash_of(script):
    return tagged('TapLeaf', bytes([0xc0]) + ser_bytes(script))


def digest_ctx(c):
    return pq_digest(c['tx'], c['spent'], c['idx'], c['ht'], leaf_hash_of(c['leaf_script']),
                     c['codesep'], c['alg'], c['pk_commit'], c['annex'])


def apply_mutation(name, c):
    tx, sp = c['tx'], c['spent']
    if name == 'version': tx['version'] = 3
    elif name == 'locktime': tx['locktime'] += 1
    elif name == 'other_txid': tx['inputs'][1]['txid'] = flip(tx['inputs'][1]['txid'])
    elif name == 'other_vout': tx['inputs'][1]['vout'] += 1
    elif name == 'own_amount': sp[0]['value'] += 1
    elif name == 'other_amount': sp[1]['value'] += 1
    elif name == 'own_spk': sp[0]['spk'] = flip(sp[0]['spk'], 33)
    elif name == 'other_sequence': tx['inputs'][1]['sequence'] = 0xfffffffe
    elif name == 'own_sequence': tx['inputs'][0]['sequence'] = 0xfffffffe
    elif name == 'output_value': tx['outputs'][0]['value'] -= 1
    elif name == 'output_spk': tx['outputs'][1]['spk'] = flip(tx['outputs'][1]['spk'], 21)
    elif name == 'append_output': tx['outputs'].append({'value': 0, 'spk': b'\x6a\x03CR2'})
    elif name == 'drop_output': tx['outputs'].pop()
    elif name == 'swap_inputs': tx['inputs'].reverse(); sp.reverse(); c['idx'] = 1
    elif name == 'input_index_replay': c['idx'] = 1
    elif name == 'leaf_hash': c['leaf_script'] = c['leaf_script'] + b'\x51'
    elif name == 'annex_a': c['annex'] = b'\x50'
    elif name == 'annex_b': c['annex'] = b'\x50\x00'
    elif name == 'alg_id': c['alg'] = 0x02
    elif name == 'pk_commit': c['pk_commit'] = flip(c['pk_commit'])
    elif name == 'hash_type': c['ht'] = 0x01
    elif name == 'codesep': c['codesep'] = 0
    elif name == 'cross_tx_replay':
        tx['inputs'] = [{'txid': sha256(b'sit-r610-other-tx-in'), 'vout': 0, 'sequence': 0xfffffffd}]
        tx['outputs'] = [{'value': 69_990_000, 'spk': b'\x51\x20' + sha256(b'sit-r610-other-tx-out')}]
        c['spent'] = [{'value': 70_000_000, 'spk': sp[0]['spk']}]
    else:
        raise KeyError(name)


def to_vector(name, c, pk, sig):
    return {'name': name, 'tx_hex': ser_tx(c['tx']).hex(),
            'spent': [{'value': s['value'], 'spk': s['spk'].hex()} for s in c['spent']],
            'input_index': c['idx'], 'leaf_script': c['leaf_script'].hex(),
            'leaf_hash': leaf_hash_of(c['leaf_script']).hex(), 'codesep_pos': c['codesep'],
            'alg_id': c['alg'], 'pk_commit': c['pk_commit'].hex(),
            'annex': c['annex'].hex() if c['annex'] is not None else None,
            'pk': pk.hex(), 'sig': sig.hex()}


def verify_vector(v, verifier):
    '''Independent path: everything is re-derived from the hex fields of the vector.'''
    tx = parse_tx(bytes.fromhex(v['tx_hex']))
    spent = [{'value': s['value'], 'spk': bytes.fromhex(s['spk'])} for s in v['spent']]
    if len(spent) != len(tx['inputs']):
        return False, 'spent_count', None
    sig = bytes.fromhex(v['sig'])
    if len(sig) == SIG_LEN:
        ht = 0
    elif len(sig) == SIG_LEN + 1:
        ht, sig = sig[-1], sig[:-1]
        if ht == 0:
            return False, 'explicit_default_hash_type', None
    else:
        return False, 'sig_length', None
    if ht not in VALID_HT:
        return False, 'hash_type', None
    annex = bytes.fromhex(v['annex']) if v['annex'] is not None else None
    if annex is not None and (len(annex) == 0 or annex[0] != 0x50):
        return False, 'annex_prefix', None
    try:
        d = pq_digest(tx, spent, v['input_index'], ht, bytes.fromhex(v['leaf_hash']), v['codesep_pos'],
                      v['alg_id'], bytes.fromhex(v['pk_commit']), annex)
    except ValueError:
        return False, 'single_no_output', None
    if v['alg_id'] != ALG_MLDSA44:
        return False, 'alg_id_mismatch', d.hex()
    if not verifier.verify(d, sig, bytes.fromhex(v['pk'])):
        return False, 'sig_invalid', d.hex()
    return True, None, d.hex()


def build_corpus():
    import oqs
    signer = oqs.Signature(ALG_NAME)
    verifier = oqs.Signature(ALG_NAME)
    pk = signer.generate_keypair()
    assert len(pk) == PK_LEN
    pkc = tagged('SitoshiPQ/KeyCommit', bytes([ALG_MLDSA44]) + pk)
    base = {'tx': {'version': 2, 'locktime': 870000,
                   'inputs': [{'txid': sha256(b'sit-r610-prev-pq'), 'vout': 1, 'sequence': 0xfffffffd},
                              {'txid': sha256(b'sit-r610-prev-other'), 'vout': 0, 'sequence': 0xffffffff}],
                   'outputs': [{'value': 60_000_000, 'spk': b'\x51\x20' + sha256(b'sit-r610-out0')},
                               {'value': 39_990_000, 'spk': b'\x00\x14' + sha256(b'sit-r610-out1')[:20]}]},
            'spent': [{'value': 70_000_000, 'spk': b'\x51\x20' + sha256(b'sit-r610-pq-output-key')},
                      {'value': 30_000_000, 'spk': b'\x00\x14' + sha256(b'sit-r610-other')[:20]}],
            'idx': 0, 'ht': 0, 'leaf_script': b'\x20' + pkc + bytes([OP_CHECKSIGPQ]),
            'codesep': CODESEP_NONE, 'alg': ALG_MLDSA44, 'pk_commit': pkc, 'annex': None}

    def sign_ctx(c):
        s = signer.sign(digest_ctx(c))
        assert len(s) == SIG_LEN
        return s + (bytes([c['ht']]) if c['ht'] else b'')

    base_sig = sign_ctx(base)
    entries = [('base', base, base_sig, True, None, True)]
    mut_ctxs = []
    for name in MUTATIONS:
        c = copy.deepcopy(base)
        apply_mutation(name, c)
        mut_ctxs.append(c)
        sig = base_sig + b'\x01' if name == 'hash_type' else base_sig
        err = 'alg_id_mismatch' if name == 'alg_id' else 'sig_invalid'
        entries.append(('mut_' + name, c, sig, False, err, True))
    for name, ht, annex in (('valid_ht_0x01', 0x01, None), ('valid_ht_0x83_annex', 0x83, b'\x50\xab\xcd'),
                            ('valid_ht_0x02', 0x02, None)):
        c = copy.deepcopy(base)
        c['ht'], c['annex'] = ht, annex
        entries.append((name, c, sign_ctx(c), True, None, True))
    c = copy.deepcopy(base)
    entries.append(('reject_explicit_default_hash_type', c, base_sig + b'\x00', False, 'explicit_default_hash_type', False))
    c = copy.deepcopy(base)
    c['tx']['outputs'] = c['tx']['outputs'][:1]
    c['idx'], c['ht'] = 1, 0x03
    entries.append(('reject_single_no_output', c, base_sig + b'\x03', False, 'single_no_output', False))
    c = copy.deepcopy(base)
    c['annex'] = b'\x51'
    entries.append(('reject_annex_prefix', c, base_sig, False, 'annex_prefix', False))

    digests = [digest_ctx(base)] + [digest_ctx(c) for c in mut_ctxs]
    assert len(mut_ctxs) == 23 and len(set(digests)) == 24, len(set(digests))

    vectors = []
    for name, c, sig, valid, err, has_digest in entries:
        v = to_vector(name, c, pk, sig)
        v['expected'] = {'valid': valid, 'error': err, 'digest': digest_ctx(c).hex() if has_digest else None}
        vectors.append(v)
    replay = json.loads(json.dumps(vectors))
    errors = {}
    for v in replay:
        got = verify_vector(v, verifier)
        exp = (v['expected']['valid'], v['expected']['error'], v['expected']['digest'])
        assert got == exp, (v['name'], got[:2], exp[:2])
        errors[str(got[1])] = errors.get(str(got[1]), 0) + 1
    corpus = {'rule': 'SIT-BIP-0002 R6.10', 'digest': 'TaggedHash(TapSighash, 0x00||SigMsg(ext_flag=2)||ext_pq)',
              'ext_flag': PQ_EXT_FLAG, 'alg_id_mldsa44': ALG_MLDSA44, 'vectors': vectors}
    blob = json.dumps(corpus, sort_keys=True, indent=1).encode()
    path = os.path.join(HERE, 'sit_bip_0002_r610_tx_vectors.json')
    with open(path, 'wb') as f:
        f.write(blob)
    return {'vectors': len(vectors), 'valid': sum(1 for v in vectors if v['expected']['valid']),
            'invalid': sum(1 for v in vectors if not v['expected']['valid']),
            'distinct_base_plus_mutation_digests': len(set(digests)), 'verdicts': errors,
            'mutations': MUTATIONS, 'pk_bytes': len(pk), 'sig_bytes': SIG_LEN,
            'corpus_path': os.path.relpath(path), 'corpus_sha256': hashlib.sha256(blob).hexdigest()}


def probe_prior_draft():
    p = os.path.join(HERE, 'sit_bip_0002_sighash.py')
    if not os.path.exists(p):
        return {'present': False}
    src = open(p, 'rb').read()
    return {'present': True, 'sha256': hashlib.sha256(src).hexdigest(), 'mentions_ext_flag': b'ext_flag' in src,
            'note': 'informative; R6.10 is the normative digest for OP_CHECKSIGPQ'}


def main():
    core = core_control()
    corpus = build_corpus()
    out = {'core_control': core, 'corpus': corpus, 'prior_sighash_draft': probe_prior_draft(),
           'source_sha256': hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS R6.10: Core accepted %d/7 hash types, wrong amount rejected, 0x00 spend mined; vectors=%d (valid=%d); '
          'distinct digests=%d; corpus sha256=%s' % (len(core['hash_types_accepted']), corpus['vectors'], corpus['valid'],
                                                    corpus['distinct_base_plus_mutation_digests'], corpus['corpus_sha256'][:16]))
    return 0


if __name__ == '__main__':
    sys.exit(main())
