#!/usr/bin/env python3
'''SIT-BIP-0002 R6.11 -- one expected-digest vector per (hash_type, annex) cell.

Turn 289 (Red-Team) showed the Turn 282 corpus has only 4 valid vectors, so a verifier
that is wrong in one (hash_type, annex) cell can still pass. R6.11 keeps BIP-341 annex
semantics for OP_CHECKSIGPQ (annex allowed, committed via sha_annex), so all 7 x 2 = 14
cells are normative. Each cell gets a valid base vector plus own-amount, annex (annex
cells), other-prevout, other-output and own-output mutations, each labelled by whether
BIP-341 commits that field. Uncommitted mutations must keep the digest and stay valid.

Control: the SAME sigmsg() signs BIP-341 key-path spends (ext_flag=0) in all 14 cells on
Bitcoin Core regtest. generateblock (consensus checks only) must mine them, and two
deliberately mis-signed spends must be refused.

PQ message (R6.10): TaggedHash('TapSighash', 0x00 || SigMsg(ext_flag=2) || tapleaf_hash
|| 0x00 || codesep_pos(u32le) || alg_id(1) || pk_commit(32)). The 70-byte extension is
asserted. tapleaf_hash, alg_id and pk_commit are digest-layer fixtures; key-commitment
derivation is checked by the key-reference rules, not here.
'''
import copy, hashlib, json, shutil, socket, subprocess, sys, tempfile, time
from decimal import Decimal
from pathlib import Path

OUT = Path(__file__).resolve().parent / 'sit_bip_0002_r611_cell_vectors.json'
HASH_TYPES = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)


def require(cond, msg):
    if not cond:
        print('FAIL R6.11: ' + str(msg))
        sys.exit(1)


def sha256(b):
    return hashlib.sha256(b).digest()


def tagged(tag, msg):
    t = sha256(tag.encode())
    return sha256(t + t + msg)


def cs(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def u32(n):
    return n.to_bytes(4, 'little')


def u64(n):
    return n.to_bytes(8, 'little')


class Tx:
    def __init__(self, version, locktime, vin, vout):
        self.version, self.locktime, self.vin, self.vout = version, locktime, vin, vout

    def outpoint(self, i):
        return self.vin[i]['txid'] + u32(self.vin[i]['vout'])

    @staticmethod
    def output(o):
        return u64(o['value']) + cs(len(o['spk'])) + o['spk']

    def serialize(self, witnesses=None):
        seg = witnesses is not None
        b = u32(self.version) + (bytes([0, 1]) if seg else b'')
        b += cs(len(self.vin))
        for i, x in enumerate(self.vin):
            b += self.outpoint(i) + bytes([0]) + u32(x['sequence'])
        b += cs(len(self.vout))
        for o in self.vout:
            b += self.output(o)
        if seg:
            for w in witnesses:
                b += cs(len(w))
                for item in w:
                    b += cs(len(item)) + item
        return b + u32(self.locktime)

    def txid(self):
        return sha256(sha256(self.serialize()))[::-1].hex()


def sigmsg(tx, spent, idx, ht, ext_flag, annex):
    '''BIP-341 SigMsg. Returns None for SIGHASH_SINGLE without a matching output.'''
    require(ht in HASH_TYPES, 'invalid hash type %r' % ht)
    out_type = 1 if ht == 0 else ht & 3
    acp = bool(ht & 0x80)
    m = bytes([ht]) + u32(tx.version) + u32(tx.locktime)
    if not acp:
        m += sha256(b''.join(tx.outpoint(i) for i in range(len(tx.vin))))
        m += sha256(b''.join(u64(s['value']) for s in spent))
        m += sha256(b''.join(cs(len(s['spk'])) + s['spk'] for s in spent))
        m += sha256(b''.join(u32(x['sequence']) for x in tx.vin))
    if out_type == 1:
        m += sha256(b''.join(Tx.output(o) for o in tx.vout))
    m += bytes([ext_flag * 2 + (1 if annex is not None else 0)])
    if acp:
        s = spent[idx]
        m += tx.outpoint(idx) + u64(s['value']) + cs(len(s['spk'])) + s['spk'] + u32(tx.vin[idx]['sequence'])
    else:
        m += u32(idx)
    if annex is not None:
        m += sha256(cs(len(annex)) + annex)
    if out_type == 3:
        if idx >= len(tx.vout):
            return None
        m += sha256(Tx.output(tx.vout[idx]))
    return m


def keypath_digest(tx, spent, idx, ht, annex):
    m = sigmsg(tx, spent, idx, ht, 0, annex)
    return None if m is None else tagged('TapSighash', bytes([0]) + m)


def pq_preimage(tx, spent, idx, ht, annex, leaf, codesep, alg_id, pk_commit):
    m = sigmsg(tx, spent, idx, ht, 2, annex)
    if m is None:
        return None, None
    ext = leaf + bytes([0]) + u32(codesep) + bytes([alg_id]) + pk_commit
    require(len(ext) == 70, 'PQ extension must be 70 bytes')
    return m, tagged('TapSighash', bytes([0]) + m + ext)


# ---- BIP-340 (pure Python, control only) ----
P_ = 2 ** 256 - 2 ** 32 - 977
N_ = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G_ = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
      0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def padd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P_ == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], P_ - 2, P_) % P_
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], P_ - 2, P_) % P_
    x = (lam * lam - a[0] - b[0]) % P_
    return (x, (lam * (a[0] - x) - a[1]) % P_)


def pmul(k, pt=G_):
    r = None
    while k:
        if k & 1:
            r = padd(r, pt)
        pt = padd(pt, pt)
        k >>= 1
    return r


def xb(pt):
    return pt[0].to_bytes(32, 'big')


def lift_x(x):
    y2 = (pow(x, 3, P_) + 7) % P_
    y = pow(y2, (P_ + 1) // 4, P_)
    if y * y % P_ != y2:
        return None
    return (x, y if y % 2 == 0 else P_ - y)


def schnorr_sign(msg, d0):
    pt = pmul(d0)
    d = d0 if pt[1] % 2 == 0 else N_ - d0
    t = (d ^ int.from_bytes(tagged('BIP0340/aux', bytes(32)), 'big')).to_bytes(32, 'big')
    k0 = int.from_bytes(tagged('BIP0340/nonce', t + xb(pt) + msg), 'big') % N_
    R = pmul(k0)
    k = k0 if R[1] % 2 == 0 else N_ - k0
    e = int.from_bytes(tagged('BIP0340/challenge', xb(R) + xb(pt) + msg), 'big') % N_
    return xb(R) + ((k + e * d) % N_).to_bytes(32, 'big')


def schnorr_verify(msg, pkx, sig):
    pt = lift_x(int.from_bytes(pkx, 'big'))
    r = int.from_bytes(sig[:32], 'big')
    s = int.from_bytes(sig[32:], 'big')
    if pt is None or r >= P_ or s >= N_:
        return False
    e = int.from_bytes(tagged('BIP0340/challenge', sig[:32] + pkx + msg), 'big') % N_
    R = padd(pmul(s), pmul(N_ - e, pt))
    return R is not None and R[1] % 2 == 0 and R[0] == r


# ---- Bitcoin Core regtest control ----
def free_port():
    s = socket.socket()
    s.bind(('127.0.0.1', 0))
    p = s.getsockname()[1]
    s.close()
    return p


class Node:
    def __init__(self):
        for exe in ('bitcoind', 'bitcoin-cli'):
            require(shutil.which(exe), exe + ' not on PATH')
        self.dir = tempfile.mkdtemp(prefix='sit_r611_')
        rpc = free_port()
        common = ['-datadir=' + self.dir, '-regtest', '-rpcport=%d' % rpc, '-rpcuser=sit', '-rpcpassword=sit']
        self.cli_base = ['bitcoin-cli'] + common
        self.proc = subprocess.Popen(['bitcoind'] + common + ['-port=%d' % free_port(), '-listen=0', '-disablewallet=1', '-fallbackfee=0.0001', '-printtoconsole=0'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        deadline = time.time() + 90
        while True:
            p = subprocess.run(self.cli_base + ['getblockcount'], capture_output=True, text=True)
            if p.returncode == 0:
                break
            require(time.time() < deadline and self.proc.poll() is None, 'bitcoind did not start: ' + p.stderr.strip()[:300])
            time.sleep(0.5)

    def raw(self, *args):
        return subprocess.run(self.cli_base + [str(a) for a in args], capture_output=True, text=True, timeout=180)

    def call(self, *args):
        p = self.raw(*args)
        require(p.returncode == 0, '%s: %s' % (args[0], p.stderr.strip()[:400]))
        out = p.stdout.strip()
        try:
            return json.loads(out, parse_float=Decimal)
        except ValueError:
            return out

    def close(self):
        try:
            self.raw('stop')
            self.proc.wait(timeout=60)
        except Exception:
            self.proc.kill()
        shutil.rmtree(self.dir, ignore_errors=True)


def core_control():
    secret = int.from_bytes(tagged('Sitoshi/R6.11/control-key', b''), 'big') % N_
    pi = pmul(secret)
    p_even = lift_x(pi[0])
    tweak = int.from_bytes(tagged('TapTweak', xb(p_even)), 'big') % N_
    d = secret if pi[1] % 2 == 0 else N_ - secret
    dq = (d + tweak) % N_
    qx = xb(padd(p_even, pmul(tweak)))
    spk = bytes.fromhex('5120') + qx
    burn = bytes.fromhex('51')
    node = Node()
    try:
        desc = node.call('getdescriptorinfo', 'raw(' + spk.hex() + ')')['descriptor']
        burn_desc = node.call('getdescriptorinfo', 'raw(51)')['descriptor']
        coins = []
        for h in node.call('generatetodescriptor', 32, desc):
            cb = node.call('getblock', h, 2)['tx'][0]
            for o in cb['vout']:
                if o['scriptPubKey']['hex'] == spk.hex():
                    coins.append({'txid': bytes.fromhex(cb['txid'])[::-1], 'vout': o['n'], 'value': int(o['value'] * 100000000)})
        require(len(coins) == 32, 'expected 32 coinbase coins, got %d' % len(coins))
        node.call('generatetodescriptor', 100, burn_desc)

        def build(pair, ht_sign, ht_byte, annex_sign, annex_wit, tag):
            vin = [{'txid': c['txid'], 'vout': c['vout'], 'sequence': s} for c, s in zip(pair, (0xfffffffd, 0xffffffff))]
            total = sum(c['value'] for c in pair)
            tx = Tx(2, 0, vin, [{'value': 2000000000, 'spk': burn}, {'value': total - 2000000000 - 10000, 'spk': burn}])
            spent = [{'value': c['value'], 'spk': spk} for c in pair]
            wits = []
            for i in range(2):
                a_s = None if annex_sign is None else annex_sign + bytes([tag, i])
                a_w = None if annex_wit is None else annex_wit + bytes([tag, i])
                dig = keypath_digest(tx, spent, i, ht_sign, a_s)
                sig = schnorr_sign(dig, dq)
                require(schnorr_verify(dig, qx, sig), 'local BIP-340 self-check')
                if ht_byte != 0:
                    sig += bytes([ht_byte])
                wits.append([sig] + ([a_w] if a_w is not None else []))
            return tx, tx.serialize(wits)

        mined = {}
        k = 0
        for ht in HASH_TYPES:
            for a in (0, 1):
                ann = bytes([0x50]) if a else None
                tx, hexb = build(coins[2 * k:2 * k + 2], ht, ht, ann, ann, k)
                res = node.call('generateblock', burn_desc, json.dumps([hexb.hex()]))
                blk = node.call('getblock', res['hash'], 1)
                require(tx.txid() in blk['tx'], 'cell 0x%02x/annex=%d not mined' % (ht, a))
                mined['0x%02x/annex=%d' % (ht, a)] = tx.txid()
                k += 1
        neg = {}
        _, h1 = build(coins[28:30], 0x01, 0x02, None, None, 28)
        p1 = node.raw('generateblock', burn_desc, json.dumps([h1.hex()]))
        neg['signed_0x01_tagged_0x02'] = p1.returncode != 0
        _, h2 = build(coins[30:32], 0x01, 0x01, None, bytes([0x50]), 30)
        p2 = node.raw('generateblock', burn_desc, json.dumps([h2.hex()]))
        neg['annex_not_committed'] = p2.returncode != 0
        require(all(neg.values()), 'Core accepted a mis-signed control: %r' % neg)
        tx3, h3 = build(coins[28:30], 0x01, 0x01, None, None, 28)
        res = node.call('generateblock', burn_desc, json.dumps([h3.hex()]))
        require(tx3.txid() in node.call('getblock', res['hash'], 1)['tx'], 'post-negative respend not mined')
        return {'core': node.call('getnetworkinfo')['subversion'], 'cells_mined': len(mined),
                'negatives_refused': neg,
                'refusal_stderr_tail': [p1.stderr.strip()[-160:], p2.stderr.strip()[-160:]],
                'post_negative_respend_mined': True}
    finally:
        node.close()


# ---- PQ (ext_flag=2) per-cell corpus ----
def m_own_amount(t, s, a):
    s[1]['value'] += 1
    return a


def m_annex(t, s, a):
    return a[:-1] + bytes([a[-1] ^ 1])


def m_other_prevout(t, s, a):
    t.vin[0]['txid'] = tagged('Sitoshi/R6.11/prevout0-alt', b'')
    return a


def m_other_output(t, s, a):
    t.vout[0]['value'] += 1
    return a


def m_own_output(t, s, a):
    t.vout[1]['value'] += 1
    return a


MUTATIONS = [
    ('own_amount', m_own_amount, lambda a: True, lambda acp, ot: True),
    ('annex_byte', m_annex, lambda a: a == 1, lambda acp, ot: True),
    ('other_prevout', m_other_prevout, lambda a: True, lambda acp, ot: not acp),
    ('other_output_value', m_other_output, lambda a: True, lambda acp, ot: ot == 1),
    ('own_output_value', m_own_output, lambda a: True, lambda acp, ot: ot in (1, 3)),
]


def build_corpus():
    import oqs
    alg, signer = None, None
    for name in ('ML-DSA-44', 'Dilithium2'):
        try:
            signer = oqs.Signature(name)
            alg = name
            break
        except Exception:
            continue
    require(alg is not None, 'liboqs lacks ML-DSA-44')
    pk = signer.generate_keypair()
    verifier = oqs.Signature(alg)
    require(len(pk) == 1312, 'pk length %d' % len(pk))

    def fx(label):
        return tagged('Sitoshi/R6.11/' + label, b'')

    tx = Tx(2, 500, [
        {'txid': fx('prevout0'), 'vout': 3, 'sequence': 0xfffffffe},
        {'txid': fx('prevout1'), 'vout': 1, 'sequence': 0xfffffffd}],
        [{'value': 600000, 'spk': bytes.fromhex('5120') + fx('out0')},
         {'value': 399000, 'spk': bytes.fromhex('0014') + fx('out1')[:20]}])
    spent = [{'value': 75000, 'spk': bytes.fromhex('0014') + fx('spent0')[:20]},
             {'value': 1000000, 'spk': bytes.fromhex('5120') + fx('spent1')}]
    idx, codesep, alg_id = 1, 0xffffffff, 0x01
    leaf, pk_commit = fx('tapleaf'), fx('pk-commit')

    def vec(name, cell, ht, t, s, a, m, d, wsig, mutation, committed, err):
        return {'name': name, 'cell': cell, 'hash_type': ht, 'input_index': idx,
                'tx_hex': t.serialize().hex(),
                'spent_outputs': [{'value': o['value'], 'spk_hex': o['spk'].hex()} for o in s],
                'annex_hex': None if a is None else a.hex(),
                'tapleaf_hash': leaf.hex(), 'key_version': 0, 'codesep_pos': codesep,
                'alg_id': alg_id, 'pk_commit': pk_commit.hex(),
                'sigmsg_hex': m.hex(), 'expected_digest': d.hex(),
                'witness_sig_hex': wsig.hex(), 'mutation': mutation,
                'bip341_commits_mutation': committed, 'expected_error': err}

    vectors, base, per_cell = [], {}, {}
    for ht in HASH_TYPES:
        acp = bool(ht & 0x80)
        ot = 1 if ht == 0 else ht & 3
        for a in (0, 1):
            cell = '0x%02x/annex=%d' % (ht, a)
            annex = (bytes([0x50]) + b'sitoshi-r611') if a else None
            m, dig = pq_preimage(tx, spent, idx, ht, annex, leaf, codesep, alg_id, pk_commit)
            require(dig is not None, cell + ' no digest')
            mk = sigmsg(tx, spent, idx, ht, 0, annex)
            off = 9 + (0 if acp else 128) + (32 if ot == 1 else 0)
            require(len(mk) == len(m) and mk[off] == a and m[off] == 4 + a
                    and mk[:off] == m[:off] and mk[off + 1:] == m[off + 1:],
                    cell + ': PQ and key-path SigMsg must differ only at spend_type')
            sig = signer.sign(dig)
            require(len(sig) == 2420 and verifier.verify(dig, sig, pk), cell + ' ML-DSA self-verify')
            wsig = sig + (bytes([ht]) if ht else b'')
            base[cell] = dig
            vectors.append(vec(cell + ' base', cell, ht, tx, spent, annex, m, dig, wsig, None, None, None))
            counts = {'valid': 1, 'invalid': 0}
            for name, fn, applies, commits in MUTATIONS:
                if not applies(a):
                    continue
                t2, s2 = copy.deepcopy(tx), copy.deepcopy(spent)
                a2 = fn(t2, s2, annex)
                m2, d2 = pq_preimage(t2, s2, idx, ht, a2, leaf, codesep, alg_id, pk_commit)
                c = commits(acp, ot)
                require((d2 != dig) == c, '%s %s: digest changed=%s but BIP-341 commits=%s' % (cell, name, d2 != dig, c))
                ok = verifier.verify(d2, sig, pk)
                require(ok == (not c), '%s %s: signature validity %s' % (cell, name, ok))
                vectors.append(vec(cell + ' ' + name, cell, ht, t2, s2, a2, m2, d2, wsig, name, c, None if ok else 'sig_invalid'))
                counts['valid' if ok else 'invalid'] += 1
            per_cell[cell] = counts
    require(len(set(base.values())) == 14, 'base digests across 14 cells must be distinct')
    valid = sum(1 for v in vectors if v['expected_error'] is None)
    require(len(vectors) == 77 and valid == 32, 'corpus shape %d/%d' % (len(vectors), valid))
    require(all(c['valid'] >= 1 for c in per_cell.values()) and len(per_cell) == 14, 'cell coverage')
    layer = json.dumps([[v['name'], v['sigmsg_hex'], v['expected_digest']] for v in vectors]).encode()
    corpus = {'spec': 'SIT-BIP-0002 R6.11 per-cell R6.10 digest vectors', 'alg': alg,
              'pk_hex': pk.hex(), 'annex_rule': 'allowed; committed via sha_annex exactly as BIP-341',
              'vectors': vectors}
    summary = {'alg': alg, 'vectors': len(vectors), 'valid': valid, 'invalid': len(vectors) - valid,
               'cells': len(per_cell), 'per_cell': per_cell, 'distinct_base_digests': len(set(base.values())),
               'uncommitted_mutations_valid': valid - 14,
               'digest_layer_sha256': sha256(layer).hex()}
    return corpus, summary


def main():
    control = core_control()
    corpus, summary = build_corpus()
    OUT.write_text(json.dumps(corpus, indent=1, sort_keys=True))
    summary['core_control'] = control
    summary['corpus_file'] = OUT.name
    summary['corpus_file_sha256'] = sha256(OUT.read_bytes()).hex()
    summary['source_sha256'] = sha256(Path(__file__).read_bytes()).hex()
    print(json.dumps(summary, indent=1, sort_keys=True))
    print('PASS R6.11: Core mined %d/14 key-path cells, refused %d/2 mis-signed; PQ corpus %d vectors (%d valid) over %d cells; digest layer %s' % (
        control['cells_mined'], sum(control['negatives_refused'].values()), summary['vectors'],
        summary['valid'], summary['cells'], summary['digest_layer_sha256'][:16]))


if __name__ == '__main__':
    main()
