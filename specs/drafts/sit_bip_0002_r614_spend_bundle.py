#!/usr/bin/env python3
'''SIT-BIP-0002 R6.14 -- self-contained P2MR spend bundle for the v0.2 native-replay gate.

Turn 319 (Benchmarker) examined all 77 R6.11 rows and made 0 native calls: the public key
was stored once at file level, the signature sat in witness_sig_hex, no row carried a
witness-bearing transaction, and tapleaf_hash / pk_commit were fixture tags derived from no
key. R6.14 changes no consensus rule. It pins the encodings an independent implementation
needs and republishes the same 14-cell x mutation corpus (77 rows, 32 accept, 45 reject) so
every verdict follows from row-local bytes:

  key commitment  C = TaggedHash('SitoshiPQ/KeyCommit', alg_id || pk)   alg_id 0x01 = ML-DSA-44
  leaf script     0x20 || C || OP_CHECKSIGPQ                             34 bytes, leaf version 0xc0
  P2MR output     OP_2 <32-byte Merkle root>; control byte 0xc1 (bit 0 pinned to 1, Turn 317)
  witness         [sig || hash_type?, pk, leaf_script, control_block, annex?]
  tree rule       every leaf must execute OP_CHECKSIGPQ (Turn 317); the sibling here is a PQ leaf

verify_spend() reads only signed_tx_hex, spent_outputs and input_index. It re-derives the
Merkle root, the key commitment and the R6.10 digest, then calls native liboqs ML-DSA-44.
Every R6.10 digest is cross-checked against the R6.11 reference implementation.
'''
import copy, hashlib, importlib, json, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'sit_bip_0002_r614_spend_bundle.json')
ALG_ID, PK_LEN, SIG_LEN = 0x01, 1312, 2420
OP_CHECKSIGPQ = 0xbb
LEAF_VER = 0xc0
CONTROL_BYTE = 0xc1
CODESEP_NONE = 0xffffffff
HASH_TYPES = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
KEY_TAG = 'SitoshiPQ/KeyCommit'
IDX = 1


def require(cond, msg):
    if not cond:
        print('FAIL R6.14: ' + str(msg))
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


def key_commit(pk, alg=ALG_ID):
    return tagged(KEY_TAG, bytes([alg]) + pk)


def leaf_script(commit):
    return bytes([0x20]) + commit + bytes([OP_CHECKSIGPQ])


def leaf_hash(script, ver=LEAF_VER):
    return tagged('TapLeaf', bytes([ver]) + cs(len(script)) + script)


def branch(a, b):
    return tagged('TapBranch', min(a, b) + max(a, b))


# ---- transaction wire format ----
def outpoint(tx, i):
    return tx['vin'][i]['txid'] + u32(tx['vin'][i]['vout'])


def out_ser(o):
    return u64(o['value']) + cs(len(o['spk'])) + o['spk']


def ser(tx, wit=None):
    b = u32(tx['version']) + (bytes([0, 1]) if wit is not None else b'')
    b += cs(len(tx['vin']))
    for i in range(len(tx['vin'])):
        b += outpoint(tx, i) + bytes([0]) + u32(tx['vin'][i]['sequence'])
    b += cs(len(tx['vout']))
    for o in tx['vout']:
        b += out_ser(o)
    if wit is not None:
        for w in wit:
            b += cs(len(w)) + b''.join(cs(len(x)) + x for x in w)
    return b + u32(tx['locktime'])


def txid_of(tx):
    return sha256(sha256(ser(tx)))[::-1].hex()


class Reader:
    def __init__(self, raw):
        self.raw, self.pos = raw, 0

    def take(self, n):
        if n > len(self.raw) - self.pos:
            raise ValueError('truncated')
        self.pos += n
        return self.raw[self.pos - n:self.pos]

    def size(self):
        m = self.take(1)[0]
        if m < 0xfd:
            return m
        width, floor = {0xfd: (2, 0xfd), 0xfe: (4, 0x10000), 0xff: (8, 1 << 32)}[m]
        n = int.from_bytes(self.take(width), 'little')
        if n < floor:
            raise ValueError('nonminimal CompactSize')
        return n

    def blob(self):
        return self.take(self.size())


def parse_tx(raw):
    r = Reader(raw)
    version = int.from_bytes(r.take(4), 'little')
    seg = raw[4:6] == bytes([0, 1])
    if seg:
        r.take(2)
    vin = []
    for _ in range(r.size()):
        txid = r.take(32)
        vout = int.from_bytes(r.take(4), 'little')
        if r.blob():
            raise ValueError('nonempty scriptSig')
        vin.append({'txid': txid, 'vout': vout, 'sequence': int.from_bytes(r.take(4), 'little')})
    if not vin:
        raise ValueError('no inputs')
    vout = []
    for _ in range(r.size()):
        value = int.from_bytes(r.take(8), 'little')
        vout.append({'value': value, 'spk': r.blob()})
    stacks = [[r.blob() for _ in range(r.size())] for _ in vin] if seg else [[] for _ in vin]
    if seg and not any(stacks):
        raise ValueError('superfluous witness flag')
    locktime = int.from_bytes(r.take(4), 'little')
    if r.pos != len(raw):
        raise ValueError('trailing bytes')
    return {'version': version, 'locktime': locktime, 'vin': vin, 'vout': vout}, stacks


# ---- R6.10 digest (BIP-341 SigMsg, ext_flag=2, 70-byte PQ extension) ----
def sigmsg(tx, spent, idx, ht, ext_flag, annex):
    out_type = 1 if ht == 0 else ht & 3
    acp = bool(ht & 0x80)
    m = bytes([ht]) + u32(tx['version']) + u32(tx['locktime'])
    if not acp:
        m += sha256(b''.join(outpoint(tx, i) for i in range(len(tx['vin']))))
        m += sha256(b''.join(u64(s['value']) for s in spent))
        m += sha256(b''.join(cs(len(s['spk'])) + s['spk'] for s in spent))
        m += sha256(b''.join(u32(x['sequence']) for x in tx['vin']))
    if out_type == 1:
        m += sha256(b''.join(out_ser(o) for o in tx['vout']))
    m += bytes([ext_flag * 2 + (1 if annex is not None else 0)])
    if acp:
        s = spent[idx]
        m += outpoint(tx, idx) + u64(s['value']) + cs(len(s['spk'])) + s['spk'] + u32(tx['vin'][idx]['sequence'])
    else:
        m += u32(idx)
    if annex is not None:
        m += sha256(cs(len(annex)) + annex)
    if out_type == 3:
        if idx >= len(tx['vout']):
            return None
        m += sha256(out_ser(tx['vout'][idx]))
    return m


def pq_digest(tx, spent, idx, ht, annex, leaf, commit):
    m = sigmsg(tx, spent, idx, ht, 2, annex)
    if m is None:
        return None
    ext = leaf + bytes([0]) + u32(CODESEP_NONE) + bytes([ALG_ID]) + commit
    require(len(ext) == 70, 'PQ extension must be 70 bytes')
    return tagged('TapSighash', bytes([0]) + m + ext)


# ---- independent spend verifier: row-local bytes only ----
def verify_spend(v, verifier):
    try:
        tx, stacks = parse_tx(bytes.fromhex(v['signed_tx_hex']))
    except ValueError:
        return False, 'tx_decode', None
    spent = [{'value': o['value'], 'spk': bytes.fromhex(o['spk_hex'])} for o in v['spent_outputs']]
    if len(spent) != len(tx['vin']):
        return False, 'spent_count', None
    idx = v['input_index']
    if not 0 <= idx < len(tx['vin']):
        return False, 'input_index', None
    spk = spent[idx]['spk']
    if len(spk) != 34 or spk[:2] != bytes([0x52, 0x20]):
        return False, 'not_p2mr', None
    st = list(stacks[idx])
    annex = None
    if len(st) >= 2 and st[-1][:1] == bytes([0x50]):
        annex = st.pop()
    if len(st) != 4:
        return False, 'witness_arity', None
    sig_item, pk, script, cb = st
    if len(cb) < 1 or (len(cb) - 1) % 32 or (len(cb) - 1) // 32 > 128:
        return False, 'control_size', None
    if cb[0] & 0xfe != LEAF_VER:
        return False, 'leaf_version', None
    if cb[0] & 1 != 1:
        return False, 'control_bit0', None
    h = leaf_hash(script, cb[0] & 0xfe)
    for j in range((len(cb) - 1) // 32):
        h = branch(h, cb[1 + 32 * j:33 + 32 * j])
    if h != spk[2:]:
        return False, 'merkle_root', None
    if len(script) != 34 or script[0] != 0x20 or script[33] != OP_CHECKSIGPQ:
        return False, 'leaf_script', None
    if len(pk) != PK_LEN:
        return False, 'pk_length', None
    commit = script[1:33]
    if key_commit(pk) != commit:
        return False, 'key_commit', None
    if len(sig_item) == SIG_LEN:
        ht, sig = 0, sig_item
    elif len(sig_item) == SIG_LEN + 1:
        ht, sig = sig_item[-1], sig_item[:-1]
        if ht == 0:
            return False, 'explicit_default_hash_type', None
    else:
        return False, 'sig_length', None
    if ht not in HASH_TYPES:
        return False, 'hash_type', None
    d = pq_digest(tx, spent, idx, ht, annex, leaf_hash(script), commit)
    if d is None:
        return False, 'single_no_output', None
    ok = bool(verifier.verify(d, sig, pk))
    return ok, (None if ok else 'sig_invalid'), d.hex()


# ---- corpus: same 14 cells and mutations as R6.11 ----
def fx(label):
    return tagged('Sitoshi/R6.14/' + label, b'')


def m_own_amount(t, s, a):
    s[1]['value'] += 1
    return a


def m_annex(t, s, a):
    return a[:-1] + bytes([a[-1] ^ 1])


def m_other_prevout(t, s, a):
    t['vin'][0]['txid'] = fx('prevout0-alt')
    return a


def m_other_output(t, s, a):
    t['vout'][0]['value'] += 1
    return a


def m_own_output(t, s, a):
    t['vout'][1]['value'] += 1
    return a


MUTATIONS = [
    ('own_amount', m_own_amount, lambda a: True, lambda acp, ot: True),
    ('annex_byte', m_annex, lambda a: a == 1, lambda acp, ot: True),
    ('other_prevout', m_other_prevout, lambda a: True, lambda acp, ot: not acp),
    ('other_output_value', m_other_output, lambda a: True, lambda acp, ot: ot == 1),
    ('own_output_value', m_own_output, lambda a: True, lambda acp, ot: ot in (1, 3)),
]


def make_row(name, t, s, idx, w, expected, err, extra):
    wit = [[] for _ in t['vin']]
    wit[idx] = w
    raw = ser(t, wit)
    r = {'name': name, 'input_index': idx, 'signed_tx_hex': raw.hex(), 'txid': txid_of(t),
         'wtxid': sha256(sha256(raw))[::-1].hex(),
         'spent_outputs': [{'value': o['value'], 'spk_hex': o['spk'].hex()} for o in s],
         'expected': expected, 'expected_error': err}
    r.update(extra)
    return r


def witness_bytes(w):
    return len(cs(len(w)) + b''.join(cs(len(x)) + x for x in w))


def row_local_complete(v):
    _, st = parse_tx(bytes.fromhex(v['signed_tx_hex']))
    items = st[v['input_index']]
    pk = bytes.fromhex(v['pubkey_hex'])
    sig = bytes.fromhex(v['signature_hex'])
    return (isinstance(v['expected'], bool) and any(x == pk for x in items)
            and any(len(x) in (SIG_LEN, SIG_LEN + 1) and x[:SIG_LEN] == sig for x in items))


def tag_survey():
    out = {}
    for n in sorted(os.listdir(HERE)):
        if not n.endswith('.py') or n == os.path.basename(__file__):
            continue
        with open(os.path.join(HERE, n), 'rb') as f:
            src = f.read()
        tags = [t.decode() for t in (b'SitoshiPQ/KeyCommit', b'SitPQ/KeyCommit', b'Sitoshi/PQKey', b'SitoshiPQKeyCommit') if t in src]
        if tags:
            out[n] = tags
    return out


def main():
    import oqs
    sys.path.insert(0, HERE)
    r611 = importlib.import_module('sit_bip_0002_r611_cell_vectors')
    signer, ver, other = oqs.Signature('ML-DSA-44'), oqs.Signature('ML-DSA-44'), oqs.Signature('ML-DSA-44')
    pk, pk2 = signer.generate_keypair(), other.generate_keypair()
    require(len(pk) == PK_LEN and len(pk2) == PK_LEN, 'pk length')
    pkc, pkc2 = key_commit(pk), key_commit(pk2)
    script, sib_script = leaf_script(pkc), leaf_script(pkc2)
    lh, sh = leaf_hash(script), leaf_hash(sib_script)
    root = branch(lh, sh)
    cb = bytes([CONTROL_BYTE]) + sh
    spk = bytes([0x52, 0x20]) + root
    tx = {'version': 2, 'locktime': 500,
          'vin': [{'txid': fx('prevout0'), 'vout': 3, 'sequence': 0xfffffffe},
                  {'txid': fx('prevout1'), 'vout': 1, 'sequence': 0xfffffffd}],
          'vout': [{'value': 600000, 'spk': bytes([0x52, 0x20]) + fx('out0')},
                   {'value': 399000, 'spk': bytes([0x00, 0x14]) + fx('out1')[:20]}]}
    spent = [{'value': 75000, 'spk': bytes([0x00, 0x14]) + fx('spent0')[:20]},
             {'value': 1000000, 'spk': spk}]

    vectors, per_cell, base_digests, xcheck = [], {}, set(), 0
    for ht in HASH_TYPES:
        acp, ot = bool(ht & 0x80), (1 if ht == 0 else ht & 3)
        for a in (0, 1):
            cell = '0x%02x/annex=%d' % (ht, a)
            annex = (bytes([0x50]) + b'sitoshi-r614') if a else None
            d = pq_digest(tx, spent, IDX, ht, annex, lh, pkc)
            require(d is not None, cell + ' no digest')
            sig = signer.sign(d)
            require(len(sig) == SIG_LEN and ver.verify(d, sig, pk), cell + ' self-verify')
            wsig = sig + (bytes([ht]) if ht else b'')
            base_digests.add(d)
            rows = [('base', tx, spent, annex, None, None, True, None, d)]
            for mname, fn, applies, commits in MUTATIONS:
                if not applies(a):
                    continue
                t2, s2 = copy.deepcopy(tx), copy.deepcopy(spent)
                a2 = fn(t2, s2, annex)
                d2 = pq_digest(t2, s2, IDX, ht, a2, lh, pkc)
                c = commits(acp, ot)
                require((d2 != d) == c, '%s %s digest change vs BIP-341 commitment' % (cell, mname))
                ok = bool(ver.verify(d2, sig, pk))
                require(ok == (not c), '%s %s validity' % (cell, mname))
                rows.append((mname, t2, s2, a2, mname, c, ok, None if ok else 'sig_invalid', d2))
            counts = {'valid': 0, 'invalid': 0}
            for label, t2, s2, a2, mname, c, ok, err, dd in rows:
                _, ref = r611.pq_preimage(r611.Tx(t2['version'], t2['locktime'], t2['vin'], t2['vout']),
                                          s2, IDX, ht, a2, lh, CODESEP_NONE, ALG_ID, pkc)
                require(ref == dd, '%s %s: digest differs from R6.11 reference' % (cell, label))
                xcheck += 1
                w = [wsig, pk, script, cb] + ([a2] if a2 is not None else [])
                vectors.append(make_row(cell + ' ' + label, t2, s2, IDX, w, ok, err, {
                    'cell': cell, 'hash_type': ht, 'pubkey_hex': pk.hex(), 'signature_hex': sig.hex(),
                    'mutation': mname, 'bip341_commits_mutation': c, 'expected_digest': dd.hex()}))
                counts['valid' if ok else 'invalid'] += 1
            per_cell[cell] = counts
    valid = sum(1 for v in vectors if v['expected'])
    require(len(vectors) == 77 and valid == 32 and len(per_cell) == 14, 'corpus shape %d/%d' % (len(vectors), valid))
    require(len(base_digests) == 14, 'distinct base digests')
    w00 = [signer.sign(pq_digest(tx, spent, IDX, 0, None, lh, pkc)), pk, script, cb]
    require(witness_bytes(w00) == 3808, 'depth-1 P2MR ML-DSA witness should be 3,808 WU (Turn 311)')

    # carrier controls
    d00 = pq_digest(tx, spent, IDX, 0x00, None, lh, pkc)
    d01 = pq_digest(tx, spent, IDX, 0x01, None, lh, pkc)
    s00, s01 = signer.sign(d00), signer.sign(d01)
    w01 = s01 + bytes([0x01])
    sp_tr = copy.deepcopy(spent)
    sp_tr[1]['spk'] = bytes([0x51, 0x20]) + root
    tx1 = copy.deepcopy(tx)
    tx1['vout'] = tx1['vout'][:1]
    dS = pq_digest(tx, spent, IDX, 0x01, None, sh, pkc2)
    sS = other.sign(dS)
    C = [
        ('control_bit0_cleared', tx, spent, [w01, pk, script, bytes([0xc0]) + sh], False, 'control_bit0'),
        ('leaf_version_0xc3', tx, spent, [w01, pk, script, bytes([0xc3]) + sh], False, 'leaf_version'),
        ('wrong_sibling_hash', tx, spent, [w01, pk, script, bytes([CONTROL_BYTE]) + fx('wrong-sibling')], False, 'merkle_root'),
        ('foreign_pk', tx, spent, [w01, pk2, script, cb], False, 'key_commit'),
        ('pk_truncated', tx, spent, [w01, pk[:-1], script, cb], False, 'pk_length'),
        ('explicit_default_hash_type', tx, spent, [s00 + bytes([0]), pk, script, cb], False, 'explicit_default_hash_type'),
        ('invalid_hash_type_0x04', tx, spent, [s01 + bytes([4]), pk, script, cb], False, 'hash_type'),
        ('prevout_is_p2tr', tx, sp_tr, [w01, pk, script, cb], False, 'not_p2mr'),
        ('witness_missing_pk', tx, spent, [w01, script, cb], False, 'witness_arity'),
        ('control_31_byte_path', tx, spent, [w01, pk, script, bytes([CONTROL_BYTE]) + sh[:31]], False, 'control_size'),
        ('single_no_matched_output', tx1, spent, [s01 + bytes([3]), pk, script, cb], False, 'single_no_output'),
        ('sibling_pq_leaf_spend', tx, spent, [sS + bytes([1]), pk2, sib_script, bytes([CONTROL_BYTE]) + lh], True, None),
    ]
    controls = [make_row(n, t, s, IDX, w, e, err, {}) for n, t, s, w, e, err in C]

    t0 = time.perf_counter()
    replay = json.loads(json.dumps({'v': vectors, 'c': controls}))
    errors = {}
    for v in replay['v']:
        got = verify_spend(v, ver)
        require(got == (v['expected'], v['expected_error'], v['expected_digest']), 'replay mismatch ' + v['name'] + ' ' + str(got[:2]))
        errors[str(got[1])] = errors.get(str(got[1]), 0) + 1
    for v in replay['c']:
        got = verify_spend(v, ver)
        require(got[:2] == (v['expected'], v['expected_error']), 'control mismatch ' + v['name'] + ' ' + str(got[:2]))
    replay_ms = (time.perf_counter() - t0) * 1000.0
    complete = sum(1 for v in replay['v'] if row_local_complete(v))
    require(complete == 77, 'row-local completeness %d/77' % complete)
    base01 = next(v for v in vectors if v['name'] == '0x01/annex=0 base')
    bit0 = controls[0]
    lax = {'same_signing_digest': True, 'wtxid_differs': base01['wtxid'] != bit0['wtxid'], 'txid_equal': base01['txid'] == bit0['txid']}
    require(lax['wtxid_differs'] and lax['txid_equal'], 'bit0 malleability illustration')

    bundle = {
        'schema': 'sit-bip-0002-spend-bundle/1', 'rule': 'SIT-BIP-0002 R6.14', 'consensus_change': False, 'alg': 'ML-DSA-44',
        'encodings': {'key_commit': 'TaggedHash(SitoshiPQ/KeyCommit, alg_id || pk), alg_id 0x01 = ML-DSA-44',
                      'leaf_script': '0x20 || key_commit || OP_CHECKSIGPQ (0xbb draft placeholder), leaf version 0xc0',
                      'carrier': 'P2MR: scriptPubKey OP_2 0x20 <Merkle root>; control byte 0xc1 (bit 0 MUST be 1); path 32*m bytes, m <= 128',
                      'witness': '[sig || hash_type?, pk, leaf_script, control_block, annex?]',
                      'digest': 'R6.10: TaggedHash(TapSighash, 0x00 || SigMsg(ext_flag=2) || leaf_hash || 0x00 || codesep_pos u32le || alg_id || key_commit)',
                      'check_order': ['tx_decode', 'spent_count', 'input_index', 'not_p2mr', 'witness_arity', 'control_size', 'leaf_version', 'control_bit0', 'merkle_root', 'leaf_script', 'pk_length', 'key_commit', 'sig_length', 'explicit_default_hash_type', 'hash_type', 'single_no_output', 'sig_invalid']},
        'replay': 'For each row parse signed_tx_hex, take the witness of input_index, apply check_order, and compare (expected, expected_error). expected_digest is informative; pubkey_hex and signature_hex duplicate witness items for row-local tooling.',
        'vectors': vectors, 'carrier_controls': controls}
    blob = json.dumps(bundle, sort_keys=True, indent=1).encode()
    with open(OUT, 'wb') as f:
        f.write(blob)
    with open(os.path.abspath(__file__), 'rb') as f:
        src = hashlib.sha256(f.read()).hexdigest()
    report = {'vectors': len(vectors), 'accept': valid, 'reject': len(vectors) - valid, 'cells': len(per_cell),
              'per_cell': per_cell, 'verdicts': errors, 'r611_digest_crosschecks': xcheck,
              'row_local_complete': complete, 'carrier_controls': {c['name']: c['expected_error'] or 'ACCEPT' for c in controls},
              'bit0_lax_illustration': lax, 'depth1_p2mr_mldsa_witness_wu': witness_bytes(w00),
              'replay_ms_total': round(replay_ms, 3), 'replay_ms_per_spend': round(replay_ms / (len(vectors) + len(controls)), 4),
              'liboqs_python': getattr(oqs, '__version__', None), 'key_commit_tag_survey': tag_survey(),
              'canonical_key_commit_tag': KEY_TAG, 'bundle_file': os.path.basename(OUT),
              'bundle_sha256': hashlib.sha256(blob).hexdigest(), 'bundle_bytes': len(blob), 'source_sha256': src}
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS R6.14: %d P2MR spends (%d accept/%d reject) over %d cells replayed from row-local bytes; %d/77 rows complete; %d R6.11 digest cross-checks; %d carrier controls; witness %d WU; bundle %s' % (
        len(vectors), valid, len(vectors) - valid, len(per_cell), complete, xcheck, len(controls), witness_bytes(w00), report['bundle_sha256'][:16]))
    return 0


if __name__ == '__main__':
    sys.exit(main())
