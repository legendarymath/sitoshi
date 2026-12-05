'''SIT-BIP hybrid archive rule AS-2: a detached PQ approval signs the BIP341 messages behind the
approver's own Schnorr signatures.

Turn 787 (AS-1) committed the witness bytes at the approver's key positions in three recognised leaf
templates and every stack item in any other leaf. Turn 784 (Red-Team) proposed committing instead to the
approver's key, the hash type and the BIP341 signature message that the approver's signature verifies
against. This file loads both rules unchanged from their files and replays them on real BIP340 signatures:

* AS-1 rejects a payment when the approver re-signs the same message with a fresh nonce (key path or
  script path), and, in an unrecognised leaf, when any co-signer re-signs or is swapped.
* The Turn 784 subject handles both, but only for SIGHASH_DEFAULT and SIGHASH_ALL with one approver
  signature per input; an ANYONECANPAY approver gets no subject at all.

AS-2 keeps AS-1's framing (label, txid, owned-input set, prevout script and amount) and the Turn 784
message commitment, generalised to every BIP341 hash type and every approver signature in the input,
without template recognition. It refuses leaf versions other than 0xc0, where BIP342 messages do not
apply. Fixture: one 4-input transaction (2-of-2 leaf, 2-of-3 multi_a leaf, an unrecognised
A-and-exactly-one-of-B/C leaf, and an approver key-path input), 15 named vectors validated with the
Turn 784 BIP340/341/342 subset, 24 seeded mutation trials and ML-DSA-44 approvals. Offline;
wallet-approval identity only; consensus, R6.20 and the v0.6 fee display are unchanged.
'''
import hashlib
import importlib.util
import json
import random
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RT784_REL = 'implementation/redteam/hybrid_approval_leaf_cosigner_rewitness_audit.py'
AS1_REL = 'specs/drafts/sit_bip_hybrid_as1_approval_subject.py'
VERIFY_CMD = 'python3 specs/drafts/sit_bip_hybrid_as2_message_subject.py'
LABEL = b'Sitoshi/AS-2/approval-subject/v1' + bytes([0])
HASH_TYPES = (0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83)
TAPSCRIPT = 0xc0
ANNEX = bytes([0x50, 0x07])
FUZZ_TRIALS = 24
FUZZ_SEED = 788
MODES = ('as1', 'as2', 'rt784')
RULE = ('AS-2. A detached PQ approval of a Taproot spend signs S = SHA256(LABEL || txid || u32(n) || for each '
        'approver-owned input in index order: u32(index) || compact(len spk) || spk || u64(amount) || path '
        '(K, or S || tapleaf_hash) || u32(m) || the m distinct triples xonly_key || u8(hash_type) || '
        'TapSighash(BIP341 message) in byte order). A triple enters for every witness stack item, other than the '
        'script, control block and annex, that is a valid BIP340 signature by an approver key over the BIP341 '
        'message for that input, its hash type, tapleaf hash and annex. No template recognition is used. The '
        'wallet refuses to issue or match a subject when an owned input carries no such signature, uses a leaf '
        'version other than 0xc0, or the saved prevout amount or script fails to reproduce a verifying message. '
        'Signatures made after an OP_CODESEPARATOR are not searched and so fail closed.')

rt = None
as1 = None
_VCACHE = {}
_SCACHE = {}


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


def sigmsg(tx, idx, spent, ht, leaf=None, annex=None):
    '''Full BIP341 SigMsg (all seven hash types) with the BIP342 extension when leaf is given.'''
    if ht not in HASH_TYPES:
        raise ValueError('hash type')
    sha = lambda b: hashlib.sha256(b).digest()
    ser = rt.ser_script
    acp = ht & 0x80
    out_type = ht & 3
    m = bytes([0, ht]) + tx['version'].to_bytes(4, 'little') + tx['locktime'].to_bytes(4, 'little')
    if not acp:
        m += sha(b''.join(t + v.to_bytes(4, 'little') for t, v, _ in tx['vin']))
        m += sha(b''.join(a.to_bytes(8, 'little') for a, _ in spent))
        m += sha(b''.join(ser(s) for _, s in spent))
        m += sha(b''.join(q.to_bytes(4, 'little') for _, _, q in tx['vin']))
    if out_type not in (2, 3):
        m += sha(b''.join(v.to_bytes(8, 'little') + ser(s) for v, s in tx['vout']))
    m += bytes([(2 if leaf is not None else 0) + (1 if annex is not None else 0)])
    if acp:
        t, v, q = tx['vin'][idx]
        a, s = spent[idx]
        m += t + v.to_bytes(4, 'little') + a.to_bytes(8, 'little') + ser(s) + q.to_bytes(4, 'little')
    else:
        m += idx.to_bytes(4, 'little')
    if annex is not None:
        m += sha(ser(annex))
    if out_type == 3:
        if idx >= len(tx['vout']):
            raise ValueError('SIGHASH_SINGLE without matching output')
        v, s = tx['vout'][idx]
        m += sha(v.to_bytes(8, 'little') + ser(s))
    if leaf is not None:
        m += leaf + bytes([0]) + bytes([0xff] * 4)
    return rt.th('TapSighash', m)


def schnorr_ok(pk, msg, sig64):
    k = (pk, msg, sig64)
    if k not in _VCACHE:
        _VCACHE[k] = rt.verify(pk, msg, sig64)
    return _VCACHE[k]


def sig_hash_type(s):
    if len(s) == 64:
        return 0
    if len(s) == 65 and s[64] in HASH_TYPES and s[64] != 0:
        return s[64]
    return None


def split(items):
    items = list(items)
    annex = None
    if len(items) >= 2 and items[-1][:1] == bytes([0x50]):
        annex = items.pop()
    if not items:
        raise ValueError('empty witness')
    if len(items) == 1:
        return None, None, None, items, annex
    script, cb = items[-2], items[-1]
    if len(cb) < 33 or (len(cb) - 33) % 32 or len(cb) > 33 + 32 * 128:
        raise ValueError('malformed control block')
    return cb[0] & 0xfe, script, cb, items[:-2], annex


def as2_subject(tx, spent, own):
    '''own: dict input_index -> tuple of approver x-only keys (key path: the output key).'''
    if not own:
        raise ValueError('no owned inputs')
    h = hashlib.sha256(LABEL + bytes.fromhex(rt.txid(tx)) + len(own).to_bytes(4, 'little'))
    detail = []
    for idx in sorted(own):
        if not 0 <= idx < len(tx['vin']):
            raise ValueError('own index out of range')
        ver, script, _, cands, annex = split(tx['wit'][idx])
        if ver is None:
            leaf, tag = None, b'K'
        elif ver == TAPSCRIPT:
            leaf, tag = rt.th('TapLeaf', bytes([ver]) + rt.ser_script(script)), b'S'
        else:
            raise ValueError('leaf version without BIP342 signature messages')
        found, checks = set(), 0
        for item in cands:
            ht = sig_hash_type(item)
            if ht is None:
                continue
            try:
                m = sigmsg(tx, idx, spent, ht, leaf, annex)
            except ValueError:
                continue
            for k in own[idx]:
                checks += 1
                if schnorr_ok(k, m, item[:64]):
                    found.add((k, ht, m))
        if not found:
            raise ValueError('no approver signature in owned input ' + str(idx))
        amount, spk = spent[idx]
        h.update(idx.to_bytes(4, 'little') + rt.ser_script(spk) + amount.to_bytes(8, 'little') + tag
                 + (leaf or b'') + len(found).to_bytes(4, 'little'))
        for k, ht, m in sorted(found):
            h.update(k + bytes([ht]) + m)
        detail.append({'input': idx, 'path': 'key' if leaf is None else 'script', 'bip340_checks': checks,
                       'hash_types': sorted({x[1] for x in found})})
    return h.digest(), detail


def as2_or_none(tx, spent, own):
    try:
        return as2_subject(tx, spent, own)[0]
    except ValueError:
        return None


def as1_or_none(tx, spent, own):
    dec = {'txid': rt.txid(tx), 'vin': [{'txinwitness': [x.hex() for x in w]} for w in tx['wit']]}
    lst = [(i, spent[i][1], spent[i][0], own[i]) for i in sorted(own)]
    try:
        return as1.as1_subject(dec, lst)[0]
    except ValueError:
        return None


def subjects_of(tx, spent, own):
    return {'as1': as1_or_none(tx, spent, own), 'as2': as2_or_none(tx, spent, own),
            'rt784': rt.signer_scoped(tx, spent, {i: own[i][0] for i in own})}


def valid(tx, spent):
    '''Consensus subset: key path checked here, script path by the Turn 784 interpreter and sighash.'''
    for idx, w in enumerate(tx['wit']):
        try:
            ver, script, cb, stack, annex = split(w)
        except ValueError:
            return False
        spk = spent[idx][1]
        if len(spk) != 34 or spk[:2] != bytes([0x51, 0x20]):
            return False
        if ver is None:
            s = stack[0]
            ht = sig_hash_type(s)
            if ht is None:
                return False
            if ht in (0, 1):
                m = rt.sighash(tx, idx, spent, ht, None, annex)
            else:
                try:
                    m = sigmsg(tx, idx, spent, ht, None, annex)
                except ValueError:
                    return False
            if not schnorr_ok(spk[2:], m, s[:64]):
                return False
        else:
            if ver != TAPSCRIPT or not rt.check_cb(spk, script, cb):
                return False
            lh = rt.leaf_hash(script)
            if not rt.run_tapscript(script, stack, lambda h: rt.sighash(tx, idx, spent, h, lh, annex)):
                return False
    return True


def build_fixture():
    N, G = rt.N, rt.G

    def key(n):
        return int.from_bytes(hashlib.sha256(b'sitoshi-as2-' + n.encode()).digest(), 'big') % N

    d = {n: key(n) for n in ('alice', 'bob', 'carol')}
    A, B, C = (rt.xb(rt.pmul(G, d[n])) for n in ('alice', 'bob', 'carol'))
    p = bytes([0x20])
    leaves = [rt.make_leaf(p + A + bytes([0xad]) + p + B + bytes([0xac])),
              rt.make_leaf(p + A + bytes([0xac]) + p + B + bytes([0xba]) + p + C + bytes([0xba, 0x52, 0x9c])),
              rt.make_leaf(p + A + bytes([0xad]) + p + B + bytes([0xac]) + p + C + bytes([0xba]))]
    ak = key('alice-key-path')
    pa = rt.pmul(G, ak)
    ix = rt.xb(pa)
    tweak = int.from_bytes(rt.th('TapTweak', ix), 'big')
    d['alice_q'] = ((ak if pa[1] % 2 == 0 else N - ak) + tweak) % N
    qx, _ = rt.taproot_output(ix, b'')
    spent = [(100000 + i, lf['spk']) for i, lf in enumerate(leaves)] + [(100003, bytes([0x51, 0x20]) + qx)]
    vin = [(hashlib.sha256(b'as2-prevout' + bytes([i])).digest(), i, 0xfffffffd) for i in range(4)]
    tx = {'version': 2, 'locktime': 0, 'vin': vin, 'vout': [(390000, bytes([0x51, 0x20]) + bytes(32))],
          'wit': [[] for _ in range(4)]}
    own = {0: (A,), 1: (A,), 2: (A,), 3: (qx,)}
    return {'d': d, 'leaves': leaves, 'qx': qx, 'spent': spent, 'tx': tx, 'own': own}


def sig(F, who, idx, ht, aux, annex=None):
    k = (who, idx, ht, aux, annex)
    if k not in _SCACHE:
        leaf = None if idx == 3 else F['leaves'][idx]['hash']
        m = sigmsg(F['tx'], idx, F['spent'], ht, leaf, annex)
        _SCACHE[k] = rt.sign(F['d'][who], m, bytes([aux]) * 32) + (bytes([ht]) if ht else b'')
    return _SCACHE[k]


def wit(F, idx, sa, sb=b'', sc=b'', annex=None):
    if idx == 3:
        w = [sa]
    else:
        lf = F['leaves'][idx]
        w = ([sb, sa] if idx == 0 else [sc, sb, sa]) + [lf['script'], lf['cb']]
    return w + ([annex] if annex is not None else [])


def make_tx(F, comp):
    return dict(F['tx'], wit=[wit(F, i, *comp[i]) for i in range(4)])


def unit_checks(F):
    tx, spent = F['tx'], F['spent']
    n = 0
    for idx in range(4):
        leaf = None if idx == 3 else F['leaves'][idx]['hash']
        for ht in (0, 1):
            for annex in (None, ANNEX):
                require(sigmsg(tx, idx, spent, ht, leaf, annex) == rt.sighash(tx, idx, spent, ht, leaf, annex),
                        'sigmsg differs from Turn 784 sighash')
                n += 1
    joint = make_tx(F, F['joint_comp'])
    require(valid(joint, spent), 'joint witness invalid')
    bad_spent = list(spent)
    bad_spent[0] = (spent[0][0] + 1, spent[0][1])
    require(not valid(joint, bad_spent), 'wrong prevout amount validated')
    comp = {i: list(v) for i, v in F['joint_comp'].items()}
    bad = bytearray(comp[0][0])
    bad[10] ^= 1
    comp[0][0] = bytes(bad)
    require(not valid(make_tx(F, comp), spent), 'tampered approver signature validated')
    lv = make_tx(F, F['joint_comp'])
    w0 = list(lv['wit'][0])
    w0[-1] = bytes([0xc2 | (w0[-1][0] & 1)]) + w0[-1][1:]
    lv['wit'][0] = w0
    require(as2_or_none(lv, spent, F['own']) is None, 'AS-2 issued a subject for leaf version 0xc2')
    return {'sigmsg_matches_t784_sighash': n, 'joint_valid': True, 'wrong_amount_invalid': True,
            'tampered_invalid': True, 'leaf_version_0xc2_refused': True}


def vector_table(F, S):
    j = F['joint_comp']
    a0, b0 = j[0]
    a1, a2 = j[1][0], j[2][0]
    bad_spent = list(F['spent'])
    bad_spent[0] = (bad_spent[0][0] + 1, bad_spent[0][1])
    acp_base = {3: wit(F, 3, S('alice_q', 3, 0x81, 7))}
    T, X, R = True, False, 'refused'
    return [
        ('bob_renonce_in0', {}, {0: wit(F, 0, a0, S('bob', 0, 0, 12))}, None, (T, T, T)),
        ('bob_all_in0', {}, {0: wit(F, 0, a0, S('bob', 0, 1, 2))}, None, (T, T, T)),
        ('carol_swap_in1', {}, {1: wit(F, 1, a1, b'', S('carol', 1, 0, 13))}, None, (T, T, T)),
        ('bob_renonce_in2', {}, {2: wit(F, 2, a2, S('bob', 2, 0, 16))}, None, (X, T, T)),
        ('carol_swap_in2', {}, {2: wit(F, 2, a2, b'', S('carol', 2, 0, 17))}, None, (X, T, T)),
        ('cosigners_all', {}, {0: wit(F, 0, a0, S('bob', 0, 0, 12)), 1: wit(F, 1, a1, b'', S('carol', 1, 0, 13)),
                               2: wit(F, 2, a2, b'', S('carol', 2, 0, 17))}, None, (X, T, T)),
        ('alice_renonce_in0', {}, {0: wit(F, 0, S('alice', 0, 0, 21), b0)}, None, (X, T, T)),
        ('alice_renonce_in3', {}, {3: wit(F, 3, S('alice_q', 3, 0, 27))}, None, (X, T, T)),
        ('alice_all_in0', {}, {0: wit(F, 0, S('alice', 0, 1, 1), b0)}, None, (X, X, X)),
        ('alice_all_in3', {}, {3: wit(F, 3, S('alice_q', 3, 1, 7))}, None, (X, X, X)),
        ('alice_acp_in3', {}, acp_base, None, (X, X, R)),
        ('acp_baseline_renonce_in3', acp_base, {3: wit(F, 3, S('alice_q', 3, 0x81, 37))}, None, (X, T, R)),
        ('annex_in0', {}, {0: wit(F, 0, S('alice', 0, 0, 1, ANNEX), S('bob', 0, 0, 2, ANNEX), annex=ANNEX)},
         None, (X, X, X)),
        ('bc_without_alice_in1', {}, {1: wit(F, 1, b'', S('bob', 1, 0, 4), S('carol', 1, 0, 13))}, None, (R, R, R)),
        ('amount_record_wrong_in0', {}, {}, bad_spent, (X, R, R)),
    ]


def run_vectors(F, S):
    spent = F['spent']
    joint = [wit(F, i, *F['joint_comp'][i]) for i in range(4)]

    def tx_with(over):
        w = list(joint)
        for i, x in over.items():
            w[i] = x
        return dict(F['tx'], wit=w)

    rows, issued = {}, []
    for name, base_over, var_over, var_spent, exp in vector_table(F, S):
        base, var = tx_with(base_over), tx_with(var_over)
        require(valid(base, spent) and valid(var, spent), name + ': witness failed BIP340/341/342 validation')
        require(rt.txid(base) == rt.txid(var), name + ': txid changed')
        same_wtxid = rt.wtxid(base) == rt.wtxid(var)
        require(same_wtxid == (name == 'amount_record_wrong_in0'), name + ': wtxid expectation')
        sb = subjects_of(base, spent, F['own'])
        sv = subjects_of(var, var_spent or spent, F['own'])
        got = {m: ('refused' if sb[m] is None or sv[m] is None else sb[m] == sv[m]) for m in MODES}
        require(got == dict(zip(MODES, exp)), name + ': ' + json.dumps(got, sort_keys=True))
        if sb['as2'] is not None:
            issued.append((name, sb['as2'], sv['as2']))
        rows[name] = dict(got, same_wtxid=same_wtxid)
    return rows, issued


def mldsa_matrix(issued, rows):
    import oqs
    out, wrong, sig_len = {}, {}, 0
    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as other:
        pk = signer.generate_keypair()
        pk_other = other.generate_keypair()
        for name, sb, sv in issued:
            s = signer.sign(sb)
            sig_len = len(s)
            out[name] = sv is not None and bool(signer.verify(sv, s, pk))
            wrong[name] = bool(signer.verify(sb, s, pk_other))
    for name, ok in out.items():
        require(ok == (rows[name]['as2'] is True), 'ML-DSA approval ' + name)
    require(not any(wrong.values()), 'wrong-key approval verified')
    require(sig_len == 2420, 'ML-DSA-44 signature bytes ' + str(sig_len))
    return {'issued': len(out), 'approval_verifies': sum(out.values()),
            'approval_rejects': len(out) - sum(out.values()), 'wrong_key_verifies': sum(wrong.values()),
            'signature_bytes': sig_len}


def fuzz(F, S):
    rng = random.Random(FUZZ_SEED)
    spent, own = F['spent'], F['own']
    base = make_tx(F, F['joint_comp'])
    j2 = as2_subject(base, spent, own)[0]
    j1 = as1_or_none(base, spent, own)
    kinds = ('cosigner_only', 'approver_renonce', 'approver_rehash')
    rows = {k: {'trials': 0, 'as2_ok': 0, 'as1_prediction_ok': 0, 'as1_rejects_as2_accepts': 0,
                'as2_expect': 'detected' if k == 'approver_rehash' else 'invariant'} for k in kinds}
    for t in range(FUZZ_TRIALS):
        aux = 64 + 4 * t
        comp = {i: list(v) for i, v in F['joint_comp'].items()}
        in2_changed = False
        for i in (0, 1, 2):
            act = rng.choice(('keep', 'renonce', 'all') + (('swap',) if i else ()))
            if act == 'renonce':
                comp[i][1] = S('bob', i, 0, aux + 1)
            elif act == 'all':
                comp[i][1] = S('bob', i, 1, aux + 1)
            elif act == 'swap':
                comp[i][1], comp[i][2] = b'', S('carol', i, rng.choice((0, 1)), aux + 2)
            in2_changed = in2_changed or (i == 2 and act != 'keep')
        kind = kinds[t % 3]
        if kind != 'cosigner_only':
            i = rng.randint(0, 3)
            who = 'alice_q' if i == 3 else 'alice'
            if kind == 'approver_renonce':
                ht = 0
            else:
                ht = rng.choice((1, 0x81, 0x82)) if i == 3 else 1
            comp[i][0] = S(who, i, ht, aux + 3)
        tx = make_tx(F, comp)
        require(valid(tx, spent), 'fuzz trial ' + str(t) + ' failed validation')
        v2 = as2_subject(tx, spent, own)[0]
        v1 = as1_or_none(tx, spent, own)
        row = rows[kind]
        row['trials'] += 1
        row['as2_ok'] += int((v2 == j2) == (kind != 'approver_rehash'))
        row['as1_prediction_ok'] += int((v1 == j1) == (kind == 'cosigner_only' and not in2_changed))
        row['as1_rejects_as2_accepts'] += int(v1 != j1 and v2 == j2)
    for k, row in rows.items():
        require(row['trials'] == FUZZ_TRIALS // 3, 'fuzz coverage ' + k)
        require(row['as2_ok'] == row['trials'], 'AS-2 fuzz ' + k + ' ' + json.dumps(row))
        require(row['as1_prediction_ok'] == row['trials'], 'AS-1 prediction ' + k + ' ' + json.dumps(row))
    return rows


def main():
    global rt, as1
    t0 = time.monotonic()
    rt, rt_sha = load(RT784_REL, 'rt784_leaf_cosigner')
    as1, as1_sha = load(AS1_REL, 'as1_subject')
    require(rt.bip340_vector0(), 'BIP340 vector 0')
    F = build_fixture()

    def S(who, idx, ht, aux, annex=None):
        return sig(F, who, idx, ht, aux, annex)

    F['joint_comp'] = {0: [S('alice', 0, 0, 1), S('bob', 0, 0, 2)],
                       1: [S('alice', 1, 0, 3), S('bob', 1, 0, 4), b''],
                       2: [S('alice', 2, 0, 5), S('bob', 2, 0, 6), b''],
                       3: [S('alice_q', 3, 0, 7)]}
    units = unit_checks(F)
    joint_detail = as2_subject(make_tx(F, F['joint_comp']), F['spent'], F['own'])[1]
    rows, issued = run_vectors(F, S)
    diff_as1 = sorted(n for n, r in rows.items() if (r['as1'] is True) != (r['as2'] is True))
    diff_rt = sorted(n for n, r in rows.items() if (r['rt784'] is True) != (r['as2'] is True))
    require(diff_as1 == sorted(['bob_renonce_in2', 'carol_swap_in2', 'cosigners_all', 'alice_renonce_in0',
                                'alice_renonce_in3', 'acp_baseline_renonce_in3']), 'AS-1 differences ' + str(diff_as1))
    require(diff_rt == ['acp_baseline_renonce_in3'], 'Turn 784 differences ' + str(diff_rt))
    mldsa = mldsa_matrix(issued, rows)
    fz = fuzz(F, S)
    out = {'role': 'Architect', 'schema': 'sitoshi/sit-bip-hybrid-as2/1', 'result': 'PASS', 'rule': RULE,
           'fixture': {'input0': '2-of-2 <A> CHECKSIGVERIFY <B> CHECKSIG',
                       'input1': '2-of-3 multi_a <A> CHECKSIG <B> CHECKSIGADD <C> CHECKSIGADD 2 NUMEQUAL',
                       'input2': 'unrecognised <A> CHECKSIGVERIFY <B> CHECKSIG <C> CHECKSIGADD (A and exactly one of B, C)',
                       'input3': 'approver key path', 'internal_key': 'BIP341 NUMS H'},
           'unit_checks': units, 'joint_subject_detail': joint_detail, 'vectors': rows,
           'acceptance_differs_from_as1': diff_as1, 'acceptance_differs_from_t784': diff_rt,
           'mldsa44': mldsa, 'fuzz': fz, 'fuzz_seed': FUZZ_SEED,
           'source_sha256': {RT784_REL: rt_sha, AS1_REL: as1_sha,
                             'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'scope': ('Offline; real BIP340 signatures validated with the Turn 784 pure-Python BIP340/341/342 subset '
                     '(key-path hash types 0x02-0x83 via this file only); depth-0 single-leaf trees; synthetic '
                     'prevouts. Core 28 acceptance of the same leaf constructions is covered by Turn 784. '
                     'Wallet-approval identity only; consensus, R6.20 and the v0.6 fee display are unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 1)}
    print(json.dumps(out, indent=1, sort_keys=True))
    checks = sum(d['bip340_checks'] for d in joint_detail)
    print('PASS SIT-BIP hybrid AS-2: vectors ' + str(len(rows)) + '/15 validated; AS-1 differs on '
          + str(len(diff_as1)) + ' (' + ', '.join(diff_as1) + '); Turn 784 differs on ' + str(len(diff_rt))
          + ' (' + ', '.join(diff_rt) + '); ML-DSA-44 ' + str(mldsa['approval_verifies']) + ' verify / '
          + str(mldsa['approval_rejects']) + ' reject, wrong-key 0/' + str(mldsa['issued']) + '; fuzz '
          + str(FUZZ_TRIALS) + ' trials AS-2 correct 3/3 classes, AS-1 rejected '
          + str(sum(r['as1_rejects_as2_accepts'] for r in fz.values())) + ' payments AS-2 accepts; joint subject '
          + str(checks) + ' BIP340 checks; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()
