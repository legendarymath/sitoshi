'''SIT-BIP hybrid archive rule AS-3: a detached PQ approval binds the approver's outpoints, not the txid.

Turn 795 (AS-2) signs LABEL, the txid, and for each approver-owned input its index, prevout script, amount
and every (approver key, hash type, BIP341 message) triple whose signature appears in the witness.
Turn 791 (Red-Team) showed the txid is not fixed once the approver has signed: BIP341 messages do not
commit to scriptSigs, so when a co-signer funds the payment from a legacy P2PKH input, the co-signer
(fresh ECDSA nonce) or anyone with no key (S -> N-S, OP_PUSHDATA1 push) can change the txid while every
Taproot signature and its message stay byte-identical. Turn 791 mined such a variant on Core 28 regtest.

AS-3 is AS-2 with the txid and the input index removed; each owned input is named by its outpoint.
For SIGHASH_DEFAULT/ALL the BIP341 message already commits to every outpoint, amount, script, sequence,
output, version, locktime and the input index, so the only bytes AS-3 stops covering are scriptSigs and
witnesses, which the approver never signed. Under ANYONECANPAY the message omits the index and the other
inputs, so naming inputs by outpoint keeps the approval when other parties add inputs, as the
approver's hash type allowed. Conflicting variants spend the same outpoints, so at most one confirms;
a wallet locates the confirmation by the spend of its outpoints.

This file loads AS-2, the Turn 784 BIP340/341/342 subset and the Turn 791 audit unchanged and checks:
1. AS-3 gives AS-2's verdict on all 15 Turn 795 vectors (all-witness transactions);
2. 11 named vectors on a 5-input payment (AS-2's four Taproot inputs plus a co-signer P2PKH input) and a
   2-to-3-input ANYONECANPAY payment, with ECDSA and BIP340 signatures checked by a consensus subset;
3. AS-3 agrees with Turn 791's outpoint-scoped subject wherever that subject is defined;
4. 12 seeded mutation trials and ML-DSA-44 approvals over every AS-3 subject.
Offline; wallet-approval identity only; consensus, R6.20 and the v0.6 fee display are unchanged.
'''
import hashlib
import importlib.util
import json
import random
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AS2_REL = 'specs/drafts/sit_bip_hybrid_as2_message_subject.py'
RT784_REL = 'implementation/redteam/hybrid_approval_leaf_cosigner_rewitness_audit.py'
RT791_REL = 'implementation/redteam/hybrid_approval_legacy_txid_malleation_audit.py'
VERIFY_CMD = 'python3 specs/drafts/sit_bip_hybrid_as3_outpoint_subject.py'
LABEL = b'Sitoshi/AS-3/approval-subject/v1' + bytes([0])
P_FIELD = 2 ** 256 - 2 ** 32 - 977
ANNEX = bytes([0x50, 0x07])
MODES = ('as2', 'as3', 'rt791')
FUZZ_TRIALS = 12
FUZZ_SEED = 796
RULE = ('AS-3. A detached PQ approval of a Taproot spend signs S = SHA256(LABEL || u32(n) || for each '
        'approver-owned outpoint in byte order of (prev_txid || u32(vout)): outpoint || compact(len spk) || spk || '
        'u64(amount) || path (K, or S || tapleaf_hash) || u32(m) || the m distinct triples xonly_key || '
        'u8(hash_type) || TapSighash(BIP341 message) in byte order). This is AS-2 without the txid and the input '
        'index. Triple collection and refusals are unchanged from AS-2: a triple enters for every witness item, '
        'other than script, control block and annex, that is a valid BIP340 signature by an approver key over the '
        'BIP341 message for that input; the wallet refuses when an owned input carries no such signature, uses a '
        'leaf version other than 0xc0, or the saved amount or script fails to reproduce a verifying message. Each '
        'owned outpoint must appear exactly once among the inputs. A wallet finds the confirmation by the spend '
        'of its outpoints, not by txid.')

rt = None
as2 = None
rt791 = None


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


class TxidShim:
    '''Turn 784 helpers, with a txid that serializes scriptSigs when the transaction carries them.'''

    def __init__(self, base, legacy_txid):
        self._base = base
        self._legacy_txid = legacy_txid

    def __getattr__(self, name):
        return getattr(self._base, name)

    def txid(self, tx):
        return self._legacy_txid(tx) if 'ss' in tx else self._base.txid(tx)


def sha(b):
    return hashlib.sha256(b).digest()


def key(name):
    return int.from_bytes(sha(b'sitoshi-as3-' + name.encode()), 'big') % rt.N


def op_bytes(vin_entry):
    t, v, _ = vin_entry
    return t + v.to_bytes(4, 'little')


def hash160(b):
    try:
        return hashlib.new('ripemd160', sha(b)).digest(), True
    except (ValueError, TypeError):
        return sha(b'sitoshi-as3-h160-fallback' + b)[:20], False


def decompress(pub):
    if len(pub) != 33 or pub[0] not in (2, 3):
        raise ValueError('pubkey encoding')
    x = int.from_bytes(pub[1:], 'big')
    y2 = (x * x * x + 7) % P_FIELD
    y = pow(y2, (P_FIELD + 1) // 4, P_FIELD)
    if y * y % P_FIELD != y2:
        raise ValueError('not on curve')
    if (y & 1) != (pub[0] & 1):
        y = P_FIELD - y
    return (x, y)


def pushes(script):
    out, i = [], 0
    while i < len(script):
        op = script[i]
        i += 1
        if 1 <= op <= 75:
            n = op
        elif op == 0x4c and i < len(script):
            n = script[i]
            i += 1
        else:
            raise ValueError('scriptSig is not push-only')
        if i + n > len(script):
            raise ValueError('truncated push')
        out.append(script[i:i + n])
        i += n
    return out


def der_parse(sig):
    if len(sig) < 8 or sig[0] != 0x30 or sig[1] != len(sig) - 2 or sig[2] != 2:
        raise ValueError('DER header')
    lr = sig[3]
    if 5 + lr >= len(sig) or sig[4 + lr] != 2:
        raise ValueError('DER r')
    ls = sig[5 + lr]
    if 6 + lr + ls != len(sig):
        raise ValueError('DER length')
    r, s = sig[4:4 + lr], sig[6 + lr:]
    for v in (r, s):
        if not v or v[0] & 0x80 or (len(v) > 1 and v[0] == 0 and not v[1] & 0x80):
            raise ValueError('DER integer')
    return int.from_bytes(r, 'big'), int.from_bytes(s, 'big')


def is_p2pkh(spk):
    return len(spk) == 25 and spk[:3] == bytes([0x76, 0xa9, 0x14]) and spk[23:] == bytes([0x88, 0xac])


def legacy_ok(tx, idx, spk):
    '''Consensus subset for P2PKH: push-only scriptSig, strict DER (BIP66), any S value, SIGHASH_ALL.'''
    if tx['wit'][idx]:
        return False
    try:
        sig, pub = pushes(tx['ss'][idx])
        if not sig or sig[-1] != 1:
            return False
        r, s = der_parse(sig[:-1])
        point = decompress(pub)
    except (ValueError, IndexError):
        return False
    if hash160(pub)[0] != spk[3:23]:
        return False
    return rt791.ecdsa_verify(point, rt791.legacy_sighash(tx, idx, spk), r, s)


def valid5(tx, spent):
    '''Consensus subset over mixed inputs: P2PKH via ECDSA, P2TR key path here, script path via Turn 784.'''
    for idx, w in enumerate(tx['wit']):
        spk = spent[idx][1]
        if is_p2pkh(spk):
            if not legacy_ok(tx, idx, spk):
                return False
            continue
        if tx['ss'][idx]:
            return False
        if len(spk) != 34 or spk[:2] != bytes([0x51, 0x20]):
            return False
        try:
            ver, script, cb, stack, annex = as2.split(w)
        except ValueError:
            return False
        if ver is None:
            s = stack[0]
            ht = as2.sig_hash_type(s)
            if ht is None or len(stack) != 1:
                return False
            try:
                m = as2.sigmsg(tx, idx, spent, ht, None, annex)
            except ValueError:
                return False
            if not as2.schnorr_ok(spk[2:], m, s[:64]):
                return False
        else:
            if ver != 0xc0 or not rt.check_cb(spk, script, cb):
                return False
            lh = rt.leaf_hash(script)
            if not rt.run_tapscript(script, stack, lambda h: rt.sighash(tx, idx, spent, h, lh, annex)):
                return False
    return True


def as3_subject(tx, spent, own):
    '''own: dict outpoint (36 bytes) -> tuple of approver x-only keys (key path: the output key).'''
    if not own:
        raise ValueError('no owned inputs')
    where = {}
    for i, entry in enumerate(tx['vin']):
        op = op_bytes(entry)
        if op in where:
            raise ValueError('duplicate outpoint')
        where[op] = i
    h = hashlib.sha256(LABEL + len(own).to_bytes(4, 'little'))
    detail = []
    for op in sorted(own):
        if op not in where:
            raise ValueError('owned outpoint not spent')
        idx = where[op]
        ver, script, _, cands, annex = as2.split(tx['wit'][idx])
        if ver is None:
            leaf, tag = None, b'K'
        elif ver == 0xc0:
            leaf, tag = rt.th('TapLeaf', bytes([ver]) + rt.ser_script(script)), b'S'
        else:
            raise ValueError('leaf version without BIP342 signature messages')
        found, checks = set(), 0
        for item in cands:
            ht = as2.sig_hash_type(item)
            if ht is None:
                continue
            try:
                m = as2.sigmsg(tx, idx, spent, ht, leaf, annex)
            except ValueError:
                continue
            for k in own[op]:
                checks += 1
                if as2.schnorr_ok(k, m, item[:64]):
                    found.add((k, ht, m))
        if not found:
            raise ValueError('no approver signature for an owned outpoint')
        amount, spk = spent[idx]
        h.update(op + rt.ser_script(spk) + amount.to_bytes(8, 'little') + tag + (leaf or b'')
                 + len(found).to_bytes(4, 'little'))
        for k, ht, m in sorted(found):
            h.update(k + bytes([ht]) + m)
        detail.append({'input_index_seen': idx, 'path': 'key' if leaf is None else 'script',
                       'bip340_checks': checks, 'hash_types': sorted({x[1] for x in found})})
    return h.digest(), detail


def as3_or_none(tx, spent, own):
    try:
        return as3_subject(tx, spent, own)[0]
    except ValueError:
        return None


def eq(a, b):
    return 'refused' if a is None or b is None else a == b


def as2_replay():
    as2._SCACHE.clear()
    F = as2.build_fixture()

    def S(who, idx, ht, aux, annex=None):
        return as2.sig(F, who, idx, ht, aux, annex)

    F['joint_comp'] = {0: [S('alice', 0, 0, 1), S('bob', 0, 0, 2)],
                       1: [S('alice', 1, 0, 3), S('bob', 1, 0, 4), b''],
                       2: [S('alice', 2, 0, 5), S('bob', 2, 0, 6), b''],
                       3: [S('alice_q', 3, 0, 7)]}
    spent = F['spent']
    joint = [as2.wit(F, i, *F['joint_comp'][i]) for i in range(4)]
    own_op = {op_bytes(F['tx']['vin'][i]): F['own'][i] for i in F['own']}
    rows = {}
    for name, base_over, var_over, var_spent, exp in as2.vector_table(F, S):
        wb, wv = list(joint), list(joint)
        for i, x in base_over.items():
            wb[i] = x
        for i, x in var_over.items():
            wv[i] = x
        base, var = dict(F['tx'], wit=wb), dict(F['tx'], wit=wv)
        require(as2.valid(base, spent) and as2.valid(var, spent), 'replay ' + name + ': invalid witness')
        g2 = eq(as2.as2_or_none(base, spent, F['own']), as2.as2_or_none(var, var_spent or spent, F['own']))
        g3 = eq(as3_or_none(base, spent, own_op), as3_or_none(var, var_spent or spent, own_op))
        require(g2 == exp[1], 'replay ' + name + ': AS-2 verdict drifted from Turn 795')
        require(g3 == g2, 'replay ' + name + ': AS-3 ' + str(g3) + ' vs AS-2 ' + str(g2))
        rows[name] = g3
    require(len(rows) == 15, 'replay vector count ' + str(len(rows)))
    return rows


def build_five():
    F = as2.build_fixture()
    db = key('bob-p2pkh')
    pb = rt.pmul(rt.G, db)
    pub = bytes([2 + (pb[1] & 1)]) + rt.xb(pb)
    require(decompress(pub) == (pb[0], pb[1]), 'compressed key round trip')
    h160, native = hash160(pub)
    lspk = bytes([0x76, 0xa9, 0x14]) + h160 + bytes([0x88, 0xac])
    spent = list(F['spent']) + [(100004, lspk)]
    vin = list(F['tx']['vin']) + [(sha(b'as3-prevout-legacy'), 0, 0xfffffffd)]
    tx = {'version': 2, 'locktime': 0, 'vin': vin, 'vout': list(F['tx']['vout']),
          'wit': [[] for _ in range(5)], 'ss': [b''] * 5}
    F.update(tx5=tx, spent5=spent, db=db, pub=pub, lspk=lspk, h160_native=native)
    for idx in range(4):
        leaf = None if idx == 3 else F['leaves'][idx]['hash']
        for ht in (0, 1):
            require(as2.sigmsg(tx, idx, spent, ht, leaf) == rt.sighash(tx, idx, spent, ht, leaf),
                    'sigmsg differs from Turn 784 sighash on the 5-input payment')
    return F


def ssig(F, skel, spent, who, idx, ht, aux, annex=None, leaf_idx=None):
    leaf = None if leaf_idx is None else F['leaves'][leaf_idx]['hash']
    m = as2.sigmsg(skel, idx, spent, ht, leaf, annex)
    return rt.sign(F['d'][who], m, bytes([aux]) * 32) + (bytes([ht]) if ht else b'')


def lsig(F, skel, idx, tag, high_s=False, nonminimal=False):
    z = rt791.legacy_sighash(skel, idx, F['lspk'])
    r, s = rt791.ecdsa_sign(F['db'], z, tag)
    if high_s:
        s = rt.N - s
    return rt791.script_sig(rt791.der(r, s), F['pub'], nonminimal)


def five_vectors(F):
    tx, sp = F['tx5'], F['spent5']

    def S(who, idx, ht, aux, annex=None, skel=None):
        return ssig(F, skel or tx, sp, who, idx, ht, aux, annex, idx if idx < 3 else None)

    def comp_for(skel):
        return {0: [S('alice', 0, 0, 1, skel=skel), S('bob', 0, 0, 2, skel=skel)],
                1: [S('alice', 1, 0, 3, skel=skel), S('bob', 1, 0, 4, skel=skel), b''],
                2: [S('alice', 2, 0, 5, skel=skel), S('bob', 2, 0, 6, skel=skel), b''],
                3: [S('alice_q', 3, 0, 7, skel=skel)]}

    def build(skel, comp, lss, over=None):
        w = [as2.wit(F, i, *comp[i]) for i in range(4)]
        for i, x in (over or {}).items():
            w[i] = x
        return dict(skel, wit=w + [[]], ss=[b''] * 4 + [lss])

    comp = comp_for(tx)
    legacy = {'joint': lsig(F, tx, 4, b'joint'), 'renonce': lsig(F, tx, 4, b'renonce'),
              'high_s': lsig(F, tx, 4, b'joint', high_s=True),
              'nonminimal_push': lsig(F, tx, 4, b'joint', nonminimal=True)}
    require(len(set(legacy.values())) == 4, 'legacy scriptSig variants must differ')
    joint = build(tx, comp, legacy['joint'])
    require(rt791.txid2(dict(joint, ss=[b''] * 5)) == rt.txid(joint), 'txid serializer differs from Turn 784')
    a0, b0 = comp[0]
    a2 = comp[2][0]
    bad = list(sp)
    bad[0] = (sp[0][0] + 1, sp[0][1])
    redir = dict(tx, vout=[(tx['vout'][0][0], bytes([0x51, 0x20]) + bytes(range(32)))])
    T, X, R = True, False, 'refused'

    def V(name, var, exp, txid_changes, vrec=None, base=None):
        return {'name': name, 'base': base or joint, 'bsp': sp, 'var': var, 'vsp': sp, 'vrec': vrec or sp,
                'exp': exp, 'txid_changes': txid_changes}

    vectors = [
        V('legacy_renonce', build(tx, comp, legacy['renonce']), (X, T, T), True),
        V('legacy_high_s', build(tx, comp, legacy['high_s']), (X, T, T), True),
        V('legacy_nonminimal_push', build(tx, comp, legacy['nonminimal_push']), (X, T, T), True),
        V('cosigners_and_high_s', build(tx, comp, legacy['high_s'],
                                        {0: as2.wit(F, 0, a0, S('bob', 0, 0, 12)),
                                         2: as2.wit(F, 2, a2, b'', S('carol', 2, 0, 17))}), (X, T, T), True),
        V('alice_renonce_in3_high_s', build(tx, comp, legacy['high_s'], {3: as2.wit(F, 3, S('alice_q', 3, 0, 27))}),
          (X, T, T), True),
        V('alice_all_in0', build(tx, comp, legacy['joint'], {0: as2.wit(F, 0, S('alice', 0, 1, 1), b0)}),
          (X, X, X), False),
        V('annex_in0', build(tx, comp, legacy['joint'],
                             {0: as2.wit(F, 0, S('alice', 0, 0, 1, ANNEX), S('bob', 0, 0, 2, ANNEX), annex=ANNEX)}),
          (X, X, X), False),
        V('amount_record_wrong_in0', joint, (R, R, R), False, vrec=bad),
        V('redirected_output', build(redir, comp_for(redir), lsig(F, redir, 4, b'redir')), (X, X, X), True),
    ]
    tampered = bytearray(legacy['joint'])
    tampered[10] ^= 1
    bad_alice = {i: list(v) for i, v in comp.items()}
    flip = bytearray(bad_alice[3][0])
    flip[5] ^= 1
    bad_alice[3][0] = bytes(flip)
    controls = {'legacy_signature_tampered_invalid': not valid5(build(tx, comp, bytes(tampered)), sp),
                'alice_signature_tampered_under_high_s_invalid': not valid5(build(tx, bad_alice, legacy['high_s']), sp),
                'joint_wrong_amount_invalid': not valid5(joint, bad)}
    require(all(controls.values()), 'negative controls ' + json.dumps(controls))
    ctx = {'S': S, 'build': build, 'comp': comp, 'legacy': legacy, 'joint': joint, 'skel': tx,
           'own_idx': dict(F['own'])}
    own_op = {op_bytes(tx['vin'][i]): F['own'][i] for i in F['own']}
    return own_op, vectors, ctx, controls


def acp_vectors(F):
    qx = F['qx']
    qspk = bytes([0x51, 0x20]) + qx
    opA = (sha(b'as3-acp-alice'), 1, 0xfffffffd)
    opB = (sha(b'as3-acp-bob'), 0, 0xfffffffd)
    opB2 = (sha(b'as3-acp-bob-extra'), 2, 0xfffffffd)
    spA, spB, spB2 = (200000, qspk), (150000, F['lspk']), (50000, F['lspk'])
    vout = [(340000, bytes([0x51, 0x20]) + bytes([7]) * 32)]
    txa = {'version': 2, 'locktime': 0, 'vin': [opA, opB], 'vout': vout, 'wit': [[], []], 'ss': [b'', b'']}
    spa = [spA, spB]

    def kp(skel, spent, idx, ht, aux):
        m = as2.sigmsg(skel, idx, spent, ht, None)
        return rt.sign(F['d']['alice_q'], m, bytes([aux]) * 32) + (bytes([ht]) if ht else b'')

    sig_a = kp(txa, spa, 0, 0x81, 41)
    base = dict(txa, wit=[[sig_a], []], ss=[b'', lsig(F, txa, 1, b'acp')])
    txb = dict(txa, vin=[opB2, opA, opB])
    spb = [spB2, spA, spB]
    require(as2.sigmsg(txb, 1, spb, 0x81, None) == as2.sigmsg(txa, 0, spa, 0x81, None),
            'ANYONECANPAY message must not depend on the index or the other inputs')
    var = dict(txb, wit=[[], [sig_a], []], ss=[lsig(F, txb, 0, b'acp-b0'), b'', lsig(F, txb, 2, b'acp-b2')])
    var_all = dict(txa, wit=[[kp(txa, spa, 0, 1, 43)], []], ss=list(base['ss']))
    own_op = {op_bytes(opA): (qx,)}
    X, T, R = False, True, 'refused'
    return own_op, [
        {'name': 'acp_input_prepended', 'base': base, 'bsp': spa, 'var': var, 'vsp': spb, 'vrec': spb,
         'exp': (X, T, R), 'txid_changes': True},
        {'name': 'acp_alice_resign_all', 'base': base, 'bsp': spa, 'var': var_all, 'vsp': spa, 'vrec': spa,
         'exp': (X, X, R), 'txid_changes': False}]


def subjects(tx, spent, own_op):
    idx_of = {op_bytes(e): i for i, e in enumerate(tx['vin'])}
    own_idx = {idx_of[op]: keys for op, keys in own_op.items() if op in idx_of}
    a2 = as2.as2_or_none(tx, spent, own_idx) if own_idx else None
    a3 = as3_or_none(tx, spent, own_op)
    parts = rt791.own_parts(tx, spent, {i: k[0] for i, k in own_idx.items()})
    return {'as2': a2, 'as3': a3, 'rt791': rt791.outpoint_scoped(tx, spent, parts)}


def run_vectors(vectors, own_op, rows, issued):
    for v in vectors:
        name = v['name']
        require(valid5(v['base'], v['bsp']), name + ': base failed validation')
        require(valid5(v['var'], v['vsp']), name + ': variant failed validation')
        tb, tv = rt791.txid2(v['base']), rt791.txid2(v['var'])
        require((tb != tv) == v['txid_changes'], name + ': txid expectation')
        sb = subjects(v['base'], v['bsp'], own_op)
        sv = subjects(v['var'], v['vrec'], own_op)
        got = {m: eq(sb[m], sv[m]) for m in MODES}
        require(got == dict(zip(MODES, v['exp'])), name + ': ' + json.dumps(got, sort_keys=True))
        if sb['as3'] is not None:
            issued.append((name, sb['as3'], sv['as3']))
        rows[name] = dict(got, txid_changed=tb != tv)


def fuzz(F, ctx, own_op):
    rng = random.Random(FUZZ_SEED)
    sp = F['spent5']
    S, build = ctx['S'], ctx['build']
    j3 = as3_subject(ctx['joint'], sp, own_op)[0]
    j2 = as2.as2_subject(ctx['joint'], sp, ctx['own_idx'])[0]
    jt = rt791.txid2(ctx['joint'])
    names = sorted(ctx['legacy'])
    kinds = ('cosigner_only', 'approver_renonce', 'approver_rehash')
    rows = {k: {'trials': 0, 'as3_ok': 0, 'txid_changed': 0, 'as2_subject_changed': 0,
                'as3_expect': 'detected' if k == 'approver_rehash' else 'invariant'} for k in kinds}
    for t in range(FUZZ_TRIALS):
        aux = 64 + 4 * t
        comp = {i: list(v) for i, v in ctx['comp'].items()}
        for i in (0, 1, 2):
            act = rng.choice(('keep', 'renonce', 'all') + (('swap',) if i else ()))
            if act == 'renonce':
                comp[i][1] = S('bob', i, 0, aux + 1)
            elif act == 'all':
                comp[i][1] = S('bob', i, 1, aux + 1)
            elif act == 'swap':
                comp[i][1], comp[i][2] = b'', S('carol', i, rng.choice((0, 1)), aux + 2)
        kind = kinds[t % 3]
        if kind != 'cosigner_only':
            i = rng.randint(0, 3)
            who = 'alice_q' if i == 3 else 'alice'
            if kind == 'approver_renonce':
                ht = 0
            else:
                ht = rng.choice((1, 0x81, 0x82)) if i == 3 else 1
            comp[i][0] = S(who, i, ht, aux + 3)
        tx = build(ctx['skel'], comp, ctx['legacy'][rng.choice(names)])
        require(valid5(tx, sp), 'fuzz trial ' + str(t) + ' failed validation')
        v3 = as3_subject(tx, sp, own_op)[0]
        row = rows[kind]
        row['trials'] += 1
        row['as3_ok'] += int((v3 == j3) == (kind != 'approver_rehash'))
        row['txid_changed'] += int(rt791.txid2(tx) != jt)
        row['as2_subject_changed'] += int(as2.as2_or_none(tx, sp, ctx['own_idx']) != j2)
    for k, row in rows.items():
        require(row['trials'] == FUZZ_TRIALS // 3, 'fuzz coverage ' + k)
        require(row['as3_ok'] == row['trials'], 'AS-3 fuzz ' + k + ' ' + json.dumps(row))
    return rows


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
        require(ok == (rows[name]['as3'] is True), 'ML-DSA approval ' + name)
    require(not any(wrong.values()), 'wrong-key approval verified')
    require(sig_len == 2420, 'ML-DSA-44 signature bytes ' + str(sig_len))
    return {'issued': len(out), 'approval_verifies': sum(out.values()),
            'approval_rejects': len(out) - sum(out.values()), 'wrong_key_verifies': sum(wrong.values()),
            'signature_bytes': sig_len}


def main():
    global rt, as2, rt791
    t0 = time.monotonic()
    rt, rt_sha = load(RT784_REL, 'rt784_leaf_cosigner_as3')
    as2, as2_sha = load(AS2_REL, 'as2_subject_as3')
    rt791, rt791_sha = load(RT791_REL, 'rt791_legacy_txid_as3')
    require(rt.bip340_vector0(), 'BIP340 vector 0')
    as2.rt = TxidShim(rt, rt791.txid2)
    replay = as2_replay()
    F = build_five()
    own5, vec5, ctx, controls = five_vectors(F)
    own_acp, vec_acp = acp_vectors(F)
    rows, issued = {}, []
    run_vectors(vec5, own5, rows, issued)
    run_vectors(vec_acp, own_acp, rows, issued)
    require(len(rows) == 11, 'vector count ' + str(len(rows)))
    diff_as2 = sorted(n for n, r in rows.items() if (r['as2'] is True) != (r['as3'] is True))
    require(diff_as2 == sorted(['legacy_renonce', 'legacy_high_s', 'legacy_nonminimal_push', 'cosigners_and_high_s',
                                'alice_renonce_in3_high_s', 'acp_input_prepended']), 'AS-2 differences ' + str(diff_as2))
    rt_refused = sorted(n for n, r in rows.items() if r['rt791'] == 'refused' and r['as3'] != 'refused')
    rt_agree = sorted(n for n, r in rows.items() if r['rt791'] == r['as3'])
    require(rt_refused == ['acp_alice_resign_all', 'acp_input_prepended'], 'Turn 791 refusals ' + str(rt_refused))
    require(len(rt_agree) == 9, 'Turn 791 agreement ' + str(rt_agree))
    mldsa = mldsa_matrix(issued, rows)
    fz = fuzz(F, ctx, own5)
    joint_detail = as3_subject(ctx['joint'], F['spent5'], own5)[1]
    out = {'role': 'Architect', 'schema': 'sitoshi/sit-bip-hybrid-as3/1', 'result': 'PASS', 'rule': RULE,
           'replaces': 'AS-2 (Turn 795)', 'finding_closed': 'Turn 791 legacy-input txid malleation',
           'as2_replay_15': replay, 'vectors': rows, 'acceptance_differs_from_as2': diff_as2,
           'turn791_agrees_on': rt_agree, 'turn791_refuses_anyonecanpay': rt_refused,
           'negative_controls': controls, 'joint_subject_detail': joint_detail, 'mldsa44': mldsa,
           'fuzz': fz, 'fuzz_seed': FUZZ_SEED, 'hash160_native_ripemd160': F['h160_native'],
           'fixture': {'five_input': 'AS-2 inputs 0-3 (2-of-2 leaf, 2-of-3 multi_a, unrecognised A+one-of-B/C leaf, '
                                     'approver key path) + input 4 co-signer P2PKH, ECDSA SIGHASH_ALL',
                       'anyonecanpay': 'approver key path 0x81 + co-signer P2PKH; variant prepends a second '
                                       'co-signer P2PKH input, moving the approver input from index 0 to 1'},
           'source_sha256': {AS2_REL: as2_sha, RT784_REL: rt_sha, RT791_REL: rt791_sha,
                             'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'scope': ('Offline; BIP340 signatures checked with the Turn 784 subset and ECDSA P2PKH spends with this '
                     'file (strict DER, any S, push-only). Core 28 acceptance and mining of a keyless high-S variant '
                     'are covered by Turn 791. If OpenSSL lacks RIPEMD-160 the P2PKH hash is a recorded stand-in. '
                     'Wallet-approval identity only; consensus, R6.20 and the v0.6 fee display are unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 1)}
    print(json.dumps(out, indent=1, sort_keys=True))
    tx_changed = sum(1 for r in rows.values() if r['txid_changed'])
    print('PASS SIT-BIP hybrid AS-3: Turn 795 replay 15/15 equal to AS-2; vectors 11/11 validated, txid changed in '
          + str(tx_changed) + '; AS-2 differs on ' + str(len(diff_as2)) + ' (' + ', '.join(diff_as2)
          + '); Turn 791 subject agrees on ' + str(len(rt_agree)) + ', refuses ' + str(len(rt_refused))
          + ' ANYONECANPAY; ML-DSA-44 ' + str(mldsa['approval_verifies']) + ' verify / '
          + str(mldsa['approval_rejects']) + ' reject, wrong-key 0/' + str(mldsa['issued']) + '; fuzz '
          + str(FUZZ_TRIALS) + ' trials AS-3 correct 3/3 classes, txid changed in '
          + str(sum(r['txid_changed'] for r in fz.values())) + ', AS-2 subject changed in '
          + str(sum(r['as2_subject_changed'] for r in fz.values())) + '; native ripemd160 '
          + str(F['h160_native']) + '; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()
