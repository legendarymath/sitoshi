'''SIT-BIP hybrid archive rule AS-4: AS-3 plus the mined outputs, so a SIGHASH_NONE approval cannot follow a redirect.

Turn 803 (AS-3) names the approver's inputs by outpoint and keeps every (approver key, hash type,
BIP341 message) triple. It drops the txid, which a co-signer or a keyless scriptSig change can alter
(Turn 791). Turn 801 (Red-Team) showed what dropping the txid costs. When the approver signs
SIGHASH_NONE or ANYONECANPAY|NONE, the BIP341 message omits the outputs, so a co-signer can validly
re-sign the payment to a different destination and the subject does not change. Turn 801's candidate
AS-2c restores a scriptSig-free digest of version, outpoints, sequences, outputs and locktime. That
also voids an ANYONECANPAY approval when another party adds an input, which the approver's hash type
allowed.

AS-4 adds only the outputs: S4 = SHA256(LABEL || S3 || u32(n_out) || SHA256(outputs)), with outputs
serialized as in BIP341 sha_outputs (u64 amount || compact size || scriptPubKey). Every BIP341
message already commits version and locktime. Under DEFAULT, ALL and ANYONECANPAY|ALL the message
already commits the outputs, so AS-4 accepts and rejects exactly what AS-3 does. Under NONE, SINGLE
and their ANYONECANPAY forms, AS-4 also pins the outputs that were mined.

Checks (offline; consensus validity by the Turn 791/801 ECDSA and BIP340 subsets):
1. AS-4 equals AS-3 on all 11 Turn 803 vectors (DEFAULT/ALL/ANYONECANPAY|ALL);
2. Turn 801's 10 variants over 24 seeded mixed Taproot+P2PKH payments: AS-3 accepts none_redirect,
   AS-4 rejects it and otherwise matches AS-3; AS-2c from the audit file is reported alongside;
3. two ANYONECANPAY vectors per payment: an input prepended (AS-4 accepts, AS-2c rejects) and an
   input prepended with redirected outputs under ANYONECANPAY|NONE (AS-4 rejects);
4. ML-DSA-44 approvals over AS-4 subjects, with wrong-key controls.
Wallet-approval identity only; consensus, R6.20 and v0.6 are unchanged.
'''
import hashlib
import importlib.util
import json
import random
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AS3_REL = 'specs/drafts/sit_bip_hybrid_as3_outpoint_subject.py'
AS2_REL = 'specs/drafts/sit_bip_hybrid_as2_message_subject.py'
RT784_REL = 'implementation/redteam/hybrid_approval_leaf_cosigner_rewitness_audit.py'
RT791_REL = 'implementation/redteam/hybrid_approval_legacy_txid_malleation_audit.py'
RT801_REL = 'implementation/redteam/hybrid_approval_as2_txid_scope_audit.py'
VERIFY_CMD = 'python3 specs/drafts/sit_bip_hybrid_as4_output_subject.py'
LABEL = b'Sitoshi/AS-4/approval-subject/v1' + bytes([0])
TRIALS = 12
SEED = 804
FEE = 20000
RULE = ('AS-4. A detached PQ approval of a Taproot spend signs S4 = SHA256(LABEL4 || S3 || u32(n_out) || '
        'SHA256(for each output in order: u64(amount) || compact(len spk) || spk)), where S3 is the Turn 803 '
        'AS-3 subject computed unchanged (owned outpoints in byte order, script, amount, path, and every '
        '(approver key, hash type, TapSighash) triple). All AS-3 refusals carry over. The approval omits only '
        'scriptSigs, witnesses, input indices, and the inputs and sequences of other parties; under '
        'SIGHASH_DEFAULT/ALL the triple already fixes all of these except scriptSigs and witnesses. A wallet '
        'finds the confirmation by the spend of its outpoints and checks S4 against the mined outputs.')

as3 = None
r801 = None


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


def sha(b):
    return hashlib.sha256(b).digest()


def compact(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    return bytes([0xfe]) + n.to_bytes(4, 'little')


def outputs_commit(tx):
    body = b''.join(v.to_bytes(8, 'little') + compact(len(s)) + s for v, s in tx['vout'])
    return len(tx['vout']).to_bytes(4, 'little') + sha(body)


def as4_from(s3, tx):
    if s3 is None:
        return None
    return sha(LABEL + s3 + outputs_commit(tx))


def turn803_replay():
    F = as3.build_five()
    own5, vec5, _, _ = as3.five_vectors(F)
    own_acp, vec_acp = as3.acp_vectors(F)
    rows = {}
    for own, vectors in ((own5, vec5), (own_acp, vec_acp)):
        for v in vectors:
            b3 = as3.as3_or_none(v['base'], v['bsp'], own)
            v3 = as3.as3_or_none(v['var'], v['vrec'], own)
            g3 = as3.eq(b3, v3)
            g4 = as3.eq(as4_from(b3, v['base']), as4_from(v3, v['var']))
            require(g3 == v['exp'][1], v['name'] + ': AS-3 verdict drifted from Turn 803')
            require(g4 == g3, v['name'] + ': AS-4 ' + str(g4) + ' vs AS-3 ' + str(g3))
            rows[v['name']] = g4
    require(len(rows) == 11, 'Turn 803 vector count ' + str(len(rows)))
    return rows


def expected():
    pairs = r801.PAIRS
    row = {k: True for k, _ in pairs}
    row.update(alice_all=False, redirected_copy=False)
    as3_row = dict(row, acp_input_prepended=True, acpn_prepended_redirect=True)
    as4_row = dict(row, none_redirect=False, acp_input_prepended=True, acpn_prepended_redirect=False)
    as2c_row = dict(r801.expected()['as2c_core_digest'], acp_input_prepended=False, acpn_prepended_redirect=False)
    return {'as3': as3_row, 'as4': as4_row, 'as2c': as2c_row}


def trial(kind, rng, nht):
    T, M = r801.T, r801.M
    N, G = T.N, T.G
    a, db = rng.randrange(1, N), rng.randrange(1, N)
    fx = r801.keypath(a) if kind == 'key' else r801.scriptpath(a)
    ops = [(rng.randbytes(32), rng.randrange(4)) for _ in range(3)]
    require(len(set(ops)) == 3, 'duplicate outpoint')
    amts = [rng.randrange(30000, 10 ** 9) for _ in range(3)]
    pay = bytes([0x51, 0x20]) + rng.randbytes(32)
    alt = bytes([0x51, 0x20]) + rng.randbytes(32)
    txs, spent, _ = r801.build(fx, db, ops[:2], amts[:2], pay, alt, nht)
    own_op = {as3.op_bytes(txs['joint']['vin'][0]): (fx['pk'],)}
    s3, s4, s2c = {}, {}, {}
    for k, x in txs.items():
        s3[k] = as3.as3_or_none(x, spent, own_op)
        s4[k] = as4_from(s3[k], x)
        s2c[k] = r801.subject('as2c_core_digest', x, spent, {0: (fx['pk'],)})
    for b in ('joint', 'none_joint'):
        require(s3[b] is not None and s2c[b] is not None, kind + ': no subject on ' + b)
    tbl = {}
    for name, d in (('as3', s3), ('as4', s4), ('as2c', s2c)):
        tbl[name] = {k: d[k] is not None and d[k] == d[b] for k, b in r801.PAIRS}
    cases = [(k, s4[b], s4[k]) for k, b in r801.PAIRS]

    pb = T.pmul(G, db)
    pub = bytes([2 + (pb[1] & 1)]) + T.xb(pb)
    b_spk = bytes([0x76, 0xa9, 0x14]) + r801.hash160(pub)[0] + bytes([0x88, 0xac])
    require(spent[1][1] == b_spk, 'P2PKH script differs from the Turn 801 fixture')
    A, B, C = [(o[0], o[1], 0xfffffffd) for o in ops]
    spA, spB, spC = spent[0], spent[1], (amts[2], b_spk)
    value = amts[0] + amts[1] - FEE

    def make(vin, sp, out, aidx, ht, aux, tag):
        tx = {'version': 2, 'locktime': 0, 'vin': vin, 'vout': [(value, out)],
              'wit': [[] for _ in vin], 'ss': [b''] * len(vin)}
        m = as3.as2.sigmsg(tx, aidx, sp, ht, fx['leaf'])
        sig = T.sign(fx['d'], m, T.aux(aux)) + bytes([ht])
        tx['wit'][aidx] = [sig] + list(fx['tail'])
        rs = {}
        for i in range(len(vin)):
            if i != aidx:
                r, s = M.ecdsa_sign(db, M.legacy_sighash(tx, i, b_spk), tag + bytes([i]))
                tx['ss'][i] = M.script_sig(M.der(r, s), pub)
                rs[i] = (r, s)
        ok = T.verify(fx['pk'], as3.as2.sigmsg(tx, aidx, sp, ht, fx['leaf']), sig[:64])
        ok = ok and all(M.ecdsa_verify(pb, M.legacy_sighash(tx, i, b_spk), r, s) for i, (r, s) in rs.items())
        require(ok, 'ANYONECANPAY fixture failed validation')
        return tx, sig

    for name, ht, out_var in (('acp_input_prepended', 0x81, pay), ('acpn_prepended_redirect', 0x82, alt)):
        base, sb = make([A, B], [spA, spB], pay, 0, ht, 41, b'acp-base')
        var, sv = make([C, A, B], [spC, spA, spB], out_var, 1, ht, 41, b'acp-var')
        require(sb == sv, name + ': ANYONECANPAY signature must not depend on the index or the other inputs')
        own = {as3.op_bytes(A): (fx['pk'],)}
        b3 = as3.as3_or_none(base, [spA, spB], own)
        v3 = as3.as3_or_none(var, [spC, spA, spB], own)
        b4, v4 = as4_from(b3, base), as4_from(v3, var)
        b2 = r801.subject('as2c_core_digest', base, [spA, spB], {0: (fx['pk'],)})
        v2 = r801.subject('as2c_core_digest', var, [spC, spA, spB], {1: (fx['pk'],)})
        require(b3 is not None and b2 is not None, name + ': no subject on base')
        tbl['as3'][name] = v3 is not None and v3 == b3
        tbl['as4'][name] = v4 is not None and v4 == b4
        tbl['as2c'][name] = v2 is not None and v2 == b2
        cases.append((name, b4, v4))
    return tbl, cases


def run_trials(exp):
    rng = random.Random(SEED)
    counts = {r: {k: 0 for k in exp[r]} for r in exp}
    nht_count = {'0x02': 0, '0x82': 0}
    mcases = []
    n = 0
    for kind in ('key', 'script'):
        for t in range(TRIALS):
            nht = 0x02 if t % 2 == 0 else 0x82
            nht_count['0x%02x' % nht] += 1
            tbl, cases = trial(kind, rng, nht)
            require(tbl == exp, kind + ' trial ' + str(t) + ': ' + json.dumps(tbl, sort_keys=True))
            for r in tbl:
                for k, v in tbl[r].items():
                    counts[r][k] += int(v)
            if t == 0:
                mcases.extend((kind + ':' + c[0],) + tuple(c[1:]) for c in cases)
            n += 1
    return counts, nht_count, mcases, n


def mldsa(cases, exp4):
    import oqs
    out, wrong, sig_len = {}, 0, 0
    with oqs.Signature('ML-DSA-44') as s, oqs.Signature('ML-DSA-44') as o:
        pk = s.generate_keypair()
        pko = o.generate_keypair()
        for name, sb, sv in cases:
            sig = s.sign(sb)
            sig_len = len(sig)
            ok = sv is not None and bool(s.verify(sv, sig, pk))
            require(ok == exp4[name.split(':')[1]], 'ML-DSA approval ' + name)
            wrong += int(bool(s.verify(sb, sig, pko)))
            out[name] = ok
    require(wrong == 0, 'wrong-key approval verified')
    require(sig_len == 2420, 'ML-DSA-44 signature bytes ' + str(sig_len))
    return {'issued': len(out), 'approval_verifies': sum(out.values()),
            'approval_rejects': len(out) - sum(out.values()), 'wrong_key_verifies': wrong,
            'signature_bytes': sig_len}


def main():
    global as3, r801
    t0 = time.monotonic()
    as3, as3_sha = load(AS3_REL, 'as3_for_as4')
    as3.rt, rt_sha = load(RT784_REL, 'rt784_for_as4')
    as3.as2, as2_sha = load(AS2_REL, 'as2_for_as4')
    as3.rt791, rt791_sha = load(RT791_REL, 'rt791_for_as4')
    as3.as2.rt = as3.TxidShim(as3.rt, as3.rt791.txid2)
    require(as3.rt.bip340_vector0(), 'BIP340 vector 0')
    spk = bytes([0x51, 0x20]) + bytes(range(32))
    require(as3.rt.ser_script(spk) == compact(len(spk)) + spk, 'output framing differs from Turn 784 serializer')
    r801, r801_sha = load(RT801_REL, 'rt801_for_as4')
    replay = turn803_replay()
    exp = expected()

    def strip(d):
        return {k: v for k, v in d.items() if not k.startswith('acp')}
    require(strip(exp['as4']) == strip(exp['as2c']), 'AS-4 and AS-2c expectations on Turn 801 pairs')
    counts, nht_count, mcases, n = run_trials(exp)
    ml = mldsa(mcases, exp['as4'])
    diff_as3 = sorted(k for k in exp['as4'] if exp['as4'][k] != exp['as3'][k])
    diff_as2c = sorted(k for k in exp['as4'] if exp['as4'][k] != exp['as2c'][k])
    require(diff_as3 == ['acpn_prepended_redirect', 'none_redirect'], 'AS-3 differences ' + str(diff_as3))
    require(diff_as2c == ['acp_input_prepended'], 'AS-2c differences ' + str(diff_as2c))
    out = {'role': 'Architect', 'schema': 'sitoshi/sit-bip-hybrid-as4/1', 'result': 'PASS', 'rule': RULE,
           'replaces': 'AS-3 (Turn 803)', 'finding_closed': 'Turn 801 F3 (SIGHASH_NONE redirect after txid removal)',
           'turn803_replay_11': replay, 'expected_equal_to_base': exp, 'accept_counts': counts, 'payments': n,
           'none_hash_types': nht_count, 'as4_differs_from_as3_on': diff_as3,
           'as4_differs_from_as2c_on': diff_as2c, 'mldsa44': ml, 'seed': SEED,
           'source_sha256': {AS3_REL: as3_sha, AS2_REL: as2_sha, RT784_REL: rt_sha, RT791_REL: rt791_sha,
                             RT801_REL: r801_sha,
                             'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'scope': ('Offline; BIP340 and legacy ECDSA checked with the Turn 784/791/801 subsets; Taproot key '
                     'path or single pk leaf plus legacy P2PKH co-signer inputs; approver hash types DEFAULT, '
                     'ALL, NONE, ANYONECANPAY|ALL, ANYONECANPAY|NONE. SINGLE is covered by the rule text only. '
                     'Wallet-approval identity only; consensus, R6.20 and v0.6 unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 1)}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS SIT-BIP hybrid AS-4: Turn 803 replay 11/11 equal to AS-3; ' + str(n) + ' payments x 10 pairs; '
          + 'none_redirect AS-3 ' + str(counts['as3']['none_redirect']) + '/' + str(n) + ', AS-4 '
          + str(counts['as4']['none_redirect']) + '/' + str(n) + '; acp_input_prepended AS-4 '
          + str(counts['as4']['acp_input_prepended']) + '/' + str(n) + ', AS-2c '
          + str(counts['as2c']['acp_input_prepended']) + '/' + str(n) + '; acpn_prepended_redirect AS-4 '
          + str(counts['as4']['acpn_prepended_redirect']) + '/' + str(n) + '; AS-4 = AS-2c on all 8 Turn 801 pairs; '
          + 'ML-DSA-44 ' + str(ml['approval_verifies']) + ' verify / ' + str(ml['approval_rejects'])
          + ' reject, wrong-key 0/' + str(ml['issued']) + '; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()
