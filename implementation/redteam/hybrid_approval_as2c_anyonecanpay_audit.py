'''Red-Team: the AS-2c patch proposed in Turn 801 over-commits. Any third party can void an
ANYONECANPAY approval by adding its own input, and AS-2 minus txid certifies a keyless
SIGHASH_SINGLE change redirect.

Turn 801 replaced the AS-2 txid with a scriptSig-free core digest of version, outpoints,
sequences, outputs and locktime. Under SIGHASH_DEFAULT and SIGHASH_ALL that digest adds nothing:
the BIP341 message already commits every field it covers. Under ANYONECANPAY|ALL (0x81) it
commits inputs that the approver deliberately left open, so anyone holding any Taproot coin can
append or prepend an input (a fee bump), get the payment mined with the approved outputs and the
approver signature byte-identical, and void the approval. AS-2 also commits u32(index), which an
ANYONECANPAY message does not, so a prepended input voids even AS-2 minus txid. Under
ANYONECANPAY|SINGLE (0x83) the opposite failure appears: with no key at all, anyone can redirect
the change output, and AS-2 minus txid still matches.

Candidate AS-2r: no txid, no index; each owned input keyed by its outpoint and sorted; approver
signatures admitted only with hash types 0x00, 0x01 and 0x81; any other approver hash type makes
the wallet refuse to issue or match a subject.

Checks: a per-field mutation lemma (which fields change the BIP341 message and which change the
core digest), 24 seeded ACP/SINGLE fixtures (12 key path, 12 script path) with a third-party
Taproot input, and a 12-payment replay of the Turn 801 mixed Taproot/P2PKH variants. Offline;
wallet-approval identity only; no funds at risk; consensus, R6.20 and v0.6 are unchanged.
'''
import hashlib
import importlib.util
import json
import random
import time
from pathlib import Path

import oqs

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R801_REL = 'implementation/redteam/hybrid_approval_as2_txid_scope_audit.py'
AS2_REL = 'specs/drafts/sit_bip_hybrid_as2_message_subject.py'
VERIFY_CMD = 'python3 implementation/redteam/hybrid_approval_as2c_anyonecanpay_audit.py'
SEED = 803
ACP_TRIALS = 12
REPLAY_TRIALS = 6
LEMMA_TRIALS = 8
FEE = 20000
SEQ = 0xfffffffd
LABEL_R = b'Sitoshi/redteam-AS-2r/approval-subject/v1' + bytes([0])
AS2R_HASH_TYPES = (0x00, 0x01, 0x81)
FIELDS = ('version', 'locktime', 'own_outpoint', 'own_sequence', 'own_amount', 'other_outpoint',
          'other_sequence', 'other_amount', 'other_spk', 'add_input', 'reorder_others', 'output_value',
          'output_script', 'add_output', 'scriptsig')
MSG_81 = {'version', 'locktime', 'own_outpoint', 'own_sequence', 'own_amount', 'output_value', 'output_script',
          'add_output'}
CORE = {'version', 'locktime', 'own_outpoint', 'own_sequence', 'other_outpoint', 'other_sequence', 'add_input',
        'reorder_others', 'output_value', 'output_script', 'add_output'}
ACP_PAIRS = (('acp_append', 'acp_base'), ('acp_prepend', 'acp_base'), ('acp_alice_all', 'acp_base'),
             ('acp_redirect_invalid', 'acp_base'), ('single_change_redirect', 'single_base'),
             ('single_append_pair', 'single_base'))
DEFAULT_PAIRS = ('bob_renonce', 'high_s', 'nonminimal_push', 'alice_renonce', 'alice_all', 'redirected_copy')
EXP_R = {'bob_renonce': True, 'high_s': True, 'nonminimal_push': True, 'alice_renonce': True,
         'alice_all': False, 'redirected_copy': False, 'none_high_s': 'refused', 'none_redirect': 'refused'}


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load(rel, name):
    path = ROOT / rel
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(path.read_bytes()).hexdigest()


R, R801_SHA = load(R801_REL, 'r801_audit')
T, AS2, N, G = R.T, R.AS2, R.N, R.G
AS2_SHA = hashlib.sha256((ROOT / AS2_REL).read_bytes()).hexdigest()
RULES = tuple(R.RULES) + ('as2r',)


def mk(vin, vout, wit):
    return {'version': 2, 'locktime': 0, 'vin': list(vin), 'vout': list(vout), 'wit': [list(w) for w in wit],
            'ss': [b''] * len(vin)}


def as2r_subject(tx, spent, own):
    if not own:
        raise ValueError('no owned inputs')
    entries = []
    for idx in sorted(own):
        if not 0 <= idx < len(tx['vin']):
            raise ValueError('own index out of range')
        ver, script, _, cands, annex = AS2.split(tx['wit'][idx])
        if ver is None:
            leaf, tag = None, b'K'
        elif ver == AS2.TAPSCRIPT:
            leaf, tag = T.th('TapLeaf', bytes([ver]) + T.ser_script(script)), b'S'
        else:
            raise ValueError('leaf version')
        found = set()
        for item in cands:
            ht = AS2.sig_hash_type(item)
            if ht is None:
                continue
            try:
                m = AS2.sigmsg(tx, idx, spent, ht, leaf, annex)
            except ValueError:
                continue
            for k in own[idx]:
                if AS2.schnorr_ok(k, m, item[:64]):
                    if ht not in AS2R_HASH_TYPES:
                        raise ValueError('approver hash type outside AS-2r scope')
                    found.add((k, ht, m))
        if not found:
            raise ValueError('no approver signature')
        t, v, _ = tx['vin'][idx]
        amount, spk = spent[idx]
        e = (t + v.to_bytes(4, 'little') + T.ser_script(spk) + amount.to_bytes(8, 'little') + tag + (leaf or b'')
             + len(found).to_bytes(4, 'little') + b''.join(k + bytes([ht]) + m for k, ht, m in sorted(found)))
        entries.append(e)
    entries.sort()
    body = len(entries).to_bytes(4, 'little') + b''.join(len(e).to_bytes(4, 'little') + e for e in entries)
    return hashlib.sha256(LABEL_R + body).digest()


def as2r_or_none(tx, spent, own):
    AS2.rt = T
    try:
        return as2r_subject(tx, spent, own)
    except ValueError:
        return None


def subjects(tx, spent, own):
    out = {r: R.subject(r, tx, spent, own) for r in R.RULES}
    out['as2r'] = as2r_or_none(tx, spent, own)
    return out


def compare(subj, pairs):
    tbl = {}
    for r in RULES:
        row = {}
        for k, b in pairs:
            sb = subj[b][r]
            row[k] = 'refused' if sb is None else subj[k][r] == sb
        tbl[r] = row
    return tbl


def sign_alice(fx, tx, idx, spent, ht, aux):
    AS2.rt = T
    m = AS2.sigmsg(tx, idx, spent, ht, fx['leaf'])
    s = T.sign(fx['d'], m, T.aux(aux))
    require(T.verify(fx['pk'], m, s), 'alice BIP340 self-check')
    return s + (bytes([ht]) if ht else b'')


def sign_carol(cfx, tx, idx, spent, aux):
    AS2.rt = T
    m = AS2.sigmsg(tx, idx, spent, 0, None)
    s = T.sign(cfx['d'], m, T.aux(aux))
    require(T.verify(cfx['pk'], m, s), 'carol BIP340 self-check')
    return s


def sig_ok(tx, spent, idx, pk, leaf):
    AS2.rt = T
    s = tx['wit'][idx][0]
    ht = AS2.sig_hash_type(s)
    if ht is None:
        return False
    try:
        m = AS2.sigmsg(tx, idx, spent, ht, leaf)
    except ValueError:
        return False
    return bool(T.verify(pk, m, s[:64]))


def build_acp(fx, cfx, opA, opC, amtA, amtC, spks):
    pay, alt, change, attacker, carol_out = spks
    inA, inC = (opA[0], opA[1], SEQ), (opC[0], opC[1], SEQ)
    sA, sC = (amtA, fx['spk']), (amtC, cfx['spk'])
    tail = list(fx['tail'])
    v = {}
    out1 = [(amtA - FEE, pay)]
    base = mk([inA], out1, [[]])
    s81 = sign_alice(fx, base, 0, [sA], 0x81, 11)
    s01 = sign_alice(fx, base, 0, [sA], 0x01, 12)
    v['acp_base'] = (mk([inA], out1, [[s81] + tail]), [sA], 0, None)
    v['acp_alice_all'] = (mk([inA], out1, [[s01] + tail]), [sA], 0, None)
    v['acp_redirect_invalid'] = (mk([inA], [(amtA - FEE, alt)], [[s81] + tail]), [sA], 0, None)
    app = mk([inA, inC], out1, [[s81] + tail, []])
    app['wit'][1] = [sign_carol(cfx, app, 1, [sA, sC], 13)]
    v['acp_append'] = (app, [sA, sC], 0, 1)
    pre = mk([inC, inA], out1, [[], [s81] + tail])
    pre['wit'][0] = [sign_carol(cfx, pre, 0, [sC, sA], 14)]
    v['acp_prepend'] = (pre, [sC, sA], 1, 0)
    pay_amt = amtA // 2
    chg_amt = amtA - pay_amt - FEE
    out2 = [(pay_amt, pay), (chg_amt, change)]
    sbase = mk([inA], out2, [[]])
    s83 = sign_alice(fx, sbase, 0, [sA], 0x83, 15)
    v['single_base'] = (mk([inA], out2, [[s83] + tail]), [sA], 0, None)
    v['single_change_redirect'] = (mk([inA], [(pay_amt, pay), (chg_amt, attacker)], [[s83] + tail]), [sA], 0, None)
    sap = mk([inA, inC], out2 + [(amtC - FEE, carol_out)], [[s83] + tail, []])
    sap['wit'][1] = [sign_carol(cfx, sap, 1, [sA, sC], 16)]
    v['single_append_pair'] = (sap, [sA, sC], 0, 1)
    return v


def valid_variant(x, fx, cfx):
    tx, sp, ai, ci = x
    ok = sig_ok(tx, sp, ai, fx['pk'], fx['leaf'])
    if ci is not None:
        ok = ok and sig_ok(tx, sp, ci, cfx['pk'], None)
    return ok


def expected_acp():
    F = False

    def row(app, pre, sr, sap):
        return {'acp_append': app, 'acp_prepend': pre, 'acp_alice_all': F, 'acp_redirect_invalid': F,
                'single_change_redirect': sr, 'single_append_pair': sap}
    return {'as2_reference_code': row(F, F, F, F), 'as2_rule_text': row(F, F, F, F),
            'as2_minus_txid': row(True, F, True, True), 'as2c_core_digest': row(F, F, F, F),
            'as2r': row(True, True, 'refused', 'refused')}


def lemma(rng):
    AS2.rt = T
    fx = R.keypath(rng.randrange(1, N))
    rb = rng.randbytes

    def tspk():
        return bytes([0x51, 0x20]) + rb(32)
    vin = [(rb(32), 0, SEQ), (rb(32), 1, SEQ), (rb(32), 2, SEQ)]
    spent = [(rng.randrange(10 ** 5, 10 ** 8), fx['spk']), (rng.randrange(10 ** 5, 10 ** 8), tspk()),
             (rng.randrange(10 ** 5, 10 ** 8), tspk())]
    vout = [(rng.randrange(10 ** 4, 10 ** 5), tspk()), (rng.randrange(10 ** 4, 10 ** 5), tspk())]
    base = mk(vin, vout, [[], [], []])

    def mut(name):
        tx = mk(vin, vout, [[], [], []])
        sp = list(spent)
        if name == 'version':
            tx['version'] = 3
        elif name == 'locktime':
            tx['locktime'] = 1
        elif name == 'own_outpoint':
            tx['vin'][0] = (rb(32), 0, SEQ)
        elif name == 'own_sequence':
            tx['vin'][0] = (vin[0][0], 0, SEQ + 1)
        elif name == 'own_amount':
            sp[0] = (spent[0][0] + 1, spent[0][1])
        elif name == 'other_outpoint':
            tx['vin'][1] = (rb(32), 1, SEQ)
        elif name == 'other_sequence':
            tx['vin'][1] = (vin[1][0], 1, SEQ + 1)
        elif name == 'other_amount':
            sp[1] = (spent[1][0] + 1, spent[1][1])
        elif name == 'other_spk':
            sp[1] = (spent[1][0], tspk())
        elif name == 'add_input':
            tx['vin'].append((rb(32), 3, SEQ))
            sp.append((50000, tspk()))
            tx['wit'].append([])
            tx['ss'].append(b'')
        elif name == 'reorder_others':
            tx['vin'][1], tx['vin'][2] = vin[2], vin[1]
            sp[1], sp[2] = spent[2], spent[1]
        elif name == 'output_value':
            tx['vout'][0] = (vout[0][0] + 1, vout[0][1])
        elif name == 'output_script':
            tx['vout'][0] = (vout[0][0], tspk())
        elif name == 'add_output':
            tx['vout'].append((1000, tspk()))
        elif name == 'scriptsig':
            tx['ss'][1] = bytes([1, 2])
        else:
            raise SystemExit('FAIL: unknown field ' + name)
        return tx, sp

    rows = {}
    for f in FIELDS:
        tx, sp = mut(f)
        row = {'msg_0x%02x' % ht: AS2.sigmsg(tx, 0, sp, ht) != AS2.sigmsg(base, 0, spent, ht)
               for ht in (0x00, 0x01, 0x81)}
        row['core'] = R.core_digest(tx) != R.core_digest(base)
        row['txid'] = R.M.txid2(tx) != R.M.txid2(base)
        rows[f] = row
    return rows


def lemma_expected(f):
    return {'msg_0x00': f != 'scriptsig', 'msg_0x01': f != 'scriptsig', 'msg_0x81': f in MSG_81,
            'core': f in CORE, 'txid': f in CORE or f == 'scriptsig'}


def mldsa(subj):
    keys = ('acp_append', 'acp_prepend', 'acp_alice_all', 'acp_redirect_invalid')
    with oqs.Signature('ML-DSA-44') as s, oqs.Signature('ML-DSA-44') as o:
        pk = s.generate_keypair()
        pko = o.generate_keypair()
        out = {}
        wrong = 0
        sig_len = 0
        for r in ('as2r', 'as2c_core_digest'):
            b = subj['acp_base'][r]
            sig = s.sign(b)
            sig_len = len(sig)
            out[r] = {k: subj[k][r] is not None and bool(s.verify(subj[k][r], sig, pk)) for k in keys}
            wrong += int(bool(s.verify(b, sig, pko)))
    return out, wrong, sig_len


def main():
    t0 = time.monotonic()
    require(T.bip340_vector0(), 'BIP340 vector 0')
    rng = random.Random(SEED)

    gaps = {'0x00': set(), '0x01': set(), '0x81': set()}
    for i in range(LEMMA_TRIALS):
        rows = lemma(rng)
        for f in FIELDS:
            require(rows[f] == lemma_expected(f), 'lemma ' + f + ' ' + json.dumps(rows[f], sort_keys=True))
            for ht in gaps:
                if rows[f]['core'] and not rows[f]['msg_' + ht]:
                    gaps[ht].add(f)
    require(not gaps['0x00'] and not gaps['0x01'], 'DEFAULT/ALL message misses a core field')
    require(gaps['0x81'] == CORE - MSG_81, 'ACP|ALL gap ' + str(sorted(gaps['0x81'])))

    exp_acp = expected_acp()
    acp_counts = {r: {k: 0 for k, _ in ACP_PAIRS} for r in RULES}
    acp_trials, named = {}, {}
    for kind in ('key', 'script'):
        ok = 0
        for t in range(ACP_TRIALS):
            a, c = rng.randrange(1, N), rng.randrange(1, N)
            require(a != c, 'same key')
            fx = R.keypath(a) if kind == 'key' else R.scriptpath(a)
            cfx = R.keypath(c)
            opA = (rng.randbytes(32), rng.randrange(4))
            opC = (rng.randbytes(32), rng.randrange(4))
            amtA = rng.randrange(10 ** 5, 10 ** 9)
            amtC = rng.randrange(40000, 10 ** 7)
            spks = [bytes([0x51, 0x20]) + rng.randbytes(32) for _ in range(5)]
            v = build_acp(fx, cfx, opA, opC, amtA, amtC, spks)
            valid = {k: valid_variant(x, fx, cfx) for k, x in v.items()}
            require(valid == {k: k != 'acp_redirect_invalid' for k in v}, 'validity ' + json.dumps(valid, sort_keys=True))
            AS2.rt = T
            for k, b, ht in (('acp_append', 'acp_base', 0x81), ('acp_prepend', 'acp_base', 0x81),
                             ('single_change_redirect', 'single_base', 0x83),
                             ('single_append_pair', 'single_base', 0x83)):
                tx, sp, ai, _ = v[k]
                btx, bsp, bai, _ = v[b]
                require(tx['wit'][ai] == btx['wit'][bai], k + ': approver witness changed')
                require(AS2.sigmsg(tx, ai, sp, ht, fx['leaf']) == AS2.sigmsg(btx, bai, bsp, ht, fx['leaf']),
                        k + ': approver BIP341 message changed')
            txids = {k: R.M.txid2(x[0]) for k, x in v.items()}
            require(len({txids[k] for k in ('acp_base', 'acp_append', 'acp_prepend')}) == 3, 'acp txids')
            require(len({txids[k] for k in ('single_base', 'single_change_redirect', 'single_append_pair')}) == 3,
                    'single txids')
            subj = {k: subjects(x[0], x[1], {x[2]: (fx['pk'],)}) for k, x in v.items()}
            require(subj['acp_base']['as2r'] is not None, 'AS-2r refused ACP|ALL base')
            require(subj['single_base']['as2r'] is None, 'AS-2r issued a subject for ACP|SINGLE')
            tbl = compare(subj, ACP_PAIRS)
            require(tbl == exp_acp, kind + ' acp trial ' + str(t) + ': ' + json.dumps(tbl, sort_keys=True))
            for r in RULES:
                for k, _ in ACP_PAIRS:
                    if tbl[r][k] is True:
                        acp_counts[r][k] += 1
            ok += 1
            if t == 0:
                approvals, wrong, sig_len = mldsa(subj)
                require(approvals['as2r'] == {'acp_append': True, 'acp_prepend': True, 'acp_alice_all': False,
                                              'acp_redirect_invalid': False}, 'ML-DSA AS-2r ' + json.dumps(approvals))
                require(not any(approvals['as2c_core_digest'].values()), 'ML-DSA AS-2c ' + json.dumps(approvals))
                require(wrong == 0, 'wrong-key approval verified')
                require(sig_len == 2420, 'ML-DSA-44 signature bytes ' + str(sig_len))
                named[kind] = {'core_txids': txids, 'mldsa44_approvals': approvals,
                               'mldsa44_wrong_key_verifies': wrong, 'mldsa44_signature_bytes': sig_len}
        acp_trials[kind] = {'trials': ACP_TRIALS, 'matched_expected_table': ok}

    replay = {}
    agree = 0
    for kind in ('key', 'script'):
        ok = 0
        for t in range(REPLAY_TRIALS):
            a, db = rng.randrange(1, N), rng.randrange(1, N)
            fx = R.keypath(a) if kind == 'key' else R.scriptpath(a)
            ops = [(rng.randbytes(32), rng.randrange(4)) for _ in range(2)]
            require(ops[0] != ops[1], 'duplicate outpoint')
            amts = [rng.randrange(30000, 10 ** 9) for _ in range(2)]
            pay, alt = bytes([0x51, 0x20]) + rng.randbytes(32), bytes([0x51, 0x20]) + rng.randbytes(32)
            nht = 0x02 if t % 2 == 0 else 0x82
            tbl801, subj, txs, spent = R.run_trial(fx, db, ops, amts, pay, alt, nht)[:4]
            require(tbl801 == R.expected(), 'Turn 801 table drifted')
            for k, x in txs.items():
                subj[k]['as2r'] = as2r_or_none(x, spent, {0: (fx['pk'],)})
            tbl = compare(subj, R.PAIRS)
            require(tbl['as2r'] == EXP_R, kind + ' replay ' + str(t) + ': ' + json.dumps(tbl['as2r'], sort_keys=True))
            same = all(tbl['as2r'][k] == tbl['as2c_core_digest'][k] for k in DEFAULT_PAIRS)
            require(same, 'AS-2r and AS-2c disagree on a DEFAULT/ALL variant')
            agree += 1
            ok += 1
        replay[kind] = {'trials': REPLAY_TRIALS, 'matched_expected_table': ok}

    n_acp = 2 * ACP_TRIALS
    out = {'role': 'Red-Team', 'schema': 'sitoshi/redteam-as2c-anyonecanpay/1', 'result': 'PASS', 'seed': SEED,
           'lemma': {'trials': LEMMA_TRIALS, 'fields': list(FIELDS),
                     'core_fields_missing_from_message': {k: sorted(s) for k, s in gaps.items()}},
           'acp_single': {'trials': acp_trials, 'expected': exp_acp, 'accept_counts': acp_counts},
           'replay_turn801': {'trials': replay, 'as2r_row': EXP_R, 'as2r_equals_as2c_on_default_all': agree},
           'named_fixtures': named,
           'findings': [
               'F1: under DEFAULT/ALL the BIP341 message changes for every field the Turn 801 core digest covers '
               '(lemma gap empty), so AS-2c adds no protection there.',
               'F2: under ANYONECANPAY|ALL the core digest commits other outpoints, other sequences, input count '
               'and input order, which the approver left open; any third party adding its own Taproot input voids '
               'AS-2c on a valid payment that pays exactly the approved outputs.',
               'F3: AS-2 hashes u32(index); a prepended third-party input voids AS-2 even with the txid deleted.',
               'F4: under ANYONECANPAY|SINGLE AS-2 minus txid matches a keyless redirect of the change output, so '
               'SINGLE and NONE approver hash types cannot be admitted by a txid-free subject.'],
           'candidate_rule': ('AS-2r: S = SHA256(LABEL || u32(n) || sorted by outpoint, length-prefixed: outpoint || '
                              'compact spk || u64 amount || path tag || tapleaf || u32(m) || sorted triples xonly || '
                              'hash_type || TapSighash). No txid, no index. Approver signatures only with hash types '
                              '0x00, 0x01, 0x81; any other approver hash type: refuse to issue or match.'),
           'lift_condition': ('Architect revises AS-2 to drop the txid and u32(index), key owned inputs by outpoint, '
                              'and restrict approver hash types to 0x00/0x01/0x81 (or an equivalent rule); adds a '
                              'mixed Taproot/P2PKH vector and an ACP|ALL third-party append/prepend vector; this '
                              'audit and the Turn 801 audit replay green against the revised draft.'),
           'retraction': 'Turn 801 lift option 1 (adopt AS-2c) is withdrawn; its option 2 (restrict hash types, drop txid) stands, refined here.',
           'source_sha256': {R801_REL: R801_SHA, AS2_REL: AS2_SHA,
                             'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'scope': ('Offline; Taproot key path or single pk leaf plus one third-party Taproot key-path input for '
                     'ACP/SINGLE fixtures, and the Turn 801 Taproot+P2PKH fixtures for the replay; no annex; '
                     'fee and relay policy not modelled. Wallet-approval identity only; no funds at risk; '
                     'consensus, R6.20 and v0.6 unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 2)}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS Red-Team AS-2c ANYONECANPAY: lemma ' + str(LEMMA_TRIALS) + 'x' + str(len(FIELDS))
          + ' fields, DEFAULT/ALL gap 0, ACP|ALL gap ' + str(len(gaps['0x81'])) + ' ' + str(sorted(gaps['0x81']))
          + '; ' + str(n_acp) + ' ACP/SINGLE fixtures: AS-2c accepts append/prepend '
          + str(acp_counts['as2c_core_digest']['acp_append']) + '/' + str(acp_counts['as2c_core_digest']['acp_prepend'])
          + ', AS-2 minus txid ' + str(acp_counts['as2_minus_txid']['acp_append']) + '/'
          + str(acp_counts['as2_minus_txid']['acp_prepend']) + ', AS-2r ' + str(acp_counts['as2r']['acp_append'])
          + '/' + str(acp_counts['as2r']['acp_prepend']) + '; keyless SINGLE change redirect matched by AS-2 minus txid '
          + str(acp_counts['as2_minus_txid']['single_change_redirect']) + '/' + str(n_acp)
          + ', AS-2r refuses SINGLE; Turn 801 replay ' + str(agree) + ' payments AS-2r = AS-2c on DEFAULT/ALL, '
          + 'NONE refused; ML-DSA-44 2420 B, wrong-key 0; ' + str(out['wall_seconds']) + 's')


if __name__ == '__main__':
    main()
