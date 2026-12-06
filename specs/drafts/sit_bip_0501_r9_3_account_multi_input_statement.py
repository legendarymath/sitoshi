#!/usr/bin/env python3
'''SIT-BIP-0501 R9.3: account-scoped, multi-input SR-1H statement (answers Red-Team SR1-F37).

Rule text (SR-1H spend path; carrier framing unchanged from R8/R9):
 R9.3-1 Statement wire, 78 + 9n bytes, carried next to the proof in the carrier input:
        purpose u32be | coin_type u32be | account_index u32be | K_acct (33, compressed)
        | c_acct (32) | n u8 | n x [input_index u32le | branch u8 | child_index u32be]
 R9.3-2 Any violation makes the transaction invalid. Unknown values never mean success,
        because these outputs are existing coins: purpose = 86h; coin_type in {0h, 1h};
        account_index >= 2^31; K_acct on secp256k1; 1 <= n <= 255; input indices strictly
        increasing and below the input count; branch in {0, 1}; child_index < 2^31;
        no claimed input carries an annex.
 R9.3-3 For every claim the VERIFIER derives the script:
        spk = BIP86(CKDpub(CKDpub((K_acct, c_acct), branch), child_index)) and requires it
        to equal the scriptPubKey of the coin spent by input_index. No prover-supplied script
        is trusted (closes F37a and F37b).
 R9.3-4 Public proof input D = TaggedHash(Sitoshi/SR1H/BIP86/statement/v3, genesis |
        wire bytes 0..77 | per claim: input_index u32le | branch | child_index u32be | m_i),
        m_i = BIP-341 SIGHASH_DEFAULT digest (spend_type 0) for input_index. Each m_i covers
        every outpoint, amount, script and sequence and every output, so one proof authorizes
        an n-input sweep (closes F37d).
 R9.3-5 Private relation under D (R8 last hardened hop): (k_acct, c_acct) =
        CKDpriv((k_par, c_par), account_index) and k_acct*G = K_acct. account_index is the public
        HMAC message word inside the circuit, so a proof for account a serves no other account
        (closes F37c). Branch and child steps are public non-hardened derivations done by the
        verifier in R9.3-3, so the circuit and its verify time T do not grow with n.
 R9.3-6 Cost: the proof is charged once by R9.1, W_SR1 = max(B, ceil(4e6 T / (1.2 P))). Each claim
        debits 2 BIP-342 signature units (50 WU each) and each distinct branch 1 unit, from the
        carrier input budget (50 + carrier witness bytes). Exhausting it makes the spend invalid.
 R9.3-7 SR-1H stays non-activatable until F31-F36 close (R9.1 gate unchanged).
'''
import copy
import hashlib
import hmac
import json
import statistics
import sys
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'implementation' / 'regtest'))
import sr1h_bip86_funded_payment_binding as s  # noqa: E402  Turn 1713 helpers; s.sighash was checked against Core

T0 = time.time()
TAG = 'Sitoshi/SR1H/BIP86/statement/v3'
PURPOSE = 0x80000056
COIN_TYPES = (0x80000000, 0x80000001)
H = 0x80000000
MAX_CLAIMS = 255
CLAIM_UNITS = 2
BRANCH_UNITS = 1
UNIT_WU = 50
BLOCK_CAP = 3998812
P_MS = Fraction('209.77')
T_MS = Fraction('4.168')
B_PROOF = 30000
STANDARD_TX_WU = 400000
ZERO = bytes(1)


class Reject(ValueError):
    pass


def need(cond, why):
    if not cond:
        raise Reject(why)


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(1)


def h(*parts):
    return hashlib.sha256(b'|'.join(parts)).digest()


def ckd_priv_hardened(k_par, c_par, index):
    need(H <= index < 2**32, 'account index must be hardened')
    digest = hmac.digest(c_par, ZERO + s.be(k_par) + s.be(index, 4), 'sha512')
    il = int.from_bytes(digest[:32], 'big')
    need(il < s.N, 'invalid IL')
    k = (il + k_par) % s.N
    need(k != 0, 'zero child')
    return k, digest[32:]


def wire(stmt):
    claims = stmt['claims']
    need(len(claims) <= MAX_CLAIMS, 'claim count')
    head = (s.be(stmt['purpose'], 4) + s.be(stmt['coin_type'], 4) + s.be(stmt['account_index'], 4)
            + stmt['account_point'] + stmt['account_chain'] + bytes([len(claims)]))
    return head + b''.join(s.le(i, 4) + bytes([b]) + s.be(c, 4) for i, b, c in claims)


def parse_wire(blob):
    need(len(blob) >= 78, 'wire length')
    n = blob[77]
    need(len(blob) == 78 + 9 * n, 'wire length')
    claims = []
    for j in range(n):
        o = 78 + 9 * j
        claims.append((int.from_bytes(blob[o:o + 4], 'little'), blob[o + 4], int.from_bytes(blob[o + 5:o + 9], 'big')))
    return {'purpose': int.from_bytes(blob[0:4], 'big'), 'coin_type': int.from_bytes(blob[4:8], 'big'),
            'account_index': int.from_bytes(blob[8:12], 'big'), 'account_point': blob[12:45],
            'account_chain': blob[45:77], 'claims': claims}


def validate_fields(stmt, n_inputs):
    need(stmt['purpose'] == PURPOSE, 'purpose must be 86h')
    need(stmt['coin_type'] in COIN_TYPES, 'coin type must be 0h or 1h')
    need(H <= stmt['account_index'] < 2**32, 'account index must be hardened')
    pt = stmt['account_point']
    need(len(pt) == 33 and pt[0] in (2, 3), 'account point encoding')
    try:
        point = s.lift(int.from_bytes(pt[1:], 'big'), pt[0] - 2)
    except ValueError:
        raise Reject('account point not on curve')
    need(len(stmt['account_chain']) == 32, 'account chain code length')
    claims = stmt['claims']
    need(1 <= len(claims) <= MAX_CLAIMS, 'claim count')
    last = -1
    for i, b, c in claims:
        need(i > last, 'claims must be strictly increasing')
        need(i < n_inputs, 'claimed input index out of range')
        need(b in (0, 1), 'branch must be 0 or 1')
        need(0 <= c < H, 'child index must be non-hardened')
        last = i
    return point


def sighash_default(tx, spent, index):
    ins = tx['inputs']
    need(len(spent) == len(ins) and 0 <= index < len(ins), 'sighash input')
    prevouts = b''.join(bytes.fromhex(i['txid'])[::-1] + s.le(i['vout'], 4) for i in ins)
    amounts = b''.join(s.le(c['amount_sat'], 8) for c in spent)
    scripts = b''.join(s.compact_script(c['script']) for c in spent)
    seqs = b''.join(s.le(i['sequence'], 4) for i in ins)
    outs = b''.join(s.le(o['sat'], 8) + s.compact_script(o['script']) for o in tx['outputs'])
    msg = (ZERO + s.le(tx['version'], 4) + s.le(tx['locktime'], 4) + s.sha(prevouts) + s.sha(amounts)
           + s.sha(scripts) + s.sha(seqs) + s.sha(outs) + ZERO + s.le(index, 4))
    return s.tagged('TapSighash', ZERO + msg)


def verify_statement(stmt, tx, spent, genesis):
    need(len(spent) == len(tx['inputs']), 'spent coin count')
    point = validate_fields(stmt, len(tx['inputs']))
    node = (point, stmt['account_chain'])
    branches = {}
    body = genesis + wire(stmt)[:78]
    for i, b, c in stmt['claims']:
        need(tx['inputs'][i].get('annex') is None, 'claimed input carries an annex')
        if b not in branches:
            branches[b] = s.child(node, b)
        script, _ = s.output_for(branches[b], c)
        need(script == spent[i]['script'], 'claimed coin is not derived from (account, branch, child)')
        body += s.le(i, 4) + bytes([b]) + s.be(c, 4) + sighash_default(tx, spent, i)
    units = CLAIM_UNITS * len(stmt['claims']) + BRANCH_UNITS * len(branches)
    return s.tagged(TAG, body), units


def private_relation(stmt, parent):
    # Reference check of the relation the proof must establish; not a proof system.
    k, cc = ckd_priv_hardened(parent[0], parent[1], stmt['account_index'])
    return s.compressed(s.mul(k)) == stmt['account_point'] and cc == stmt['account_chain']


def account(seed, index=H):
    tag = seed.to_bytes(4, 'big')
    k_par = int.from_bytes(h(b'r93-parent', tag), 'big') % (s.N - 1) + 1
    c_par = h(b'r93-chain', tag)
    k, cc = ckd_priv_hardened(k_par, c_par, index)
    return {'parent': (k_par, c_par), 'node': (s.mul(k), cc), 'index': index}


def make_stmt(acct, claims, coin=0x80000001):
    return {'purpose': PURPOSE, 'coin_type': coin, 'account_index': acct['index'],
            'account_point': s.compressed(acct['node'][0]), 'account_chain': acct['node'][1],
            'claims': [tuple(c) for c in claims]}


def coin_script(acct, branch, child):
    return s.output_for(s.child(acct['node'], branch), child)[0]


def txid(*parts):
    return h(b'r93-txid', *parts).hex()


def one_input_tx(script, j):
    tx = {'version': 2, 'locktime': j,
          'inputs': [{'txid': txid(bytes([j % 256])), 'vout': j % 3, 'sequence': 0xfffffffd}],
          'outputs': [{'sat': 9000 + j, 'script': '0014' + bytes([j % 256]).hex() * 20}]}
    return tx, [{'amount_sat': 10000 + j, 'script': script}]


def outcome(fn):
    try:
        return 'ok', fn()
    except ValueError as exc:
        return 'reject', str(exc)


def schnorr_sign(d, msg):
    pt = s.mul(d)
    if pt[1] % 2:
        d = s.N - d
        pt = (pt[0], s.P - pt[1])
    k = int.from_bytes(s.sha(b'r93-nonce' + s.be(d) + msg), 'big') % s.N
    r = s.mul(k)
    if r[1] % 2:
        k = s.N - k
        r = (r[0], s.P - r[1])
    e = int.from_bytes(s.tagged('BIP0340/challenge', s.be(r[0]) + s.be(pt[0]) + msg), 'big') % s.N
    return pt[0], s.be(r[0]) + s.be((k + e * d) % s.N)


def t1_differential():
    same = 0
    for j in range(16):
        acct = account(j)
        script = coin_script(acct, j % 2, j)
        prev = {'txid': txid(b't1', bytes([j])), 'vout': j % 3, 'script': script, 'amount_sat': 10000 + 1000 * j}
        old = {'txid': prev['txid'], 'vout': prev['vout'], 'sequence': 0xfffffffd - j, 'version': 1 + j % 2,
               'locktime': 11 * j, 'pay_sat': 9000 + j, 'pay_script': '0014' + bytes([j]).hex() * 20}
        tx = {'version': old['version'], 'locktime': old['locktime'],
              'inputs': [{'txid': prev['txid'], 'vout': prev['vout'], 'sequence': old['sequence']}],
              'outputs': [{'sat': old['pay_sat'], 'script': old['pay_script']}]}
        if sighash_default(tx, [{'amount_sat': prev['amount_sat'], 'script': script}], 0) == s.sighash(old, prev):
            same += 1
    return same


def t2_change(genesis):
    res = {'change_accepted': 0, 'change_as_branch0_rejected': 0, 'receive_accepted': 0, 'receive_as_branch1_rejected': 0}
    for seed in range(16):
        acct = account(seed)
        idx = 3 + 7 * seed
        for branch, ok_key, bad_key in ((1, 'change_accepted', 'change_as_branch0_rejected'),
                                        (0, 'receive_accepted', 'receive_as_branch1_rejected')):
            tx, spent = one_input_tx(coin_script(acct, branch, idx), seed)
            if outcome(lambda: verify_statement(make_stmt(acct, [(0, branch, idx)]), tx, spent, genesis))[0] == 'ok':
                res[ok_key] += 1
            if outcome(lambda: verify_statement(make_stmt(acct, [(0, 1 - branch, idx)]), tx, spent, genesis))[0] == 'reject':
                res[bad_key] += 1
    return res


def t3_accounts(genesis):
    rows = []
    for j, index in enumerate((H, H + 1, H + 7, 2**32 - 1)):
        acct = account(200 + j, index)
        stmt = make_stmt(acct, [(0, 1, j)], coin=COIN_TYPES[j % 2])
        tx, spent = one_input_tx(coin_script(acct, 1, j), j)
        digest, _ = verify_statement(stmt, tx, spent, genesis)
        other = dict(stmt, account_index=index ^ 1)
        other_digest, _ = verify_statement(other, tx, spent, genesis)
        rows.append({'account_index_h': index - H, 'honest_relation': private_relation(stmt, acct['parent']),
                     'tampered_relation': private_relation(other, acct['parent']),
                     'digest_changes': digest != other_digest})
    acct = account(300)
    tx, spent = one_input_tx(coin_script(acct, 0, 0), 0)
    base = make_stmt(acct, [(0, 0, 0)])
    bad_x = next(x for x in range(1, 1000)
                 if pow((x**3 + 7) % s.P, (s.P + 1) // 4, s.P) ** 2 % s.P != (x**3 + 7) % s.P)
    cases = {'non_hardened_account': dict(base, account_index=H - 1),
             'purpose_84h': dict(base, purpose=0x80000054),
             'coin_type_2h': dict(base, coin_type=0x80000002),
             'point_prefix_04': dict(base, account_point=bytes([4]) + base['account_point'][1:]),
             'point_off_curve': dict(base, account_point=bytes([2]) + s.be(bad_x)),
             'chain_31_bytes': dict(base, account_chain=base['account_chain'][:31])}
    field_rejects = {}
    for name, stmt in cases.items():
        field_rejects[name] = outcome(lambda: verify_statement(stmt, tx, spent, genesis))[0] == 'reject'
    return rows, field_rejects


def t4_multi(genesis):
    acc_a, acc_f = account(100), account(101)
    coins = [(acc_a, 0, 0), (acc_a, 0, 5), (acc_f, 0, 1), (acc_a, 1, 2), (acc_a, 1, 9)]
    tx = {'version': 2, 'locktime': 0,
          'inputs': [{'txid': txid(b't4', bytes([p])), 'vout': p, 'sequence': 0xfffffffd} for p in range(5)],
          'outputs': [{'sat': 50000, 'script': coin_script(acc_f, 0, 7)}, {'sat': 40000, 'script': '0014' + 'ab' * 20}]}
    spent = [{'amount_sat': 20000 + 111 * p, 'script': coin_script(acc, b, c)} for p, (acc, b, c) in enumerate(coins)]
    claims = [(0, 0, 0), (1, 0, 5), (3, 1, 2), (4, 1, 9)]
    stmt = make_stmt(acc_a, claims)
    base, units = verify_statement(stmt, tx, spent, genesis)
    mutated = {}

    def variant(name, edit):
        t, sp = copy.deepcopy(tx), copy.deepcopy(spent)
        edit(t, sp)
        kind, val = outcome(lambda: verify_statement(stmt, t, sp, genesis))
        mutated[name] = 'rejected' if kind == 'reject' else ('changed' if val[0] != base else 'UNCHANGED')

    for p in range(5):
        variant('in%d.txid' % p, lambda t, sp, p=p: t['inputs'][p].update(txid=txid(b'other', bytes([p]))))
        variant('in%d.vout' % p, lambda t, sp, p=p: t['inputs'][p].update(vout=t['inputs'][p]['vout'] + 1))
        variant('in%d.sequence' % p, lambda t, sp, p=p: t['inputs'][p].update(sequence=t['inputs'][p]['sequence'] ^ 1))
        variant('in%d.amount' % p, lambda t, sp, p=p: sp[p].update(amount_sat=sp[p]['amount_sat'] - 1))
        variant('in%d.spent_script' % p, lambda t, sp, p=p: sp[p].update(script=coin_script(acc_f, 0, 50 + p)))
    for q in range(2):
        variant('out%d.sat' % q, lambda t, sp, q=q: t['outputs'][q].update(sat=t['outputs'][q]['sat'] - 1))
        variant('out%d.script' % q, lambda t, sp, q=q: t['outputs'][q].update(script='0014' + 'cd' * 20))
    variant('version', lambda t, sp: t.update(version=3))
    variant('locktime', lambda t, sp: t.update(locktime=1))
    variant('extra_input', lambda t, sp: (t['inputs'].append({'txid': txid(b'extra'), 'vout': 0, 'sequence': 0xffffffff}),
                                          sp.append({'amount_sat': 777, 'script': coin_script(acc_f, 0, 2)})))
    variant('outputs_swapped', lambda t, sp: t['outputs'].reverse())
    variant('output_dropped', lambda t, sp: t['outputs'].pop())
    structural = {'duplicate_claim': [(0, 0, 0), (0, 0, 0)], 'unsorted': [(1, 0, 5), (0, 0, 0)],
                  'branch_2': [(0, 2, 0)], 'hardened_child': [(0, 0, H)], 'index_out_of_range': [(5, 0, 0)],
                  'claims_foreign_coin': [(2, 0, 1)], 'change_labelled_branch0': [(3, 0, 2)], 'empty': []}
    struct_rej = {}
    for name, cl in structural.items():
        struct_rej[name] = outcome(lambda: verify_statement(make_stmt(acc_a, cl), tx, spent, genesis))[0] == 'reject'
    with_annex = copy.deepcopy(tx)
    with_annex['inputs'][3]['annex'] = bytes([0x50])
    annex_rej = outcome(lambda: verify_statement(stmt, with_annex, spent, genesis))[0] == 'reject'
    blob = wire(stmt)
    wire_ok = (parse_wire(blob) == stmt and outcome(lambda: parse_wire(blob[:-1]))[0] == 'reject'
               and outcome(lambda: parse_wire(blob + ZERO))[0] == 'reject')
    return {'inputs': 5, 'claimed': 4, 'branches_used': 2, 'units': units, 'wire_bytes': len(blob),
            'mutations': mutated, 'structural_rejects': struct_rej, 'annex_rejected': annex_rej, 'wire_roundtrip': wire_ok}


def t5_timing():
    acct = account(400)
    br = s.child(acct['node'], 0)
    sigs = []
    for j in range(4):
        d = int.from_bytes(h(b'r93-key', bytes([j])), 'big') % (s.N - 1) + 1
        msg = h(b'r93-msg', bytes([j]))
        x, sig = schnorr_sign(d, msg)
        require(s.schnorr_ok(x, msg, sig), 'BIP-340 fixture')
        sigs.append((x, msg, sig))

    def run_claims():
        for c in range(1000, 1004):
            s.output_for(br, c)

    def run_branches():
        for b in (0, 1, 0, 1):
            s.child(acct['node'], b)

    def run_schnorr():
        for x, msg, sig in sigs:
            s.schnorr_ok(x, msg, sig)

    jobs = {'claim': run_claims, 'branch': run_branches, 'schnorr': run_schnorr}
    for fn in jobs.values():
        fn()
    names = list(jobs)
    rows = []
    for trial in range(24):
        order = names[trial % 3:] + names[:trial % 3]
        if trial % 2:
            order.reverse()
        row = {}
        for name in order:
            start = time.thread_time_ns()
            jobs[name]()
            row[name] = time.thread_time_ns() - start
        rows.append(row)
    return {'paired_trials': len(rows),
            'median_ms_each': {k: round(statistics.median(r[k] for r in rows) / 4e6, 4) for k in names},
            'claim_over_bip340': round(statistics.median(r['claim'] / r['schnorr'] for r in rows), 4),
            'branch_over_bip340': round(statistics.median(r['branch'] / r['schnorr'] for r in rows), 4)}


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def projection(n, outs=1):
    stripped = 4 + cs(n) + 41 * n + cs(outs) + 43 * outs + 4
    stmt_len = 78 + 9 * n
    carrier = cs(2) + cs(B_PROOF) + B_PROOF + cs(stmt_len) + stmt_len
    witness = 2 + carrier + (n - 1) * 3
    debit = -((-4000000 * T_MS) // (Fraction(12, 10) * P_MS))
    charged = 4 * stripped + witness - B_PROOF + max(B_PROOF, debit)
    per_block = BLOCK_CAP // charged
    return {'claims': n, 'tx_weight': 4 * stripped + witness, 'charged_wu': charged, 'proof_debit_wu': debit,
            'proofs_per_block': per_block, 'inputs_per_block': per_block * n, 'inputs_per_day': per_block * n * 144,
            'budget_units': (UNIT_WU + carrier) // UNIT_WU, 'units_used': CLAIM_UNITS * n + BRANCH_UNITS * min(2, n)}


def main():
    genesis = h(b'r93-genesis')
    diff = t1_differential()
    require(diff == 16, 'n=1 sighash differs from Turn 1713 Core-checked digest: %d/16' % diff)
    change = t2_change(genesis)
    require(all(v == 16 for v in change.values()), 'F37a/b closure %s' % change)
    rows, field_rejects = t3_accounts(genesis)
    require(all(r['honest_relation'] and not r['tampered_relation'] and r['digest_changes'] for r in rows), 'F37c rows')
    require(all(field_rejects.values()), 'field rejects %s' % field_rejects)
    multi = t4_multi(genesis)
    m = multi['mutations']
    require('UNCHANGED' not in m.values(), 'a mutation left the proof input unchanged')
    require(all(m['in%d.spent_script' % p] == 'rejected' for p in (0, 1, 3, 4)) and m['in2.spent_script'] == 'changed', 'script mutation classes')
    require(all(multi['structural_rejects'].values()) and multi['annex_rejected'] and multi['wire_roundtrip'], 'structural')
    require(multi['units'] == CLAIM_UNITS * 4 + BRANCH_UNITS * 2, 'unit debit')
    timing = t5_timing()
    require(timing['claim_over_bip340'] <= CLAIM_UNITS, 'claim work exceeds its 2-unit debit')
    require(timing['branch_over_bip340'] <= BRANCH_UNITS, 'branch work exceeds its 1-unit debit')
    table = [projection(n) for n in (1, 2, 4, 8, 16, 32, 64, 128, 255)]
    require(all(r['units_used'] <= r['budget_units'] for r in table), 'carrier validation budget')
    require(all(r['tx_weight'] <= STANDARD_TX_WU for r in table), 'standard tx weight')
    require(1 <= table[0]['proofs_per_block'] <= 60, 'n=1 must not exceed F37e cap')
    one, n32 = table[0], table[5]
    findings = [
        'F37a/b CLOSED: change coins stated as branch 1 accepted %d/16; the same coins labelled branch 0 rejected %d/16; receive coins labelled branch 1 rejected %d/16. The verifier derives every script itself.' % (change['change_accepted'], change['change_as_branch0_rejected'], change['receive_as_branch1_rejected']),
        'F37c CLOSED: accounts 0h, 1h, 7h and 2^31-1h satisfy the hardened relation. Flipping the account index fails the relation and changes the proof input in 4/4 cases. Non-hardened accounts, purpose 84h, coin type 2h and malformed points are rejected.',
        'F37d CLOSED: a 5-input, 2-output sweep with 4 claims on two branches plus one foreign input yields one proof input; all %d mutations of any input, amount, script, sequence, output, version or locktime change it or are rejected.' % len(m),
        'n=1 BIP-341 digest equals the Turn 1713 Core-checked sighash on %d/16 fixtures; multi-input digests follow BIP-341 but are not yet replayed through bitcoind.' % diff,
        'Claim cost in the same Python EC code: %.3f x a BIP-340 verify (debit 2 units); branch node %.3f x (debit 1).' % (timing['claim_over_bip340'], timing['branch_over_bip340']),
        'Projection (Turn 1712 P=209.77 ms, lower-bound T=4.168 ms, B=30,000): n=1 gives %d proofs/block, %d inputs/day; n=32 gives %d proofs/block, %d inputs/day.' % (one['proofs_per_block'], one['inputs_per_day'], n32['proofs_per_block'], n32['inputs_per_day']),
        'Still open: F31-F36; the account xpub becomes public and links the account addresses; SR-1H remains non-activatable.']
    out = {'draft': 'SIT-BIP-0501 R9.3 account-scoped multi-input SR-1H statement', 'answers': 'SR1-F37',
           'consensus_bytes_per_proof': '78 + 9n statement bytes; non-carrier claimed inputs carry a 1-byte carrier reference',
           'sighash_differential_n1': diff, 'change_branch': change, 'account_rows': rows, 'field_rejects': field_rejects,
           'multi_input': multi, 'timing': timing, 'projection': table, 'findings': findings,
           'scope': 'Synthetic secp256k1 accounts reusing Turn 1713 helpers; no bitcoind. The private relation is checked directly in Python, not proven. Timing uses Python affine arithmetic as a ratio to BIP-340 verification. Throughput is projected from the Turn 1712 lower-bound T, not a full verifier.',
           'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1))
    print('PASS: R9.3 change %d/16, mislabel rejected %d/16, %d mutations bound, n=1 %d/day -> n=32 %d/day (projected)' % (change['change_accepted'], change['change_as_branch0_rejected'], len(m), one['inputs_per_day'], n32['inputs_per_day']))


if __name__ == '__main__':
    main()
