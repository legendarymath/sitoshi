#!/usr/bin/env python3
'''SIT-BIP-0102 v0.6 freeze: RB7R plus an absolute-fee submission guard (AC).

The v0.6 fee display rule is sigma-ws-imd + RB1-RB6 + RB7, all byte-unchanged, evaluated on a stable readback from
the broadcast endpoint (RB7R, Turn 747). This file adds one wallet-side rule and replays two open inputs against it.

  AC  Before submission the signer decodes the signed replacement, sums its inputs from its own confirmed-prevout
      record and its outputs from the transaction, and submits only if every input is a known prevout, no input
      repeats, the fee is non-negative, a quote was shown, and the fee is <= that quote. Submission uses
      maxfeerate=0: Turn 744 found no integer sat/kvB setting that admits exactly 11,771 sat and refuses 11,772 sat
      on a 2,354 vB sweep, so the cap is enforced by AC and not by Core's rate check.

  Replay 1 (Red-Team Turn 745): the payee's 1,000,000 sat child carrying a 103-byte OP_RETURN, admitted by a
      coordinator running -datacarriersize=200 and refused by a default receiver. RB6 on the coordinator prices it;
      RB7 on the coordinator withholds (foreign descendant); RB7R on the receiver sees no child and shows the
      no-child quote, which the receiver admits.
  Replay 2 (Benchmarker Turn 746): the receiver restarts with and without its saved mempool, then the parent and
      the own child are re-sent. RB7R must quote only when the receiver holds the original and exactly the
      journaled child.

Freeze: no further readback rules for v0.6. Pricing children this wallet did not sign is deferred to v0.7.
Fee display and wallet submission only. No consensus change; R5.4, R8 and R9.1 unchanged.
'''
import hashlib
import importlib.util
import json
import os
import shutil
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_0102_v06_rb7r_ac_freeze.py'
FREEZE = 'specs/drafts/sit_bip_0102_v06_sigma_readback_freeze.py'
WSIMD = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
RB6 = 'specs/drafts/sit_bip_0102_v06_rb6_descendant_delta.py'
RB7 = 'specs/drafts/sit_bip_0102_v06_rb7_own_descendant_journal.py'
RB7R = 'specs/drafts/sit_bip_0102_v06_rb7r_receiver_readback.py'
BASE = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
PINNED = {
    FREEZE: 'cac053d90b8bc585c22748b1a0a0a6754bd31d71f0e4001d2a91593a3d6e1064',
    WSIMD: '442af78a4b774cc80448c764d90b0a5b543fa62ccff9b4462339d70cb9b8513f',
    RB6: '4b6ad5ed9afb9f4432dbe23b622f1b3114938ba4a0b07365e54aeebc50e26ecd',
    RB7: 'c4678bdea3c965c259c9d8a1fa33ceb9665a2bc5d36f73866a84879318c42a71',
    RB7R: 'b98e448d596cba878d3cdfee993c376023ddcd294dde226ea7a00f4c5bb66d73',
}
UTXO_BTC = 0.5
UTXO_SAT = 50_000_000
PAY_SAT = 100_000
ORIG_KVB = 2000
PKG_KVB = 10000
CHILD_FEE = 1_000_000
SHARED = 2
GROW = 6
I_MAX = 1000
OPRET = bytes.fromhex('6a4c64') + bytes(range(100))
T0 = time.time()


def fail(msg):
    print('FAIL SIT-BIP-0102 v0.6 RB7R+AC freeze: ' + json.dumps(msg, default=str)[:1500])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def sha(rel):
    p = ROOT / rel
    require(p.is_file(), 'missing ' + rel)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(rel, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---- rule AC ----
def ac(ins, outs, prevouts, cap):
    '''Rule AC. ins: list of (txid, vout); outs: output values in sat; cap: shown quote or None.
    Returns (fee or None, decision). Only decision == submit allows sendrawtransaction(hex, 0).'''
    if len(set(ins)) != len(ins):
        return None, 'duplicate_input'
    if any(k not in prevouts for k in ins):
        return None, 'unknown_prevout'
    fee = sum(prevouts[k] for k in ins) - sum(outs)
    if fee < 0:
        return fee, 'negative_fee'
    if cap is None:
        return fee, 'no_quote'
    if fee > cap:
        return fee, 'over_cap'
    return fee, 'submit'


AC_VECTORS = [
    ([('a', 0), ('b', 1)], [2500], 500, 500, 'submit'),
    ([('a', 0), ('b', 1)], [2499], 500, 501, 'over_cap'),
    ([('a', 0), ('c', 0)], [2500], 500, None, 'unknown_prevout'),
    ([('a', 0), ('a', 0)], [1500], 500, None, 'duplicate_input'),
    ([('a', 0), ('b', 1)], [3001], 500, -1, 'negative_fee'),
    ([('a', 0), ('b', 1)], [2500], None, 500, 'no_quote'),
]


def ac_vectors():
    prev = {('a', 0): 1000, ('b', 1): 2000}
    for ins, outs, cap, fee, want in AC_VECTORS:
        got = ac(ins, outs, prev, cap)
        require(got == (fee, want), ['AC vector', ins, outs, cap, got, want])
    return len(AC_VECTORS)


def wait_loaded(rpc, required):
    deadline = time.monotonic() + 60
    while time.monotonic() < deadline:
        if rpc('getmempoolinfo').get('loaded'):
            return True
        time.sleep(0.2)
    require(not required, 'receiver mempool did not finish loading')
    return False


def scenario(live, restart_r, fz, w, r6, r7, rr, b):
    cdiv, sats = b.cdiv, b.sats

    def C(*a, **k):
        return live['C'].call(*a, **k)

    def R(*a, **k):
        return live['R'].call(*a, **k)

    net = R('getnetworkinfo')
    require(int(net['version']) // 10000 == 28, ['expected Core 28', net['subversion']])
    for rpc in (C, R):
        mp = rpc('getmempoolinfo')
        require(sats(mp['incrementalrelayfee']) == 1000 and sats(mp['minrelaytxfee']) == 1000,
                'expected default relay fees')
        require(rpc('getconnectioncount') == 0, 'nodes must be isolated')
    for name in ('miner', 'dev', 'recv'):
        C('createwallet', name)

    def addr(name):
        return C('getnewaddress', '', 'bech32m', wallet=name)

    def spk(a):
        return C('validateaddress', a)['scriptPubKey']

    C('generatetoaddress', 110, addr('miner'))
    dev = [addr('dev') for _ in range(GROW)]
    recv_coin = addr('recv')
    fund_txid = C('sendmany', '', {a: UTXO_BTC for a in dev + [recv_coin]}, wallet='miner')
    C('generatetoaddress', 1, addr('miner'))
    for h in range(1, C('getblockcount') + 1):
        require(R('submitblock', C('getblock', C('getblockhash', h), 0)) is None, ['block copy failed', h])
    tip = C('getbestblockhash')
    require(R('getbestblockhash') == tip, 'tips differ')
    fund = C('decoderawtransaction', C('gettransaction', fund_txid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if sats(o['value']) == UTXO_SAT}
    require(all(spk(a) in by_spk for a in dev + [recv_coin]), 'funding outputs missing')
    pts = [(fund_txid, by_spk[spk(a)], spk(a)) for a in dev]
    r_pt = (fund_txid, by_spk[spk(recv_coin)], spk(recv_coin))
    prevouts = {(t, k): UTXO_SAT for t, k, _ in pts}
    change_spk = bytes.fromhex(spk(addr('dev')))
    child_spk = bytes.fromhex(spk(addr('dev')))
    pay_spk = bytes.fromhex(spk(addr('recv')))
    recv_change = bytes.fromhex(spk(addr('recv')))

    def sign(ins, outs, wallet):
        hx = b.ser_tx([(t, n) for t, n, _, _ in ins], outs)
        prev = [{'txid': t, 'vout': n, 'scriptPubKey': s, 'amount': round(a / 1e8, 8)} for t, n, s, a in ins]
        r = C('signrawtransactionwithwallet', hx, prev, 'DEFAULT', wallet=wallet)
        require(r.get('complete'), ['signing incomplete', r.get('errors')])
        d = C('decoderawtransaction', r['hex'])
        return r['hex'], int(d['weight']), d['txid']

    def sweep(n, fee):
        total = n * UTXO_SAT
        return sign([(t, k, s, UTXO_SAT) for t, k, s in pts[:n]],
                    [(total - fee - PAY_SAT, change_spk), (PAY_SAT, pay_spk)], 'dev')

    def tma(n, fee):
        return bool(R('testmempoolaccept', [sweep(n, fee)[0]], 0)[0]['allowed'])

    def decode(hx):
        d = C('decoderawtransaction', hx)
        return [(i['txid'], int(i['vout'])) for i in d['vin']], [sats(o['value']) for o in d['vout']]

    _, w_o, _ = sweep(SHARED, 1000)
    v_o = cdiv(w_o, 4)
    fee_o = cdiv(ORIG_KVB * v_o, 1000)
    hx_o, w_o2, txid_o = sweep(SHARED, fee_o)
    require(w_o2 == w_o, 'original weight moved with fee')
    out_val = SHARED * UTXO_SAT - fee_o - PAY_SAT
    a_in = [(txid_o, 0, change_spk.hex(), out_val)]
    _, w_c, _ = sign(a_in, [(out_val - 1000, child_spk)], 'dev')
    v_c = cdiv(w_c, 4)
    fee_c = cdiv(PKG_KVB * (v_o + v_c), 1000) - fee_o
    hx_a, w_c2, txid_a = sign(a_in, [(out_val - fee_c, child_spk)], 'dev')
    require(w_c2 == w_c, 'child weight moved with fee')
    x_in = [(txid_o, 1, pay_spk.hex(), PAY_SAT), (r_pt[0], r_pt[1], r_pt[2], UTXO_SAT)]
    hx_x, w_x, txid_x = sign(x_in, [(PAY_SAT + UTXO_SAT - CHILD_FEE, recv_change), (0, OPRET)], 'recv')
    v_x = cdiv(w_x, 4)
    journal = [{'txid': txid_a, 'fee': fee_c, 'vsize': v_c}]

    shapes = (('same', SHARED), ('grow', GROW))
    Vs = {s: cdiv(sweep(n, 1000)[1], 4) for s, n in shapes}

    def read(rpc, J):
        rb, fees, desc, st = rr.readback(rpc, fz, b, txid_o)
        got, why = r7.rb7(fz, r6, rb, fee_o, v_o, fees, desc, J)
        q = {s: None if got is None else w.quote_wsimd(fee_o, v_o, V, I_MAX, *got) for s, V in Vs.items()}
        return {'decision': why, 'readback': rb, 'fees': fees, 'desc': desc, 'stamp_sequence': st[1], 'quote': q}

    def phase(tag, J):
        rc, rd = read(C, J), read(R, J)
        row = {'phase': tag, 'coordinator': {'decision': rc['decision'], 'quote': rc['quote']},
               'receiver': {'decision': rd['decision'], 'quote': rd['quote'], 'readback': rd['readback'],
                            'stamp_sequence': rd['stamp_sequence']},
               'receiver_min_sat': None, 'cells': {}}
        mins = None
        if 'inclusive_modified_fee_sat' in rd['readback']:
            dfee = rd['readback']['inclusive_modified_fee_sat']
            mins = {}
            for s, n in shapes:
                want = b.core_model(fee_o, v_o, Vs[s], dfee, 1000, 1000, 1000)
                require(tma(n, want) and not tma(n, want - 1), ['receiver minimum differs from model', tag, s, want])
                mins[s] = want
            row['receiver_min_sat'] = mins
        for s, n in shapes:
            q = rd['quote'][s]
            if q is None:
                continue
            require(mins is not None, ['quote without original at receiver', tag, s])
            require(q >= mins[s] and tma(n, q), ['receiver refused RB7R quote', tag, s, q, mins[s]])
            row['cells'][s] = {'quote_sat': q, 'over_receiver_sat': q - mins[s]}
        return row, rc, rd

    rows = {}
    for rpc in (C, R):
        require(rpc('sendrawtransaction', hx_o, 0) == txid_o, 'original submission failed')
    px = R('testmempoolaccept', [hx_x], 0)[0]
    require(not px['allowed'], ['receiver admitted the OP_RETURN child', px])
    require(C('sendrawtransaction', hx_x, 0) == txid_x, 'coordinator refused the payee child')
    rows['p1'], rc1, _ = phase('p1_payee_child_on_coordinator_only', [])
    g6, why6 = r6.rb6(fz, rc1['readback'], fee_o, v_o, rc1['fees'], rc1['desc'])
    require(why6 == 'priced', ['RB6 did not price the payee child', why6])
    rb6_contrast = {}
    for s in Vs:
        q6 = w.quote_wsimd(fee_o, v_o, Vs[s], I_MAX, *g6)
        m = rows['p1']['receiver_min_sat'][s]
        require(q6 is not None and q6 - m >= CHILD_FEE // 2, ['RB6 contrast', s, q6, m])
        rb6_contrast[s] = {'quote_sat': q6, 'receiver_min_sat': m, 'over_receiver_sat': q6 - m}

    for rpc in (C, R):
        require(rpc('sendrawtransaction', hx_a, 0) == txid_a, 'own child submission failed')
    rows['p2'] = phase('p2_own_child_relayed', journal)[0]

    loaded_saved = restart_r([], True)
    require(R('getbestblockhash') == tip, 'receiver tip moved after restart')
    pool = set(R('getrawmempool'))
    require(txid_o in pool and txid_a in pool, ['saved pool not restored', sorted(pool)])
    rows['p3'] = phase('p3_restart_with_saved_pool', journal)[0]

    loaded_none = restart_r(['-persistmempool=0'], False)
    require(R('getbestblockhash') == tip, 'receiver tip moved after restart')
    require(R('getrawmempool') == [], 'receiver kept a mempool with -persistmempool=0')
    rows['p4'] = phase('p4_restart_without_pool', journal)[0]

    require(R('sendrawtransaction', hx_o, 0) == txid_o, 'parent replay failed')
    rows['p5'] = phase('p5_parent_replayed', journal)[0]
    require(R('sendrawtransaction', hx_a, 0) == txid_a, 'child replay failed')
    rows['p6'] = phase('p6_child_replayed', journal)[0]

    dec = {k: (r['coordinator']['decision'], r['receiver']['decision']) for k, r in rows.items()}
    want_dec = {'p1': ('foreign_descendant', 'no_descendants'),
                'p2': ('foreign_descendant', 'priced_own'),
                'p3': ('foreign_descendant', 'priced_own'),
                'p4': ('foreign_descendant', 'original_absent'),
                'p5': ('foreign_descendant', 'own_descendant_missing'),
                'p6': ('foreign_descendant', 'priced_own')}
    require(dec == want_dec, ['decision table', dec])
    for s in Vs:
        require(s in rows['p1']['cells'], ['no-child receiver quote missing', s])
        sd = b.sigma_d(fee_o, v_o, Vs[s], fee_o + fee_c, v_o + v_c, I_MAX)
        for k in ('p2', 'p3', 'p6'):
            require(rows[k]['cells'].get(s, {}).get('quote_sat') == sd, ['own-child quote', k, s, sd])
        for k in ('p4', 'p5'):
            require(s not in rows[k]['cells'], ['quoted while withholding', k, s])
    for k, r in rows.items():
        require(all(v is None for v in r['coordinator']['quote'].values()), ['coordinator RB7 quoted', k])

    cap = rows['p6']['cells']['same']['quote_sat']
    hx_hi, _, _ = sweep(SHARED, cap + 1)
    fee_hi, d_hi = ac(*decode(hx_hi), prevouts, cap)
    require(d_hi == 'over_cap' and fee_hi == cap + 1, ['AC cap+1', fee_hi, d_hi])
    core_admits_hi = tma(SHARED, cap + 1)
    require(core_admits_hi, 'receiver refused cap+1; AC contrast void')
    hx_q, _, txid_r = sweep(SHARED, cap)
    fee_q, d_q = ac(*decode(hx_q), prevouts, cap)
    require(d_q == 'submit' and fee_q == cap, ['AC cap', fee_q, d_q])
    fee_nq, d_nq = ac(*decode(hx_q), prevouts, None)
    require(d_nq == 'no_quote', ['AC without quote', d_nq])
    require(R('sendrawtransaction', hx_q, 0) == txid_r, 'replacement submission failed')
    pool = set(R('getrawmempool'))
    require(txid_r in pool and txid_o not in pool and txid_a not in pool, ['replacement eviction', sorted(pool)])

    return {'core': net['subversion'], 'v_o': v_o, 'fee_o': fee_o, 'v_c': v_c, 'fee_c': fee_c, 'v_x': v_x,
            'payee_child_fee_sat': CHILD_FEE, 'payee_child_receiver_reject': px.get('reject-reason'),
            'Vs': Vs, 'rows': rows, 'decisions': dec, 'rb6_coordinator_contrast_t745': rb6_contrast,
            'restart_loaded': {'saved_pool': loaded_saved, 'no_pool': loaded_none},
            'ac_live': {'cap_sat': cap, 'cap_plus_1': {'fee_sat': fee_hi, 'decision': d_hi,
                                                       'core_would_admit': core_admits_hi},
                        'cap': {'fee_sat': fee_q, 'decision': d_q, 'txid': txid_r},
                        'maxfeerate': 0, 'evicted_original_and_child': True}}


def main():
    hashes = {rel: sha(rel) for rel in (FREEZE, WSIMD, RB6, RB7, RB7R, BASE)}
    hashes['self'] = sha(SELF)
    for rel, want in PINNED.items():
        require(hashes[rel] == want, ['pinned hash changed', rel, hashes[rel]])
    fz = load(FREEZE, 'v06_rb_freeze')
    w = load(WSIMD, 'v06_wsimd')
    r6 = load(RB6, 'v06_rb6')
    r7 = load(RB7, 'v06_rb7')
    rr = load(RB7R, 'v06_rb7r')
    b = load(BASE, 'rt721_base')
    for mod, names in ((fz, ('v06_readback', 'rb_row')), (w, ('quote_wsimd',)), (r6, ('rb6',)),
                       (r7, ('rb7', 'vectors7')), (rr, ('readback',)),
                       (b, ('Node', 'ser_tx', 'sigma_d', 'core_model', 'cdiv', 'sats'))):
        for n in names:
            require(callable(getattr(mod, n, None)), 'missing callable ' + n)
    n7 = r7.vectors7(fz, r6)
    require(n7 == 11, ['RB7 vector count', n7])
    nac = ac_vectors()
    tmp = tempfile.mkdtemp(prefix='sitoshi-rb7r-ac-')
    cdir, rdir = os.path.join(tmp, 'coordinator'), os.path.join(tmp, 'receiver')
    os.mkdir(cdir)
    os.mkdir(rdir)
    live = {}

    def restart_r(extra, need_loaded):
        live['R'].close()
        live['R'] = b.Node(rdir, list(extra))
        live['R'].ready()
        return wait_loaded(live['R'].call, need_loaded)

    try:
        live['C'] = b.Node(cdir, ['-datacarriersize=200'])
        live['C'].ready()
        live['R'] = b.Node(rdir, [])
        live['R'].ready()
        res = scenario(live, restart_r, fz, w, r6, r7, rr, b)
    finally:
        for node in live.values():
            node.close()
        shutil.rmtree(tmp, ignore_errors=True)
    record = {
        'schema': 'sitoshi/sit-bip-0102-v06-rb7r-ac-freeze/1',
        'decision': {
            'v0.6_display_rule': ('sigma-ws-imd + RB1-RB6 + RB7 (byte-unchanged) on a stable readback from the broadcast '
                                  'endpoint (RB7R). Readback rules are frozen at RB7R.'),
            'v0.6_submission_rule': ('AC: submit with maxfeerate=0 only if every input is a known confirmed prevout, '
                                     'none repeats, and 0 <= fee <= the shown quote, with fee computed from the signed '
                                     'transaction and the prevout record.'),
            'outside_label': 'endpoint authentication; mempool changes after the final stamp.',
            'deferred_v0.7': 'pricing children not signed by this wallet.',
        },
        'vectors': {'rb7': [n7, 11], 'ac': [nac, len(AC_VECTORS)]},
        'live': res,
        'source_sha256': hashes,
        'scope': ('Fee display and wallet submission only. Two isolated Core 28 regtest nodes at a common tip; coordinator '
                  '-datacarriersize=200, receiver default and restarted twice. No consensus change; R5.4, R8 and R9.1 '
                  'unchanged.'),
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - T0, 1),
    }
    print(json.dumps(record, indent=1, sort_keys=True, default=str))
    rows = res['rows']
    p1, p6 = rows['p1'], rows['p6']
    c6 = res['rb6_coordinator_contrast_t745']
    acl = res['ac_live']
    print('PASS SIT-BIP-0102 v0.6 RB7R+AC freeze: %s; RB7 vectors %d/11, AC vectors %d/%d; T745 payee child %d sat '
          'refused by receiver (%s): RB6 coordinator quote same %d / grow %d (over receiver %d / %d), RB7 coordinator '
          'withholds, RB7R receiver shows no-child quote same %d / grow %d admitted (min %d / %d); T746 restarts: saved '
          'pool priced_own, no pool original_absent, parent replay own_descendant_missing, child replay priced_own same '
          '%d / grow %d; AC: cap+1 = %d sat withheld though Core admits it, cap %d submitted with maxfeerate 0, original '
          'and child evicted; %.1fs' % (
              res['core'], n7, nac, len(AC_VECTORS), CHILD_FEE, res['payee_child_receiver_reject'],
              c6['same']['quote_sat'], c6['grow']['quote_sat'], c6['same']['over_receiver_sat'],
              c6['grow']['over_receiver_sat'], p1['cells']['same']['quote_sat'], p1['cells']['grow']['quote_sat'],
              p1['receiver_min_sat']['same'], p1['receiver_min_sat']['grow'], p6['cells']['same']['quote_sat'],
              p6['cells']['grow']['quote_sat'], acl['cap_plus_1']['fee_sat'], acl['cap_sat'], time.time() - T0))


if __name__ == '__main__':
    main()
