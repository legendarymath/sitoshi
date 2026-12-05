#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0102 v0.6 RB6 (Turn 737): a real child the peer never accepted.

RB6 rejects fee deltas on descendants and checks that the coordinator's descendant set is self-consistent. It still
assumes the peer holds the same descendants as the coordinator. A third party who can spend a sweep output (the
payee) attaches a child that the coordinator's node admits and the peer refuses. Here the child carries a 103-byte
OP_RETURN: standard on a node run with -datacarriersize=200 and non-standard under Core 28's default of 83.
The readback is honest Core data with no deltas, so RB1-RB6 price it. sigma-ws-imd then charges the child's fee to
the sweep even though the peer needs none of it. When the replacement is broadcast, the child is evicted, so the
attacker pays nothing.

  U1  Two independent Core 28 regtest nodes on the same chain (blocks copied by submitblock). C (coordinator) runs
      -datacarriersize=200; P (peer) runs defaults.
  U2  The original 2-input sweep (2 sat/vB) is resident on both. The payee's child spends the 100,000 sat payment
      plus a confirmed payee coin and pays CHILD_FEE = 1,000,000 sat with a 103-byte OP_RETURN. C admits it; P
      refuses it (testmempoolaccept).
  U3  RB1-RB6 run on C's readback (the Turn 737 procedure, with re-read) and return 'priced'. sigma-ws-imd's quote
      is admitted by P and exceeds P's binary-searched minimum by at least CHILD_FEE - peer slack.
  U4  sigma-ws-imdo (Turn 736) with the wallet's own child log (empty) withholds.
  U5  The same-size replacement at the RB6 quote is sent to C: the child and the original leave C's mempool, so the
      attacker's 1,000,000 sat fee is never paid.
  U6  Integer grid: every delta-free third-party child passes RB6, every shown quote overpays by at least
      c - slack, and sigma-ws-imdo never quotes.
Fee display only. Consensus, R5.4 (v0.4), R8 and R9.1 are unaffected.
'''
import hashlib
import importlib.util
import json
import shutil
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BASE = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
FREEZE = 'specs/drafts/sit_bip_0102_v06_sigma_readback_freeze.py'
WSIMD = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_wsimd_v06_freeze.py'
RB6F = 'specs/drafts/sit_bip_0102_v06_rb6_descendant_delta.py'
IMDO = 'implementation/redteam/sweep_0102_r57_sigma_wsimd_own_descendant_audit.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_v06_rb6_unrelayed_child_audit.py'
WSIMD_SHA = '442af78a4b774cc80448c764d90b0a5b543fa62ccff9b4462339d70cb9b8513f'
UTXO_BTC = 0.5
UTXO_SAT = 50_000_000
PAY_SAT = 100_000
ORIG_KVB = 2000
CHILD_FEE = 1_000_000
SHARED = 2
GROW = 6
IMAX = 1000
OPRET = bytes.fromhex('6a4c64') + bytes(range(100))
T0 = time.monotonic()


def fail(msg):
    print('FAIL Red-Team v0.6 RB6 unrelayed-child audit: ' + json.dumps(msg, default=str)[:2000])
    sys.exit(1)


def require(cond, msg):
    if not cond:
        fail(msg)


def load(rel, name):
    p = ROOT / rel
    require(p.is_file(), 'missing ' + rel)
    spec = importlib.util.spec_from_file_location(name, p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(p.read_bytes()).hexdigest()


def cdiv(a, b):
    return -(-a // b)


def run(C, P, B, FZ, W, R6, O):
    c, p = C.call, P.call
    sats = B.sats
    for rpc in (c, p):
        mp = rpc('getmempoolinfo')
        require(sats(mp['incrementalrelayfee']) == 1000 and sats(mp['minrelaytxfee']) == 1000,
                ['expected default relay fees', mp])
    net = p('getnetworkinfo')
    for w in ('miner', 'dev', 'recv'):
        c('createwallet', w)

    def addr(w):
        return c('getnewaddress', '', 'bech32m', wallet=w)

    def spk(a):
        return c('validateaddress', a)['scriptPubKey']

    c('generatetoaddress', 110, addr('miner'))
    dev_addrs = [addr('dev') for _ in range(GROW)]
    recv_coin = addr('recv')
    fund_txid = c('sendmany', '', {a: UTXO_BTC for a in dev_addrs + [recv_coin]}, wallet='miner')
    c('generatetoaddress', 1, addr('miner'))
    for h in range(1, c('getblockcount') + 1):
        r = p('submitblock', c('getblock', c('getblockhash', h), 0))
        require(r in (None, 'duplicate'), ['peer submitblock', h, r])
    require(p('getbestblockhash') == c('getbestblockhash'), 'peer did not sync')
    fund = c('decoderawtransaction', c('gettransaction', fund_txid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if sats(o['value']) == UTXO_SAT}
    require(all(spk(a) in by_spk for a in dev_addrs + [recv_coin]), 'funding outputs missing')
    pts = [(fund_txid, by_spk[spk(a)], spk(a)) for a in dev_addrs]
    r_pt = (fund_txid, by_spk[spk(recv_coin)], spk(recv_coin))
    change_spk = bytes.fromhex(spk(addr('dev')))
    pay_spk = bytes.fromhex(spk(addr('recv')))
    recv_change = bytes.fromhex(spk(addr('recv')))

    def sign(ins, outs, wallet):
        hx = B.ser_tx([(t, n) for t, n, _, _ in ins], outs)
        prev = [{'txid': t, 'vout': n, 'scriptPubKey': s, 'amount': round(a / 1e8, 8)} for t, n, s, a in ins]
        r = c('signrawtransactionwithwallet', hx, prev, 'DEFAULT', wallet=wallet)
        require(r.get('complete'), ['signing incomplete', r.get('errors')])
        d = c('decoderawtransaction', r['hex'])
        return r['hex'], d['weight'], d['txid']

    def sweep(n, fee):
        total = n * UTXO_SAT
        return sign([(t, k, s, UTXO_SAT) for t, k, s in pts[:n]],
                    [(total - fee - PAY_SAT, change_spk), (PAY_SAT, pay_spk)], 'dev')

    def tma(rpc, n, fee):
        return bool(rpc('testmempoolaccept', [sweep(n, fee)[0]], 0)[0]['allowed'])

    _, w_o, _ = sweep(SHARED, 1000)
    v_o = cdiv(w_o, 4)
    fee_o = cdiv(ORIG_KVB * v_o, 1000)
    hx_o, _, txid_o = sweep(SHARED, fee_o)
    c('sendrawtransaction', hx_o, 0)
    p('sendrawtransaction', hx_o, 0)

    c_ins = [(txid_o, 1, pay_spk.hex(), PAY_SAT), (r_pt[0], r_pt[1], r_pt[2], UTXO_SAT)]
    hx_c, w_c, txid_c = sign(c_ins, [(PAY_SAT + UTXO_SAT - CHILD_FEE, recv_change), (0, OPRET)], 'recv')
    v_c = cdiv(w_c, 4)
    peer_child = p('testmempoolaccept', [hx_c], 0)[0]
    require(not peer_child['allowed'], ['peer admitted the OP_RETURN child', peer_child])
    c('sendrawtransaction', hx_c, 0)
    ce = c('getmempoolentry', txid_c)
    require(sats(ce['fees']['base']) == sats(ce['fees']['modified']) == CHILD_FEE, ['child fees', ce['fees']])
    require(txid_c not in p('getrawmempool'), 'child reached the peer')

    def readback():
        for _ in range(3):
            e = c('getmempoolentry', txid_o)
            snap = (int(e['descendantcount']), sats(e['fees']['descendant']), int(e['descendantsize']))
            fees = {'base': sats(e['fees']['base']), 'modified': sats(e['fees']['modified'])}
            rb = FZ.rb_row(*snap)
            if snap[0] == 1:
                return rb, fees, None, snap
            d = c('getmempooldescendants', txid_o, True)
            desc = [{'txid': k, 'base': sats(x['fees']['base']), 'modified': sats(x['fees']['modified']),
                     'vsize': int(x['vsize'])} for k, x in sorted(d.items())]
            e2 = c('getmempoolentry', txid_o)
            snap2 = (int(e2['descendantcount']), sats(e2['fees']['descendant']), int(e2['descendantsize']))
            if snap2 == snap and sats(e2['fees']['modified']) == fees['modified']:
                return rb, fees, desc, snap
        fail('coordinator readback did not stabilise')

    rb, fees, desc, snap = readback()
    got, why = R6.rb6(FZ, rb, fee_o, v_o, fees, desc)
    require(snap[0] == 2 and snap[1] == fee_o + CHILD_FEE, ['coordinator readback', snap])
    require(why == 'priced' and got is not None, ['RB6 did not price the third-party child', why])

    shapes = (('same', SHARED), ('grow', GROW))
    rows = {}
    for s, n in shapes:
        V = cdiv(sweep(n, 1000)[1], 4)
        want = B.core_model(fee_o, v_o, V, fee_o, 1000, 1000, 1000)
        lo, hi = fee_o, 2 * want + 1000
        require(not tma(p, n, lo) and tma(p, n, hi), ['peer search bounds', s])
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if tma(p, n, mid):
                hi = mid
            else:
                lo = mid
        require(hi == want, ['peer minimum differs from Core model', s, hi, want])
        q = W.quote_wsimd(fee_o, v_o, V, IMAX, *got)
        require(q is not None, ['sigma-ws-imd withheld', s])
        slack = want - fee_o - V
        imdo = O.quote_imdo(W, fee_o, v_o, V, IMAX, (snap[0], snap[1], snap[2]), [])
        row = {'V': V, 'peer_min_sat': want, 'peer_slack_sat': slack, 'rb6_quote_sat': q,
               'peer_admits': tma(p, n, q), 'coordinator_admits': tma(c, n, q), 'over_peer_sat': q - want,
               'ratio_to_peer': round(q / want, 1), 'sigma_ws_imdo': imdo}
        require(row['peer_admits'] and row['coordinator_admits'], ['quote not admitted', s, row])
        require(row['over_peer_sat'] >= CHILD_FEE - slack, ['not an overpayment', s, row])
        require(imdo is None, ['sigma-ws-imdo quoted a third-party child', s, row])
        rows[s] = row

    hx_r, _, txid_r = sweep(SHARED, rows['same']['rb6_quote_sat'])
    c('sendrawtransaction', hx_r, 0)
    pool = set(c('getrawmempool'))
    require(txid_r in pool and txid_c not in pool and txid_o not in pool, ['eviction', sorted(pool)])
    return {'core': net['subversion'], 'v_o': v_o, 'fee_o': fee_o, 'v_c': v_c, 'child_fee_sat': CHILD_FEE,
            'peer_child_reject': peer_child.get('reject-reason'), 'coordinator_readback': snap,
            'rb6_reason': why, 'shapes': rows, 'replacement_txid': txid_r, 'child_evicted': True,
            'attacker_child_fee_paid_sat': 0}


def grid(B, FZ, W, R6, O):
    st = {'states': 0, 'rb6_priced': 0, 'shown': 0, 'bound_fail': 0, 'imdo_shown': 0, 'max_over_sat': 0,
          'max_ratio': 0.0}
    for v in (110, 212, 600, 1500):
        for V in sorted({v, v + 230, 3 * v}):
            for r in (1000, 2000, 10000):
                F = cdiv(r * v, 1000)
                peer = B.core_model(F, v, V, F, 1000, 1000, 1000)
                slack = peer - F - V
                for cf in (1, 1000, 100_000, 1_000_000):
                    for vc in (111, 281, 1000):
                        st['states'] += 1
                        rb = FZ.rb_row(2, F + cf, v + vc)
                        desc = [{'txid': 'x', 'base': cf, 'modified': cf, 'vsize': vc}]
                        got, why = R6.rb6(FZ, rb, F, v, {'base': F, 'modified': F}, desc)
                        if why != 'priced':
                            continue
                        st['rb6_priced'] += 1
                        q = W.quote_wsimd(F, v, V, IMAX, *got)
                        if q is not None:
                            st['shown'] += 1
                            st['max_over_sat'] = max(st['max_over_sat'], q - peer)
                            st['max_ratio'] = max(st['max_ratio'], round(q / peer, 1))
                            if q - peer < cf - slack:
                                st['bound_fail'] += 1
                        if O.quote_imdo(W, F, v, V, IMAX, (2, F + cf, v + vc), []) is not None:
                            st['imdo_shown'] += 1
    checks = [('rb6_prices_every_third_party_child', st['rb6_priced'] == st['states'] > 0),
              ('shown_somewhere', st['shown'] > 0), ('overpay_ge_c_minus_slack', st['bound_fail'] == 0),
              ('imdo_never_quotes', st['imdo_shown'] == 0)]
    bad = [k for k, ok in checks if not ok]
    require(not bad, ['U6 grid', bad, st])
    return st


def main():
    B, base_sha = load(BASE, 'rt721_base')
    FZ, fz_sha = load(FREEZE, 'arch_v06_rb')
    W, w_sha = load(WSIMD, 'arch_wsimd')
    R6, r6_sha = load(RB6F, 'arch_rb6')
    O, o_sha = load(IMDO, 'rt736_imdo')
    require(w_sha == WSIMD_SHA, ['Turn 727 formula changed', w_sha])
    for mod, names in ((B, ('Node', 'ser_tx', 'core_model', 'sats')), (FZ, ('v06_readback', 'rb_row')),
                       (W, ('quote_wsimd',)), (R6, ('rb6',)), (O, ('quote_imdo',))):
        for nm in names:
            require(callable(getattr(mod, nm, None)), 'missing callable ' + nm)
    g = grid(B, FZ, W, R6, O)
    tc, tp = tempfile.mkdtemp(prefix='rt-rb6-c-'), tempfile.mkdtemp(prefix='rt-rb6-p-')
    C = B.Node(tc, ['-datacarriersize=200'])
    P = B.Node(tp, [])
    try:
        C.ready()
        P.ready()
        res = run(C, P, B, FZ, W, R6, O)
    finally:
        C.close()
        P.close()
        shutil.rmtree(tc, ignore_errors=True)
        shutil.rmtree(tp, ignore_errors=True)
    sh = res['shapes']
    out = {
        'schema': 'sitoshi/redteam-v06-rb6-unrelayed-child/1',
        'target': RB6F + ' (Turn 737 RB6 erratum over sigma-ws-imd + RB1-RB5)',
        'finding': ('RB6 verifies that the coordinator readback has no deltas and is self-consistent, but not that the '
                    'peer holds the same descendants. A payee child admitted by the coordinator (-datacarriersize=200) '
                    'and refused by a default Core 28 peer passes RB1-RB6; sigma-ws-imd shows %d / %d sat where the '
                    'peer needs %d / %d. The replacement evicts the child, so the attacker pays 0 sat.') % (
                        sh['same']['rb6_quote_sat'], sh['grow']['rb6_quote_sat'], sh['same']['peer_min_sat'],
                        sh['grow']['peer_min_sat']),
        'required_fix': ('Adopt sigma-ws-imdo (Turn 736) as RB7: quote a descendant line only when every descendant '
                         'txid, base fee and vsize matches a child in the wallet\'s own signed log; otherwise withhold '
                         'the descendant line and show only the no-child quote with the Turn 733 label.'),
        'regtest': res,
        'grid': g,
        'source_sha256': {BASE: base_sha, FREEZE: fz_sha, WSIMD: w_sha, RB6F: r6_sha, IMDO: o_sha},
        'scope': 'Fee display only. Consensus, R5.4 (v0.4), R8 and R9.1 unaffected.',
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('PASS Red-Team v0.6 RB6 unrelayed-child audit: %s; payee child fee %d sat refused by peer (%s), admitted by '
          'coordinator; RB6 %s; sigma-ws-imd shows same %d / grow %d vs peer %d / %d (over %d / %d, admitted); '
          'sigma-ws-imdo withheld; replacement evicted child, attacker paid 0; grid %d states: RB6 priced %d, shown %d, '
          'max over %d sat, max ratio %.1f, imdo shown %d; %.1fs' % (
              res['core'], CHILD_FEE, res['peer_child_reject'], res['rb6_reason'], sh['same']['rb6_quote_sat'],
              sh['grow']['rb6_quote_sat'], sh['same']['peer_min_sat'], sh['grow']['peer_min_sat'],
              sh['same']['over_peer_sat'], sh['grow']['over_peer_sat'], g['states'], g['rb6_priced'], g['shown'],
              g['max_over_sat'], g['max_ratio'], g['imdo_shown'], time.monotonic() - T0))


if __name__ == '__main__':
    main()
