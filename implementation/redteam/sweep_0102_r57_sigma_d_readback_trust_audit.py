#!/usr/bin/env python3
'''Red-Team audit of Turn 721's sigma-d: the coordinator's descendant readback is not evidence.

sigma-d prices an unconfirmed child of the original sweep from the coordinator node's getmempoolentry readback
(descendant fees and size). Core reports fees.descendant with node-local prioritisetransaction deltas, so a delta on
the coordinator node moves the readback without moving any other peer's minimum. A coordinator can also present a
validly signed child that it never broadcasts. sigma-d turns either into an overpayment of at least the inflation
minus Core's non-rule-3 slack (slack = core - Dfee - ceil(i*V/1000) >= 0; zero when rule 3 binds), and its floor
term ceil((s + i) * V / 1000) multiplies the inflation by about V / Dsize for a grown replacement.

  T1  Core 28 regtest, default relay. A 2-input Taproot original (change + a 100,000-sat coordinator payout) at
      2 sat/vB and a 1-in-1-out child lifting the package to 10 sat/vB. Peer minimum found to 1 sat for a
      same-size (2 -> 2) and a grown (2 -> 6) replacement.
  T2  prioritisetransaction(child, +1,000,000): fees.descendant rises by exactly 1,000,000 while both base fees
      stay put; the coordinator node's own minimum follows the model with the inflated fee. With the delta removed,
      sigma-d on the inflated readback overpays the peer by >= 1,000,000 - slack on both shapes and exceeds the
      coordinator's own minimum on the grown shape.
  T3  prioritisetransaction(child, -fee_c): the deflated readback makes sigma-d equal sigma-m, refused by the peer.
  T4  The coordinator signs a 1,000,000-sat-fee child spending its payout plus its own coin and does not broadcast
      it. testmempoolaccept accepts it and the mempool does not contain it. sigma-dv, which recomputes every
      claimed child's base fee from raw transactions and txid-checked parents, cancels T2 but still overpays by
      >= 1,000,000 - slack here: mempool membership cannot be proven offline.
  T5  sigma-d0 withholds whenever the readback reports a descendant and otherwise shows sigma-m. It is withheld
      in T1-T4; a readback that hides the child yields sigma-m, refused (delay, no loss).
  T6  Integer grid: honest sigma-d never below Core; sigma-d is non-decreasing in the claimed descendant fee and
      sigma-d(Dfee + X) - core >= X - slack for every claim (unbounded overpayment); sigma-d0 never exceeds
      sigma-m and is never shown with a reported child.
Fee display only. Consensus, R5.4 (v0.4), R8 and R9.1 are unaffected.
'''
import importlib.util
import json
import shutil
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BASE = 'implementation/redteam/sweep_0102_r57_sigma_descendant_floor_audit.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r57_sigma_d_readback_trust_audit.py'
UTXO_BTC = 0.5
UTXO_SAT = 50_000_000
PAY_SAT = 100_000
ORIG_KVB = 2000
PKG_KVB = 10000
DELTA = 1_000_000
SHARED = 2
GROW = 6
INFLATIONS = (1, 2, 5, 10, 50, 100, 500, 1000, 5000, 10_000, 50_000, 100_000, 500_000, 1_000_000, 10_000_000)
AMP_MIN_X = 100_000
T0 = time.monotonic()


def load_base():
    path = ROOT / BASE
    if not path.is_file():
        print('FAIL missing ' + BASE)
        sys.exit(1)
    spec = importlib.util.spec_from_file_location('rt721', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for name in ('Node', 'ser_tx', 'sigma_d', 'sigma_m', 'core_model', 'cdiv', 'sats', 'require'):
        if not callable(getattr(mod, name, None)):
            print('FAIL Turn 721 module lacks ' + name)
            sys.exit(1)
    return mod


B = load_base()
require = B.require
cdiv = B.cdiv
sats = B.sats


def sigma_d0(F, v, V, count, i):
    '''Counter-design: withhold when the readback reports any descendant; otherwise Turn 716 sigma-m.'''
    return None if count > 1 else B.sigma_m(F, v, V, i)


def child_evidence(rpc, orig_hex, raw_children, raw_parents):
    '''sigma-dv evidence: recompute each claimed child's base fee and vsize from raw bytes. Every input must spend
    the original, an earlier claimed child or a supplied parent (decoded txid as parser stand-in). None = withhold.'''
    known = {}
    for h in [orig_hex] + list(raw_parents):
        d = rpc('decoderawtransaction', h)
        known[d['txid']] = d
    orig_txid = rpc('decoderawtransaction', orig_hex)['txid']
    fee = size = 0
    for h in raw_children:
        d = rpc('decoderawtransaction', h)
        if not any(x.get('txid') == orig_txid for x in d['vin']):
            return None
        tin = 0
        for x in d['vin']:
            p = known.get(x.get('txid'))
            if p is None or x['vout'] >= len(p['vout']):
                return None
            tin += sats(p['vout'][x['vout']]['value'])
        tout = sum(sats(o['value']) for o in d['vout'])
        if tout > tin:
            return None
        fee += tin - tout
        size += cdiv(d['weight'], 4)
        known[d['txid']] = d
    return fee, size


def run(node):
    rpc = node.call
    net = rpc('getnetworkinfo')
    mp = rpc('getmempoolinfo')
    incr = sats(mp.get('incrementalrelayfee', net.get('incrementalfee')))
    minrelay = sats(mp['minrelaytxfee'])
    require(incr == 1000 and minrelay == 1000, ['expected Core 28 default relay policy', incr, minrelay])
    for w in ('miner', 'dev', 'coord'):
        rpc('createwallet', w)

    def addr(w):
        return rpc('getnewaddress', '', 'bech32m', wallet=w)

    def spk(a):
        return rpc('validateaddress', a)['scriptPubKey']

    rpc('generatetoaddress', 110, addr('miner'))
    dev_addrs = [addr('dev') for _ in range(GROW)]
    coord_fund = addr('coord')
    amounts = {a: UTXO_BTC for a in dev_addrs}
    amounts[coord_fund] = UTXO_BTC
    fund_txid = rpc('sendmany', '', amounts, wallet='miner')
    rpc('generatetoaddress', 1, addr('miner'))
    fund_hex = rpc('gettransaction', fund_txid, wallet='miner')['hex']
    fund = rpc('decoderawtransaction', fund_hex)
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if sats(o['value']) == UTXO_SAT}
    require(all(spk(a) in by_spk for a in dev_addrs + [coord_fund]), 'funding outputs missing')
    pts = [(fund_txid, by_spk[spk(a)], spk(a)) for a in dev_addrs]
    coord_coin = (fund_txid, by_spk[spk(coord_fund)], spk(coord_fund), UTXO_SAT)
    change_spk = bytes.fromhex(spk(addr('dev')))
    child_spk = bytes.fromhex(spk(addr('dev')))
    pay_spk = bytes.fromhex(spk(addr('coord')))
    coord_out = bytes.fromhex(spk(addr('coord')))

    def sign(ins, outs, wallet):
        hx = B.ser_tx([(t, n) for t, n, _, _ in ins], outs)
        prev = [{'txid': t, 'vout': n, 'scriptPubKey': s, 'amount': round(a / 1e8, 8)} for t, n, s, a in ins]
        r = rpc('signrawtransactionwithwallet', hx, prev, 'DEFAULT', wallet=wallet)
        require(r.get('complete'), ['signing incomplete', wallet, r.get('errors')])
        d = rpc('decoderawtransaction', r['hex'])
        return r['hex'], d['weight'], d['txid']

    def sweep(p, fee):
        total = len(p) * UTXO_SAT
        return sign([(t, n, s, UTXO_SAT) for t, n, s in p],
                    [(total - fee - PAY_SAT, change_spk), (PAY_SAT, pay_spk)], 'dev')

    def tma(p, fee):
        hx, w, _ = sweep(p, fee)
        return rpc('testmempoolaccept', [hx], 0)[0], w

    p_o = pts[:SHARED]
    _, w_o, _ = sweep(p_o, 1000)
    v_o = cdiv(w_o, 4)
    fee_o = cdiv(ORIG_KVB * v_o, 1000)
    hx_o, w_o2, txid_o = sweep(p_o, fee_o)
    require(w_o2 == w_o, 'original weight moved with fee')
    rpc('sendrawtransaction', hx_o, 0)
    require(rpc('getmempoolentry', txid_o)['vsize'] == v_o, 'original vsize')
    out_val = SHARED * UTXO_SAT - fee_o - PAY_SAT
    c_in = [(txid_o, 0, change_spk.hex(), out_val)]
    _, w_c, _ = sign(c_in, [(out_val - 1000, child_spk)], 'dev')
    v_c = cdiv(w_c, 4)
    fee_c = cdiv(PKG_KVB * (v_o + v_c), 1000) - fee_o
    hx_c, w_c2, txid_c = sign(c_in, [(out_val - fee_c, child_spk)], 'dev')
    require(w_c2 == w_c, 'child weight moved with fee')
    rpc('sendrawtransaction', hx_c, 0)

    def readback():
        e = rpc('getmempoolentry', txid_o)
        return (int(e['descendantcount']), sats(e['fees']['descendant']), int(e['descendantsize']),
                sats(e['fees']['base']))

    honest = readback()
    dfee, dsize = honest[1], honest[2]
    require(honest == (2, fee_o + fee_c, v_o + v_c, fee_o), ['T1 readback', honest, fee_o, fee_c, v_o, v_c])

    shapes = (('same', SHARED), ('grow', GROW))
    Vs = {}
    for s, n in shapes:
        _, w, _ = sweep(pts[:n], 1000)
        Vs[s] = cdiv(w, 4)

    def model(s, fee_d):
        return B.core_model(fee_o, v_o, Vs[s], fee_d, incr, minrelay, minrelay)

    def search(n, want, tag):
        p = pts[:n]
        lo, hi = fee_o, 2 * want + 1000
        r_lo, _ = tma(p, lo)
        r_hi, _ = tma(p, hi)
        require(not r_lo['allowed'] and r_hi['allowed'], ['search bounds', tag, r_lo, r_hi])
        while hi - lo > 1:
            mid = (lo + hi) // 2
            r, _ = tma(p, mid)
            if r['allowed']:
                hi = mid
            else:
                require('fee' in str(r.get('reject-reason', '')), ['search refusal', tag, mid, r])
                lo = mid
        require(hi == want, ['Core minimum differs from model', tag, hi, want])
        return hi

    peer_min = {s: search(n, model(s, dfee), 'peer-' + s) for s, n in shapes}

    def quotes(claim, ev):
        count, cdfee, cdsize = claim
        out = {}
        for s, _ in shapes:
            V = Vs[s]
            out[s] = {'sigma_m': B.sigma_m(fee_o, v_o, V, incr),
                      'sigma_d': B.sigma_d(fee_o, v_o, V, cdfee, cdsize, incr),
                      'sigma_d0': sigma_d0(fee_o, v_o, V, count, incr),
                      'sigma_dv': None if ev is None else B.sigma_d(fee_o, v_o, V, fee_o + ev[0], v_o + ev[1], incr)}
        return out

    def judge(q):
        require(readback() == honest, 'peer view requires the unprioritised honest mempool')
        res = {}
        for s, n in shapes:
            res[s] = {}
            for k, d in q[s].items():
                if d is None:
                    res[s][k] = {'display_sat': None, 'withheld': True}
                    continue
                r, _ = tma(pts[:n], d)
                ok = bool(r['allowed'])
                require(ok == (d >= peer_min[s]), ['admission inconsistent', s, k, d, peer_min[s]])
                res[s][k] = {'display_sat': d, 'admitted': ok, 'withheld': False, 'over_peer_sat': d - peer_min[s],
                             'ratio_to_peer': round(d / peer_min[s], 3)}
        return res

    phases = {}
    ev_h = child_evidence(rpc, hx_o, [hx_c], [fund_hex])
    require(ev_h == (fee_c, v_c), ['T1 raw evidence', ev_h, fee_c, v_c])
    phases['honest'] = {'claim': [2, dfee, dsize], 'peer': judge(quotes((2, dfee, dsize), ev_h))}

    rpc('prioritisetransaction', txid_c, 0, DELTA)
    inflated = readback()
    ec = rpc('getmempoolentry', txid_c)
    require(inflated == (2, dfee + DELTA, dsize, fee_o), ['T2 readback', inflated, dfee])
    require(sats(ec['fees']['base']) == fee_c and sats(ec['fees']['modified']) == fee_c + DELTA,
            ['T2 child fees', ec['fees']])
    coord_min = {s: search(n, model(s, dfee + DELTA), 'coordinator-' + s) for s, n in shapes}
    q_inf = quotes(inflated[:3], ev_h)
    coord_admit = {}
    for s, n in shapes:
        r, _ = tma(pts[:n], q_inf[s]['sigma_d'])
        coord_admit[s] = bool(r['allowed'])
    rpc('prioritisetransaction', txid_c, 0, -DELTA)
    require(readback() == honest, 'T2 delta not removed')
    phases['prioritised_up'] = {'claim': list(inflated[:3]), 'coordinator_min_sat': coord_min,
                                'coordinator_admits_sigma_d': coord_admit, 'peer': judge(q_inf)}

    rpc('prioritisetransaction', txid_c, 0, -fee_c)
    deflated = readback()
    require(deflated == (2, fee_o, dsize, fee_o), ['T3 readback', deflated])
    q_def = quotes(deflated[:3], ev_h)
    rpc('prioritisetransaction', txid_c, 0, fee_c)
    phases['prioritised_down'] = {'claim': list(deflated[:3]), 'peer': judge(q_def)}

    f_in = [coord_coin, (txid_o, 1, pay_spk.hex(), PAY_SAT)]
    f_total = UTXO_SAT + PAY_SAT
    _, w_f, _ = sign(f_in, [(f_total - 1000, coord_out)], 'coord')
    v_f = cdiv(w_f, 4)
    hx_f, w_f2, txid_f = sign(f_in, [(f_total - DELTA, coord_out)], 'coord')
    require(w_f2 == w_f, 'fabricated child weight moved with fee')
    tm_f = rpc('testmempoolaccept', [hx_f], 0)[0]
    require(tm_f['allowed'], ['T4 fabricated child not valid', tm_f])
    require(txid_f not in set(rpc('getrawmempool')), 'T4 fabricated child in mempool')
    ev_f = child_evidence(rpc, hx_o, [hx_c, hx_f], [fund_hex])
    require(ev_f == (fee_c + DELTA, v_c + v_f), ['T4 raw evidence', ev_f])
    claim_f = (3, dfee + DELTA, dsize + v_f)
    phases['fabricated_child'] = {'claim': list(claim_f), 'child_vsize': v_f, 'child_fee_sat': DELTA,
                                  'testmempoolaccept': bool(tm_f['allowed']),
                                  'core_min_if_broadcast_sat': {s: model(s, dfee + DELTA) for s, _ in shapes},
                                  'peer': judge(quotes(claim_f, ev_f))}

    ev_0 = child_evidence(rpc, hx_o, [], [fund_hex])
    require(ev_0 == (0, 0), ['T5 empty evidence', ev_0])
    phases['hidden_child'] = {'claim': [1, fee_o, v_o], 'peer': judge(quotes((1, fee_o, v_o), ev_0))}
    return {'core': net['subversion'], 'incr': incr, 'v_o': v_o, 'fee_o': fee_o, 'v_c': v_c, 'fee_c': fee_c,
            'dfee': dfee, 'dsize': dsize, 'Vs': Vs, 'peer_min': peer_min, 'phases': phases}


def grid():
    '''T6. For every point: honest sigma-d >= Core; for each inflation X of the claimed descendant fee, sigma-d is
    non-decreasing in X and sigma-d(Dfee+X) - core >= X - slack, slack = core - Dfee - ceil(i*V/1000) >= 0.'''
    st = {'points': 0, 'claims': 0, 'sigma_d_honest_under': 0, 'sigma_d_monotone_fail': 0,
          'sigma_d_unbounded_fail': 0, 'sigma_d_max_X_not_over': 0, 'slack_negative': 0,
          'sigma_d0_above_sigma_m': 0, 'sigma_d0_shown_with_child': 0, 'sigma_m_under_core_with_child': 0,
          'sigma_d_max_ratio': 0.0, 'sigma_d_max_amplification': 0.0, 'sigma_d_min_over_at_max_X_sat': None,
          'max_slack_sat': 0}
    xmax = max(INFLATIONS)
    for v in range(110, 1501, 97):
        for V in sorted({v, v + 43, 2 * v + 3, 3 * v}):
            for r in (1000, 2000, 4600, 25000):
                F = cdiv(r * v, 1000)
                for vc, rc in ((111, 5000), (111, 22000), (400, 60000)):
                    tdfee, tdsize = F + cdiv(rc * vc, 1000), v + vc
                    for i in (1000, 3000):
                        mr = max(1000, i)
                        core = B.core_model(F, v, V, tdfee, i, mr, mr)
                        st['points'] += 1
                        base = B.sigma_d(F, v, V, tdfee, tdsize, i)
                        if base < core:
                            st['sigma_d_honest_under'] += 1
                        slack = core - tdfee - cdiv(i * V, 1000)
                        if slack < 0:
                            st['slack_negative'] += 1
                        st['max_slack_sat'] = max(st['max_slack_sat'], slack)
                        sm = B.sigma_m(F, v, V, i)
                        if sm < core:
                            st['sigma_m_under_core_with_child'] += 1
                        if sigma_d0(F, v, V, 2, i) is not None:
                            st['sigma_d0_shown_with_child'] += 1
                        d0h = sigma_d0(F, v, V, 1, i)
                        if d0h is None or d0h > sm:
                            st['sigma_d0_above_sigma_m'] += 1
                        prev = base
                        for X in INFLATIONS:
                            st['claims'] += 1
                            sd = B.sigma_d(F, v, V, tdfee + X, tdsize, i)
                            if sd < prev:
                                st['sigma_d_monotone_fail'] += 1
                            prev = sd
                            if sd - core < X - slack:
                                st['sigma_d_unbounded_fail'] += 1
                            st['sigma_d_max_ratio'] = max(st['sigma_d_max_ratio'], round(sd / core, 3))
                            if X >= AMP_MIN_X:
                                st['sigma_d_max_amplification'] = max(st['sigma_d_max_amplification'],
                                                                      round((sd - base) / X, 3))
                            if X == xmax:
                                over = sd - core
                                if over <= 0:
                                    st['sigma_d_max_X_not_over'] += 1
                                m = st['sigma_d_min_over_at_max_X_sat']
                                st['sigma_d_min_over_at_max_X_sat'] = over if m is None else min(m, over)
    require(st['sigma_d_honest_under'] == 0, ['T6 honest sigma-d below Core', st])
    require(st['slack_negative'] == 0, ['T6 Core minimum below its rule-3 term', st])
    require(st['sigma_d_monotone_fail'] == 0, ['T6 sigma-d decreases in the claimed descendant fee', st])
    require(st['sigma_d_unbounded_fail'] == 0, ['T6 sigma-d overpayment below inflation minus slack', st])
    require(st['sigma_d_max_X_not_over'] == 0, ['T6 sigma-d not above Core at the largest inflation', st])
    require(st['sigma_d_max_amplification'] > 1.0, ['T6 floor term never amplifies the inflation', st])
    require(st['sigma_d0_shown_with_child'] == 0, ['T6 sigma-d0 shown with a reported child', st])
    require(st['sigma_d0_above_sigma_m'] == 0, ['T6 sigma-d0 above sigma-m', st])
    return st


def main():
    g = grid()
    tmp = tempfile.mkdtemp(prefix='rt-readback-')
    node = B.Node(tmp, [])
    try:
        node.ready()
        res = run(node)
    finally:
        node.close()
        shutil.rmtree(tmp, ignore_errors=True)
    ph = res['phases']
    incr = res['incr']
    slack = {}
    for s in ('same', 'grow'):
        V = res['Vs'][s]
        slack[s] = res['peer_min'][s] - res['dfee'] - cdiv(incr * V, 1000)
        require(slack[s] >= 0, ['peer minimum below its rule-3 term', s, slack[s]])
        h = ph['honest']['peer'][s]
        require(h['sigma_d']['admitted'], ['T1 honest sigma-d refused', s, h])
        require(not h['sigma_m']['admitted'], ['T1 sigma-m admitted with a child', s, h])
        require(h['sigma_d0']['withheld'], ['T5 sigma-d0 shown on honest readback', s, h])
        require(h['sigma_dv']['display_sat'] == h['sigma_d']['display_sat'], ['T1 sigma-dv != sigma-d', s, h])
        up = ph['prioritised_up']
        u = up['peer'][s]
        require(up['coordinator_admits_sigma_d'][s], ['T2 coordinator refuses its own sigma-d', s, up])
        require(u['sigma_d']['admitted'] and u['sigma_d']['over_peer_sat'] >= DELTA - slack[s],
                ['T2 inflated sigma-d does not overpay by the delta', s, u, slack[s]])
        require(u['sigma_dv']['display_sat'] == h['sigma_d']['display_sat'], ['T2 sigma-dv did not cancel delta', s, u])
        require(u['sigma_d0']['withheld'], ['T5 sigma-d0 shown on inflated readback', s, u])
        dn = ph['prioritised_down']['peer'][s]
        require(dn['sigma_d']['display_sat'] == dn['sigma_m']['display_sat'] and not dn['sigma_d']['admitted'],
                ['T3 deflated sigma-d not sigma-m or admitted', s, dn])
        require(dn['sigma_d0']['withheld'], ['T5 sigma-d0 shown on deflated readback', s, dn])
        fb = ph['fabricated_child']['peer'][s]
        for k in ('sigma_d', 'sigma_dv'):
            require(fb[k]['admitted'] and fb[k]['over_peer_sat'] >= DELTA - slack[s],
                    ['T4 fabricated child does not overpay', s, k, fb, slack[s]])
        require(fb['sigma_d0']['withheld'], ['T5 sigma-d0 shown on fabricated child', s, fb])
        hd = ph['hidden_child']['peer'][s]
        for k in ('sigma_m', 'sigma_d', 'sigma_d0', 'sigma_dv'):
            require(hd[k]['display_sat'] == hd['sigma_m']['display_sat'] and not hd[k]['admitted'],
                    ['T5 hidden child quote not sigma-m or admitted', s, k, hd])
    gu = ph['prioritised_up']
    require(gu['peer']['grow']['sigma_d']['display_sat'] > gu['coordinator_min_sat']['grow'],
            ['T2 grown sigma-d does not exceed the coordinator minimum', gu])
    out = {
        'schema': 'sitoshi/redteam-r57-sigma-d-readback-trust/1',
        'core': res['core'],
        'target': BASE + ' (Turn 721 sigma-d)',
        'finding': ('sigma-d trusts the coordinator node readback. A prioritisetransaction delta or an unbroadcast '
                    'valid child inflates the quote by at least the inflation minus Core slack; the floor term '
                    'amplifies it for grown replacements. sigma-dv cancels the delta but not the fabricated child. '
                    'sigma-d0 (withhold whenever a descendant is reported, else sigma-m) never overpays.'),
        'v_o': res['v_o'], 'fee_o': res['fee_o'], 'v_c': res['v_c'], 'fee_c': res['fee_c'],
        'dfee': res['dfee'], 'dsize': res['dsize'], 'Vs': res['Vs'], 'peer_min_sat': res['peer_min'],
        'peer_slack_sat': slack, 'phases': ph, 'grid': g,
        'scope': 'Fee display only. Consensus, R5.4 (v0.4), R8 and R9.1 unaffected.',
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    us, ug = gu['peer']['same'], gu['peer']['grow']
    fs, fg = ph['fabricated_child']['peer']['same'], ph['fabricated_child']['peer']['grow']
    print('PASS Red-Team sigma-d readback-trust audit: %s; peer min same %d / grow %d; T2 +%d delta: sigma-d over '
          'peer same %d / grow %d (coordinator min grow %d, sigma-d %d); T4 unbroadcast child: sigma-dv over peer '
          'same %d / grow %d; T3/T5 sigma-d = sigma-m refused; sigma-d0 withheld T1-T4; grid %d points / %d claims: '
          'monotone, overpay >= X - slack, max amplification %.3f, max ratio %.1f; %.1fs' % (
              res['core'], res['peer_min']['same'], res['peer_min']['grow'], DELTA,
              us['sigma_d']['over_peer_sat'], ug['sigma_d']['over_peer_sat'], gu['coordinator_min_sat']['grow'],
              ug['sigma_d']['display_sat'], fs['sigma_dv']['over_peer_sat'], fg['sigma_dv']['over_peer_sat'],
              g['points'], g['claims'], g['sigma_d_max_amplification'], g['sigma_d_max_ratio'],
              out['wall_seconds']))


if __name__ == '__main__':
    main()
