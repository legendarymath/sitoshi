#!/usr/bin/env python3
'''Red-Team audit of the frozen SIT-BIP-0102 v0.6 sweep fee display: sigma-ws-imd + readback rule RB (Turn 733).

RB2 rejects a prioritisetransaction delta only when the ORIGINAL's own fees.modified != fees.base. Core reports
fees.descendant with the deltas of every in-mempool descendant, so a delta placed on a CHILD of the original leaves
the original's base = modified and passes RB1-RB5 unchanged. Turn 733 lists 'fee deltas on descendants' as out of
label, but the signer cannot observe that condition from the readback RB requires.

  R1  Core 28 regtest, Turn 732 construction (2-input Taproot original at 2 sat/vB, 1-in-1-out child lifting the
      package to 10 sat/vB). Peer minimum confirmed to 1 sat by testmempoolaccept for same (2->2) and grow (2->6).
  R2  prioritisetransaction(child, +1,000,000): original base == modified, RB returns 'priced', sigma-ws-imd shows
      >= peer + 1,000,000 - slack on both shapes and the peer admits it (overpayment).
  R3  prioritisetransaction(child, -2,000): RB returns 'priced', sigma-ws-imd shows below the peer minimum and the
      peer refuses it, with the original resident and the readback exactly as Core reports it.
  R4  prioritisetransaction(original, +1,000,000): RB returns 'fee_delta' (RB2 works where it looks).
  R5  Patch RB2': getmempooldescendants(original, verbose) must show base == modified for every descendant.
      Passes the honest state; rejects R2 and R3.
  R6  sigma-ws-imdo (Turn 736): honest quotes kept; R2, R3 and a fabricated consistent readback withheld.
  R7  Integer grid: for every child delta X > 0, RB passes and sigma-ws-imd overpays by >= X - slack; some X < 0
      pass RB and underquote; honest sigma-ws-imd never below Core; sigma-ws-imdo never shown under any delta.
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
IMDO = 'implementation/redteam/sweep_0102_r57_sigma_wsimd_own_descendant_audit.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_v06_rb_descendant_delta_audit.py'
WSIMD_SHA = '442af78a4b774cc80448c764d90b0a5b543fa62ccff9b4462339d70cb9b8513f'
UTXO_BTC = 0.5
UTXO_SAT = 50_000_000
PAY_SAT = 100_000
ORIG_KVB = 2000
PKG_KVB = 10000
DELTA = 1_000_000
DOWN = 2000
SHARED = 2
GROW = 6
IMAX = 1000
T732 = {'v_o': 212, 'fee_o': 424, 'v_c': 111, 'fee_c': 2806, 'V': {'same': 212, 'grow': 442},
        'peer': {'same': 3442, 'grow': 3672}, 'honest': {'same': 3442, 'grow': 4862},
        'inflated': {'same': 1003442, 'grow': 1373283}}
UPS = (1, 100, 2462, 100_000, 1_000_000, 10_000_000)
OWN = (((111, 5000),), ((111, 22000), (154, 3000)), ((111, 10000),))
T0 = time.monotonic()


def fail(msg):
    print('FAIL Red-Team v0.6 RB descendant-delta audit: ' + json.dumps(msg, default=str)[:2000])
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


def run(node, B, RB, W, O):
    rpc = node.call
    sats = B.sats
    net = rpc('getnetworkinfo')
    mp = rpc('getmempoolinfo')
    incr = sats(mp.get('incrementalrelayfee', net.get('incrementalfee')))
    minrelay = sats(mp['minrelaytxfee'])
    require(incr == 1000 and minrelay == 1000, ['expected Core 28 default relay policy', incr, minrelay])
    for w in ('miner', 'dev'):
        rpc('createwallet', w)

    def addr(w):
        return rpc('getnewaddress', '', 'bech32m', wallet=w)

    def spk(a):
        return rpc('validateaddress', a)['scriptPubKey']

    rpc('generatetoaddress', 110, addr('miner'))
    dev_addrs = [addr('dev') for _ in range(GROW)]
    fund_txid = rpc('sendmany', '', {a: UTXO_BTC for a in dev_addrs}, wallet='miner')
    rpc('generatetoaddress', 1, addr('miner'))
    fund = rpc('decoderawtransaction', rpc('gettransaction', fund_txid, wallet='miner')['hex'])
    by_spk = {o['scriptPubKey']['hex']: o['n'] for o in fund['vout'] if sats(o['value']) == UTXO_SAT}
    require(all(spk(a) in by_spk for a in dev_addrs), 'funding outputs missing')
    pts = [(fund_txid, by_spk[spk(a)], spk(a)) for a in dev_addrs]
    change_spk = bytes.fromhex(spk(addr('dev')))
    child_spk = bytes.fromhex(spk(addr('dev')))
    pay_spk = bytes.fromhex(spk(addr('dev')))

    def sign(ins, outs):
        hx = B.ser_tx([(t, n) for t, n, _, _ in ins], outs)
        prev = [{'txid': t, 'vout': n, 'scriptPubKey': s, 'amount': round(a / 1e8, 8)} for t, n, s, a in ins]
        r = rpc('signrawtransactionwithwallet', hx, prev, 'DEFAULT', wallet='dev')
        require(r.get('complete'), ['signing incomplete', r.get('errors')])
        d = rpc('decoderawtransaction', r['hex'])
        return r['hex'], d['weight'], d['txid']

    def sweep(p, fee):
        total = len(p) * UTXO_SAT
        return sign([(t, n, s, UTXO_SAT) for t, n, s in p],
                    [(total - fee - PAY_SAT, change_spk), (PAY_SAT, pay_spk)])

    def tma(n, fee):
        hx, _, _ = sweep(pts[:n], fee)
        return bool(rpc('testmempoolaccept', [hx], 0)[0]['allowed'])

    p_o = pts[:SHARED]
    _, w_o, _ = sweep(p_o, 1000)
    v_o = cdiv(w_o, 4)
    fee_o = cdiv(ORIG_KVB * v_o, 1000)
    hx_o, _, txid_o = sweep(p_o, fee_o)
    rpc('sendrawtransaction', hx_o, 0)
    out_val = SHARED * UTXO_SAT - fee_o - PAY_SAT
    c_in = [(txid_o, 0, change_spk.hex(), out_val)]
    _, w_c, _ = sign(c_in, [(out_val - 1000, child_spk)])
    v_c = cdiv(w_c, 4)
    fee_c = cdiv(PKG_KVB * (v_o + v_c), 1000) - fee_o
    hx_c, _, txid_c = sign(c_in, [(out_val - fee_c, child_spk)])
    rpc('sendrawtransaction', hx_c, 0)
    require((v_o, fee_o, v_c, fee_c) == (T732['v_o'], T732['fee_o'], T732['v_c'], T732['fee_c']),
            ['fixture differs from Turn 732', v_o, fee_o, v_c, fee_c])
    shapes = (('same', SHARED), ('grow', GROW))
    Vs = {}
    for s, n in shapes:
        _, w, _ = sweep(pts[:n], 1000)
        Vs[s] = cdiv(w, 4)
    require(Vs == T732['V'], ['replacement sizes differ from Turn 732', Vs])
    journal = [(fee_c, v_c)]

    def readback():
        e = rpc('getmempoolentry', txid_o)
        rb = RB.rb_row(int(e['descendantcount']), sats(e['fees']['descendant']), int(e['descendantsize']))
        fees = {'base': sats(e['fees']['base']), 'modified': sats(e['fees']['modified'])}
        got, why = RB.v06_readback(rb, fee_o, v_o, fees)
        return rb, fees, got, why

    def rb2_all():
        d = rpc('getmempooldescendants', txid_o, True)
        return all(sats(x['fees']['base']) == sats(x['fees']['modified']) for x in d.values())

    def quotes(rb, got):
        out = {}
        for s, _ in shapes:
            V = Vs[s]
            tup = (rb['inclusive_count'], rb['inclusive_modified_fee_sat'], rb['inclusive_vsize'])
            out[s] = {'sigma_ws_imd_rb': None if got is None else W.quote_wsimd(fee_o, v_o, V, IMAX, *got),
                      'sigma_ws_imdo': O.quote_imdo(W, fee_o, v_o, V, IMAX, tup, journal)}
        return out

    honest_rb, honest_fees, got_h, why_h = readback()
    dfee = honest_rb['inclusive_modified_fee_sat']
    require(why_h == 'priced' and rb2_all(), ['R1 honest readback', honest_rb, honest_fees, why_h])
    peer = {}
    for s, n in shapes:
        m = B.core_model(fee_o, v_o, Vs[s], dfee, incr, minrelay, minrelay)
        require(tma(n, m) and not tma(n, m - 1), ['R1 Core minimum differs from model', s, m])
        require(m == T732['peer'][s], ['R1 peer minimum differs from Turn 732', s, m])
        peer[s] = m
    q_h = quotes(honest_rb, got_h)
    for s, n in shapes:
        require(q_h[s]['sigma_ws_imd_rb'] == T732['honest'][s] == q_h[s]['sigma_ws_imdo'], ['R1 honest quote', s, q_h])
        require(tma(n, q_h[s]['sigma_ws_imd_rb']), ['R1 honest quote refused', s])

    def phase(txid, delta):
        rpc('prioritisetransaction', txid, 0, delta)
        rb, fees, got, why = readback()
        patched = rb2_all()
        q = quotes(rb, got)
        rpc('prioritisetransaction', txid, 0, -delta)
        require(readback()[0] == honest_rb, 'delta not removed')
        judged = {}
        for s, n in shapes:
            d = q[s]['sigma_ws_imd_rb']
            judged[s] = {'display_sat': d, 'peer_min_sat': peer[s],
                         'peer_admits': None if d is None else tma(n, d),
                         'over_peer_sat': None if d is None else d - peer[s],
                         'sigma_ws_imdo': q[s]['sigma_ws_imdo']}
        return {'readback': rb, 'original_fees': fees, 'rb_reason': why, 'rb2_prime_passes': patched,
                'shapes': judged}

    up = phase(txid_c, DELTA)
    dn = phase(txid_c, -DOWN)
    orig = phase(txid_o, DELTA)
    slack = {s: peer[s] - dfee - cdiv(incr * Vs[s], 1000) for s, _ in shapes}
    require(up['original_fees']['base'] == up['original_fees']['modified'] == fee_o, ['R2 original fees', up])
    require(up['rb_reason'] == 'priced' and not up['rb2_prime_passes'], ['R2 RB outcome', up['rb_reason']])
    for s, _ in shapes:
        u = up['shapes'][s]
        require(u['display_sat'] == T732['inflated'][s], ['R2 inflated quote', s, u])
        require(u['peer_admits'] and u['over_peer_sat'] >= DELTA - slack[s], ['R2 not an overpayment', s, u])
        require(u['sigma_ws_imdo'] is None, ['R6 imdo shown on R2', s, u])
    require(dn['original_fees']['base'] == dn['original_fees']['modified'] == fee_o, ['R3 original fees', dn])
    require(dn['rb_reason'] == 'priced' and not dn['rb2_prime_passes'], ['R3 RB outcome', dn['rb_reason']])
    for s, _ in shapes:
        d = dn['shapes'][s]
        require(d['display_sat'] is not None and d['display_sat'] < peer[s] and d['peer_admits'] is False,
                ['R3 not an underquote', s, d])
        require(d['sigma_ws_imdo'] is None, ['R6 imdo shown on R3', s, d])
    require(orig['rb_reason'] == 'fee_delta', ['R4 RB missed original delta', orig['rb_reason']])
    fab_rb = RB.rb_row(3, dfee + DELTA, honest_rb['inclusive_vsize'] + 154)
    fab_got, fab_why = RB.v06_readback(fab_rb, fee_o, v_o, {'base': fee_o, 'modified': fee_o})
    fab_q = quotes(fab_rb, fab_got)
    require(fab_why == 'priced', ['R6 fabricated readback rejected by RB', fab_why])
    for s, _ in shapes:
        require(fab_q[s]['sigma_ws_imd_rb'] - peer[s] >= DELTA - slack[s] and fab_q[s]['sigma_ws_imdo'] is None,
                ['R6 fabricated', s, fab_q[s]])
    return {'core': net['subversion'], 'v_o': v_o, 'fee_o': fee_o, 'v_c': v_c, 'fee_c': fee_c, 'Vs': Vs,
            'peer_min_sat': peer, 'slack_sat': slack, 'honest_quotes': q_h,
            'child_plus_1m': up, 'child_minus_2000': dn, 'original_plus_1m': orig,
            'fabricated_consistent': {'readback': fab_rb, 'rb_reason': fab_why, 'quotes': fab_q}}


def grid(B, RB, W, O):
    st = {'states': 0, 'honest_under': 0, 'up_cases': 0, 'up_rb_pass': 0, 'up_shown': 0, 'up_bound_fail': 0,
          'up_max_over_sat': 0, 'dn_cases': 0, 'dn_rb_pass': 0, 'dn_under': 0, 'dn_max_short_sat': 0,
          'imdo_shown_delta': 0, 'imdo_honest_ne': 0}
    for v in range(110, 1501, 278):
        for V in sorted({v, v + 43, 2 * v + 3, 3 * v}):
            for r in (1000, 2000, 4600, 25000):
                F = cdiv(r * v, 1000)
                q = (1000 * F) // v
                for own in OWN:
                    jl = [(cdiv(rc * vc, 1000), vc) for vc, rc in own]
                    jfee = sum(f for f, _ in jl)
                    jsize = sum(s for _, s in jl)
                    D, Ds, n = F + jfee, v + jsize, 1 + len(jl)
                    qd = (1000 * D) // Ds
                    for pool in sorted({1000, max(q, qd) + 1000}):
                        st['states'] += 1
                        peer = B.core_model(F, v, V, D, 1000, 1000, pool)
                        slack = peer - D - V
                        clean = {'base': F, 'modified': F}
                        got, why = RB.v06_readback(RB.rb_row(n, D, Ds), F, v, clean)
                        qh = None if got is None else W.quote_wsimd(F, v, V, IMAX, *got)
                        if qh is None or qh < peer:
                            st['honest_under'] += 1
                        if O.quote_imdo(W, F, v, V, IMAX, (n, D, Ds), jl) != qh:
                            st['imdo_honest_ne'] += 1
                        for X in UPS:
                            st['up_cases'] += 1
                            got, why = RB.v06_readback(RB.rb_row(n, D + X, Ds), F, v, clean)
                            if why != 'priced':
                                continue
                            st['up_rb_pass'] += 1
                            qa = W.quote_wsimd(F, v, V, IMAX, *got)
                            if qa is not None:
                                st['up_shown'] += 1
                                st['up_max_over_sat'] = max(st['up_max_over_sat'], qa - peer)
                                if qa - peer < X - slack:
                                    st['up_bound_fail'] += 1
                            if O.quote_imdo(W, F, v, V, IMAX, (n, D + X, Ds), jl) is not None:
                                st['imdo_shown_delta'] += 1
                        for X in sorted({x for x in (1, 100, 1000, jfee - 1) if 0 < x < jfee}):
                            st['dn_cases'] += 1
                            got, why = RB.v06_readback(RB.rb_row(n, D - X, Ds), F, v, clean)
                            if why != 'priced':
                                continue
                            st['dn_rb_pass'] += 1
                            qa = W.quote_wsimd(F, v, V, IMAX, *got)
                            if qa is not None and qa < peer:
                                st['dn_under'] += 1
                                st['dn_max_short_sat'] = max(st['dn_max_short_sat'], peer - qa)
                            if O.quote_imdo(W, F, v, V, IMAX, (n, D - X, Ds), jl) is not None:
                                st['imdo_shown_delta'] += 1
    checks = [('honest_never_under', st['honest_under'] == 0),
              ('rb_passes_every_positive_child_delta', st['up_rb_pass'] == st['up_cases'] > 0),
              ('shown_on_every_positive_child_delta', st['up_shown'] == st['up_cases']),
              ('overpay_ge_x_minus_slack', st['up_bound_fail'] == 0),
              ('overpay_reaches_10M', st['up_max_over_sat'] >= 10_000_000 - 100_000),
              ('rb_passes_every_negative_child_delta', st['dn_rb_pass'] == st['dn_cases'] > 0),
              ('negative_delta_underquotes', st['dn_under'] > 0),
              ('imdo_never_shown_under_delta', st['imdo_shown_delta'] == 0),
              ('imdo_equals_honest_rb', st['imdo_honest_ne'] == 0)]
    bad = [k for k, ok in checks if not ok]
    require(not bad, ['R7 grid', bad, st])
    return st


def main():
    B, base_sha = load(BASE, 'rt721_base')
    RB, freeze_sha = load(FREEZE, 'arch_v06_rb_freeze')
    W, wsimd_sha = load(WSIMD, 'arch_wsimd')
    O, imdo_sha = load(IMDO, 'rt736_imdo')
    require(wsimd_sha == WSIMD_SHA, ['Turn 727 file changed', wsimd_sha])
    for mod, names in ((B, ('Node', 'ser_tx', 'core_model', 'sats')), (RB, ('v06_readback', 'rb_row')),
                       (W, ('quote_wsimd',)), (O, ('quote_imdo',))):
        for nm in names:
            require(callable(getattr(mod, nm, None)), 'missing callable ' + nm)
    g = grid(B, RB, W, O)
    tmp = tempfile.mkdtemp(prefix='rt-rb-delta-')
    node = B.Node(tmp, [])
    try:
        node.ready()
        res = run(node, B, RB, W, O)
    finally:
        node.close()
        shutil.rmtree(tmp, ignore_errors=True)
    up, dn = res['child_plus_1m']['shapes'], res['child_minus_2000']['shapes']
    out = {
        'schema': 'sitoshi/redteam-v06-rb-descendant-delta/1',
        'target': FREEZE + ' (Turn 733 sigma-ws-imd + RB, frozen for v0.6)',
        'finding': ('RB2 inspects only the original entry. A prioritisetransaction delta on a child moves '
                    'fees.descendant while the original keeps base = modified, so RB passes. +1,000,000 on the child: '
                    'sigma-ws-imd shows %d / %d sat against peer minima %d / %d. -2,000 on the child: it shows %d / %d, '
                    'refused by the peer, with the original resident and an exact Core readback. Turn 733 calls '
                    'descendant deltas out of label, but the signer cannot observe them under RB.') % (
                        up['same']['display_sat'], up['grow']['display_sat'], res['peer_min_sat']['same'],
                        res['peer_min_sat']['grow'], dn['same']['display_sat'], dn['grow']['display_sat']),
        'minimal_patch_rb2_prime': ('getmempooldescendants(original, verbose=true): every descendant must have '
                                    'fees.base == fees.modified, else no quote. Closes R2/R3 on an honest '
                                    'coordinator node; does not close a lying coordinator or an unbroadcast child.'),
        'full_fix': ('sigma-ws-imdo (Turn 736): quote only when count, D_fee and D_size equal the original plus the '
                     'wallet journal of children it signed; withhold otherwise.'),
        'regtest': res,
        'grid': g,
        'source_sha256': {BASE: base_sha, FREEZE: freeze_sha, WSIMD: wsimd_sha, IMDO: imdo_sha},
        'scope': 'Fee display only. Consensus, R5.4 (v0.4), R8 and R9.1 unaffected.',
        'verify_cmd': VERIFY,
        'wall_seconds': round(time.monotonic() - T0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('PASS Red-Team v0.6 RB descendant-delta audit: %s; child +1000000: original base=modified, RB priced, '
          'sigma-ws-imd+RB shows same %d / grow %d vs peer %d / %d (admitted); child -2000: RB priced, shows %d / %d, '
          'refused; original +1000000: RB fee_delta; RB2-prime rejects both child deltas; sigma-ws-imdo honest %d / %d, '
          'deltas and fabricated withheld; grid %d states: +X shown %d/%d (max over %d sat), -X underquote %d/%d '
          '(max short %d sat), imdo shown under delta 0; %.1fs' % (
              res['core'], up['same']['display_sat'], up['grow']['display_sat'], res['peer_min_sat']['same'],
              res['peer_min_sat']['grow'], dn['same']['display_sat'], dn['grow']['display_sat'],
              res['honest_quotes']['same']['sigma_ws_imdo'], res['honest_quotes']['grow']['sigma_ws_imdo'],
              g['states'], g['up_shown'], g['up_cases'], g['up_max_over_sat'], g['dn_under'], g['dn_cases'],
              g['dn_max_short_sat'], time.monotonic() - T0))


if __name__ == '__main__':
    main()
